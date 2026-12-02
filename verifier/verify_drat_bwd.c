/*
 * verify_drat_bwd.c
 *
 * Standalone, zero-dependency, strict DIMACS-compliant backward-core RUP verifier
 * with optional minimal core-proof emission (--emit-core <path>).
 *
 * Architecture:
 *   - Strict token-based DIMACS CNF parser (arbitrary line lengths, multi-line
 *     clauses, exact p cnf <nvars> <nclauses> header and literal bounds checks,
 *     exact clause-count check, original empty-clause preservation, duplicate
 *     literal canonicalization, and tautology handling).
 *   - Strict token-based ASCII DRAT parser (rejects nonnumeric tokens, missing
 *     0 terminators, and out-of-range literals; supports additions and deletions).
 *   - Two-watch-list core-first unit propagation (separate core_watches and
 *     noncore_watches arrays with blocking literals and inline binary clauses).
 *   - 64-bit arena offsets (size_t), checked dynamic allocations (no fixed
 *     clause-length or line-length buffers), checked stream I/O.
 *
 * Usage:
 *   verify_drat_bwd <formula.cnf> <proof.drat> [--emit-core <core.drat>]
 */

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    size_t offset;
    int32_t len;
    int32_t alive;
    int32_t core;
    int32_t in_core_watch;
    int32_t is_orig;
    uint64_t hash;
    int32_t hash_next;
} Clause;

typedef struct {
    int32_t cid;
    int32_t blocker;
    int32_t is_bin;
} Watch;

typedef struct {
    Watch *data;
    int32_t len;
    int32_t cap;
} WatchVec;

typedef struct {
    int32_t is_del;
    int32_t cid;
} Event;

typedef struct {
    int32_t *data;
    size_t len;
    size_t cap;
} LitBuf;

static void die_msg(const char *msg) {
    fprintf(stderr, "ERROR: %s\n", msg);
    exit(2);
}

static void *xmalloc(size_t n, size_t sz) {
    if (sz != 0 && n > SIZE_MAX / sz) die_msg("allocation size overflow");
    void *p = malloc(n * sz);
    if (!p && n * sz > 0) die_msg("out of memory (malloc)");
    return p;
}

static void *xcalloc(size_t n, size_t sz) {
    if (sz != 0 && n > SIZE_MAX / sz) die_msg("allocation size overflow");
    void *p = calloc(n, sz);
    if (!p && n * sz > 0) die_msg("out of memory (calloc)");
    return p;
}

static void *xrealloc(void *ptr, size_t n, size_t sz) {
    if (sz != 0 && n > SIZE_MAX / sz) die_msg("allocation size overflow");
    void *p = realloc(ptr, n * sz);
    if (!p && n * sz > 0) die_msg("out of memory (realloc)");
    return p;
}

static void litbuf_push(LitBuf *b, int32_t x) {
    if (b->len == b->cap) {
        if (b->cap > SIZE_MAX / 2) die_msg("litbuf overflow");
        size_t ncap = b->cap ? b->cap * 2 : 64;
        b->data = (int32_t *)xrealloc(b->data, ncap, sizeof(int32_t));
        b->cap = ncap;
    }
    b->data[b->len++] = x;
}

static int32_t *lit_arena = NULL;
static size_t arena_len = 0, arena_cap = 0;

static Clause *clauses = NULL;
static int32_t n_clauses = 0, cap_clauses = 0;
static int32_t declared_vars = 0;
static int32_t declared_clauses = 0;

static WatchVec *core_watches = NULL;
static WatchVec *noncore_watches = NULL;
static size_t watch_sz = 0;

static Event *events = NULL;
static int32_t n_events = 0, cap_events = 0;

#define HT_BITS 21
#define HT_SIZE (1u << HT_BITS)
#define HT_MASK (HT_SIZE - 1u)
static int32_t *ht_head = NULL;

static LitBuf scratch_sort_a = {NULL, 0, 0};
static LitBuf scratch_sort_b = {NULL, 0, 0};

static inline size_t lit_idx(int32_t l) {
    if (l > 0) return (size_t)l * 2u;
    return (size_t)(-l) * 2u + 1u;
}

static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

static uint64_t clause_hash(const int32_t *lits, int32_t len) {
    uint64_t s = (uint64_t)(uint32_t)len * 0x9e3779b97f4a7c15ULL;
    uint64_t x = 0;
    for (int32_t i = 0; i < len; i++) {
        uint64_t h = mix64((uint64_t)(uint32_t)lits[i]);
        s += h;
        x ^= h;
    }
    return s ^ (x << 1);
}

static int cmp_int32(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a;
    int32_t y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

/*
 * Canonicalize a literal buffer in place:
 *   - sorts literals ascending
 *   - removes duplicates (e.g., [1, 1] -> [1])
 *   - returns 1 if the clause is a tautology (contains both l and -l), else 0.
 */
static int canonicalize_clause(LitBuf *b) {
    if (b->len <= 1) return 0;
    qsort(b->data, b->len, sizeof(int32_t), cmp_int32);
    size_t w = 0;
    for (size_t i = 0; i < b->len; i++) {
        if (w == 0 || b->data[i] != b->data[w - 1]) {
            b->data[w++] = b->data[i];
        }
    }
    b->len = w;
    /* Check tautology using two pointers on sorted ascending unique array. */
    size_t lo = 0, hi = b->len;
    while (lo < hi && b->data[lo] < 0) {
        int32_t target = -b->data[lo];
        while (hi > lo && b->data[hi - 1] > target) hi--;
        if (hi > lo && b->data[hi - 1] == target) return 1;
        lo++;
    }
    return 0;
}

static int clause_eq_sorted(const Clause *c, const int32_t *sorted_buf, int32_t len) {
    if (c->len != len) return 0;
    if (len == 0) return 1;
    scratch_sort_b.len = 0;
    const int32_t *cl = &lit_arena[c->offset];
    for (int32_t i = 0; i < len; i++) litbuf_push(&scratch_sort_b, cl[i]);
    qsort(scratch_sort_b.data, scratch_sort_b.len, sizeof(int32_t), cmp_int32);
    for (int32_t i = 0; i < len; i++) {
        if (scratch_sort_b.data[i] != sorted_buf[i]) return 0;
    }
    return 1;
}

static inline void watch_push(WatchVec *v, int32_t cid, int32_t blocker, int32_t is_bin) {
    if (v->len == v->cap) {
        if (v->cap > INT32_MAX / 2) die_msg("watch vector overflow");
        int32_t ncap = v->cap ? v->cap * 2 : 8;
        v->data = (Watch *)xrealloc(v->data, (size_t)ncap, sizeof(Watch));
        v->cap = ncap;
    }
    v->data[v->len].cid = cid;
    v->data[v->len].blocker = blocker;
    v->data[v->len].is_bin = is_bin;
    v->len++;
}

static void init_watches(int32_t nvars) {
    watch_sz = (size_t)(nvars + 2) * 2u;
    core_watches = (WatchVec *)xcalloc(watch_sz, sizeof(WatchVec));
    noncore_watches = (WatchVec *)xcalloc(watch_sz, sizeof(WatchVec));
}

static int32_t *unit_cids = NULL;
static int32_t n_unit = 0, cap_unit = 0;

static void add_unit_cid(int32_t cid) {
    if (n_unit == cap_unit) {
        if (cap_unit > INT32_MAX / 2) die_msg("unit_cids overflow");
        int32_t ncap = cap_unit ? cap_unit * 2 : 64;
        unit_cids = (int32_t *)xrealloc(unit_cids, (size_t)ncap, sizeof(int32_t));
        cap_unit = ncap;
    }
    unit_cids[n_unit++] = cid;
}

static void push_event(int32_t is_del, int32_t cid) {
    if (n_events == cap_events) {
        if (cap_events > INT32_MAX / 2) die_msg("events overflow");
        int32_t ncap = cap_events ? cap_events * 2 : 8192;
        events = (Event *)xrealloc(events, (size_t)ncap, sizeof(Event));
        cap_events = ncap;
    }
    events[n_events].is_del = is_del;
    events[n_events].cid = cid;
    n_events++;
}

static void attach_watches_to(WatchVec *warr, int32_t cid) {
    Clause *c = &clauses[cid];
    if (c->len == 2) {
        int32_t l0 = lit_arena[c->offset];
        int32_t l1 = lit_arena[c->offset + 1];
        watch_push(&warr[lit_idx(l0)], cid, l1, 1);
        watch_push(&warr[lit_idx(l1)], cid, l0, 1);
    } else if (c->len > 2) {
        int32_t l0 = lit_arena[c->offset];
        int32_t l1 = lit_arena[c->offset + 1];
        watch_push(&warr[lit_idx(l0)], cid, l1, 0);
        watch_push(&warr[lit_idx(l1)], cid, l0, 0);
    }
}

static int32_t add_clause_raw(const int32_t *lits, int32_t len, int32_t is_orig) {
    if (n_clauses == cap_clauses) {
        if (cap_clauses > INT32_MAX / 2) die_msg("clause table overflow");
        int32_t ncap = cap_clauses ? cap_clauses * 2 : 8192;
        clauses = (Clause *)xrealloc(clauses, (size_t)ncap, sizeof(Clause));
        cap_clauses = ncap;
    }
    size_t ulen = (size_t)len;
    if (ulen > SIZE_MAX - arena_len) die_msg("lit_arena overflow");
    if (arena_len + ulen > arena_cap) {
        if (arena_cap > SIZE_MAX / 2) die_msg("lit_arena overflow");
        size_t ncap = arena_cap ? arena_cap * 2 : ((size_t)1u << 22);
        while (arena_len + ulen > ncap) {
            if (ncap > SIZE_MAX / 2) die_msg("lit_arena overflow");
            ncap *= 2;
        }
        lit_arena = (int32_t *)xrealloc(lit_arena, ncap, sizeof(int32_t));
        arena_cap = ncap;
    }
    int32_t cid = n_clauses++;
    Clause *c = &clauses[cid];
    c->offset = arena_len;
    c->len = len;
    c->alive = 1;
    c->core = 0;
    c->in_core_watch = 0;
    c->is_orig = is_orig;
    c->hash = clause_hash(lits, len);
    for (int32_t i = 0; i < len; i++) {
        lit_arena[arena_len++] = lits[i];
    }
    uint32_t b = (uint32_t)(c->hash & HT_MASK);
    c->hash_next = ht_head[b];
    ht_head[b] = cid;
    if (len <= 1) add_unit_cid(cid);
    return cid;
}

static int32_t delete_clause_raw(const int32_t *sorted_lits, int32_t len) {
    uint64_t h = clause_hash(sorted_lits, len);
    uint32_t b = (uint32_t)(h & HT_MASK);
    int32_t prev = -1;
    int32_t cur = ht_head[b];
    while (cur != -1) {
        Clause *c = &clauses[cur];
        if (c->alive && c->hash == h && clause_eq_sorted(c, sorted_lits, len)) {
            c->alive = 0;
            if (prev == -1) ht_head[b] = c->hash_next;
            else clauses[prev].hash_next = c->hash_next;
            return cur;
        }
        prev = cur;
        cur = c->hash_next;
    }
    return -1;
}

/* ==================== Strict Buffered Token Reader ==================== */

typedef struct {
    FILE *fp;
    unsigned char buf[1 << 16];
    size_t pos;
    size_t len;
    int eof;
    int at_bol;
} Stream;

static void stream_init(Stream *s, FILE *fp) {
    s->fp = fp;
    s->pos = 0;
    s->len = 0;
    s->eof = 0;
    s->at_bol = 1;
}

static inline int stream_getc(Stream *s) {
    if (s->pos >= s->len) {
        if (s->eof) return EOF;
        s->len = fread(s->buf, 1, sizeof(s->buf), s->fp);
        s->pos = 0;
        if (s->len == 0) {
            if (ferror(s->fp)) die_msg("I/O read error");
            s->eof = 1;
            return EOF;
        }
    }
    int ch = (int)s->buf[s->pos++];
    s->at_bol = (ch == '\n');
    return ch;
}

static inline int stream_peek(Stream *s) {
    if (s->pos >= s->len) {
        if (s->eof) return EOF;
        s->len = fread(s->buf, 1, sizeof(s->buf), s->fp);
        s->pos = 0;
        if (s->len == 0) {
            if (ferror(s->fp)) die_msg("I/O read error");
            s->eof = 1;
            return EOF;
        }
    }
    return (int)s->buf[s->pos];
}

static void skip_to_eol(Stream *s) {
    int ch;
    while ((ch = stream_getc(s)) != EOF) {
        if (ch == '\n') break;
    }
}

/* Read next whitespace-delimited token into tok (dynamically sized up to 64 bytes).
 * Skips DIMACS comment lines starting with 'c' at beginning of a line when allow_comments != 0.
 * Returns 1 if a token was read, 0 on clean EOF. */
static int read_token(Stream *s, char *tok, size_t tok_sz, int allow_comments) {
    for (;;) {
        int ch;
        while ((ch = stream_peek(s)) != EOF && isspace(ch)) {
            (void)stream_getc(s);
        }
        if (ch == EOF) return 0;
        if (allow_comments && s->at_bol && ch == 'c') {
            (void)stream_getc(s);
            int nxt = stream_peek(s);
            if (nxt == EOF || isspace(nxt)) {
                skip_to_eol(s);
                continue;
            }
            /* 'c' followed immediately by non-whitespace is a real (invalid) token */
            tok[0] = 'c';
            size_t n = 1;
            while ((ch = stream_peek(s)) != EOF && !isspace(ch)) {
                if (n + 1 >= tok_sz) die_msg("token too long");
                tok[n++] = (char)stream_getc(s);
            }
            tok[n] = '\0';
            return 1;
        }
        size_t n = 0;
        while ((ch = stream_peek(s)) != EOF && !isspace(ch)) {
            if (n + 1 >= tok_sz) die_msg("token too long");
            tok[n++] = (char)stream_getc(s);
        }
        tok[n] = '\0';
        return 1;
    }
}

/* Strictly parse a base-10 signed 64-bit integer with no trailing characters. */
static int parse_int64_strict(const char *tok, int64_t *out) {
    if (!tok || tok[0] == '\0') return 0;
    const char *p = tok;
    int neg = 0;
    if (*p == '-') {
        neg = 1;
        p++;
    } else if (*p == '+') {
        return 0; /* DIMACS literals do not use leading '+' */
    }
    if (*p < '0' || *p > '9') return 0;
    uint64_t acc = 0;
    while (*p) {
        if (*p < '0' || *p > '9') return 0;
        uint64_t d = (uint64_t)(*p - '0');
        if (acc > (UINT64_MAX - d) / 10u) return 0;
        acc = acc * 10u + d;
        p++;
    }
    if (neg) {
        if (acc == 0 || acc > (uint64_t)INT64_MAX) return 0;
        *out = -(int64_t)acc;
    } else {
        if (acc > (uint64_t)INT64_MAX) return 0;
        *out = (int64_t)acc;
    }
    return 1;
}

static void parse_cnf_file(const char *path, int32_t *out_init_cnt) {
    FILE *fc = fopen(path, "rb");
    if (!fc) {
        perror(path);
        exit(2);
    }
    Stream st;
    stream_init(&st, fc);
    char tok[64];

    /* 1. Require exact DIMACS problem header: p cnf <nvars> <nclauses> */
    if (!read_token(&st, tok, sizeof(tok), 1) || strcmp(tok, "p") != 0) {
        die_msg("missing or malformed DIMACS 'p cnf' header");
    }
    if (!read_token(&st, tok, sizeof(tok), 0) || strcmp(tok, "cnf") != 0) {
        die_msg("expected 'cnf' after 'p'");
    }
    int64_t nv = 0, nc = 0;
    if (!read_token(&st, tok, sizeof(tok), 0) || !parse_int64_strict(tok, &nv) ||
        nv < 0 || nv > 100000000LL) {
        die_msg("invalid nvars in DIMACS header");
    }
    if (!read_token(&st, tok, sizeof(tok), 0) || !parse_int64_strict(tok, &nc) ||
        nc < 0 || nc > 100000000LL) {
        die_msg("invalid nclauses in DIMACS header");
    }
    /* Ensure only horizontal whitespace before end-of-line after header */
    for (;;) {
        int ch = stream_peek(&st);
        if (ch == ' ' || ch == '\t' || ch == '\r') {
            (void)stream_getc(&st);
        } else if (ch == '\n' || ch == EOF) {
            if (ch == '\n') (void)stream_getc(&st);
            break;
        } else {
            die_msg("unexpected trailing token on DIMACS header line");
        }
    }

    declared_vars = (int32_t)nv;
    declared_clauses = (int32_t)nc;
    init_watches(declared_vars);

    /* 2. Parse clauses across arbitrary whitespace/newlines until literal 0 */
    int32_t seen_clauses = 0;
    int in_clause = 0;
    scratch_sort_a.len = 0;

    while (read_token(&st, tok, sizeof(tok), !in_clause)) {
        int64_t v = 0;
        if (!parse_int64_strict(tok, &v)) {
            fprintf(stderr, "ERROR: invalid literal token '%s' in CNF\n", tok);
            exit(2);
        }
        if (v == 0) {
            int is_taut = canonicalize_clause(&scratch_sort_a);
            if (!is_taut) {
                if (scratch_sort_a.len > (size_t)INT32_MAX) die_msg("clause too long");
                add_clause_raw(scratch_sort_a.data, (int32_t)scratch_sort_a.len, 1);
            }
            seen_clauses++;
            scratch_sort_a.len = 0;
            in_clause = 0;
        } else {
            int64_t av = v > 0 ? v : -v;
            if (av > declared_vars) {
                fprintf(stderr, "ERROR: literal %lld exceeds declared nvars %d\n",
                        (long long)v, declared_vars);
                exit(2);
            }
            litbuf_push(&scratch_sort_a, (int32_t)v);
            in_clause = 1;
        }
    }
    if (fclose(fc) != 0) die_msg("error closing CNF file");
    if (in_clause) {
        die_msg("unterminated clause at EOF in CNF (missing trailing 0)");
    }
    if (seen_clauses != declared_clauses) {
        fprintf(stderr, "ERROR: CNF clause count mismatch (declared %d, parsed %d)\n",
                declared_clauses, seen_clauses);
        exit(2);
    }
    *out_init_cnt = seen_clauses;
}

/* ==================== Propagation & Backward Core Marking ==================== */

static int8_t *assign_val = NULL;
static int32_t *reason_cid = NULL;
static int8_t *var_mark = NULL;
static int32_t *trail = NULL;
static int32_t trail_len = 0;

static inline int eval_lit(int32_t l) {
    int32_t v = l > 0 ? l : -l;
    int8_t a = assign_val[v];
    if (a == 0) return 0;
    return ((l > 0 && a == 1) || (l < 0 && a == -1)) ? 1 : -1;
}

static inline int assign_lit(int32_t l, int32_t rcid) {
    int e = eval_lit(l);
    if (e == 1) return 1;
    if (e == -1) return 0;
    int32_t v = l > 0 ? l : -l;
    assign_val[v] = (l > 0) ? 1 : -1;
    reason_cid[v] = rcid;
    trail[trail_len++] = v;
    return 1;
}

static int32_t prop_lit_arr(WatchVec *warr, int32_t false_lit, int is_core_arr) {
    WatchVec *wl = &warr[lit_idx(false_lit)];
    Watch *wd = wl->data;
    int32_t i = 0, j = 0, n = wl->len;
    while (i < n) {
        Watch w = wd[i++];
        int eb = eval_lit(w.blocker);
        if (eb == 1) {
            wd[j++] = w;
            continue;
        }
        Clause *c = &clauses[w.cid];
        if (!c->alive) {
            continue;
        }
        if (!is_core_arr && c->in_core_watch) {
            continue;
        }
        if (w.is_bin) {
            wd[j++] = w;
            if (eb == -1) {
                while (i < n) wd[j++] = wd[i++];
                wl->len = j;
                return w.cid;
            }
            assign_lit(w.blocker, w.cid);
            continue;
        }
        int32_t *cl = &lit_arena[c->offset];
        int32_t clen = c->len;
        if (cl[0] == false_lit) {
            cl[0] = cl[1];
            cl[1] = false_lit;
        }
        int32_t first = cl[0];
        if (first != w.blocker && eval_lit(first) == 1) {
            w.blocker = first;
            wd[j++] = w;
            continue;
        }
        int moved = 0;
        for (int32_t k = 2; k < clen; k++) {
            int32_t lk = cl[k];
            if (eval_lit(lk) != -1) {
                cl[1] = lk;
                cl[k] = false_lit;
                watch_push(&warr[lit_idx(lk)], w.cid, first, 0);
                moved = 1;
                break;
            }
        }
        if (moved) continue;
        w.blocker = first;
        wd[j++] = w;
        if (!assign_lit(first, w.cid)) {
            while (i < n) wd[j++] = wd[i++];
            wl->len = j;
            return w.cid;
        }
    }
    wl->len = j;
    return -1;
}

static int32_t propagate_two_level(void) {
    int32_t q_core = 0;
    int32_t q_noncore = 0;
    while (q_core < trail_len || q_noncore < trail_len) {
        while (q_core < trail_len) {
            int32_t v = trail[q_core++];
            int32_t fl = (assign_val[v] == 1) ? -v : v;
            int32_t conf = prop_lit_arr(core_watches, fl, 1);
            if (conf >= 0) return conf;
        }
        if (q_noncore < trail_len) {
            int32_t v = trail[q_noncore++];
            int32_t fl = (assign_val[v] == 1) ? -v : v;
            int32_t conf = prop_lit_arr(noncore_watches, fl, 0);
            if (conf >= 0) return conf;
        }
    }
    return -1;
}

static void mark_clause_vars(int32_t cid) {
    Clause *c = &clauses[cid];
    if (!c->core) {
        c->core = 1;
        if (c->alive && c->len >= 2 && !c->in_core_watch) {
            c->in_core_watch = 1;
            attach_watches_to(core_watches, cid);
        }
    }
    const int32_t *cl = &lit_arena[c->offset];
    for (int32_t i = 0; i < c->len; i++) {
        int32_t v = cl[i] > 0 ? cl[i] : -cl[i];
        var_mark[v] = 1;
    }
}

static int check_rup_and_mark_core(const int32_t *lits, int32_t len) {
    trail_len = 0;
    int32_t conf_cid = -1;
    int tautology = 0;

    for (int pass = 0; pass < 2 && conf_cid == -1; pass++) {
        for (int32_t i = 0; i < n_unit; i++) {
            int32_t ucid = unit_cids[i];
            Clause *c = &clauses[ucid];
            if (!c->alive) continue;
            if ((pass == 0) != (c->core != 0)) continue;
            if (c->len == 0) {
                conf_cid = ucid;
                break;
            }
            int32_t u = lit_arena[c->offset];
            if (!assign_lit(u, ucid)) {
                conf_cid = ucid;
                break;
            }
        }
    }
    if (conf_cid == -1) {
        for (int32_t i = 0; i < len; i++) {
            int32_t nl = -lits[i];
            int e = eval_lit(nl);
            if (e == -1) {
                int32_t v = nl > 0 ? nl : -nl;
                if (reason_cid[v] == -1) {
                    tautology = 1;
                } else {
                    var_mark[v] = 1;
                    conf_cid = -2;
                }
                break;
            }
            if (e == 0) assign_lit(nl, -1);
        }
    }
    if (conf_cid == -1 && !tautology) {
        conf_cid = propagate_two_level();
    }
    if (conf_cid == -1 && !tautology) {
        for (int32_t i = 0; i < trail_len; i++) assign_val[trail[i]] = 0;
        trail_len = 0;
        return 0;
    }
    if (!tautology) {
        if (conf_cid >= 0) mark_clause_vars(conf_cid);
        for (int32_t i = trail_len - 1; i >= 0; i--) {
            int32_t v = trail[i];
            if (var_mark[v]) {
                int32_t r = reason_cid[v];
                if (r >= 0) mark_clause_vars(r);
                var_mark[v] = 0;
            }
        }
    }
    for (int32_t i = 0; i < trail_len; i++) {
        int32_t v = trail[i];
        assign_val[v] = 0;
        var_mark[v] = 0;
    }
    trail_len = 0;
    return 1;
}

static void emit_core_drat(const char *path, int32_t empty_event_idx) {
    FILE *out = fopen(path, "wb");
    if (!out) {
        perror(path);
        exit(2);
    }
    for (int32_t idx = 0; idx <= empty_event_idx; idx++) {
        Event ev = events[idx];
        Clause *c = &clauses[ev.cid];
        if (!c->core) continue;
        if (ev.is_del) {
            if (fputs("d ", out) == EOF) die_msg("write error in --emit-core");
        }
        const int32_t *cl = &lit_arena[c->offset];
        for (int32_t i = 0; i < c->len; i++) {
            if (fprintf(out, "%d ", cl[i]) < 0) die_msg("write error in --emit-core");
        }
        if (fputs("0\n", out) == EOF) die_msg("write error in --emit-core");
    }
    if (fclose(out) != 0) die_msg("error closing --emit-core file");
}

int main(int argc, char **argv) {
    if (argc < 3 || argc > 5 || (argc == 4) ||
        (argc == 5 && strcmp(argv[3], "--emit-core") != 0)) {
        fprintf(stderr, "Usage: %s <formula.cnf> <proof.drat> [--emit-core <core.drat>]\n", argv[0]);
        return 2;
    }
    const char *cnf_path = argv[1];
    const char *proof_path = argv[2];
    const char *emit_path = (argc == 5) ? argv[4] : NULL;

    ht_head = (int32_t *)xmalloc(HT_SIZE, sizeof(int32_t));
    for (uint32_t i = 0; i < HT_SIZE; i++) ht_head[i] = -1;

    int32_t init_cnt = 0;
    parse_cnf_file(cnf_path, &init_cnt);
    int32_t orig_stored = n_clauses;

    /* Parse strict ASCII DRAT proof */
    FILE *fp = fopen(proof_path, "rb");
    if (!fp) {
        perror(proof_path);
        return 2;
    }
    Stream pst;
    stream_init(&pst, fp);
    char tok[64];
    int32_t total_steps = 0;
    int32_t del_applied = 0;
    int32_t empty_event_idx = -1;

    while (read_token(&pst, tok, sizeof(tok), 1)) {
        int is_del = 0;
        if (strcmp(tok, "d") == 0) {
            is_del = 1;
            if (!read_token(&pst, tok, sizeof(tok), 0)) {
                die_msg("unterminated deletion step at EOF in proof");
            }
        }
        scratch_sort_a.len = 0;
        int got_zero = 0;
        for (;;) {
            int64_t v = 0;
            if (!parse_int64_strict(tok, &v)) {
                fprintf(stderr, "ERROR: invalid token '%s' in DRAT proof\n", tok);
                exit(2);
            }
            if (v == 0) {
                got_zero = 1;
                break;
            }
            int64_t av = v > 0 ? v : -v;
            if (av > declared_vars) {
                fprintf(stderr, "ERROR: proof literal %lld exceeds declared nvars %d\n",
                        (long long)v, declared_vars);
                exit(2);
            }
            litbuf_push(&scratch_sort_a, (int32_t)v);
            if (!read_token(&pst, tok, sizeof(tok), 0)) {
                die_msg("unterminated clause at EOF in DRAT proof (missing trailing 0)");
            }
        }
        if (!got_zero) die_msg("proof clause missing terminator 0");
        int is_taut = canonicalize_clause(&scratch_sort_a);
        if (is_del) {
            if (!is_taut) {
                if (scratch_sort_a.len > (size_t)INT32_MAX) die_msg("proof clause too long");
                int32_t dcid = delete_clause_raw(scratch_sort_a.data, (int32_t)scratch_sort_a.len);
                if (dcid >= 0) {
                    push_event(1, dcid);
                    del_applied++;
                }
            }
            continue;
        }
        total_steps++;
        if (is_taut) {
            continue;
        }
        if (scratch_sort_a.len > (size_t)INT32_MAX) die_msg("proof clause too long");
        int32_t cid = add_clause_raw(scratch_sort_a.data, (int32_t)scratch_sort_a.len, 0);
        push_event(0, cid);
        if (scratch_sort_a.len == 0) {
            empty_event_idx = n_events - 1;
            break;
        }
    }
    if (fclose(fp) != 0) die_msg("error closing proof file");

    if (empty_event_idx < 0) {
        fprintf(stderr, "NO_EMPTY_CLAUSE_IN_PROOF\n");
        return 1;
    }

    clauses[events[empty_event_idx].cid].alive = 0;
    clauses[events[empty_event_idx].cid].core = 1;
    for (int32_t cid = 0; cid < n_clauses; cid++) {
        if (clauses[cid].alive && clauses[cid].len >= 2) {
            attach_watches_to(noncore_watches, cid);
        }
    }

    size_t vslots = (size_t)declared_vars + 2u;
    assign_val = (int8_t *)xcalloc(vslots, sizeof(int8_t));
    reason_cid = (int32_t *)xmalloc(vslots, sizeof(int32_t));
    var_mark   = (int8_t *)xcalloc(vslots, sizeof(int8_t));
    trail      = (int32_t *)xmalloc(vslots, sizeof(int32_t));

    int32_t core_checked = 0;
    for (int32_t idx = empty_event_idx; idx >= 0; idx--) {
        Event ev = events[idx];
        Clause *c = &clauses[ev.cid];
        if (ev.is_del) {
            c->alive = 1;
            if (c->len >= 2) {
                if (c->core) {
                    c->in_core_watch = 1;
                    attach_watches_to(core_watches, ev.cid);
                } else {
                    attach_watches_to(noncore_watches, ev.cid);
                }
            }
        } else {
            c->alive = 0;
            if (!c->core) continue;
            core_checked++;
            if (!check_rup_and_mark_core(&lit_arena[c->offset], c->len)) {
                fprintf(stderr, "BACKWARD_RUP_FAIL at event %d (cid=%d, len=%d)\n",
                        idx, ev.cid, c->len);
                return 1;
            }
        }
    }

    int32_t orig_core = 0;
    for (int32_t cid = 0; cid < orig_stored; cid++) {
        if (clauses[cid].core) orig_core++;
    }
    if (emit_path) {
        emit_core_drat(emit_path, empty_event_idx);
    }
    printf("VERIFIED_BWD_RUP_OK: init_clauses=%d, total_steps=%d, core_steps=%d, orig_core=%d, del_applied=%d\n",
           init_cnt, total_steps, core_checked, orig_core, del_applied);
    return 0;
}
