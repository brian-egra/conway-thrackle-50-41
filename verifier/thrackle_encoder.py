"""
thrackle_encoder.py

Self-contained, pure-Python (stdlib-only) combinatorial-map genus evaluator,
4-edge template CNF encoder, graph family constructors, and cube partitioner
for planar thrackle obstructions.

Zero external dependencies (no PySAT, no Z3) and zero Python `assert` statements
so behavior is invariant under `PYTHONOPTIMIZE=1`.
"""

import itertools


def cycle_edges(k):
    return [(i, (i + 1) % k) for i in range(k)]


def theta_edges(a, b, c):
    """Theta(a, b, c): 3 internally disjoint paths of lengths a, b, c between vertices 0 and 1."""
    edges = []
    nxt = 2
    for L in (a, b, c):
        if L == 1:
            edges.append((0, 1))
        else:
            cur = 0
            for _ in range(L - 1):
                edges.append((cur, nxt))
                cur = nxt
                nxt += 1
            edges.append((cur, 1))
    return nxt, edges


def db_edges(c1, c2, l):
    """Dumbbell DB(c1, c2, l): cycles of lengths c1, c2 joined by path of length l >= 0
    (or sharing a path of length -l when l < 0, yielding Theta(-l, c1+l, c2+l))."""
    if l < 0:
        s = -l
        big, small = max(c1, c2), min(c1, c2)
        edges = [(i, (i + 1) % big) for i in range(big)]
        rem = small - s
        cur = s
        nxt_v = big
        for _ in range(rem - 1):
            edges.append((cur, nxt_v))
            cur = nxt_v
            nxt_v += 1
        edges.append((cur, 0))
        return nxt_v, edges
    big, small = max(c1, c2), min(c1, c2)
    edges = [(i, (i + 1) % big) for i in range(big)]
    cur = 0
    nxt_v = big
    for _ in range(l):
        edges.append((cur, nxt_v))
        cur = nxt_v
        nxt_v += 1
    attach = cur
    for _ in range(small - 1):
        edges.append((cur, nxt_v))
        cur = nxt_v
        nxt_v += 1
    edges.append((cur, attach))
    return nxt_v, edges


def has_c4_or_multi(n, edges):
    """Return True if the graph has a loop, parallel edge, or 4-cycle."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u == v or v in adj[u]:
            return True
        adj[u].add(v)
        adj[v].add(u)
    for u in range(n):
        for v in range(u + 1, n):
            if len(adj[u] & adj[v]) >= 2:
                return True
    return False


def build_graph_from_spec(spec):
    """Construct (n, edges) from canonical graph tuple:
      ('Theta', a, b, c) or ('DB', c1, c2, l) with l >= 0."""
    kind = spec[0]
    if kind == "Theta":
        _, a, b, c = spec
        return theta_edges(a, b, c)
    if kind == "DB":
        _, c1, c2, l = spec
        return db_edges(c1, c2, l)
    raise ValueError(f"Unknown graph spec: {spec}")


def format_graph_name(spec):
    kind = spec[0]
    if kind == "Theta":
        return f"Theta({spec[1]},{spec[2]},{spec[3]})"
    if kind == "DB":
        return f"DB({spec[1]},{spec[2]},{spec[3]})"
    raise ValueError(f"Unknown graph spec: {spec}")


def enumerate_small_census(m_max=15):
    """Enumerate all canonical connected simple C_4-free bicycles with m <= m_max (n <= 14)."""
    specs = []
    for m in range(5, m_max + 1):
        for a in range(1, m // 3 + 1):
            for b in range(max(a, 2 if a == 1 else a), (m - a) // 2 + 1):
                c = m - a - b
                if c < b:
                    continue
                n, edges = theta_edges(a, b, c)
                if not has_c4_or_multi(n, edges):
                    specs.append(("Theta", a, b, c))
        for c1 in range(3, m):
            if c1 == 4:
                continue
            for c2 in range(c1, m - c1 + 1):
                if c2 == 4:
                    continue
                l = m - c1 - c2
                if l < 0:
                    continue
                n, edges = db_edges(c1, c2, l)
                if not has_c4_or_multi(n, edges):
                    specs.append(("DB", c1, c2, l))
    return specs


LARGE_BIPARTITE_SPECS = [
    # n = 15, m = 16 (8 graphs)
    ("DB", 6, 6, 4),
    ("DB", 6, 8, 2),
    ("DB", 6, 10, 0),
    ("DB", 8, 8, 0),
    ("Theta", 2, 4, 10),
    ("Theta", 2, 6, 8),
    ("Theta", 4, 4, 8),
    ("Theta", 4, 6, 6),
    # n = 16, m = 17 (10 graphs)
    ("DB", 6, 6, 5),
    ("DB", 6, 8, 3),
    ("DB", 6, 10, 1),
    ("DB", 8, 8, 1),
    ("Theta", 1, 5, 11),
    ("Theta", 1, 7, 9),
    ("Theta", 3, 3, 11),
    ("Theta", 3, 5, 9),
    ("Theta", 3, 7, 7),
    ("Theta", 5, 5, 7),
    # n = 17, m = 18 (11 graphs)
    ("DB", 6, 6, 6),
    ("DB", 6, 8, 4),
    ("DB", 6, 10, 2),
    ("DB", 6, 12, 0),
    ("DB", 8, 8, 2),
    ("DB", 8, 10, 0),
    ("Theta", 2, 4, 12),
    ("Theta", 2, 6, 10),
    ("Theta", 2, 8, 8),
    ("Theta", 4, 4, 10),
    ("Theta", 4, 6, 8),
    # n = 18, m = 19 (5 graphs)
    ("DB", 6, 10, 3),
    ("DB", 8, 10, 1),
    ("Theta", 1, 7, 11),
    ("Theta", 1, 9, 9),
    ("Theta", 3, 7, 9),
    # n = 19, m = 20 (1 graph: Woodall C_10 + C_10)
    ("DB", 10, 10, 0),
]


def find_template_iso(sub_edges_uv, templates_info):
    """Match an ordered 4-edge simple graph to one of the 11 canonical 4-edge templates."""
    deg = {}
    for u, v in sub_edges_uv:
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    deg_sig = tuple(sorted(deg.values()))

    for name, info in templates_info.items():
        if info["deg_sig"] != deg_sig:
            continue
        t_edges = info["edges"]
        used_e = [False] * 4
        vmap = {}
        rev_vmap = {}
        edge_perm = [0] * 4
        flips = [False] * 4

        def bt(ti):
            if ti == 4:
                return True
            a, b = t_edges[ti]
            for li in range(4):
                if used_e[li]:
                    continue
                u, v = sub_edges_uv[li]
                for fl, (tu, tv) in ((False, (u, v)), (True, (v, u))):
                    if a in vmap and vmap[a] != tu:
                        continue
                    if b in vmap and vmap[b] != tv:
                        continue
                    if tu in rev_vmap and rev_vmap[tu] != a:
                        continue
                    if tv in rev_vmap and rev_vmap[tv] != b:
                        continue
                    added_a = a not in vmap
                    added_b = b not in vmap
                    if added_a:
                        vmap[a] = tu
                        rev_vmap[tu] = a
                    if added_b:
                        vmap[b] = tv
                        rev_vmap[tv] = b
                    used_e[li] = True
                    edge_perm[ti] = li
                    flips[ti] = fl
                    if bt(ti + 1):
                        return True
                    used_e[li] = False
                    if added_b:
                        del vmap[b]
                        del rev_vmap[tv]
                    if added_a:
                        del vmap[a]
                        del rev_vmap[tu]
            return False

        if bt(0):
            return name, edge_perm, flips, dict(vmap)
    raise RuntimeError(f"Unmatched 4-edge subgraph: {sub_edges_uv} deg={deg_sig}")


def parse_templates_info(laws):
    templates_info = {}
    for name, data in laws.items():
        deg = {}
        for u, v in data["edges"]:
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        t_vinfo = {}
        for k, vid in data["before_vars"].items():
            e, f, g = map(int, k.split(","))
            t_vinfo[vid] = ("B", e, f, g)
        for k, vid in data["sign_vars"].items():
            e, f = map(int, k.split(","))
            t_vinfo[vid] = ("S", e, f)
        t_adj = [[] for _ in range(data["n"])]
        for eid, (u, v) in enumerate(data["edges"]):
            t_adj[u].append(eid)
            t_adj[v].append(eid)
        for k, vid in data["vrot_vars"].items():
            v, a, b = map(int, k.split(","))
            t_vinfo[vid] = ("R", v, t_adj[v][0], a, b)
        templates_info[name] = {
            "nvars": data["nvars"],
            "edges": [tuple(x) for x in data["edges"]],
            "deg_sig": tuple(sorted(deg.values())),
            "clauses": data["clauses"],
            "vinfo": t_vinfo,
        }
    return templates_info


class BaseThrackleModel:
    """Core combinatorial-map variable allocator, transitivity encoder, and genus evaluator."""

    def __init__(self, n, edges, use_symmetry=True):
        self.n = n
        self.edges = list(edges)
        self.m = len(edges)
        self.adj_v = [[] for _ in range(n)]
        for eid, (u, v) in enumerate(self.edges):
            self.adj_v[u].append(eid)
            self.adj_v[v].append(eid)

        self.nonadj = [set() for _ in range(self.m)]
        self.cross_pairs = []
        for i in range(self.m):
            u1, v1 = self.edges[i]
            for j in range(i + 1, self.m):
                u2, v2 = self.edges[j]
                if u1 != u2 and u1 != v2 and v1 != u2 and v1 != v2:
                    self.nonadj[i].add(j)
                    self.nonadj[j].add(i)
                    self.cross_pairs.append((i, j))
        self.nonadj_sorted = [sorted(s) for s in self.nonadj]

        self.nvars = 0
        self.before_var = {}
        self.sign_var = {}
        self.vrot_var = {}

        for e in range(self.m):
            na = self.nonadj_sorted[e]
            for idx1 in range(len(na)):
                f = na[idx1]
                for idx2 in range(idx1 + 1, len(na)):
                    g = na[idx2]
                    self.nvars += 1
                    self.before_var[(e, f, g)] = self.nvars

        for i, j in self.cross_pairs:
            self.nvars += 1
            self.sign_var[(i, j)] = self.nvars

        for v in range(self.n):
            inc = self.adj_v[v]
            if len(inc) >= 3:
                rest = inc[1:]
                for idx1 in range(len(rest)):
                    for idx2 in range(idx1 + 1, len(rest)):
                        self.nvars += 1
                        self.vrot_var[(v, rest[idx1], rest[idx2])] = self.nvars

        self.clauses = []
        self._add_transitivity()
        if use_symmetry and self.cross_pairs:
            # Sphere reflection R reverses all crossing signs and vertex rotations.
            self.clauses.append([self.sign_var[self.cross_pairs[0]]])

    def _lit_before(self, e, f, g):
        if f < g:
            return self.before_var[(e, f, g)]
        return -self.before_var[(e, g, f)]

    def _add_transitivity(self):
        for e in range(self.m):
            na = self.nonadj_sorted[e]
            k = len(na)
            for i in range(k):
                for j in range(i + 1, k):
                    for l in range(j + 1, k):
                        a, b, c = na[i], na[j], na[l]
                        ab = self.before_var[(e, a, b)]
                        bc = self.before_var[(e, b, c)]
                        ac = self.before_var[(e, a, c)]
                        self.clauses.append([-ab, -bc, ac])
                        self.clauses.append([ab, bc, -ac])
        for v in range(self.n):
            inc = self.adj_v[v]
            if len(inc) >= 4:
                rest = inc[1:]
                k = len(rest)
                for i in range(k):
                    for j in range(i + 1, k):
                        for l in range(j + 1, k):
                            a, b, c = rest[i], rest[j], rest[l]
                            ab = self.vrot_var[(v, a, b)]
                            bc = self.vrot_var[(v, b, c)]
                            ac = self.vrot_var[(v, a, c)]
                            self.clauses.append([-ab, -bc, ac])
                            self.clauses.append([ab, bc, -ac])

    def eval_map_genus(self, model_set, subset_edges):
        S = sorted(subset_edges)
        S_set = set(S)
        cross_id = {}
        next_vid = self.n
        for idx1 in range(len(S)):
            e1 = S[idx1]
            na1 = self.nonadj[e1]
            for idx2 in range(idx1 + 1, len(S)):
                e2 = S[idx2]
                if e2 in na1:
                    cross_id[(e1, e2)] = next_vid
                    cross_id[(e2, e1)] = next_vid
                    next_vid += 1

        orig_out = {}
        cross_darts = {}
        num_darts = 0
        active_orig = set()

        for e in S:
            u, v = self.edges[e]
            active_orig.add(u)
            active_orig.add(v)
            c_edges = [f for f in self.nonadj_sorted[e] if f in S_set]
            if len(c_edges) > 1:
                ranks = []
                for f in c_edges:
                    r = 0
                    for g in c_edges:
                        if g != f:
                            lit = self._lit_before(e, g, f)
                            if (lit > 0 and lit in model_set) or (
                                lit < 0 and (-lit) not in model_set
                            ):
                                r += 1
                    ranks.append((r, f))
                ranks.sort()
                c_edges = [f for _, f in ranks]

            k = len(c_edges)
            for s_idx in range(k + 1):
                d_fwd = num_darts
                d_bwd = num_darts + 1
                num_darts += 2
                if s_idx == 0:
                    orig_out[(u, e)] = d_fwd
                else:
                    f_prev = c_edges[s_idx - 1]
                    pair = (e, f_prev) if e < f_prev else (f_prev, e)
                    arr = cross_darts.setdefault(pair, [-1, -1, -1, -1])
                    if e < f_prev:
                        arr[1] = d_fwd
                    else:
                        arr[3] = d_fwd
                if s_idx == k:
                    orig_out[(v, e)] = d_bwd
                else:
                    f_next = c_edges[s_idx]
                    pair = (e, f_next) if e < f_next else (f_next, e)
                    arr = cross_darts.setdefault(pair, [-1, -1, -1, -1])
                    if e < f_next:
                        arr[0] = d_bwd
                    else:
                        arr[2] = d_bwd

        sigma = [-1] * num_darts
        for v in active_orig:
            inc = [e for e in self.adj_v[v] if e in S_set]
            if len(inc) == 1:
                d = orig_out[(v, inc[0])]
                sigma[d] = d
            elif len(inc) == 2:
                d0 = orig_out[(v, inc[0])]
                d1 = orig_out[(v, inc[1])]
                sigma[d0] = d1
                sigma[d1] = d0
            else:
                ref = self.adj_v[v][0]
                has_ref = ref in S_set
                rest = [e for e in inc if e != ref]
                if len(rest) > 1:
                    ranks = []
                    for e1 in rest:
                        r = 0
                        for e2 in rest:
                            if e2 != e1:
                                lit = self.vrot_var[(v, e2, e1)] if e2 < e1 else -self.vrot_var[(v, e1, e2)]
                                if (lit > 0 and lit in model_set) or (
                                    lit < 0 and (-lit) not in model_set
                                ):
                                    r += 1
                        ranks.append((r, e1))
                    ranks.sort()
                    rest = [e1 for _, e1 in ranks]
                cyc = ([ref] + rest) if has_ref else rest
                L = len(cyc)
                for idx in range(L):
                    sigma[orig_out[(v, cyc[idx])]] = orig_out[(v, cyc[(idx + 1) % L])]

        for (e1, e2), arr in cross_darts.items():
            e1_bwd, e1_fwd, e2_bwd, e2_fwd = arr
            sv = self.sign_var[(e1, e2)]
            if sv in model_set:
                cyc = (e1_fwd, e2_bwd, e1_bwd, e2_fwd)
            else:
                cyc = (e1_fwd, e2_fwd, e1_bwd, e2_bwd)
            for idx in range(4):
                sigma[cyc[idx]] = cyc[(idx + 1) % 4]

        visited = [False] * num_darts
        F = 0
        for d in range(num_darts):
            if not visited[d]:
                F += 1
                cur = d
                while not visited[cur]:
                    visited[cur] = True
                    cur = sigma[cur ^ 1]

        V = len(active_orig) + len(cross_darts)
        E = num_darts // 2
        chi = V - E + F
        if chi % 2 != 0 or chi > 2:
            raise RuntimeError(f"Invalid Euler characteristic chi={chi} (V={V}, E={E}, F={F})")
        return (2 - chi) // 2, V, E, F


class FourEdgeCNFBuilder(BaseThrackleModel):
    """Pure-Python deterministic 4-edge CNF builder (eager on all non-4K2 templates,
    indexed table for 4K2 instances so any learned (inst_idx, cl_idx) pair is
    independently auditable against laws_4edge.json without running a SAT solver)."""

    def __init__(self, n, edges, laws, use_symmetry=True):
        super().__init__(n, edges, use_symmetry=use_symmetry)
        self.cyc_var = {}
        self.clauses_4k2_sorted = sorted(laws["4K2"]["clauses"], key=len)
        self.k_4k2 = laws["4K2"]["nvars"]
        self.inst_4k2_flat = []
        self.n_4k2 = 0
        self._load_templates(laws)

    def _get_cyc_lit(self, v, a, b, c):
        inc = self.adj_v[v]
        ref = inc[0]
        if a == ref:
            return self.vrot_var[(v, b, c)] if b < c else -self.vrot_var[(v, c, b)]
        if b == ref:
            return self.vrot_var[(v, c, a)] if c < a else -self.vrot_var[(v, a, c)]
        if c == ref:
            return self.vrot_var[(v, a, b)] if a < b else -self.vrot_var[(v, b, a)]
        mn = min(a, b, c)
        if b == mn:
            a, b, c = b, c, a
        elif c == mn:
            a, b, c = c, a, b
        neg = False
        if b > c:
            b, c = c, b
            neg = True
        key = (v, a, b, c)
        if key not in self.cyc_var:
            self.nvars += 1
            z = self.nvars
            self.cyc_var[key] = z
            ab = self.vrot_var[(v, a, b)]
            bc = self.vrot_var[(v, b, c)]
            ac = self.vrot_var[(v, a, c)]
            for s1 in (0, 1):
                for s2 in (0, 1):
                    for s3 in (0, 1):
                        val = s1 ^ s2 ^ s3
                        l1 = -ab if s1 else ab
                        l2 = -bc if s2 else bc
                        l3 = -ac if s3 else ac
                        lz = z if val else -z
                        self.clauses.append([l1, l2, l3, lz])
        return -self.cyc_var[key] if neg else self.cyc_var[key]

    def _load_templates(self, laws):
        templates_info = parse_templates_info(laws)
        vinfo_4k2 = [templates_info["4K2"]["vinfo"][vid] for vid in range(1, self.k_4k2 + 1)]
        edges = self.edges
        m = self.m

        for e0 in range(m):
            u0, v0 = edges[e0]
            for e1 in range(e0 + 1, m):
                u1, v1 = edges[e1]
                for e2 in range(e1 + 1, m):
                    u2, v2 = edges[e2]
                    for e3 in range(e2 + 1, m):
                        u3, v3 = edges[e3]
                        vs = {u0, v0, u1, v1, u2, v2, u3, v3}
                        if len(vs) == 8:
                            te_to_ge = (e0, e1, e2, e3)
                            for spec in vinfo_4k2:
                                if spec[0] == "B":
                                    _, te, tf, tg = spec
                                    self.inst_4k2_flat.append(
                                        self.before_var[(te_to_ge[te], te_to_ge[tf], te_to_ge[tg])]
                                    )
                                else:
                                    _, te, tf = spec
                                    self.inst_4k2_flat.append(
                                        self.sign_var[(te_to_ge[te], te_to_ge[tf])]
                                    )
                            self.n_4k2 += 1
                            continue

                        sub = (e0, e1, e2, e3)
                        sub_uv = ((u0, v0), (u1, v1), (u2, v2), (u3, v3))
                        tname, eperm, flips, vmap = find_template_iso(sub_uv, templates_info)
                        tinfo = templates_info[tname]
                        t_clauses = tinfo["clauses"]
                        if not t_clauses:
                            continue
                        te_to_ge = [sub[eperm[ti]] for ti in range(4)]
                        t_to_g_lit = {}
                        for tvid, spec in tinfo["vinfo"].items():
                            kind = spec[0]
                            if kind == "B":
                                _, te, tf, tg = spec
                                ge, gf, gg = te_to_ge[te], te_to_ge[tf], te_to_ge[tg]
                                lit = self._lit_before(ge, gf, gg)
                                if flips[te]:
                                    lit = -lit
                                t_to_g_lit[tvid] = lit
                            elif kind == "S":
                                _, te, tf = spec
                                ge, gf = te_to_ge[te], te_to_ge[tf]
                                tflip = flips[te] ^ flips[tf] ^ (ge > gf)
                                pair = (ge, gf) if ge < gf else (gf, ge)
                                lit = self.sign_var[pair]
                                if tflip:
                                    lit = -lit
                                t_to_g_lit[tvid] = lit
                            elif kind == "R":
                                _, tv, tref, ta, tb = spec
                                gv = vmap[tv]
                                gref, ga, gb = te_to_ge[tref], te_to_ge[ta], te_to_ge[tb]
                                t_to_g_lit[tvid] = self._get_cyc_lit(gv, gref, ga, gb)
                        for tcl in t_clauses:
                            self.clauses.append(
                                [t_to_g_lit[l] if l > 0 else -t_to_g_lit[-l] for l in tcl]
                            )

    def instantiate_4k2_clause(self, inst_idx, cl_idx):
        """Return the exact substituted CNF clause for (inst_idx, cl_idx) in 4K2."""
        if inst_idx < 0 or inst_idx >= self.n_4k2:
            raise ValueError(f"4K2 inst_idx out of range: {inst_idx} / {self.n_4k2}")
        if cl_idx < 0 or cl_idx >= len(self.clauses_4k2_sorted):
            raise ValueError(f"4K2 cl_idx out of range: {cl_idx} / {len(self.clauses_4k2_sorted)}")
        base = inst_idx * self.k_4k2
        tcl = self.clauses_4k2_sorted[cl_idx]
        flat = self.inst_4k2_flat
        return [flat[base + l - 1] if l > 0 else -flat[base + (-l) - 1] for l in tcl]


def build_cube_model(spec, mode, cube_info, laws):
    """Deterministically build the base CNF model for a graph spec and cube mode.
    Every mode uses ONLY sphere reflection symmetry R (no graph-automorphism assumptions)."""
    n, edges = build_graph_from_spec(spec)
    if mode == "single":
        ts = FourEdgeCNFBuilder(n, edges, laws, use_symmetry=True)
        return ts, "full"
    if mode == "split4":
        cid, bits = cube_info
        ts = FourEdgeCNFBuilder(n, edges, laws, use_symmetry=True)
        cp = ts.cross_pairs[1:]
        b_vars = [
            ts.sign_var[cp[len(cp) // 3]],
            ts.sign_var[cp[(2 * len(cp)) // 3]],
        ]
        for v, b in zip(b_vars, bits):
            ts.clauses.append([v if b else -v])
        return ts, f"s4_{cid}_{''.join(map(str, bits))}"
    if mode == "cube16":
        cid, bits = cube_info
        ts = FourEdgeCNFBuilder(n, edges, laws, use_symmetry=True)
        b_vars = []
        for v_rot in sorted(ts.vrot_var.values()):
            b_vars.append(v_rot)
            if len(b_vars) == 2:
                break
        cp = ts.cross_pairs[1:]
        step = max(1, len(cp) // 5)
        idx = step
        while len(b_vars) < 4:
            sv = ts.sign_var[cp[idx % len(cp)]]
            if sv not in b_vars:
                b_vars.append(sv)
            idx += step
        for v, b in zip(b_vars, bits):
            ts.clauses.append([v if b else -v])
        return ts, f"c{cid:02d}_{''.join(map(str, bits))}"
    if mode == "woodall_cube48":
        oid, sid, sbits = cube_info
        # DB(10,10,0): hub 0 has 4 incident edges [e_ref, a, b, c].
        # Reflection R reverses (a, b, c), so imposing vrot(0, b, c) = +1 leaves exactly 3
        # transitive hub-0 orders:
        #   oid=0: a < b < c  (non-interleaved)
        #   oid=1: b < a < c  (interleaved; also excluded by LPS Lemma 2.2)
        #   oid=2: b < c < a  (non-interleaved)
        # Each hub order is partitioned across 2^4 = 16 sign assignments -> 48 exhaustive cubes.
        ts = FourEdgeCNFBuilder(n, edges, laws, use_symmetry=False)
        inc0 = ts.adj_v[0]
        if len(inc0) != 4:
            raise RuntimeError(f"Expected degree-4 hub 0 for DB(10,10,0), got deg={len(inc0)}")
        a, b, c = inc0[1], inc0[2], inc0[3]
        v_ab = ts.vrot_var[(0, a, b)]
        v_ac = ts.vrot_var[(0, a, c)]
        v_bc = ts.vrot_var[(0, b, c)]
        if oid == 0:
            ts.clauses.extend([[v_ab], [v_ac], [v_bc]])
        elif oid == 1:
            ts.clauses.extend([[-v_ab], [v_ac], [v_bc]])
        elif oid == 2:
            ts.clauses.extend([[-v_ab], [-v_ac], [v_bc]])
        else:
            raise ValueError(f"Invalid oid: {oid}")
        cp = ts.cross_pairs
        svars = [
            ts.sign_var[cp[len(cp) // 5]],
            ts.sign_var[cp[(2 * len(cp)) // 5]],
            ts.sign_var[cp[(3 * len(cp)) // 5]],
            ts.sign_var[cp[(4 * len(cp)) // 5]],
        ]
        for v, bit in zip(svars, sbits):
            ts.clauses.append([v if bit else -v])
        return ts, f"o{oid}_s{sid:02d}_{''.join(map(str, sbits))}"
    raise ValueError(f"Unknown mode: {mode}")


def write_dimacs_cnf(path, nvars, clauses):
    with open(path, "w", encoding="ascii") as fp:
        fp.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            fp.write(" ".join(map(str, cl)) + " 0\n")
