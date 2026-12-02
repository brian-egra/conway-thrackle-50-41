#include <stddef.h>
#include <stdint.h>

/*
 * Prime-implicant LUT separator for 4-edge templates (P3_2K2: 13 vars, 4K2: 18 vars).
 * Used only during SAT/CEGAR search; independent proof verification does not invoke this file.
 */
int scan_lut(
    const uint8_t *model_val,
    const int32_t *inst_lits,
    int n_inst,
    int k,
    const int16_t *lut,
    int start_offset,
    int max_out,
    int32_t *out_inst,
    int32_t *out_cl
) {
    int found = 0;
    if (n_inst <= 0 || max_out <= 0) return 0;
    int off = start_offset % n_inst;
    if (off < 0) off += n_inst;

    for (int step = 0; step < n_inst; step++) {
        int i = off + step;
        if (i >= n_inst) i -= n_inst;
        const int32_t *lits = inst_lits + (size_t)i * (size_t)k;
        uint32_t mask = 0;
        for (int j = 0; j < k; j++) {
            int32_t l = lits[j];
            uint32_t b = (l > 0) ? (uint32_t)model_val[l] : (uint32_t)(1u - model_val[-l]);
            mask |= (b << (unsigned)j);
        }
        int16_t cl = lut[mask];
        if (cl >= 0) {
            out_inst[found] = i;
            out_cl[found] = (int32_t)cl;
            found++;
            if (found >= max_out) break;
        }
    }
    return found;
}

void build_lut(
    int k,
    int n_clauses,
    const int32_t *cl_lits,
    const int32_t *cl_offsets,
    int16_t *lut
) {
    uint32_t N = 1u << (unsigned)k;
    for (uint32_t m = 0; m < N; m++) lut[m] = -1;

    for (int c = 0; c < n_clauses; c++) {
        int a = cl_offsets[c];
        int b = cl_offsets[c + 1];
        uint32_t mask_bits = 0;
        uint32_t bad_val = 0;
        for (int p = a; p < b; p++) {
            int32_t l = cl_lits[p];
            unsigned v = (unsigned)((l > 0 ? l : -l) - 1);
            mask_bits |= (1u << v);
            if (l < 0) bad_val |= (1u << v);
        }
        uint32_t free_bits = (N - 1u) ^ mask_bits;
        uint32_t sub = free_bits;
        for (;;) {
            uint32_t m = bad_val | sub;
            if (lut[m] == -1) lut[m] = (int16_t)c;
            if (sub == 0) break;
            sub = (sub - 1u) & free_bits;
        }
    }
}
