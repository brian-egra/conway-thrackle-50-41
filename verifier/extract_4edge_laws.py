"""
extract_4edge_laws.py

Deterministic prime-implicant generator for ALL 11 isomorphism types of 4-edge
simple graphs (including 4K2 = [(0,1),(2,3),(4,5),(6,7)], 88,398 total transitive
combinatorial-map states).

Pure Python (stdlib-only), zero `assert` statements.
"""

import argparse
import json
import os
import time
from itertools import permutations, product
from thrackle_encoder import BaseThrackleModel

# All 11 isomorphism types of 4-edge simple graphs (oriented u -> v):
TEMPLATES = {
    "star_K14": (5, [(0, 1), (0, 2), (0, 3), (0, 4)]),
    "C4":       (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    "paw":      (4, [(0, 1), (1, 2), (2, 0), (0, 3)]),
    "fork":     (5, [(0, 1), (0, 2), (0, 3), (3, 4)]),
    "P5":       (5, [(0, 1), (1, 2), (2, 3), (3, 4)]),
    "C3_K2":    (5, [(0, 1), (1, 2), (2, 0), (3, 4)]),
    "K13_K2":   (6, [(0, 1), (0, 2), (0, 3), (4, 5)]),
    "P4_K2":    (6, [(0, 1), (1, 2), (2, 3), (4, 5)]),
    "P3_P3":    (6, [(0, 1), (1, 2), (3, 4), (4, 5)]),
    "P3_2K2":   (7, [(0, 1), (1, 2), (3, 4), (5, 6)]),
    "4K2":      (8, [(0, 1), (2, 3), (4, 5), (6, 7)]),
}


def all_valid_assignments(ts):
    """Yield every valid (transitive) combinatorial-map assignment as a variable set."""
    edge_orders = [list(permutations(ts.nonadj_sorted[e])) for e in range(ts.m)]
    vrot_verts = [v for v in range(ts.n) if len(ts.adj_v[v]) >= 3]
    vrot_orders = [list(permutations(ts.adj_v[v][1:])) for v in vrot_verts]
    sign_pairs = ts.cross_pairs
    n_signs = len(sign_pairs)

    for eo in product(*edge_orders):
        base_set = set()
        for e in range(ts.m):
            ord_e = eo[e]
            for i in range(len(ord_e)):
                for j in range(i + 1, len(ord_e)):
                    f, g = ord_e[i], ord_e[j]
                    if f < g:
                        base_set.add(ts.before_var[(e, f, g)])
        for vo in product(*vrot_orders):
            v_set = set(base_set)
            for idx, v in enumerate(vrot_verts):
                ord_v = vo[idx]
                for i in range(len(ord_v)):
                    for j in range(i + 1, len(ord_v)):
                        a, b = ord_v[i], ord_v[j]
                        if a < b:
                            v_set.add(ts.vrot_var[(v, a, b)])
            for sbits in range(1 << n_signs):
                mset = set(v_set)
                for b_idx, pair in enumerate(sign_pairs):
                    if (sbits >> b_idx) & 1:
                        mset.add(ts.sign_var[pair])
                yield mset


def extract_minimal_cnf(nvars, good_masks, bad_masks):
    """Deterministic greedy prime-implicant cover over bit-packed truth tables."""
    if not bad_masks:
        return []
    if not good_masks:
        return [[]]

    good_list = sorted(good_masks)
    uncovered = sorted(bad_masks)
    uncovered_set = set(uncovered)
    clauses = []

    n_good = len(good_list)
    all_good_bits = (1 << n_good) - 1
    good_match = {}
    for v in range(nvars):
        m0 = 0
        m1 = 0
        bit = 1 << v
        for gi, gm in enumerate(good_list):
            if gm & bit:
                m1 |= 1 << gi
            else:
                m0 |= 1 << gi
        good_match[(v, 0)] = m0
        good_match[(v, 1)] = m1

    u_ptr = 0
    while uncovered_set:
        while uncovered[u_ptr] not in uncovered_set:
            u_ptr += 1
        bm = uncovered[u_ptr]
        rem_good = all_good_bits
        cube = []
        avail = [(v, (bm >> v) & 1) for v in range(nvars)]
        while rem_good:
            best_lit = None
            best_rem = rem_good
            best_cnt = rem_good.bit_count()
            for lit in avail:
                nr = rem_good & good_match[lit]
                c = nr.bit_count()
                if c < best_cnt:
                    best_cnt = c
                    best_rem = nr
                    best_lit = lit
                    if c == 0:
                        break
            cube.append(best_lit)
            rem_good = best_rem
            avail.remove(best_lit)

        i = 0
        while i < len(cube):
            test = all_good_bits
            for j, lit in enumerate(cube):
                if j != i:
                    test &= good_match[lit]
            if test == 0:
                cube.pop(i)
            else:
                i += 1

        clause = [-(v + 1) if val == 1 else (v + 1) for v, val in cube]
        clauses.append(clause)

        mask_bits = 0
        req_bits = 0
        for v, val in cube:
            mask_bits |= 1 << v
            if val:
                req_bits |= 1 << v
        to_rem = [x for x in uncovered_set if (x & mask_bits) == req_bits]
        for x in to_rem:
            uncovered_set.remove(x)

    # Exhaustive soundness & completeness verification (never bypassed by -O)
    for gm in good_list:
        for cl in clauses:
            sat = False
            for lit in cl:
                v = abs(lit) - 1
                val = (gm >> v) & 1
                if (lit > 0 and val == 1) or (lit < 0 and val == 0):
                    sat = True
                    break
            if not sat:
                raise RuntimeError("SOUNDNESS ERROR: genus-0 assignment violated a generated clause")
    for bm in bad_masks:
        blocked = False
        for cl in clauses:
            sat = False
            for lit in cl:
                v = abs(lit) - 1
                val = (bm >> v) & 1
                if (lit > 0 and val == 1) or (lit < 0 and val == 0):
                    sat = True
                    break
            if not sat:
                blocked = True
                break
        if not blocked:
            raise RuntimeError("COMPLETENESS ERROR: non-planar assignment was not blocked")

    return clauses


def generate_all_laws(out_path):
    t0 = time.time()
    out = {}
    total_states = 0
    for name, (n, edges) in TEMPLATES.items():
        ts = BaseThrackleModel(n, edges, use_symmetry=False)
        good = []
        bad = []
        for mset in all_valid_assignments(ts):
            g, _, _, _ = ts.eval_map_genus(mset, [0, 1, 2, 3])
            mask = 0
            for v in mset:
                mask |= 1 << (v - 1)
            if g == 0:
                good.append(mask)
            else:
                bad.append(mask)
        total_states += len(good) + len(bad)
        clauses = extract_minimal_cnf(ts.nvars, good, bad)
        print(
            f"{name:10s}: nvars={ts.nvars:2d}, valid={len(good)+len(bad):6d}, "
            f"good={len(good):5d}, bad={len(bad):5d}, clauses={len(clauses):4d}",
            flush=True,
        )
        out[name] = {
            "n": n,
            "edges": [list(e) for e in edges],
            "nvars": ts.nvars,
            "before_vars": {f"{e},{f},{g}": v for (e, f, g), v in ts.before_var.items()},
            "sign_vars": {f"{e},{f}": v for (e, f), v in ts.sign_var.items()},
            "vrot_vars": {f"{v},{a},{b}": vid for (v, a, b), vid in ts.vrot_var.items()},
            "clauses": clauses,
        }
    with open(out_path, "w", encoding="ascii") as fp:
        json.dump(out, fp)
    print(f"Generated {len(out)} templates ({total_states:,d} states) -> {out_path} in {time.time()-t0:.2f}s", flush=True)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(here, "laws_4edge.json"))
    args = ap.parse_args()
    generate_all_laws(args.out)


if __name__ == "__main__":
    main()
