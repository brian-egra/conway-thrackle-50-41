"""
cert_all_183.py

Unified 72-core solver + strict backward-core RUP certification pipeline covering
ALL 183 canonical forbidden graph isomorphism types (338 exhaustive jobs):
  - 148 minimal C_4-free bicycles with n <= 14 (m <= 15)          [148 single jobs]
  -  18 bipartite obstructions with n = 15..16 (m = 16..17)       [ 18 single jobs]
  -  11 bipartite obstructions with n = 17 (m = 18)               [ 44 split4 cubes]
  -   5 bipartite obstructions with n = 18 (m = 19)               [ 80 cube16 cubes]
  -   1 Woodall obstruction DB(10,10,0) with n = 19 (m = 20)      [ 48 woodall_cube48 cubes]

Every single job uses ONLY sphere reflection symmetry R (no graph-automorphism
assumptions), emits a trimmed core-only DRAT proof via the hardened strict
DIMACS verifier `verify_drat_bwd --emit-core`, IMMEDIATELY replays the trimmed
core proof in a fresh `verify_drat_bwd` invocation, records audited `(inst, cl)`
4K2 clause indices and FULL 64-hex SHA-256 digests, and uses zero `assert`
statements.
"""

import argparse
import ctypes
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

from pysat.solvers import Solver

from thrackle_encoder import (
    LARGE_BIPARTITE_SPECS,
    build_cube_model,
    enumerate_small_census,
    format_graph_name,
    write_dimacs_cnf,
)

LIB = None
LUT_4K2 = None
LAWS = None


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_rup_stats(out_str):
    stats = {}
    for key in ("init_clauses", "total_steps", "core_steps", "orig_core", "del_applied"):
        m = re.search(rf"{key}=(\d+)", out_str)
        if m:
            stats[key] = int(m.group(1))
    return stats


def init_worker(laws_path, lib_path):
    global LIB, LUT_4K2, LAWS
    with open(laws_path, "r", encoding="ascii") as fp:
        LAWS = json.load(fp)
    LIB = ctypes.CDLL(lib_path)
    LIB.build_lut.argtypes = [
        ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int16),
    ]
    LIB.scan_lut.argtypes = [
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int16),
        ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
    ]
    LIB.scan_lut.restype = ctypes.c_int

    data = LAWS["4K2"]
    k = data["nvars"]
    clauses = sorted(data["clauses"], key=len)
    flat_lits = []
    offsets = [0]
    for cl in clauses:
        flat_lits.extend(cl)
        offsets.append(len(flat_lits))
    c_lits = (ctypes.c_int32 * len(flat_lits))(*flat_lits)
    c_offs = (ctypes.c_int32 * len(offsets))(*offsets)
    lut = (ctypes.c_int16 * (1 << k))()
    LIB.build_lut(k, len(clauses), c_lits, c_offs, lut)
    LUT_4K2 = (k, clauses, lut)


def safe_stem(job_id):
    return (
        job_id.replace("(", "_")
        .replace(")", "")
        .replace(",", "_")
        .replace("[", "_")
        .replace("]", "")
        .replace("=", "_")
        .replace(" ", "")
    )


def run_job(args):
    job_id, group, spec, mode, cube_info, verifier_bin, proof_root, tmp_root = args
    t0 = time.time()
    graph_name = format_graph_name(spec)
    ts, cube_tag = build_cube_model(spec, mode, cube_info, LAWS)
    k_4k2, cl_4k2, lut_4k2 = LUT_4K2

    c_4k2 = (ctypes.c_int32 * len(ts.inst_4k2_flat))(*ts.inst_4k2_flat)
    max_batch = 64
    out_inst = (ctypes.c_int32 * max_batch)()
    out_cl = (ctypes.c_int32 * max_batch)()
    model_val = (ctypes.c_uint8 * (ts.nvars + 1))()

    learned_pairs = []
    seen_pairs = set()
    extra_4k2 = []

    with Solver(name="cadical195", bootstrap_with=ts.clauses) as solver:
        iters = 0
        while True:
            if not solver.solve():
                break
            model = solver.get_model()
            for lit in model:
                model_val[lit if lit > 0 else -lit] = 1 if lit > 0 else 0
            iters += 1
            nf = LIB.scan_lut(
                model_val,
                c_4k2,
                ts.n_4k2,
                k_4k2,
                lut_4k2,
                (iters * 131) % max(1, ts.n_4k2),
                max_batch,
                out_inst,
                out_cl,
            )
            if nf <= 0:
                raise RuntimeError(f"Non-4K2 genus-0 model found on {job_id}!")
            for r in range(nf):
                ii = int(out_inst[r])
                ci = int(out_cl[r])
                if (ii, ci) not in seen_pairs:
                    seen_pairs.add((ii, ci))
                    learned_pairs.append([ii, ci])
                    gcl = ts.instantiate_4k2_clause(ii, ci)
                    solver.add_clause(gcl)
                    extra_4k2.append(gcl)

    t_cegar = time.time() - t0
    all_cl = ts.clauses + extra_4k2
    stem = safe_stem(job_id)
    cnf_path = os.path.join(tmp_root, f"{stem}.cnf")
    raw_drat_path = os.path.join(tmp_root, f"{stem}.raw.drat")

    out_dir = os.path.join(proof_root, group)
    os.makedirs(out_dir, exist_ok=True)
    core_drat_path = os.path.join(out_dir, f"{stem}.core.drat")
    k4_path = os.path.join(out_dir, f"{stem}.4k2.json")

    write_dimacs_cnf(cnf_path, ts.nvars, all_cl)
    cnf_sha = sha256_file(cnf_path)

    with Solver(name="cadical195", bootstrap_with=all_cl, with_proof=True) as s2:
        if s2.solve():
            raise RuntimeError(f"Static CNF unexpectedly SAT on {job_id}!")
        proof = s2.get_proof()
    with open(raw_drat_path, "w", encoding="ascii") as fp:
        for line in proof:
            fp.write(line + "\n")
    del proof
    raw_drat_sha = sha256_file(raw_drat_path)

    # 1. Verify full raw DRAT and emit trimmed core-only DRAT
    p1 = subprocess.run(
        [verifier_bin, cnf_path, raw_drat_path, "--emit-core", core_drat_path],
        capture_output=True,
        text=True,
    )
    if p1.returncode != 0 or "VERIFIED_BWD_RUP_OK" not in p1.stdout:
        raise RuntimeError(f"Raw BWD RUP FAILED on {job_id}: {p1.stderr} {p1.stdout}")
    raw_stats = parse_rup_stats(p1.stdout.strip())

    # 2. Immediately replay & re-verify the emitted core-only DRAT independently
    p2 = subprocess.run(
        [verifier_bin, cnf_path, core_drat_path],
        capture_output=True,
        text=True,
    )
    if p2.returncode != 0 or "VERIFIED_BWD_RUP_OK" not in p2.stdout:
        raise RuntimeError(f"Core replay FAILED on {job_id}: {p2.stderr} {p2.stdout}")
    core_stats = parse_rup_stats(p2.stdout.strip())
    core_drat_sha = sha256_file(core_drat_path)
    core_drat_bytes = os.path.getsize(core_drat_path)

    with open(k4_path, "w", encoding="ascii") as fp:
        json.dump(learned_pairs, fp, separators=(",", ":"))
    k4_sha = sha256_file(k4_path)

    os.remove(cnf_path)
    os.remove(raw_drat_path)

    dt = time.time() - t0
    return {
        "job_id": job_id,
        "stem": stem,
        "group": group,
        "graph_name": graph_name,
        "spec": list(spec),
        "mode": mode,
        "cube_info": cube_info,
        "cube_tag": cube_tag,
        "n": ts.n,
        "m": ts.m,
        "nvars": ts.nvars,
        "base_clauses": len(ts.clauses),
        "learned_4k2_count": len(learned_pairs),
        "total_clauses": len(all_cl),
        "raw_total_steps": raw_stats.get("total_steps", 0),
        "raw_core_steps": raw_stats.get("core_steps", 0),
        "raw_orig_core": raw_stats.get("orig_core", 0),
        "raw_del_applied": raw_stats.get("del_applied", 0),
        "core_replay_steps": core_stats.get("core_steps", 0),
        "core_replay_orig_core": core_stats.get("orig_core", 0),
        "core_drat_bytes": core_drat_bytes,
        "cnf_sha256": cnf_sha,
        "raw_drat_sha256": raw_drat_sha,
        "core_drat_sha256": core_drat_sha,
        "learned_4k2_sha256": k4_sha,
        "cegar_s": round(t_cegar, 3),
        "time_s": round(dt, 3),
    }


def build_all_jobs(verifier_bin, proof_root, tmp_root):
    jobs = []
    # 1. Woodall DB(10,10,0) (n=19, m=20) — 48 exhaustive cubes (LPT: schedule FIRST!)
    wspec = ("DB", 10, 10, 0)
    wname = format_graph_name(wspec)
    # Schedule interleaved o1 first (heaviest), then o0, then o2
    for oid in (1, 0, 2):
        for sid, sbits in enumerate(itertools.product([0, 1], repeat=4)):
            bstr = "".join(map(str, sbits))
            jid = f"{wname}[o{oid}_s{sid:02d}_{bstr}]"
            jobs.append((jid, "woodall", wspec, "woodall_cube48", [oid, sid, list(sbits)],
                         verifier_bin, proof_root, tmp_root))

    # 2. n = 18 (5 graphs) — 16 exhaustive cubes each (ONLY reflection R!)
    for spec in LARGE_BIPARTITE_SPECS:
        if spec == wspec:
            continue
        m_val = (spec[1] + spec[2] + spec[3])
        if m_val == 19:
            gname = format_graph_name(spec)
            for cid, bits in enumerate(itertools.product([0, 1], repeat=4)):
                bstr = "".join(map(str, bits))
                jid = f"{gname}[c{cid:02d}_{bstr}]"
                jobs.append((jid, "n15_18", spec, "cube16", [cid, list(bits)],
                             verifier_bin, proof_root, tmp_root))

    # 3. n = 17 (11 graphs) — 4 exhaustive sign cubes each
    for spec in LARGE_BIPARTITE_SPECS:
        m_val = (spec[1] + spec[2] + spec[3])
        if m_val == 18:
            gname = format_graph_name(spec)
            for cid, bits in enumerate(itertools.product([0, 1], repeat=2)):
                bstr = "".join(map(str, bits))
                jid = f"{gname}[s4_{cid}_{bstr}]"
                jobs.append((jid, "n15_18", spec, "split4", [cid, list(bits)],
                             verifier_bin, proof_root, tmp_root))

    # 4. n = 15..16 (18 graphs) — single jobs
    for spec in LARGE_BIPARTITE_SPECS:
        m_val = (spec[1] + spec[2] + spec[3])
        if m_val in (16, 17):
            gname = format_graph_name(spec)
            jobs.append((gname, "n15_18", spec, "single", None,
                         verifier_bin, proof_root, tmp_root))

    # 5. All 148 minimal n <= 14 (m <= 15) — single jobs (heaviest first)
    small_specs = enumerate_small_census(15)
    small_specs.sort(key=lambda sp: (-(sp[1] + sp[2] + sp[3]), sp))
    for spec in small_specs:
        gname = format_graph_name(spec)
        jobs.append((gname, "n_le_14", spec, "single", None,
                     verifier_bin, proof_root, tmp_root))

    return jobs


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=72)
    ap.add_argument("--workdir", default=here)
    args = ap.parse_args()

    workdir = os.path.abspath(args.workdir)
    laws_path = os.path.join(workdir, "laws_4edge.json")
    lib_path = os.path.join(workdir, "fast_lut.so")
    verifier_bin = os.path.join(workdir, "verify_drat_bwd")
    verifier_src = os.path.join(workdir, "verify_drat_bwd.c")
    proof_root = os.path.join(workdir, "proofs_raw")
    tmp_root = os.path.join(workdir, "tmp_cnf")
    manifest_path = os.path.join(workdir, "manifest.json")

    os.makedirs(proof_root, exist_ok=True)
    os.makedirs(tmp_root, exist_ok=True)

    jobs = build_all_jobs(verifier_bin, proof_root, tmp_root)
    distinct_graphs = len({j[2] for j in jobs})
    if distinct_graphs != 183:
        raise RuntimeError(f"Expected 183 distinct graph types, got {distinct_graphs}")

    verifier_src_sha = sha256_file(verifier_src)
    laws_sha = sha256_file(laws_path)

    # Resume support if manifest already exists with verified entries
    done_map = {}
    if os.path.exists(manifest_path):
        prev = json.load(open(manifest_path, "r", encoding="ascii"))
        if prev.get("verifier_src_sha256") == verifier_src_sha and prev.get("laws_sha256") == laws_sha:
            for r in prev.get("results", []):
                cp = os.path.join(proof_root, r["group"], f"{r['stem']}.core.drat")
                kp = os.path.join(proof_root, r["group"], f"{r['stem']}.4k2.json")
                if os.path.exists(cp) and os.path.exists(kp):
                    done_map[r["job_id"]] = r

    todo = [j for j in jobs if j[0] not in done_map]
    print(
        f"=== CANONICAL 183-GRAPH CORE-PROOF CERTIFICATION: {len(jobs)} TOTAL JOBS "
        f"({len(done_map)} cached, {len(todo)} todo) ON {args.workers} CORES ===",
        flush=True,
    )

    t0 = time.time()
    results = list(done_map.values())

    def flush_manifest():
        res_sorted = sorted(results, key=lambda r: (r["group"], r["n"], r["m"], r["job_id"]))
        with open(manifest_path + ".tmp", "w", encoding="ascii") as fp:
            json.dump(
                {
                    "schema_version": 2,
                    "distinct_graphs": distinct_graphs,
                    "completed_jobs": len(res_sorted),
                    "total_jobs": len(jobs),
                    "verifier_src_sha256": verifier_src_sha,
                    "laws_sha256": laws_sha,
                    "wall_time_s": round(time.time() - t0, 3),
                    "totals": {
                        "raw_total_steps": sum(r["raw_total_steps"] for r in res_sorted),
                        "raw_core_steps": sum(r["raw_core_steps"] for r in res_sorted),
                        "core_replay_steps": sum(r["core_replay_steps"] for r in res_sorted),
                        "raw_del_applied": sum(r["raw_del_applied"] for r in res_sorted),
                        "core_drat_bytes": sum(r["core_drat_bytes"] for r in res_sorted),
                    },
                    "results": res_sorted,
                },
                fp,
                indent=2,
            )
        os.replace(manifest_path + ".tmp", manifest_path)

    with ProcessPoolExecutor(
        max_workers=args.workers,
        initializer=init_worker,
        initargs=(laws_path, lib_path),
    ) as ex:
        futs = [ex.submit(run_job, j) for j in todo]
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            if r["group"] != "n_le_14" or len(results) % 25 == 0 or len(results) == len(jobs):
                print(
                    f"[{len(results):3d}/{len(jobs)}] {r['job_id']:32s} (n={r['n']:2d},m={r['m']:2d}): "
                    f"raw={r['raw_total_steps']:7d} core={r['core_replay_steps']:7d} "
                    f"4k2={r['learned_4k2_count']:4d} bytes={r['core_drat_bytes']:8d} "
                    f"sha={r['core_drat_sha256'][:16]} ({r['time_s']:.1f}s)",
                    flush=True,
                )
            flush_manifest()

    flush_manifest()
    print(
        f"\n=== ALL {len(results)}/{len(jobs)} JOBS ({distinct_graphs} DISTINCT GRAPHS) "
        f"VERIFIED & CORE-REPLAYED IN {time.time()-t0:.2f}s ===",
        flush=True,
    )


if __name__ == "__main__":
    main()
