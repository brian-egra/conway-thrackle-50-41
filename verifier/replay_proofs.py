"""
replay_proofs.py

Independent, zero-CaDiCaL, zero-PySAT proof verifier for all 183 forbidden
graph isomorphism types (338 exhaustive jobs).

For every job in the requested group (`woodall`, `n_le_14`, `n15_18`, or `all`):
  1. Verifies full 64-hex SHA-256 digests of `verify_drat_bwd.c` and `laws_4edge.json`.
  2. Extracts `<stem>.core.drat` and `<stem>.4k2.json` from the bundled `.tar.xz` archive.
  3. Deterministically reconstructs the base DIMACS CNF from `thrackle_encoder.py`
     and `laws_4edge.json` (using ONLY sphere reflection R).
  4. Audits and instantiates every learned 4K2 clause directly from `(inst_idx, cl_idx)`
     into `laws_4edge.json["4K2"]`.
  5. Verifies full 64-hex SHA-256 digests of BOTH the reconstructed CNF and the core DRAT.
  6. Executes the compiled standalone C verifier `verify_drat_bwd <cnf> <core.drat>`
     and requires exit code 0 and `VERIFIED_BWD_RUP_OK`.

Zero Python `assert` statements (invariant under `PYTHONOPTIMIZE=1`).
"""

import argparse
import hashlib
import itertools
import json
import os
import re
import subprocess
import tarfile
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

from thrackle_encoder import (
    LARGE_BIPARTITE_SPECS,
    build_cube_model,
    enumerate_small_census,
    format_graph_name,
    write_dimacs_cnf,
)

ARCHIVE_PREFIXES = {
    "n_le_14": "proofs_n_le_14",
    "n15_18": "proofs_n15_18",
    "woodall": "proofs_woodall",
}

LAWS = None


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def init_replayer(laws_path):
    global LAWS
    with open(laws_path, "r", encoding="ascii") as fp:
        LAWS = json.load(fp)


def verify_one_job(task):
    rec, extract_dir, verifier_bin = task
    t0 = time.time()
    stem = rec["stem"]
    spec = tuple(rec["spec"])
    core_path = os.path.join(extract_dir, f"{stem}.core.drat")
    k4_path = os.path.join(extract_dir, f"{stem}.4k2.json")

    if not os.path.exists(core_path):
        raise RuntimeError(f"Missing core DRAT for {rec['job_id']}: {core_path}")
    if not os.path.exists(k4_path):
        raise RuntimeError(f"Missing 4K2 index list for {rec['job_id']}: {k4_path}")

    actual_core_sha = sha256_file(core_path)
    if actual_core_sha != rec["core_drat_sha256"]:
        raise RuntimeError(
            f"Core DRAT SHA-256 mismatch on {rec['job_id']}: "
            f"got {actual_core_sha}, expected {rec['core_drat_sha256']}"
        )
    actual_k4_sha = sha256_file(k4_path)
    if actual_k4_sha != rec["learned_4k2_sha256"]:
        raise RuntimeError(
            f"4K2 index SHA-256 mismatch on {rec['job_id']}: "
            f"got {actual_k4_sha}, expected {rec['learned_4k2_sha256']}"
        )

    ts, cube_tag = build_cube_model(spec, rec["mode"], rec["cube_info"], LAWS)
    if cube_tag != rec["cube_tag"]:
        raise RuntimeError(f"Cube tag mismatch on {rec['job_id']}: {cube_tag} != {rec['cube_tag']}")

    with open(k4_path, "r", encoding="ascii") as fp:
        learned_pairs = json.load(fp)
    if len(learned_pairs) != rec["learned_4k2_count"]:
        raise RuntimeError(f"4K2 count mismatch on {rec['job_id']}")

    extra_4k2 = [ts.instantiate_4k2_clause(int(ii), int(ci)) for ii, ci in learned_pairs]
    all_cl = ts.clauses + extra_4k2

    cnf_path = os.path.join(extract_dir, f"{stem}.replay.cnf")
    write_dimacs_cnf(cnf_path, ts.nvars, all_cl)
    actual_cnf_sha = sha256_file(cnf_path)
    if actual_cnf_sha != rec["cnf_sha256"]:
        os.remove(cnf_path)
        raise RuntimeError(
            f"Reconstructed CNF SHA-256 mismatch on {rec['job_id']}: "
            f"got {actual_cnf_sha}, expected {rec['cnf_sha256']}"
        )

    proc = subprocess.run([verifier_bin, cnf_path, core_path], capture_output=True, text=True)
    os.remove(cnf_path)
    if proc.returncode != 0 or "VERIFIED_BWD_RUP_OK" not in proc.stdout:
        raise RuntimeError(f"Verifier rejected {rec['job_id']}: {proc.stderr} {proc.stdout}")

    m_core = re.search(r"core_steps=(\d+)", proc.stdout)
    if not m_core or int(m_core.group(1)) != rec["core_replay_steps"]:
        raise RuntimeError(
            f"Core step count mismatch on {rec['job_id']}: "
            f"stdout={proc.stdout.strip()}, expected={rec['core_replay_steps']}"
        )

    return rec["job_id"], rec["group"], round(time.time() - t0, 3), proc.stdout.strip()


def audit_manifest_completeness(manifest):
    """Independently verify that the manifest covers ALL 183 required graph types and ALL cubes."""
    results = manifest["results"]
    if len(results) != 338 or manifest.get("completed_jobs") != 338 or manifest.get("total_jobs") != 338:
        raise RuntimeError(
            f"Expected 338 completed jobs, got len={len(results)}, "
            f"completed={manifest.get('completed_jobs')}, total={manifest.get('total_jobs')}"
        )
    if manifest.get("distinct_graphs") != 183:
        raise RuntimeError(f"Expected 183 distinct graphs, got {manifest.get('distinct_graphs')}")

    job_ids = [r["job_id"] for r in results]
    if len(set(job_ids)) != len(job_ids):
        raise RuntimeError("Duplicate job_id detected in manifest")

    by_spec = {}
    for r in results:
        sp = tuple(r["spec"])
        by_spec.setdefault(sp, []).append(r)

    required_small = set(enumerate_small_census(15))
    required_large = set(LARGE_BIPARTITE_SPECS)
    required_all = required_small | required_large
    if len(required_small) != 148 or len(required_large) != 35 or len(required_all) != 183:
        raise RuntimeError("Unexpected required census cardinality")

    missing = required_all - set(by_spec.keys())
    if missing:
        raise RuntimeError(f"Manifest missing {len(missing)} graph types: {sorted(missing)[:5]}")
    extra = set(by_spec.keys()) - required_all
    if extra:
        raise RuntimeError(f"Manifest has {len(extra)} unexpected graph types: {sorted(extra)[:5]}")

    for sp in required_all:
        recs = by_spec[sp]
        m_val = sp[1] + sp[2] + sp[3]
        if sp == ("DB", 10, 10, 0):
            expected = {(oid, sid, tuple(bits))
                        for oid in (0, 1, 2)
                        for sid, bits in enumerate(itertools.product([0, 1], repeat=4))}
            got = {(r["cube_info"][0], r["cube_info"][1], tuple(r["cube_info"][2])) for r in recs}
            if len(recs) != 48 or got != expected or any(r["mode"] != "woodall_cube48" for r in recs):
                raise RuntimeError(f"Woodall DB(10,10,0) cube set invalid: {len(got)}/{len(expected)}")
        elif m_val == 19:
            expected = {(cid, tuple(bits)) for cid, bits in enumerate(itertools.product([0, 1], repeat=4))}
            got = {(r["cube_info"][0], tuple(r["cube_info"][1])) for r in recs}
            if len(recs) != 16 or got != expected or any(r["mode"] != "cube16" for r in recs):
                raise RuntimeError(f"{format_graph_name(sp)} 16-cube set invalid: {len(got)}/16")
        elif m_val == 18:
            expected = {(cid, tuple(bits)) for cid, bits in enumerate(itertools.product([0, 1], repeat=2))}
            got = {(r["cube_info"][0], tuple(r["cube_info"][1])) for r in recs}
            if len(recs) != 4 or got != expected or any(r["mode"] != "split4" for r in recs):
                raise RuntimeError(f"{format_graph_name(sp)} 4-cube set invalid: {len(got)}/4")
        else:
            if len(recs) != 1 or recs[0]["mode"] != "single":
                raise RuntimeError(f"{format_graph_name(sp)} expected 1 single job, got {len(recs)}")


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", choices=["woodall", "n_le_14", "n15_18", "all"], default="all")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2)))
    ap.add_argument("--verifier", default=os.path.join(here, "verify_drat_bwd"))
    args = ap.parse_args()

    manifest_path = os.path.join(here, "manifest.json")
    laws_path = os.path.join(here, "laws_4edge.json")
    verifier_src = os.path.join(here, "verify_drat_bwd.c")
    proofs_dir = os.path.join(here, "proofs")

    with open(manifest_path, "r", encoding="ascii") as fp:
        manifest = json.load(fp)

    # 1. Verify pinned C verifier source & laws table SHA-256 digests
    vsha = sha256_file(verifier_src)
    if vsha != manifest["verifier_src_sha256"]:
        raise RuntimeError(f"verify_drat_bwd.c SHA-256 mismatch: {vsha} != {manifest['verifier_src_sha256']}")
    lsha = sha256_file(laws_path)
    if lsha != manifest["laws_sha256"]:
        raise RuntimeError(f"laws_4edge.json SHA-256 mismatch: {lsha} != {manifest['laws_sha256']}")

    # 2. Audit full 183-graph cube completeness
    audit_manifest_completeness(manifest)
    print(f"Manifest completeness audit PASSED: 183/183 distinct graph types, {len(manifest['results'])} jobs.", flush=True)

    groups = ["woodall", "n_le_14", "n15_18"] if args.group == "all" else [args.group]
    selected = [r for r in manifest["results"] if r["group"] in groups]

    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="thrackle_replay_") as tmpdir:
        group_dirs = {}
        for g in groups:
            prefix = ARCHIVE_PREFIXES[g]
            archs = sorted(
                os.path.join(proofs_dir, fn)
                for fn in os.listdir(proofs_dir)
                if fn.startswith(prefix) and fn.endswith(".tar.xz")
            )
            if not archs:
                raise RuntimeError(f"No proof archives matching {prefix}*.tar.xz in {proofs_dir}")
            gdir = os.path.join(tmpdir, g)
            os.makedirs(gdir, exist_ok=True)
            for arch in archs:
                with tarfile.open(arch, "r:xz") as tf:
                    if hasattr(tarfile, "data_filter"):
                        tf.extractall(gdir, filter="data")
                    else:
                        tf.extractall(gdir)
            group_dirs[g] = gdir

        tasks = [(r, group_dirs[r["group"]], args.verifier) for r in selected]
        done = 0
        with ProcessPoolExecutor(
            max_workers=args.jobs,
            initializer=init_replayer,
            initargs=(laws_path,),
        ) as ex:
            futs = [ex.submit(verify_one_job, t) for t in tasks]
            for fut in as_completed(futs):
                jid, grp, dt, msg = fut.result()
                done += 1
                if grp == "woodall" or done % 25 == 0 or done == len(tasks):
                    print(f"[{done:3d}/{len(tasks)}] REPLAY OK {jid:32s} ({dt:.2f}s) | {msg}", flush=True)

    print(f"\nALL {done}/{len(tasks)} REPLAYED PROOFS VERIFIED_BWD_RUP_OK IN {time.time()-t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
