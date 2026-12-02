# A 50/41 (n - 1) Edge Bound for Planar Thrackles and Non-Thrackleability of DB(10, 10, 0)

This repository contains the manuscript, standalone Lean 4 formalization, deterministic 4-edge prime-implicant law generator, strict DIMACS backward-core RUP verifier, and complete bundled trimmed core DRAT proofs establishing:

1. **Main Edge Bound:** Every simple planar thrackle $G = (V, E)$ on $n = |V|$ vertices and $m = |E|$ edges satisfies
   $$41\,m \le 50\,(n - 1) \quad (\forall\, n \ge 6), \qquad 41\,m \le 50\,n \quad (\forall\, n \ge 1),$$
   i.e., $m \le \frac{50}{41}(n - 1) \approx 1.219512\,(n - 1)$ for $n \ge 6$, improving the $5/4 = 1.25$ frontier (Filković, Nov 30 / Dec 1, 2026; Xiang, Dec 1, 2026). Every connected bipartite thrackle with $n \ge 12$ satisfies $41\,m \le 50\,(n - 2)$.
2. **Decagonal Woodall Figure-Eight:** The 19-vertex, 20-edge graph $\mathrm{DB}(10, 10, 0)$ (two $10$-cycles sharing one vertex) is not thrackleable.

## Repository Contents

| Path | Description |
| :--- | :--- |
| `paper/paper.tex`, `paper/paper.pdf` | Complete self-contained manuscript with repaired discharging, connected bipartite $n \ge 12$, Conway-doubling, and disconnected reductions. |
| `lean/ConwayThrackle5041.lean` | Standalone Lean 4.35.0 formalization (1,309 lines, zero Mathlib, zero `sorry`, zero `native_decide`, zero warnings under Lean 4.35.0, 37 audited declarations using only standard core axioms). |
| `verifier/verify_drat_bwd.c` | Standalone, zero-dependency, strict DIMACS-compliant C11 backward-core RUP verifier with `--emit-core`, 64-bit arena offsets, and overflow-guarded dynamic buffers (`-std=c11 -O3 -Wall -Wextra -Werror -Wconversion -Wshadow -DNDEBUG` clean under Clang). |
| `verifier/test_verifier_soundness.sh` | Adversarial verifier soundness suite: 11 test cases (12 checks covering multi-line SAT trap, nonnumeric proof token, duplicate unit literal, header/variable/terminator validation, and core-trimming replay). |
| `verifier/extract_4edge_laws.py` | Deterministic generator of all 11 4-edge simple-graph prime-implicant tables (88,398 transitive combinatorial-map states, including `4K2` with 5,217 clauses). |
| `verifier/laws_4edge.json` | Pre-generated deterministic 11-template prime-implicant table matching `extract_4edge_laws.py` byte-for-byte. |
| `verifier/thrackle_encoder.py` | Pure-Python (stdlib-only) combinatorial-map genus evaluator, 4-edge CNF builder, and cube partitioner (using only sphere reflection symmetry $R$). |
| `verifier/replay_proofs.py` | Standalone zero-CaDiCaL, zero-PySAT proof replayer: audits every learned `4K2` clause index against `laws_4edge.json`, verifies full 64-hex SHA-256 digests of every CNF and core DRAT, and runs `verify_drat_bwd`. |
| `verifier/cert_all_183.py` | End-to-end CaDiCaL 1.9.5 + `fast_lut.c` solver and core-proof generator for all 183 distinct graph types (338 exhaustive jobs). |
| `verifier/proofs/*.tar.xz` | Complete bundled trimmed backward-core DRAT proofs and audited `4K2` index lists for all 183 graph types (338 jobs, including all 48 exhaustive cubes of $\mathrm{DB}(10,10,0)$). |
| `verifier/manifest.json` | Complete 64-hex SHA-256 manifest of `verify_drat_bwd.c`, `laws_4edge.json`, all 338 CNFs, all 338 core DRAT proofs, and exact raw/core step counts. |
| `verifier/SHA256SUMS.txt` | Full 64-hex SHA-256 checksums of all package files. |

## Quick Independent Verification (No SAT Solver Required)

```bash
# Verify SHA-256 checksums of the package
shasum -a 256 -c verifier/SHA256SUMS.txt

# Compile strict C11 verifier, run all 11 adversarial test cases (12 checks), and replay all 48 Woodall DB(10,10,0) proofs
./verifier/verify_all.sh --group woodall

# Replay all 148 small-census (n <= 14) proofs
./verifier/verify_all.sh --group n_le_14

# Replay all 338 proofs across all 183 forbidden graph types (plus byte-for-byte regeneration check of laws_4edge.json)
./verifier/verify_all.sh --group all --regen-laws

# Independently check the standalone Lean 4 formalization
lean -j 2 lean/ConwayThrackle5041.lean
```

## Certification Totals (Single Pinned `verify_drat_bwd`)

All 55 bundled `.tar.xz` proof archives are strictly $\le 60.2\text{ MB}$ ($\le 58\text{ MiB}$; `2.55 GB` total). Emitted core steps are the clauses written to `.core.drat`; replay core steps are the active backward-core steps on deletion-free replay.

| Group | Distinct Graphs | Exhaustive Jobs | Raw RUP Steps | Emitted Core Steps | Replay Core Steps | Archives (Size) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Small census ($n \le 14$) | 148 | 148 | 12,157,288 | 2,372,522 | 2,210,096 | 1 (50.6 MB) |
| Large bipartite ($n = 15..18$) | 34 | 142 | 104,985,434 | 38,885,479 | 36,603,456 | 33 (1,543.1 MB) |
| Woodall $\mathrm{DB}(10,10,0)$ ($n = 19$) | 1 | 48 | 46,217,018 | 19,492,403 | 18,414,545 | 21 (958.5 MB) |
| **Total** | **183** | **338** | **163,359,740** | **60,750,404** | **57,228,097** | **55 (2.55 GB)** |

## Exact Scope & Trust Boundary

- **Lean 4 kernel (`lean/ConwayThrackle5041.lean`):** Formally proves the cyclic corner-count bounds, numerical ear/shortcut inequalities, degree-list excess classification, single- and multi-neighbor donor inequalities for $d = 12, 14, 16, \ge 18$, the Euler-sum discharging identity `certified_parity_map_bound_50_41` for an abstract `ParityMapRecord50_41`, the repaired connected bipartite $n \ge 12$ slack theorem `connected_bipartite_ge12_bound`, Conway doubling arithmetic `conway_doubling_C3_C5_bound`, girth-$\ge 6$ block summation, disconnected reduction, all-$n$ corollary, concrete 4-edge faithfulness for $C_4$, paw, $P_5$, and $P_3+P_3$, abstract DRAT-RUP and backward-core RUP soundness `bwdCore_rup_sound`, and abstract exhaustion of 4-, 16-, and 48-cube partitions under sphere reflection.
- **Paper & standalone C verifier:** Topological surface embeddings (Cairns–Nikolayevsky 2000; Simon 2026 Lemma 5; Fulek–Pach 2011 Lemma 5; Lovász–Pach–Szegedy 1997 Lemma 2.1), construction of ears and face records from a surface embedding, generation of the remaining 4-edge prime-implicant tables (`extract_4edge_laws.py`), graph-to-DIMACS encoding (`thrackle_encoder.py`), and execution of the 338 concrete backward-core RUP refutations (`verify_drat_bwd.c`).

## License

MIT License. See `LICENSE`.
