#!/usr/bin/env bash
set -euo pipefail

BIN="${1:-./verify_drat_bwd}"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

expect_pass() {
    local name="$1" cnf="$2" pf="$3"
    if ! "$BIN" "$cnf" "$pf" >/dev/null 2>&1; then
        echo "FAIL (expected PASS): $name"
        exit 1
    fi
    echo "PASS: $name"
}

expect_fail() {
    local name="$1" cnf="$2" pf="$3"
    if "$BIN" "$cnf" "$pf" >/dev/null 2>&1; then
        echo "FAIL (expected REJECT, got PASS!): $name"
        exit 1
    fi
    echo "PASS (correctly rejected): $name"
}

# 1. Multi-line SAT trap: (x1 v x2) & ~x1 is SAT (x1=0, x2=1)
cat > "$TMPDIR/ml_sat.cnf" <<'EOF'
p cnf 2 2
1
2 0
-1 0
EOF
printf "0\n" > "$TMPDIR/empty.drat"
expect_fail "multi-line SAT clause split across lines" "$TMPDIR/ml_sat.cnf" "$TMPDIR/empty.drat"

# 2. Multi-line UNSAT valid DIMACS: (x1 v x2) & ~x1 & ~x2
cat > "$TMPDIR/ml_unsat.cnf" <<'EOF'
c valid multi-line DIMACS
p cnf 2 3
1
2 0
-1 0 -2 0
EOF
expect_pass "valid multi-line & multi-clause-per-line UNSAT" "$TMPDIR/ml_unsat.cnf" "$TMPDIR/empty.drat"

# 3. Duplicate literals in unit clause: (x1 v x1) & ~x1 is UNSAT
cat > "$TMPDIR/dup_unit.cnf" <<'EOF'
p cnf 1 2
1 1 0
-1 0
EOF
expect_pass "duplicate literal unit clause (1 1 0)" "$TMPDIR/dup_unit.cnf" "$TMPDIR/empty.drat"

# 4. Nonnumeric proof line must be rejected even on UNSAT CNF
printf "not_a_number\n0\n" > "$TMPDIR/bad_tok.drat"
expect_fail "nonnumeric proof token" "$TMPDIR/dup_unit.cnf" "$TMPDIR/bad_tok.drat"

# 5. Missing 0 terminator in CNF must be rejected
cat > "$TMPDIR/no_zero.cnf" <<'EOF'
p cnf 1 2
1 0
-1
EOF
expect_fail "missing 0 terminator in CNF" "$TMPDIR/no_zero.cnf" "$TMPDIR/empty.drat"

# 6. Clause count mismatch in p cnf header must be rejected
cat > "$TMPDIR/bad_cnt.cnf" <<'EOF'
p cnf 1 3
1 0
-1 0
EOF
expect_fail "header clause count mismatch" "$TMPDIR/bad_cnt.cnf" "$TMPDIR/empty.drat"

# 7. Out-of-range variable index must be rejected
cat > "$TMPDIR/bad_var.cnf" <<'EOF'
p cnf 1 2
2 0
-2 0
EOF
expect_fail "variable exceeding declared nvars" "$TMPDIR/bad_var.cnf" "$TMPDIR/empty.drat"

# 8. Original empty clause in CNF is preserved and accepted with proof 0
cat > "$TMPDIR/orig_empty.cnf" <<'EOF'
p cnf 1 1
0
EOF
expect_pass "original empty clause in CNF" "$TMPDIR/orig_empty.cnf" "$TMPDIR/empty.drat"

# 9. Tautological clause in CNF does not cause false contradiction
cat > "$TMPDIR/taut_sat.cnf" <<'EOF'
p cnf 2 2
1 -1 0
2 0
EOF
expect_fail "SAT formula with tautological clause" "$TMPDIR/taut_sat.cnf" "$TMPDIR/empty.drat"

# 10. Non-trivial RUP proof with addition + deletion + --emit-core replay on PHP(3,2)
cat > "$TMPDIR/php32.cnf" <<'EOF'
p cnf 6 9
1 2 0
3 4 0
5 6 0
-1 -3 0
-1 -5 0
-3 -5 0
-2 -4 0
-2 -6 0
-4 -6 0
EOF
cat > "$TMPDIR/php32_valid.drat" <<'EOF'
1 3 0
-1 0
d 1 3 0
-2 0
0
EOF
if ! "$BIN" "$TMPDIR/php32.cnf" "$TMPDIR/php32_valid.drat" --emit-core "$TMPDIR/php32_core.drat" >/dev/null; then
    echo "FAIL: valid PHP(3,2) RUP + --emit-core"
    exit 1
fi
expect_pass "replay emitted core proof on PHP(3,2)" "$TMPDIR/php32.cnf" "$TMPDIR/php32_core.drat"
if grep -q "^1 3 0" "$TMPDIR/php32_core.drat"; then
    echo "FAIL: non-core clause was not trimmed"
    exit 1
fi
echo "PASS: non-core clause trimmed cleanly from --emit-core output"

# 11. Invalid RUP step on SAT formula PHP(2,2) must be rejected
cat > "$TMPDIR/php22.cnf" <<'EOF'
p cnf 4 6
1 2 0
3 4 0
-1 -3 0
-2 -4 0
-1 -2 0
-3 -4 0
EOF
cat > "$TMPDIR/php22_bad.drat" <<'EOF'
-1 0
-2 0
0
EOF
expect_fail "bogus RUP proof on SAT formula" "$TMPDIR/php22.cnf" "$TMPDIR/php22_bad.drat"

echo "ALL 12 ADVERSARIAL CHECKS (11 TEST CASES) PASSED!"
