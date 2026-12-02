#!/usr/bin/env bash
set -euo pipefail

# One-command independent verification pipeline (zero CaDiCaL / PySAT required).
# Usage:
#   ./verify_all.sh [--group woodall|n_le_14|n15_18|all] [--jobs N] [--regen-laws]

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
GROUP="all"
JOBS=""
REGEN_LAWS=0

while [[ $# -gt 0 ]]; do
    case "$1" in
        --group) GROUP="$2"; shift 2 ;;
        --jobs) JOBS="$2"; shift 2 ;;
        --regen-laws) REGEN_LAWS=1; shift ;;
        *) echo "Unknown option: $1" >&2; exit 2 ;;
    esac
done

CC="${CC:-cc}"
echo "=== 1. Compiling strict DIMACS backward-core RUP verifier ($CC) ==="
"$CC" -std=c11 -O3 -Wall -Wextra -Werror -Wconversion -Wshadow -DNDEBUG \
    "$DIR/verify_drat_bwd.c" -o "$DIR/verify_drat_bwd"

echo "=== 2. Running adversarial soundness suite (11 cases, 12 checks) on verify_drat_bwd ==="
bash "$DIR/test_verifier_soundness.sh" "$DIR/verify_drat_bwd"

if [[ "$REGEN_LAWS" -eq 1 ]]; then
    echo "=== 3. Regenerating all 11 4-edge prime-implicant laws (88,398 states) ==="
    TMP_LAWS="$(mktemp)"
    trap 'rm -f "$TMP_LAWS"' EXIT
    python3 "$DIR/extract_4edge_laws.py" --out "$TMP_LAWS"
    if ! cmp -s "$TMP_LAWS" "$DIR/laws_4edge.json"; then
        echo "ERROR: Regenerated laws_4edge.json differs from bundled laws_4edge.json!" >&2
        exit 1
    fi
    echo "PASS: Regenerated laws_4edge.json matches bundled file byte-for-byte."
fi

echo "=== 4. Replaying bundled trimmed core DRAT proofs (group=$GROUP) ==="
EXTRA_ARGS=(--group "$GROUP" --verifier "$DIR/verify_drat_bwd")
if [[ -n "$JOBS" ]]; then
    EXTRA_ARGS+=(--jobs "$JOBS")
fi
python3 "$DIR/replay_proofs.py" "${EXTRA_ARGS[@]}"

echo "=== ALL INDEPENDENT VERIFICATION CHECKS PASSED ==="
