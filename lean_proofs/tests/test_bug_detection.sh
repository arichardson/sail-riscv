#!/usr/bin/env bash
# Regression test harness for CheriProofs:
#   1. Builds `CheriProofs` (pure production proofs, 0 errors).
#   2. Builds `Tests` (per-theorem CamelCase suites `tests/Test*.lean`: formal
#      bug-injection counterexamples, tightness, contract consistency, non-vacuity).
#   3. Verifies 0 `sorry`s and 0 custom `axiom`s across `CheriProofs/` and `tests/Test*.lean`.
#   4. Verifies Lean rejects every negative bug-injection file in `tests/negative/`
#      at the exact injected bug site.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROOF_DIR="$(dirname "$SCRIPT_DIR")"
cd "$PROOF_DIR"

echo "=== [1/4] Building CheriProofs (pure production proofs) ==="
lake build CheriProofs

echo "=== [2/4] Building Tests (per-theorem Test*.lean regression suites) ==="
lake build Tests

echo "=== [3/4] Checking for forbidden proof-bypass declarations ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b|skipKernelTC' CheriProofs/ CheriProofs.lean tests/Test*.lean; then
  echo "FAIL: found forbidden proof-bypass token in CheriProofs or Tests!" >&2
  exit 1
fi
echo "PASS: 0 sorry, 0 admit, 0 custom axioms, 0 native_decide/implemented_by/unsafe/skipKernelTC."

check_rejected() {
  local file="$1"
  local pattern="$2"
  local desc="$3"
  local pattern2="${4:-}"
  local log
  log="$(mktemp /tmp/cheri_neg_test.XXXXXX)"
  if lake env lean "$file" >"$log" 2>&1; then
    echo "FAIL: Lean unexpectedly accepted $file!" >&2
    cat "$log" >&2
    rm -f "$log"
    exit 1
  fi
  if grep -Eq "unknownIdentifier|Unknown constant|Unknown identifier" "$log"; then
    echo "FAIL: $file failed due to an unknown identifier instead of the injected bug:" >&2
    cat "$log" >&2
    rm -f "$log"
    exit 1
  fi
  if ! grep -Eq "$pattern" "$log"; then
    echo "FAIL: Lean rejected $file for an unexpected reason ($desc):" >&2
    cat "$log" >&2
    rm -f "$log"
    exit 1
  fi
  if [[ -n "$pattern2" ]] && ! grep -Eq "$pattern2" "$log"; then
    echo "FAIL: Lean rejected $file without matching '$pattern2' ($desc):" >&2
    cat "$log" >&2
    rm -f "$log"
    exit 1
  fi
  echo "PASS: Lean rejected $file ($desc)."
  grep -E "error:" "$log" | head -n 4
  rm -f "$log"
}

echo "=== [4/4] Verifying Lean rejects negative bug-injection proofs at exact bug sites ==="
check_rejected "tests/negative/TestJalrBugRejected.lean" \
  "setCapAddrChecked" \
  "JALR setCapAddr vs setCapAddrChecked bug"

check_rejected "tests/negative/TestCapMonotonicityBugRejected.lean" \
  "REFUSED forbidden capability-sensitive function.*wY_bits" \
  "NonCapAuto rejecting wY_bits capability leak in ITYPE"

check_rejected "tests/negative/TestNoMalformedTagBugRejected.lean" \
  "bitsToCap true" \
  "YHIW bitsToCap true vs false well-formedness bug"

check_rejected "tests/negative/TestAsrBugRejected.lean" \
  "exception_handler.*CTL_MRET" \
  "MRET missing ext_check_system_priv (ASR) check"

check_rejected "tests/negative/TestTvecBugRejected.lean" \
  "tvec_y_vector_range_check" \
  "set_mtvec_y missing tvec_y_vector_range_check"

check_rejected "tests/negative/TestSealedCapBugRejected.lean" \
  "unsolved goals" \
  "setCapAddrChecked missing capIsSealed guard allows modifying sealed cap" \
  "addr = address"

echo "=== ALL CHERI PROOF REGRESSION TESTS PASSED ==="
