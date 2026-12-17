#!/usr/bin/env bash
# Regression test harness for CheriProofs:
#   1. Verifies all positive security theorems and all 17 formal bug-injection
#      counterexample proofs (`CheriProofs.RegressionTests`) build with 0 errors.
#   2. Verifies there are 0 `sorry`s and 0 custom `axiom`s in `CheriProofs/`.
#   3. Verifies Lean rejects `tests/jalr_bug_rejected.lean` (non-zero exit code)
#      when trying to verify buggy `JALR_capmode` variants.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROOF_DIR="$(dirname "$SCRIPT_DIR")"
cd "$PROOF_DIR"

echo "=== [1/3] Building CheriProofs (positive proofs + 17 formal counterexample proofs) ==="
lake build CheriProofs

echo "=== [2/3] Checking for forbidden sorry / axiom declarations ==="
if grep -rnE '\b(sorry|axiom)\b' CheriProofs/ CheriProofs.lean; then
  echo "FAIL: found sorry or custom axiom in CheriProofs!" >&2
  exit 1
fi
echo "PASS: 0 sorry, 0 custom axioms."

echo "=== [3/3] Verifying Lean rejects buggy JALR proof attempt at the exact bug site ==="
if lake env lean tests/jalr_bug_rejected.lean >/tmp/jalr_bug_rejected.log 2>&1; then
  echo "FAIL: Lean unexpectedly accepted tests/jalr_bug_rejected.lean!" >&2
  cat /tmp/jalr_bug_rejected.log >&2
  exit 1
fi
if ! grep -q "setCapAddrChecked" /tmp/jalr_bug_rejected.log || ! grep -q "setCapAddr " /tmp/jalr_bug_rejected.log; then
  echo "FAIL: Lean rejected tests/jalr_bug_rejected.lean for an unexpected reason (not the setCapAddrChecked vs setCapAddr bug):" >&2
  cat /tmp/jalr_bug_rejected.log >&2
  rm -f /tmp/jalr_bug_rejected.log
  exit 1
fi
echo "PASS: Lean rejected tests/jalr_bug_rejected.lean at the exact setCapAddrChecked/setCapAddr bug site."
grep -E "error:" /tmp/jalr_bug_rejected.log | head -n 6
rm -f /tmp/jalr_bug_rejected.log

echo "=== ALL CHERI PROOF REGRESSION TESTS PASSED ==="
