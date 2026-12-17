#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== [1/3] Building CheriProofsRV32 (RV32 64-bit capability proofs) ==="
lake build CheriProofsRV32

echo "=== [2/3] Building TestsRV32 (RV32 regression tests) ==="
lake build TestsRV32

echo "=== [3/3] Checking for forbidden sorry / axiom declarations ==="
if grep -rnE '\b(sorry|axiom)\b' CheriProofsRV32.lean CheriProofsRV32/ tests/TestRV32.lean; then
  echo "FAIL: Found sorry or custom axiom in RV32 proofs!"
  exit 1
fi
echo "PASS: 0 sorry, 0 custom axioms."

echo "=== ALL RV32 CHERI PROOF TESTS PASSED ==="
