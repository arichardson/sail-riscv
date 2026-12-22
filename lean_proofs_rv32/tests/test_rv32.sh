#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== [1/3] Building CheriProofsRV32 (RV32 64-bit capability proofs) ==="
lake build CheriProofsRV32

echo "=== [2/3] Building TestsRV32 (RV32 regression tests) ==="
lake build TestsRV32

echo "=== [3/3] Checking for forbidden proof-bypass declarations ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b|skipKernelTC' CheriProofsRV32.lean CheriProofsRV32/ tests/TestRV32.lean; then
  echo "FAIL: found forbidden proof-bypass token in RV32 proofs!" >&2
  exit 1
fi
echo "PASS: 0 sorry, 0 admit, 0 custom axioms, 0 native_decide/implemented_by/unsafe/skipKernelTC."

echo "=== ALL RV32 CHERI PROOF TESTS PASSED ==="
