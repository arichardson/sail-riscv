#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

echo "=== [1/3] Building CheriProofs against minimal_integrity_checks Lean_RV64D ==="
lake build CheriProofs

echo "=== [2/3] Building TestMinimalIntegrity ==="
lake build TestMinimalIntegrity

echo "=== [3/3] Checking for forbidden proof-bypass declarations ==="
if grep -rnE '\b(sorry|admit|native_decide|implemented_by|unsafe)\b|skipKernelTC|^[[:space:]]*((private|protected|noncomputable|scoped)[[:space:]]+)*axiom\b' TestMinimalIntegrity.lean; then
  echo "FAIL: found forbidden proof-bypass token in TestMinimalIntegrity.lean!" >&2
  exit 1
fi
echo "PASS: 0 sorry, 0 admit, 0 custom axioms, 0 native_decide/implemented_by/unsafe/skipKernelTC."

echo "=== ALL MINIMAL-INTEGRITY CHERI PROOF TESTS PASSED ==="
