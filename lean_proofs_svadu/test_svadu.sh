#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

echo "=== [1/3] Building mode-independent CHERI proofs and VmemAndPte against Svadu Lean_RV64D ==="
lake build CheriProofs.VmemAndPte CheriProofs.Sandboxing CheriProofs.IntPtrSandboxing CheriProofs.SandboxConfidentiality CheriProofs.MutualDistrust

echo "=== [2/3] Building TestSvadu ==="
lake build TestSvadu

echo "=== [3/3] Checking for forbidden proof-bypass declarations ==="
if grep -rnE '\b(sorry|admit|native_decide|implemented_by|unsafe)\b|skipKernelTC|^[[:space:]]*((private|protected|noncomputable|scoped)[[:space:]]+)*axiom\b' TestSvadu.lean; then
  echo "FAIL: found forbidden proof-bypass token in TestSvadu.lean!" >&2
  exit 1
fi
echo "PASS: 0 sorry, 0 admit, 0 custom axioms, 0 native_decide/implemented_by/unsafe/skipKernelTC."

echo "=== ALL SVADU CHERI PROOF TESTS PASSED ==="
