/-
  Negative Test: `TestNoMalformedTagBugRejected`
  ==============================================
  Verifies Lean rejects the `execute_YHIW` well-formedness proof at the exact
  injected bug site when `YHIW` passes `tag = true` instead of `tag = false` to
  `bitsToCap`.

  This file MUST FAIL to typecheck (`lake env lean tests/negative/TestNoMalformedTagBugRejected.lean`
  must exit non-zero). Executed by `tests/test_bug_detection.sh`.
-/

import TestNoMalformedTag

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests.NoMalformedTag

-- Identical proof to `execute_YHIW_inv`: Lean rejects `bitsToCap true` because
-- `capWellFormed_of_tag_false` requires `tag = false`!
theorem should_fail_buggy_yhiw_wf (rd rs1 rs2 : regidx) :
    PreservesInv StateWellFormed (execute_YHIW_buggy rd rs1 rs2) (fun _ => True) := by
  unfold execute_YHIW_buggy
  refine PreservesInv.bind (stateEq_rX_bits rs1).toPreservesInv fun lo _ => ?_
  refine PreservesInv.bind (stateEq_rX_bits rs2).toPreservesInv fun hi _ => ?_
  refine PreservesInv.bind
    (UnprivCapInv.wf.wY_bits rd (capWellFormed_of_tag_false (c := bitsToCap true (hi +++ lo)) rfl)) fun _ _ => ?_
  exact PreservesInv.pure trivial
