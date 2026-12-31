/-
  Negative Test: `TestCapMonotonicityBugRejected`
  ===============================================
  Verifies Lean's full-ISA fast-path prover (`noncap_auto`) immediately rejects
  a base RV64I instruction (`execute_ITYPE`) when a minor bug causes it to write
  a tagged capability via `wY_bits` instead of an untagged integer via `wX_bits`.

  This file MUST FAIL to typecheck (`lake env lean tests/negative/TestCapMonotonicityBugRejected.lean`
  must exit non-zero). Executed by `tests/test_bug_detection.sh`.
-/

import CheriProofs.Auto.NonCapAuto

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.NonCapAuto

/-- **Injected Bug (`ITYPE`)**: writes `root_cap` via `wY_bits` instead of an
    untagged integer via `wX_bits`, breaking capability monotonicity. -/
def execute_ITYPE_buggy (imm : BitVec 12) (rs1 rd : regidx) : SailM ExecutionResult := do
  let _ ← rX_bits rs1
  let _ := sign_extend (m := 64) imm
  wY_bits rd root_cap
  pure RETIRE_SUCCESS

-- `noncap_auto` MUST reject `wY_bits` (blacklisted capability write)!
theorem should_fail_buggy_itype_writes_cap (htag : TagRamContract) (hplat : PlatformExterns)
    (imm : BitVec 12) (rs1 rd : regidx) :
    NonCapRel (execute_ITYPE_buggy imm rs1 rd) := by
  unfold execute_ITYPE_buggy
  noncap_auto
