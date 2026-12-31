/-
  CheriProofs.Auto.AllInstructions
  ===========================
  Shared full-ISA 386-instruction dispatch infrastructure over Sail's top-level
  executor `LeanRV64D.Functions.execute (instr : instruction)`, used by both:
    - `CheriProofs.NoMalformedTag` (`execute_all_well_formed`, `cheri_no_tagged_malformed_or_reserved_without_mem_fault`)
    - `CheriProofs.CapMonotonicity` (`execute_all_monotonicity`)

  Contains:
    1. `derive_noncap` / `derive_noncap_execute`: single bottom-up cache of `NonCapRel`
       proofs for the non-capability instructions and non-YLEN CSR operations.
    2. `UnprivStepCtx`, `dispatch_execute_o1`, & `dispatch_execute_o1_with`: O(1) per-branch
       dispatcher covering the pure-return instructions, `nonCapExt` instructions, and 34
       unprivileged CHERI instructions (leaving only `MRET`, `SRET`, `CSRReg`, `CSRImm`; 386 total).
-/

import CheriProofs.Auto.NonCapAuto
import CheriProofs.Auto.Monotonicity
import CheriProofs.Memory.MemorySafety

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open NonCapAuto

/-! ### 1. Automatic Fast-Path Non-Capability Proofs (336 Monadic Instructions + Non-YLEN CSRs) -/

derive_noncap read_CSR check_CSR

@[noncap_rule]
theorem noncap_write_CSR_non_ylen (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (hny : is_ylen_csr csr = false) (value : BitVec 64) :
    NonCapRel (write_CSR csr value) := by
  unfold write_CSR
  noncap_auto

theorem noncap_default_handle_csr_op_non_ylen (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (hny : is_ylen_csr csr = false) (rs1 rd : regidx)
    (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    NonCapRel (default_handle_csr_op csr rs1 rd is_imm op isW isR) := by
  unfold default_handle_csr_op
  noncap_auto

derive_noncap_execute

/-! ### 2. O(1) Full-ISA `execute` Dispatcher (`UnprivStepCtx`, `dispatch_execute_o1`) -/

/-- Hypotheses needed to dispatch all 34 capability-modifying unprivileged CHERI
    instructions against a register invariant `U : UnprivCapInv` (instantiated for
    both `FullWellFormed` in `NoMalformedTag` and `FullUnprivInv Auth s0` in
    `CapMonotonicity`). -/
structure UnprivStepCtx (U : UnprivCapInv) : Prop where
  memInv : UnprivMemInv U
  clearG : ClosedUnderClearGlobal U
  bounds : BoundsNarrowingClosed U
  unsealOk : ∀ c, U.cap c → U.cap (unsealCap c)

-- 1-line compressed CHERI wrapper theorems matching `execute_C_*` head constants directly
theorem execute_C_LYSP_inv (U : UnprivCapInv) (M : UnprivMemInv U) (hclearG : ClosedUnderClearGlobal U)
    (rd : regidx) (uimm : BitVec 10) :
    PreservesInv U.inv (execute_C_LYSP rd uimm) := execute_LoadCapImm_inv U M hclearG rd sp _
theorem execute_C_LY_inv (U : UnprivCapInv) (M : UnprivMemInv U) (hclearG : ClosedUnderClearGlobal U)
    (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv U.inv (execute_C_LY rdc rsc1 uimm) := execute_LoadCapImm_inv U M hclearG _ _ _
theorem execute_C_SYSP_inv (U : UnprivCapInv) (M : UnprivMemInv U) (rs2 : regidx) (uimm : BitVec 10) :
    PreservesInv U.inv (execute_C_SYSP rs2 uimm) := execute_StoreCapImm_inv U M rs2 sp _
theorem execute_C_SY_inv (U : UnprivCapInv) (M : UnprivMemInv U) (rsc2 rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv U.inv (execute_C_SY rsc2 rsc1 uimm) := execute_StoreCapImm_inv U M _ _ _
theorem execute_C_YMV_inv (U : UnprivCapInv) (rd rs2 : regidx) :
    PreservesInv U.inv (execute_C_YMV rd rs2) := execute_YMV_inv U rd rs2
theorem execute_C_ADDI4SPN_capmode_inv (U : UnprivCapInv) (rdc : cregidx) (nzuimm : BitVec 10) :
    PreservesInv U.inv (execute_C_ADDI4SPN_capmode rdc nzuimm) := execute_YADDI_inv U _ sp _
theorem execute_C_ADDI16SP_capmode_inv (U : UnprivCapInv) (nzimm : BitVec 10) :
    PreservesInv U.inv (execute_C_ADDI16SP_capmode nzimm) := execute_YADDI_inv U sp sp _
theorem execute_C_JAL_capmode_inv (U : UnprivCapInv) (imm : BitVec 12) :
    PreservesInv U.inv (execute_C_JAL_capmode imm) := execute_JAL_capmode_inv U _ ra
theorem execute_C_JR_capmode_inv (U : UnprivCapInv) (hunseal : ∀ c, U.cap c → U.cap (unsealCap c))
    (rs1 : regidx) : PreservesInv U.inv (execute_C_JR_capmode rs1) :=
  execute_JALR_capmode_inv U hunseal _ rs1 zreg
theorem execute_C_JALR_capmode_inv (U : UnprivCapInv) (hunseal : ∀ c, U.cap c → U.cap (unsealCap c))
    (rs1 : regidx) : PreservesInv U.inv (execute_C_JALR_capmode rs1) :=
  execute_JALR_capmode_inv U hunseal _ rs1 ra

section ExecuteDispatch

open Lean Meta Elab Tactic

/-- The 4 privileged instructions handled outside the unprivileged O(1) dispatcher
    (`MRET`, `SRET`, `CSRReg`, `CSRImm`). -/
def isPrivInstr : instruction → Bool
  | .Make_instruction_M (.MRET _) => true
  | .Make_instruction_S (.SRET _) => true
  | .Make_instruction_C (.CSRReg _) => true
  | .Make_instruction_C (.CSRImm _) => true
  | _ => false

/-- Extra hypothesis shape required by a per-instruction lemma in the O(1) dispatch tables. -/
inductive DispatchArgKind
  | capOnly
  | memInv
  | loadInv
  | clearG
  | bounds
  | unseal
  deriving BEq

/-- O(1) lookup table for all 34 capability-modifying unprivileged CHERI instructions:
    maps `execute_<OP>` to `(thmName, argKind)`. -/
private def cheriUnprivTable : Std.HashMap Name (Name × DispatchArgKind) :=
  Std.HashMap.ofList [
    (``LeanRV64D.Functions.execute_LoadCapImm, (``execute_LoadCapImm_inv, .loadInv)),
    (``LeanRV64D.Functions.execute_LoadResCap, (``execute_LoadResCap_inv, .loadInv)),
    (``LeanRV64D.Functions.execute_StoreCapImm, (``execute_StoreCapImm_inv, .memInv)),
    (``LeanRV64D.Functions.execute_StoreCondCap, (``execute_StoreCondCap_inv, .memInv)),
    (``LeanRV64D.Functions.execute_AMOSwapCap, (``execute_AMOSwapCap_inv, .loadInv)),
    (``LeanRV64D.Functions.execute_C_LYSP, (``execute_C_LYSP_inv, .loadInv)),
    (``LeanRV64D.Functions.execute_C_LY, (``execute_C_LY_inv, .loadInv)),
    (``LeanRV64D.Functions.execute_C_SYSP, (``execute_C_SYSP_inv, .memInv)),
    (``LeanRV64D.Functions.execute_C_SY, (``execute_C_SY_inv, .memInv)),
    (``LeanRV64D.Functions.execute_YHIW, (``execute_YHIW_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YMV, (``execute_YMV_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_C_YMV, (``execute_C_YMV_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YADDRW, (``execute_YADDRW_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YADDI, (``execute_YADDI_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_C_ADDI4SPN_capmode, (``execute_C_ADDI4SPN_capmode_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_C_ADDI16SP_capmode, (``execute_C_ADDI16SP_capmode_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YADD, (``execute_YADD_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_ZBA_Y_RTYPE, (``execute_ZBA_Y_RTYPE_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_ZBA_Y_RTYPEUW, (``execute_ZBA_Y_RTYPEUW_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YSEALE, (``execute_YSEALE_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YBLD, (``execute_YBLD_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YUNSEALS, (``execute_YUNSEALS_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YMODEW, (``execute_YMODEW_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YMODESW, (``execute_YMODESW_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_YPERMC, (``execute_YPERMC_inv, .clearG)),
    (``LeanRV64D.Functions.execute_YBNDSWI, (``execute_YBNDSWI_inv, .bounds)),
    (``LeanRV64D.Functions.execute_YBNDSW, (``execute_YBNDSW_inv, .bounds)),
    (``LeanRV64D.Functions.execute_YBNDSRW, (``execute_YBNDSRW_inv, .bounds)),
    (``LeanRV64D.Functions.execute_AUIPC_capmode, (``execute_AUIPC_capmode_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_JAL_capmode, (``execute_JAL_capmode_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_C_JAL_capmode, (``execute_C_JAL_capmode_inv, .capOnly)),
    (``LeanRV64D.Functions.execute_JALR_capmode, (``execute_JALR_capmode_inv, .unseal)),
    (``LeanRV64D.Functions.execute_C_JR_capmode, (``execute_C_JR_capmode_inv, .unseal)),
    (``LeanRV64D.Functions.execute_C_JALR_capmode, (``execute_C_JALR_capmode_inv, .unseal))
  ]

/-- Hypotheses needed to dispatch all 31 non-sentry-jump capability-modifying
    unprivileged CHERI instructions (no `hUnsealClosed` unseal-closure assumption). -/
structure UnprivNoSentryCtx (U : UnprivCapInv)
    (VAddrOk PAddrOk : BitVec 64 → Prop := fun _ => True) : Prop where
  memInv : UnprivMemInv U VAddrOk PAddrOk
  clearG : ClosedUnderClearGlobal U
  bounds : BoundsNarrowingClosed U

/-- Hypotheses needed to dispatch all 25 strict capability-modifying unprivileged
    CHERI instructions (no `hUnsealClosed` and no `ClosedUnderClearGlobal` assumption). -/
structure UnprivStrictCtx (U : UnprivCapInv)
    (VAddrOk PAddrOk : BitVec 64 → Prop := fun _ => True) : Prop where
  memInv : UnprivMemInv U VAddrOk PAddrOk
  bounds : BoundsNarrowingClosed U

structure UnprivNoStoreCtx (U : UnprivCapInv) : Prop where
  clearG : ClosedUnderClearGlobal U
  bounds : BoundsNarrowingClosed U
  unsealOk : ∀ c, U.cap c → U.cap (unsealCap c)

/-- O(1) per-branch dispatcher for `PreservesInv FullWellFormed (execute ...)`,
    `PreservesInv (FullUnprivInv Auth s0) (execute ...)`,
    `PreservesInv (FullUnprivInvOn Region Auth s0) (execute ...)`,
    and custom state invariants via `ncLiftTerm`. Dispatches pure-return,
    `nonCapExt`, and unprivileged CHERI instructions in O(1) with zero backtracking. -/
private def dispatchExecuteImpl (uTerm ctxTerm : Syntax) (skipSentry : Bool)
    (ncLiftTerm : Option Syntax := none) (skipZylgClearG : Bool := false)
    (skipCapStore : Bool := false) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let tFn := target.getAppFn
    let tArgs := target.getAppArgs
    if !tFn.isConstOf ``PreservesInv || tArgs.size < 4 then
      return
    let invExpr := tArgs[0]!.consumeMData
    let retTy := tArgs[1]!
    let mExpr := tArgs[2]!.consumeMData
    let postExpr := tArgs[3]!
    let mFn := mExpr.getAppFn
    let mArgs := mExpr.getAppArgs
    if mFn.isConstOf ``Pure.pure || mFn.isConstOf ``EStateM.pure then
      let valExpr := mArgs[mArgs.size - 1]!
      let prf ← mkAppOptM ``PreservesInv.pure #[some invExpr, some retTy, some valExpr, some postExpr, some (mkConst ``True.intro)]
      goal.assign prf
      return
    let some c := mFn.constName? | return
    let env ← getEnv
    if let some thmName := (nonCapExt.getState env)[c]? then
      let (htag, hplat) ← findContextHypotheses
      let ncPrf ← mkAppM thmName (#[htag, hplat] ++ mArgs)
      if let some liftSyntax := ncLiftTerm then
        let prf ← mkAppM liftSyntax.getId #[ncPrf, invExpr.getAppArgs[0]!]
        goal.assign prf
        return
      if invExpr.isConstOf ``FullWellFormed then
        let prf ← mkAppM ``NonCapRel.toPreservesFullWF #[ncPrf]
        goal.assign prf
        return
      else if invExpr.getAppFn.isConstOf ``FullUnprivInv && invExpr.getAppArgs.size == 2 then
        let authExpr := invExpr.getAppArgs[0]!
        let s0Expr := invExpr.getAppArgs[1]!
        let prf ← mkAppM ``NonCapRel.toPreservesFullUnpriv #[ncPrf, authExpr, s0Expr]
        goal.assign prf
        return
      else if invExpr.getAppFn.isConstOf ``FullUnprivInvOn && invExpr.getAppArgs.size == 3 then
        let regExpr := invExpr.getAppArgs[0]!
        let authExpr := invExpr.getAppArgs[1]!
        let s0Expr := invExpr.getAppArgs[2]!
        let prf ← mkAppM ``NonCapRel.toPreservesFullUnprivOn #[ncPrf, regExpr, authExpr, s0Expr]
        goal.assign prf
        return
    if let some (thmName, kind) := cheriUnprivTable[c]? then
      if skipSentry && kind == .unseal then
        return
      if skipZylgClearG && (kind == .loadInv || kind == .clearG) then
        return
      if skipCapStore && (kind == .memInv || kind == .loadInv) then
        return
      let isRegion := invExpr.getAppFn.isConstOf ``FullUnprivInvOn
      if skipSentry && isRegion && (kind == .memInv || kind == .loadInv) then
        return
      let uExpr ← Term.elabTerm uTerm none
      let ctxExpr ← Term.elabTerm ctxTerm none
      let leadArgs ← match kind with
        | .capOnly => pure #[uExpr]
        | .memInv =>
          let proj :=
            if skipZylgClearG then ``UnprivStrictCtx.memInv
            else if skipSentry then ``UnprivNoSentryCtx.memInv
            else ``UnprivStepCtx.memInv
          pure #[uExpr, ← mkAppM proj #[ctxExpr]]
        | .loadInv =>
          let projM := if skipSentry then ``UnprivNoSentryCtx.memInv else ``UnprivStepCtx.memInv
          let projG := if skipSentry then ``UnprivNoSentryCtx.clearG else ``UnprivStepCtx.clearG
          pure #[uExpr, ← mkAppM projM #[ctxExpr], ← mkAppM projG #[ctxExpr]]
        | .clearG =>
          if skipSentry && isRegion then
            return
          else
            let projG :=
              if skipCapStore then ``UnprivNoStoreCtx.clearG
              else if skipSentry then ``UnprivNoSentryCtx.clearG
              else ``UnprivStepCtx.clearG
            pure #[uExpr, ← mkAppM projG #[ctxExpr]]
        | .bounds =>
          if skipSentry && isRegion then
            pure #[uExpr, ctxExpr]
          else
            let proj :=
              if skipCapStore then ``UnprivNoStoreCtx.bounds
              else if skipZylgClearG then ``UnprivStrictCtx.bounds
              else if skipSentry then ``UnprivNoSentryCtx.bounds
              else ``UnprivStepCtx.bounds
            pure #[uExpr, ← mkAppM proj #[ctxExpr]]
        | .unseal =>
          let proj := if skipCapStore then ``UnprivNoStoreCtx.unsealOk else ``UnprivStepCtx.unsealOk
          pure #[uExpr, ← mkAppM proj #[ctxExpr]]
      let prf ← mkAppM thmName (leadArgs ++ mArgs)
      goal.assign prf
      return

elab "dispatch_execute_o1 " uTerm:term ", " ctxTerm:term : tactic =>
  dispatchExecuteImpl uTerm ctxTerm false

elab "dispatch_execute_o1_with " uTerm:term ", " ctxTerm:term ", " ncLiftTerm:term : tactic =>
  dispatchExecuteImpl uTerm ctxTerm false (some ncLiftTerm)

elab "dispatch_execute_no_sentry_o1 " uTerm:term ", " ctxTerm:term : tactic =>
  dispatchExecuteImpl uTerm ctxTerm true

elab "dispatch_execute_no_sentry_o1_with " uTerm:term ", " ctxTerm:term ", " ncLiftTerm:term : tactic =>
  dispatchExecuteImpl uTerm ctxTerm true (some ncLiftTerm)

elab "dispatch_execute_strict_o1 " uTerm:term ", " ctxTerm:term ", " ncLiftTerm:term : tactic =>
  dispatchExecuteImpl uTerm ctxTerm true (some ncLiftTerm) true

elab "dispatch_execute_no_capstore_o1_with " uTerm:term ", " ctxTerm:term ", " ncLiftTerm:term : tactic =>
  dispatchExecuteImpl uTerm ctxTerm false (some ncLiftTerm) false true

end ExecuteDispatch

end CheriProofs
