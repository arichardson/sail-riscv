/-
  Tests.TestAxiomsAndStatements
  =============================
  Lean trust-boundary audit across all headline theorems in `CheriProofs`.
  Runs `Lean.collectAxioms` on each headline theorem and rejects any dependency
  outside:
    - Lean's three standard kernel postulates (`propext`, `Classical.choice`, `Quot.sound`)
    - Lean's compiled `bv_decide` LRAT checker (`_native.bv_decide.ax_*`)
    - Non-`Prop` Sail external data stubs under `LeanRV64D.Functions.*`
      (explicitly rejecting `sys_pmp_count_ok`, `sys_pmp_grain_ok`, and any
      `Prop`-valued external declaration).
-/

import CheriProofs
import Lean

open Lean Elab Command Meta
open CheriProofs

namespace CheriProofs.Tests.AxiomsAndStatements

private def headlineTheorems : List Name := [
  ``execute_all_well_formed,
  ``cheri_no_tagged_malformed_or_reserved_without_mem_fault,
  ``execute_all_monotonicity,
  ``try_step_monotonicity,
  ``try_step_trace_monotonicity,
  ``try_step_full_wf,
  ``try_step_trace_full_wf,
  ``execute_trap_pc_eq_PC,
  ``execute_not_xret_trap,
  ``cheri_jalr_sentry_discipline,
  ``try_step_sealed_discipline,
  ``try_step_no_zylg_sealed_discipline,
  ``execute_all_preserves_ramGlobalOn,
  ``execute_all_non_priv_non_cap_non_sfence_regionCtrlRel,
  ``fetch_preserves_userSandboxInv,
  ``execute_user_non_sentry_preserves,
  ``user_sandbox_isolation_trace,
  ``user_sandbox_bare_trace,
  ``user_sandbox_local_non_leakage,
  ``supervisor_sandbox_isolation_trace,
  ``supervisor_sandbox_bare_trace,
  ``int_ptr_user_execute_preserves,
  ``int_ptr_user_sandbox_trace,
  ``int_ptr_user_wx_sandbox_trace,
  ``ext_data_get_addr_int_ptr_mode,
  ``execute_YMODESW_exact,
  ``fetch_nonInterf,
  ``execute_all_nonInterf,
  ``user_sandbox_confidentiality_trace,
  ``user_sandbox_bare_confidentiality,
  ``two_comp_step_isolation,
  ``two_comp_step_confidentiality,
  ``two_comp_call_return_roundtrip,
  ``two_comp_mutual_integrity_trace,
  ``two_comp_phase_confidentiality,
  ``regClearingSwitch_satisfies_contract,
  ``detRegClearingSwitch_lowEq,
  ``ext_reset_cheri_establishes_wf,
  ``ext_reset_cheri_regs_bounded_by_root,
  ``cre_false_baseline_rv64_compatible
]

private def allowedStd : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

private def isBvDecidePostulate (env : Environment) (n : Name) : Bool :=
  match n, env.find? n with
  | .str (.str (.str _ "_native") "bv_decide") s, some (.axiomInfo ai) =>
    s.startsWith "ax_" && (s.drop 3).all (fun c => c.isDigit || c == '_') &&
    match ai.type.eq? with
    | some (ty, lhs, rhs) =>
      ty.isConstOf ``Bool &&
      lhs.isAppOfArity `Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
      rhs.isConstOf ``Bool.true
    | none => false
  | _, _ => false

private def isAllowedSailDataStub (env : Environment) (n : Name) : CoreM Bool := do
  if n == `LeanRV64D.Functions.sys_pmp_count_ok || n == `LeanRV64D.Functions.sys_pmp_grain_ok then
    return false
  match env.getModuleIdxFor? n, env.find? n with
  | some idx, some ci =>
    let modName := env.header.moduleNames[idx.toNat]!
    if !modName.toString.startsWith "LeanRV64D" then return false
    let isProp ← (Meta.isProp ci.type).run'
    return !isProp
  | _, _ => return false

run_cmd do
  let env ← getEnv
  for thm in headlineTheorems do
    let some _ := env.find? thm
      | throwError "Missing headline theorem `{thm}`"
    let deps ← liftCoreM (Lean.collectAxioms thm)
    for dep in deps do
      if allowedStd.contains dep || isBvDecidePostulate env dep then
        continue
      let ok ← liftCoreM (isAllowedSailDataStub env dep)
      if !ok then
        throwError "Unexpected trust-boundary dependency `{dep}` in `{thm}`"

end CheriProofs.Tests.AxiomsAndStatements
