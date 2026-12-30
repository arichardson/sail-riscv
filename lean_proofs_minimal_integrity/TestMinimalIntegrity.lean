/-
  TestMinimalIntegrity
  ====================
  Verifies all core CHERI security invariants against the RV64D model built
  with `extensions.Y.minimal_integrity_checks = true`
  (`config/rv64d_minimal_integrity.json`), and witnesses the exact behavioral
  differences when reliability-only malformed-tag checks are omitted:
    1. `sys_cheri_minimal_integrity_checks = true`.
    2. Headline theorems from `NoMalformedTag`, `CapMonotonicity`,
       `StepAndDecode`, `SealedCaps`, and `Sandboxing` instantiate unchanged.
    3. `YSEALE` and `YMODEW` preserve the tag of a pre-existing malformed
       input capability (witnessing `¬ DestCapWF` in minimal mode).
    4. `YADDRW` clears the tag on malformed bounds while preserving the tag on
       non-zero reserved bits.
    5. `YBLD` and `YSS` still reject capabilities with non-zero reserved bits.
-/

import Lean
import CheriProofs

namespace CheriProofs.Tests.MinimalIntegrity

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

/-- Confirms this test suite runs against the `minimal_integrity_checks = true` model. -/
theorem minimal_integrity_enabled : sys_cheri_minimal_integrity_checks = true := rfl

/-! ### 1. Core Security Invariants Hold Under `minimal_integrity_checks = true` -/

example :
    TagRamContract → PlatformExterns →
    ∀ (trace : List CheriSystemOp) (s0 s' : State),
      FullWellFormed s0 →
      (execSystemTrace trace).run s0 = .ok () s' →
      RegPredInv (RegCapProp CapFieldsValid CapFieldsValid) s' ∧
      (∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
        Sail.BitVec.extractLsb addr 3 0 = 0#4 →
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' →
        (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' →
        let c := bitsToCap true v
        c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 ∧
        permsMalformed c = false ∧ boundsMalformed c = false ∧
        (sys_cheri_zylg = false → c.g = 0#1)) :=
  cheri_no_tagged_malformed_or_reserved_without_mem_fault

example :
    ∀ (Auth : AuthoritySet), TagRamContract → PlatformExterns →
      (∀ c, Auth.holds c → Auth.holds (unsealCap c)) →
      ∀ (instr : instruction),
        PreservesInv (FullCapStateInv Auth) (execute instr) :=
  execute_all_monotonicity

example :
    ∀ (Auth : AuthoritySet), TagRamContract → PlatformExterns →
      (∀ c, Auth.holds c → Auth.holds (unsealCap c)) →
      ∀ (instr : instruction) (s s1 s2 : State) (res : ExecutionResult),
        FullCapStateInv Auth s →
        (execute instr).run s = .ok res s1 →
        (tick_pc ()).run s1 = .ok () s2 →
        FullCapStateInv Auth s2 :=
  execute_and_tick_pc_monotonicity

example :
    ∀ (Auth : AuthoritySet), TagRamContract → PlatformExterns →
      ∀ (instr : instruction) (s s1 s2 : State) (res : ExecutionResult),
        FullCapStateInv Auth s →
        (execute instr).run s = .ok res s1 →
        (tick_pc ()).run s1 = .ok () s2 →
        FullCapStateInvOrPccSentry Auth.holds s2 :=
  execute_and_tick_pc_sealed_discipline

example :
    ∀ {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet}
      {ctx : SandboxCtx R vc Auth}
      {calleeRel trapRel : State → State → Prop},
      UserSentryCalleeContract vc Auth calleeRel →
      UserTrapHandlerContract vc Auth trapRel →
      ∀ {s0 s s' : State},
        UserSandboxInv Auth vc s0 s →
        UserSandboxTrace vc Auth ctx calleeRel trapRel s s' →
        UserSandboxInv Auth vc s0 s' := by
  intro R vc Auth ctx calleeRel trapRel hcallee htrap s0 s s' hinit htrace
  exact user_sandbox_isolation_trace hcallee htrap hinit htrace

/-! ### 2. Behavioral Witnesses for `minimal_integrity_checks = true` -/

private def badReservedCap : Capability := { root_cap with reserved_0 := 1#15 }
private def badBoundsCap : Capability := { root_cap with B := BitVec.allOnes 14 }

private def mkRegState (r : Register) (v : RegisterType r) : State :=
  { (default : State) with regs := (default : State).regs.insert r v }

private theorem rY_bits_x1_of_get {s : State} {v : Capability}
    (h : s.regs.get? Register.x1 = some v) : (rY_bits (regidx.Regidx 1#5)).run s = .ok v s := by
  unfold rY_bits rY rX_full; exact readReg_eval h

private theorem rY_bits_x2_of_get {s : State} {v : Capability}
    (h : s.regs.get? Register.x2 = some v) : (rY_bits (regidx.Regidx 2#5)).run s = .ok v s := by
  unfold rY_bits rY rX_full; exact readReg_eval h

private theorem rY_bits_x3_of_get {s : State} {v : Capability}
    (h : s.regs.get? Register.x3 = some v) : (rY_bits (regidx.Regidx 3#5)).run s = .ok v s := by
  unfold rY_bits rY rX_full; exact readReg_eval h

/-- With `minimal_integrity_checks = true`, `YSEALE` preserves the tag of an
    unsealed capability with non-zero reserved bits. -/
theorem yseale_preserves_malformed_tag_in_minimal_mode :
    ∃ s s' v,
      (execute_YSEALE (regidx.Regidx 2#5) (regidx.Regidx 1#5)).run s = .ok RETIRE_SUCCESS s' ∧
      (rY_bits (regidx.Regidx 2#5)).run s' = .ok v s' ∧
      v.tag = true ∧ capIsMalformed v = true := by
  let s0 := mkRegState Register.x1 badReservedCap
  let resCap := sealCap badReservedCap
  let s1 := { s0 with regs := s0.regs.insert Register.x2 resCap }
  refine ⟨s0, s1, resCap, ?_, rY_bits_x2_of_get Std.ExtDHashMap.get?_insert_self, rfl, by decide⟩
  unfold execute_YSEALE
  rw [esm_bind_ok (rY_bits_x1_of_get Std.ExtDHashMap.get?_insert_self)]
  simp only [minimal_integrity_enabled, Functions.not, Bool.not_true, Bool.false_and,
             Bool.or_false, clearTagIf, capIsSealed, show badReservedCap.sealed = false from rfl]
  rfl

/-- With `minimal_integrity_checks = true`, `YMODEW` preserves the tag of an
    unsealed capability with non-zero reserved bits. -/
theorem ymodew_preserves_malformed_tag_in_minimal_mode :
    ∃ s s' v,
      (execute_YMODEW (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s = .ok RETIRE_SUCCESS s' ∧
      (rY_bits (regidx.Regidx 2#5)).run s' = .ok v s' ∧
      v.tag = true ∧ capIsMalformed v = true := by
  let s0 := mkRegState Register.x1 badReservedCap
  let s1 := { s0 with regs := s0.regs.insert Register.x2 badReservedCap }
  refine ⟨s0, s1, badReservedCap, ?_, rY_bits_x2_of_get Std.ExtDHashMap.get?_insert_self, rfl, by decide⟩
  unfold execute_YMODEW
  rw [esm_bind_ok (rY_bits_x1_of_get Std.ExtDHashMap.get?_insert_self)]
  have hrx0 : (rX_bits (regidx.Regidx 0#5)).run s0 = .ok 0#64 s0 := rfl
  simp only [minimal_integrity_enabled, Functions.not, Bool.not_true, Bool.false_and,
             Bool.or_false, clearTagIf, capIsSealed, show badReservedCap.sealed = false from rfl]
  rw [esm_bind_ok hrx0]
  simp only [pure_bind]
  rfl

/-- With `minimal_integrity_checks = true`, `YADDRW` clears the tag on malformed
    bounds (`badBoundsCap`) while preserving the tag on non-zero reserved bits
    (`badReservedCap`). -/
theorem yaddrw_checks_bounds_only_in_minimal_mode :
    (∀ (s : State) (c' : Capability) (s' : State),
      (setCapAddrChecked badBoundsCap 0#64 false).run s = .ok c' s' → c'.tag = false) ∧
    (∃ s c' s',
      (setCapAddrChecked badReservedCap 0#64 false).run s = .ok c' s' ∧
      c'.tag = true ∧ c'.reserved_0 = 1#15) := by
  constructor
  · intro s c' s' hrun
    have hbm := (pureSail_setCapAddrChecked_bounds_ok badBoundsCap 0#64 false s c' s' hrun).2.1
    cases ht : c'.tag with
    | false => rfl
    | true =>
      have hbd := hbm ht
      have hbad : boundsMalformed c' = true := by
        unfold setCapAddrChecked at hrun
        sail_step hrun => pr, sp, hpr
        obtain ⟨_, ⟨hnew, _⟩, _⟩ := pureSail_setCapAddr badBoundsCap 0#64 s pr sp hpr
        obtain ⟨heq, _⟩ := pure_ok_iff.mp hrun
        have hbm_eq : boundsMalformed c' = boundsMalformed badBoundsCap := by
          rw [← heq]; unfold clearTagIf boundsMalformed; rw [hnew]
        rw [hbm_eq]; decide
      rw [hbad] at hbd; cases hbd
  · refine ⟨default, badReservedCap, default, ?_, rfl, rfl⟩
    unfold setCapAddrChecked setCapAddr
    simp only [show ({ badReservedCap with address := 0#64 } : Capability) = badReservedCap from rfl,
               minimal_integrity_enabled, capBoundsCheckMalformed,
               show boundsMalformed badReservedCap = false from by decide,
               show capIsSealed badReservedCap = false from rfl,
               clearTagIf, Functions.not]
    rfl

/-- Even with `minimal_integrity_checks = true`, `YBLD` and `YSS` still check
    reserved bits and reject `badReservedCap`. -/
theorem ybld_and_yss_still_reject_bad_reserved :
    let s0 : State := { (default : State) with
      regs := ((default : State).regs.insert Register.x1 root_cap).insert Register.x2 badReservedCap }
    (∀ s', (execute_YBLD (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s0 =
      .ok RETIRE_SUCCESS s' →
      ∃ v, (rY_bits (regidx.Regidx 3#5)).run s' = .ok v s' ∧ v.tag = false) ∧
    (∀ s', (execute_YSS (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s0 =
      .ok RETIRE_SUCCESS s' →
      ∃ v, (rX_bits (regidx.Regidx 3#5)).run s' = .ok v s' ∧ v = 0#64) := by
  intro s0
  have hr1 : (rY_bits (regidx.Regidx 1#5)).run s0 = .ok root_cap s0 :=
    rY_bits_x1_of_get (by
      change (((default : State).regs.insert Register.x1 root_cap).insert Register.x2 badReservedCap).get? Register.x1 = some root_cap
      rw [Std.ExtDHashMap.get?_insert]
      simp only [show (Register.x2 == Register.x1) = false from rfl, Bool.false_eq_true, ↓reduceDIte]
      exact Std.ExtDHashMap.get?_insert_self)
  have hr2 : (rY_bits (regidx.Regidx 2#5)).run s0 = .ok badReservedCap s0 :=
    rY_bits_x2_of_get (by simp [s0])
  have hsub_false : ∀ b s1, (capIsSubset badReservedCap root_cap).run s0 = .ok b s1 → b = false ∧ s1 = s0 := by
    intro b s1 hsub
    obtain ⟨hs1, hprop, _⟩ := pureSail_capIsSubset badReservedCap root_cap s0 b s1 hsub
    refine ⟨?_, hs1⟩
    cases b with
    | false => rfl
    | true =>
      have hm := (hprop rfl).1
      have hbad : capIsMalformed badReservedCap = true := by decide
      rw [hbad] at hm; cases hm
  constructor
  · intro s' hrun
    unfold execute_YBLD at hrun
    rw [esm_bind_ok hr1, esm_bind_ok hr2] at hrun
    simp only [andM, pure_bind, toBool, show root_cap.tag = true from rfl,
               show capIsSealed root_cap = false from rfl, Functions.not, Bool.not_false] at hrun
    sail_step hrun => b, s1, hsub
    obtain ⟨rfl, rfl⟩ := hsub_false b s1 hsub
    sail_step hrun => _, s2, hw
    obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
    have hget : s2.regs.get? Register.x3 = some { badReservedCap with tag := false } := by
      unfold wY_bits wY wX_full at hw
      rw [writeReg_ok_elim hw]
      exact Std.ExtDHashMap.get?_insert_self
    exact ⟨{ badReservedCap with tag := false }, rY_bits_x3_of_get hget, rfl⟩
  · intro s' hrun
    unfold execute_YSS at hrun
    rw [esm_bind_ok hr1, esm_bind_ok hr2] at hrun
    simp only [andM, pure_bind, toBool, show root_cap.tag = true from rfl,
               show badReservedCap.tag = true from rfl, beq_self_eq_true] at hrun
    sail_step hrun => b, s1, hsub
    obtain ⟨rfl, rfl⟩ := hsub_false b s1 hsub
    sail_step hrun => _, s2, hw
    obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
    have hget : s2.regs.get? Register.x3 = some null_cap := by
      unfold wX_bits wX wX_full at hw
      sail_step hw => _, s3, hwr
      rw [(preservesRegs_xreg_write_callback _ _ _ _ _ hw).1]
      rw [writeReg_ok_elim hwr]
      exact Std.ExtDHashMap.get?_insert_self
    refine ⟨0#64, ?_, rfl⟩
    unfold rX_bits rX rX_full
    exact (esm_bind_ok (readReg_eval hget)).trans rfl

/-- Regression test: `is_root` rejects non-zero reserved bits even under
    `minimal_integrity_checks = true`. -/
theorem is_root_rejects_bad_reserved_in_minimal_mode (s : State) :
    (is_root badReservedCap).run s = .ok false s := by
  have hcb : (capBoundsInfinite badReservedCap).run s = .ok true s := by
    unfold capBoundsInfinite getCapBounds
    have hbb : (getCapBoundsBits badReservedCap).run s = .ok (some (0#64, (1#65 <<< 64))) s := by
      unfold getCapBoundsBits
      have hbm : capBoundsCheckMalformed badReservedCap = false := by decide
      rw [hbm]
      rfl
    simp only [bind_assoc]
    rw [esm_bind_ok hbb]
    rfl
  unfold is_root
  have ht : badReservedCap.tag = true := rfl
  have hs : badReservedCap.sealed = false := rfl
  have hr : capReservedValid badReservedCap = false := by decide
  rw [ht, hs, hr]
  simp only [_root_.andM, pure_bind, toBool, Functions.not, Bool.not_false, Bool.false_and, Bool.and_false]
  rw [esm_bind_ok hcb]
  rfl

-- Trust-boundary audit for all minimal-integrity theorems and witnesses.
private def isBvDecideAxiom (env : Lean.Environment) (n : Lean.Name) : Bool :=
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

run_cmd do
  let env ← Lean.getEnv
  let thms := [
    ``minimal_integrity_enabled,
    ``yseale_preserves_malformed_tag_in_minimal_mode,
    ``ymodew_preserves_malformed_tag_in_minimal_mode,
    ``yaddrw_checks_bounds_only_in_minimal_mode,
    ``ybld_and_yss_still_reject_bad_reserved,
    ``is_root_rejects_bad_reserved_in_minimal_mode,
    ``cheri_no_tagged_malformed_or_reserved_without_mem_fault,
    ``execute_all_monotonicity,
    ``execute_and_tick_pc_monotonicity,
    ``execute_and_tick_pc_sealed_discipline,
    ``user_sandbox_isolation_trace
  ]
  for thm in thms do
    let deps ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms thm)
    for dep in deps do
      if dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound || isBvDecideAxiom env dep then
        continue
      match env.getModuleIdxFor? dep, env.find? dep with
      | some idx, some ci =>
        let modName := env.header.moduleNames[idx.toNat]!
        if modName.toString.startsWith "LeanRV64D" then
          let prop? ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.MetaM.run' <| Lean.Meta.isProp ci.type
          if !prop? then continue
        throwError "Unexpected trust-boundary dependency `{dep}` (from {modName}) in `{thm}`"
      | _, _ =>
        throwError "Unexpected trust-boundary dependency `{dep}` in `{thm}`"

end CheriProofs.Tests.MinimalIntegrity
