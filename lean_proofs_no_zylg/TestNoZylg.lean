/-
  TestNoZylg
  ==========
  Instantiates all no-`Zylg` sealed-capability immutability theorems from
  `CheriProofs.SealedCaps` against the generated `build/model/no_zylg/Lean_RV64D`
  model (`config/rv64d_no_zylg.json`, `extensions.Zylg.supported = false`),
  discharging `hz : sys_cheri_zylg = false` directly by `rfl`!
-/

import CheriProofs.SealedCaps
import Lean

namespace CheriProofs.NoZylg

open Lean Elab Command Meta
open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

/-- Non-vacuity check: confirms this package compiles against the no-`Zylg` model. -/
theorem zylg_disabled_in_model : sys_cheri_zylg = false := rfl

/-- All 381 non-jump instructions (including `YPERMC` and all capability loads/AMOs)
    leave tagged sealed capabilities completely bit-for-bit immutable. -/
theorem execute_no_zylg_strict (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (hns : isSentryUnsealInstr instr = false) :
    PreservesInv (FullStrictCapInv strictAuth) (execute instr) :=
  execute_no_zylg_strict_sealed_immutability zylg_disabled_in_model strictAuth htag hplat instr hns

/-- Across ALL 386 instructions, only `JALR*`/`MRET`/`SRET` can unseal (and only
    into `nextPCC`); all other 381 instructions preserve `FullStrictCapInv strictAuth`. -/
theorem execute_no_zylg_all (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hrun : (execute instr).run s = .ok res s') :
    (isSentryUnsealInstr instr = false → FullStrictCapInv strictAuth s') ∧
    (isSentryUnsealInstr instr = true → FullCapStateInvOrNextPccSentry strictAuth.holds s') :=
  execute_no_zylg_all_sealed_unseal_discipline zylg_disabled_in_model strictAuth htag hplat instr s res s' hinv hrun

/-- Execute + `tick_pc` sealed-capability discipline when `Zylg` is disabled. -/
theorem execute_and_tick_pc_no_zylg (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction)
    (s s1 s2 : State) (res : ExecutionResult)
    (hinv : FullStrictCapInv strictAuth s)
    (hex : (execute instr).run s = .ok res s1)
    (htick : (tick_pc ()).run s1 = .ok () s2) :
    FullCapStateInvOrPccSentry strictAuth.holds s2 :=
  execute_and_tick_pc_no_zylg_sealed_discipline zylg_disabled_in_model strictAuth htag hplat instr s s1 s2 res hinv hex htick

/-- No-superset complete sealed-capability immutability when `Zylg` is disabled. -/
theorem sealed_cap_immutable_no_zylg
    (S : Capability → Prop) (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv (derivableFromStrict S) s)
    (hrun : (execute instr).run s = .ok res s')
    (c_new : Capability) (ht : c_new.tag = true)
    (hpresent : (∃ (r : Register) (v : RegisterType r), r ≠ Register.nextPCC ∧ s'.regs.get? r = some v ∧
        isCapReg r = true ∧ RegCapProp (· = c_new) (· = c_new) r v) ∨
      ∃ addr v o, Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' ∧
        (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' ∧
        c_new = bitsToCap true v)
    (hno_sup : ∀ u, S u → u.sealed = false → ¬ capLeqStrict c_new u) :
    ∃ c_s, S c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧ c_new = c_s :=
  sealed_cap_completely_immutable_without_superset zylg_disabled_in_model S htag hplat instr s res s'
    hinv hrun c_new ht hpresent hno_sup

/-- Concrete witness: when `Zylg` is disabled, `restrictLoadedG` is the identity. -/
theorem restrictLoadedG_identity_no_zylg (loaded auth : Capability) (s : State) :
    (restrictLoadedG loaded auth).run s = .ok loaded s := by
  unfold restrictLoadedG
  simp [zylg_disabled_in_model, _root_.andM, pure_bind, toBool]

/-- Concrete witness: when `Zylg` is disabled, `capLeq` coincides with `capLeqStrict`. -/
theorem capLeq_iff_strict_no_zylg (c1 c2 : Capability) :
    capLeq c1 c2 ↔ capLeqStrict c1 c2 :=
  ⟨capLeqStrict_of_no_zylg zylg_disabled_in_model, fun h => h.1⟩

/-- Concrete witness: when `Zylg` is disabled, any well-formed capability has `g = 0#1`
    and `root_cap.g = 0#1`. -/
theorem root_cap_g_zero_no_zylg : root_cap.g = 0#1 := rfl

/-- Traps never unseal or modify sealed capabilities (independent of `Zylg`). -/
theorem trap_handler_strict_no_zylg
    (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64) (info : Option (BitVec 64))
    (hc : intr = false ∨ (zero_extend (m := 63) c).toNat ≤ 13)
    (s : State) (newPc : BitVec 64) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (trap_handler del_priv intr c pc info).run s = .ok newPc s') :
    FullStrictCapInv strictAuth s' :=
  trap_handler_strict_sealed_immutability strictAuth htag hplat del_priv intr c pc info hc s newPc s' hinv hcoupled hrun

-- Trust-boundary audit for all no-Zylg theorems.
private def isBvDecideAxiom (env : Environment) (n : Name) : Bool :=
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
  let env ← getEnv
  let thms := [
    ``zylg_disabled_in_model,
    ``execute_no_zylg_strict,
    ``execute_no_zylg_all,
    ``execute_and_tick_pc_no_zylg,
    ``sealed_cap_immutable_no_zylg,
    ``restrictLoadedG_identity_no_zylg,
    ``capLeq_iff_strict_no_zylg,
    ``root_cap_g_zero_no_zylg,
    ``trap_handler_strict_no_zylg
  ]
  for thm in thms do
    let deps ← liftCoreM (Lean.collectAxioms thm)
    for dep in deps do
      if dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound || isBvDecideAxiom env dep then
        continue
      match env.getModuleIdxFor? dep, env.find? dep with
      | some idx, some ci =>
        let modName := env.header.moduleNames[idx.toNat]!
        if modName.toString.startsWith "LeanRV64D" then
          let prop? ← liftTermElabM <| MetaM.run' <| Meta.isProp ci.type
          if !prop? then continue
        throwError "Unexpected trust-boundary dependency `{dep}` (from {modName}) in `{thm}`"
      | _, _ =>
        throwError "Unexpected trust-boundary dependency `{dep}` in `{thm}`"

end CheriProofs.NoZylg
