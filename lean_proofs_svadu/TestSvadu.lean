/-
  TestSvadu
  =========
  Instantiates Svadu (`memory.translation.dirty_update = true`) page-table
  integrity and PTE update theorems from `CheriProofs.SvaduIntegrity` and
  `CheriProofs.VmemAndPte` against `build/model/svadu/Lean_RV64D`
  (`config/rv64d_svadu.json`), discharging `hSvadu : plat_enable_dirty_update = true`
  directly by `rfl` so non-vacuity is verified on a real Svadu-enabled model.
-/

import CheriProofs.SvaduIntegrity
import CheriProofs.VmemAndPte
import Lean

namespace CheriProofs.Tests.Svadu

open Lean Elab Command Meta
open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

/-- Non-vacuity check: confirms this package compiles against the Svadu-enabled model. -/
theorem svadu_enabled_in_model : Functions.plat_enable_dirty_update = true := rfl

/-- Unconditional instantiation of `translateAddr_svadu_pt_integrity` with Svadu enabled. -/
theorem translateAddr_svadu_pt_integrity_enabled
    {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (s : State) (res : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s' : State)
    (hpt : PtTreeProtected SandboxPAddr s)
    (htlb : TlbPteProtected SandboxPAddr s)
    (hrun : (translateAddr vAddr ac).run s = .ok res s') :
    CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧
    (∀ a : BitVec 64, SandboxPAddr a → s'.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    (∀ ta : BitVec 64, (read_tag_bool ta).run s' = .ok true s' →
      (read_tag_bool ta).run s = .ok true s) ∧
    (∀ Auth, RamCapsBoundedOn SandboxPAddr Auth s → RamCapsBoundedOn SandboxPAddr Auth s') ∧
    TlbPteProtected SandboxPAddr s' ∧
    PtTreeProtected SandboxPAddr s' ∧
    (s'.mem = s.mem ∨
      ∃ (pte_size : Nat) (_ : pte_size = 4 ∨ pte_size = 8)
        (pa : physaddr) (oldPte newPte : BitVec (pte_size * 8)),
        PteOutside SandboxPAddr s pa pte_size ∧
        (bits_of_physaddr pa).toNat % pte_size = 0 ∧
        pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb oldPte 7 0)) = false ∧
        PteAdYdOnlyUpdateW pte_size oldPte newPte ∧
        (∀ a : Nat, ¬ InByteRange pa pte_size a → s'.mem[a]? = s.mem[a]?) ∧
        (∀ i : Fin pte_size,
          s'.mem[(bits_of_physaddr pa).toNat + i.val]? =
            some ((newPte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8))) :=
  translateAddr_svadu_pt_integrity svadu_enabled_in_model htag hplat vAddr ac s res s' hpt htlb hrun

/-- Unconditional instantiation of `update_pte_svadu_spec` with Svadu enabled. -/
theorem update_pte_svadu_spec_enabled (pteAddr : physaddr) (pte : BitVec 64)
    (ac : AccessType ext_access_type) (ptw : ext_ptw) (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms) :
    let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))
    let pte_new := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
    (isTaggedWrite ac = true → _get_Mstatus_YRGE ms = 1#1 → yd = 0#1 →
      (∀ b s', (write_pte pteAddr 8 pte_new).run s = .ok (.Ok b) s' →
        (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok (some pte_new), ptw) s') ∧
      (∀ e s', (write_pte pteAddr 8 pte_new).run s = .ok (.Err e) s' →
        (update_pte 8 pteAddr pte ac ptw).run s =
          .ok (.Err (.PTW_Access ()), { ptw with cheri_page_fault := some .CheriPage_St }) s')) ∧
    ((isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1) →
      (∀ pte1, (updated_pte_bits pte ac).run s = .ok (some pte1) s →
        (∀ b s', (write_pte pteAddr 8 pte1).run s = .ok (.Ok b) s' →
          (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok (some pte1), ptw) s') ∧
        (∀ e s', (write_pte pteAddr 8 pte1).run s = .ok (.Err e) s' →
          (update_pte 8 pteAddr pte ac ptw).run s =
            .ok (.Err (.PTW_Access ()), { ptw with cheri_page_fault := none }) s')) ∧
      ((updated_pte_bits pte ac).run s = .ok none s →
        (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok none, ptw) s)) :=
  update_pte_svadu_spec pteAddr pte ac ptw s ms hms svadu_enabled_in_model

/-- Unconditional instantiation of `translate_TLB_hit_svadu_yd0_updates_pte_and_tlb`
    with Svadu enabled. -/
theorem translate_TLB_hit_svadu_yd0_enabled
    (sv_width : Nat) (hsv : sv_width ≠ 32)
    (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (ptw : ext_ptw) (idx : Nat) (ent : TLB_Entry)
    (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (htw : isTaggedWrite ac = true)
    (hpbmt : _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) ≠ 0b11#2)
    (hrwxu : (pte_rwxu_permission_ok ac priv mxr do_sum (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))).run s = .ok true s)
    (hYW1 : _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 1#1)
    (hYD0 : _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 0#1) :
    let pte_new := ent.pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
    ∃ pbmt ptw1,
      ptw1.cheri_page_fault = none ∧
      (∀ b s1 s2,
        (write_pte ent.pteAddr 8 pte_new).run s = .ok (.Ok b) s1 →
        (write_TLB idx (tlb_set_pte (k_n := 8) ent pte_new)).run s1 = .ok () s2 →
        (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
          .ok (.Ok (tlb_get_ppn sv_width ent vpn, pbmt, ptw1)) s2) ∧
      (∀ e s1,
        (write_pte ent.pteAddr 8 pte_new).run s = .ok (.Err e) s1 →
        (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
          .ok (.Err (.PTW_Access (), { ptw1 with cheri_page_fault := some .CheriPage_St })) s1 ∧
        (translationException ac (.PTW_Access ()) { ptw1 with cheri_page_fault := some .CheriPage_St }).run s1 =
          .ok (.E_SAMO_Access_Fault ()) s1) :=
  translate_TLB_hit_svadu_yd0_updates_pte_and_tlb sv_width hsv asid vpn ac priv mxr do_sum
    ptw idx ent s ms hms hyrge1 htw hpbmt hrwxu hYW1 hYD0 svadu_enabled_in_model

/-- Concrete witness: with Svadu enabled and `YRGE = 1`, a tagged write on a leaf
    PTE with `A = D = YD = 0` computes `A = D = YD = 1`, satisfies `PteAdYdOnlyUpdate64`,
    and causes `update_pte` to write `pte_new` via `write_pte`. -/
theorem svadu_tagged_write_sets_ad_yd_witness (pteAddr : physaddr) (ptw : ext_ptw) :
    let pte : BitVec 64 := 0x000000000000040F#64
    let ms : BitVec 64 := 1#64 <<< 59
    let s : State := { (default : State) with regs := (default : State).regs.insert Register.mstatus ms }
    let pte_ad : BitVec 64 := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)
    let pte_new : BitVec 64 := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
    _get_Mstatus_YRGE ms = 1#1 ∧
    PteAdYdOnlyUpdate64 pte pte_new ∧
    (updated_pte_bits pte (AccessType.Write ext_access_type.Tagged)).run s = .ok (some pte_ad) s ∧
    (updated_cheri_pte_bits pte_ad (AccessType.Write ext_access_type.Tagged)).run s = .ok (some pte_new) s ∧
    (∀ b s', (write_pte pteAddr 8 pte_new).run s = .ok (.Ok b) s' →
      (update_pte 8 pteAddr pte (AccessType.Write ext_access_type.Tagged) ptw).run s =
        .ok (.Ok (some pte_new), ptw) s') := by
  dsimp only
  have hyrge : _get_Mstatus_YRGE (1#64 <<< 59) = 1#1 := by decide
  have hup := (update_pte_svadu_spec_enabled pteAddr 0x000000000000040F#64
    (AccessType.Write ext_access_type.Tagged) ptw
    { (default : State) with regs := (default : State).regs.insert Register.mstatus (1#64 <<< 59) }
    (1#64 <<< 59) (by simp [Std.ExtDHashMap.get?_insert_self])).1 rfl hyrge (by decide)
  refine ⟨hyrge, ⟨by decide, by decide⟩, ?_, ?_, hup.1⟩
  · unfold updated_pte_bits
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, Sail.BitVec.extractLsb]
    rfl
  · exact updated_cheri_pte_bits_preserves_other_bits _ _ _ (1#64 <<< 59)
      (by simp [Std.ExtDHashMap.get?_insert_self]) rfl hyrge (by decide)

-- Trust-boundary dependency audit for all Svadu theorems.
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
    ``svadu_enabled_in_model,
    ``translateAddr_svadu_pt_integrity_enabled,
    ``update_pte_svadu_spec_enabled,
    ``translate_TLB_hit_svadu_yd0_enabled,
    ``svadu_tagged_write_sets_ad_yd_witness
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

end CheriProofs.Tests.Svadu
