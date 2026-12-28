/-
  Tests.TestLoadStoreAndPte
  =========================
  Regression tests for capability load/store permissions (`C`, `LG`, `LM`),
  CHERI PTE `Y`/`YR`/`YW`/`YRG`/`YD` permissions, and BOTH Svade and Svadu
  PTE update behavior.

  Main theorems under test:
    - `CheriProofs.execute_LoadCapImm_no_C_no_tag`, `_no_LG`, `_no_LM`
      (`CheriProofs/CapLoadStorePermissions.lean`)
    - `CheriProofs.execute_StoreCapImm_no_C_no_tag`
      (`CheriProofs/CapLoadStorePermissions.lean`)
    - `CheriProofs.pte_permission_ok_YRGE0_spec`, `pte_permission_ok_YRGE1_spec`
      (`CheriProofs/CapLoadStorePermissions.lean`)
    - `CheriProofs.update_pte_svade_spec`, `update_pte_svadu_spec`,
      `translate_TLB_hit_svade_*`, `translate_TLB_hit_svadu_yd0_updates_pte_and_tlb`
      (`CheriProofs/VmemAndPte.lean`)
-/

import TestCommon
import CheriProofs.CapLoadStorePermissions
import CheriProofs.VmemAndPte

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.LoadStoreAndPte

-- Encoded RV64 `ap_p` bitmasks:
-- `0x00C#9` = data R + W, C = 0; `0x00A#9` = R + C, LG = 0, LM = 0.
private def capRWNoC : Capability := { root_cap with ap_p := 0x00C#9 }
private def capRCNoLGLM : Capability := { root_cap with ap_p := 0x00A#9 }

/-! ### 1. Bug Injections — `¬canC`, `¬canLG`, `¬canLM` on Capability Load/Store -/

/-- **Injected Bug (`store_cap_prep`)**: forgets to clear the tag of the stored
    capability when the authorizing capability lacks `C` permission. -/
def store_cap_prep_buggy_no_C_clear (rs2 : regidx) (auth_val : Capability) : SailM Capability := do
  legalizeStoredPermissions (← rY_bits rs2) auth_val

theorem buggy_store_cap_prep_no_C_clear_caught :
    ¬ (∀ (rs2 : regidx) (auth_val rs2_cap : Capability) (s s' : State),
        (canC auth_val).run s = .ok false s →
        (store_cap_prep_buggy_no_C_clear rs2 auth_val).run s = .ok rs2_cap s' → rs2_cap.tag = false) := by
  intro hspec
  let s0 := singleRegState Register.x1 root_cap
  have hrun : (store_cap_prep_buggy_no_C_clear (regidx.Regidx 1#5) capRWNoC).run s0 = .ok root_cap s0 := by
    change (EStateM.bind (rY_bits (regidx.Regidx 1#5)) (fun c => legalizeStoredPermissions c capRWNoC)) s0 = _
    simp only [EStateM.bind]; rw [rY_bits_x1_eval (singleRegState_get _ _)]; rfl
  cases hspec (regidx.Regidx 1#5) capRWNoC root_cap s0 s0 rfl hrun

/-- **Injected Bug (`legalizeLoadedPermissions`, missing `LG`)**: skips clearing
    `G` and `LG` when the authorizing capability lacks `LG`. -/
def legalizeLoadedPermissions_buggy_no_LG (loaded auth : Capability) : SailM Capability := do
  if loaded.tag && Functions.not (capIsSealed loaded) && Functions.not (← canLM auth) then
    let p ← getArchPermsLegalized loaded; setArchPerms loaded { p with W := false, LM := false }
  else pure loaded

theorem buggy_legalizeLoadedPermissions_no_LG_caught :
    ¬ (∀ (loaded auth : Capability) (s : State) (res : Capability) (s' : State),
        (canLG auth).run s = .ok false s → (legalizeLoadedPermissions_buggy_no_LG loaded auth).run s = .ok res s' →
        (loaded.tag = true → res.g = 0#1) ∧
        (loaded.tag = true → capIsSealed loaded = false → (canLG res).run s' = .ok false s')) := by
  intro hspec
  cases (hspec root_cap capRCNoLGLM default { root_cap with ap_p := 0b010111011#9 } default rfl rfl).1 rfl

/-- **Injected Bug (`legalizeLoadedPermissions`, missing `LM`)**: skips clearing
    `W`, `LM`, and `SL` when the authorizing capability lacks `LM`. -/
def legalizeLoadedPermissions_buggy_no_LM (loaded auth : Capability) : SailM Capability := do
  let loaded_cap ← restrictLoadedG loaded auth
  if loaded_cap.tag && Functions.not (capIsSealed loaded_cap) && Functions.not (← canLG auth) then
    let p ← getArchPermsLegalized loaded_cap; setArchPerms loaded_cap { p with LG := false }
  else pure loaded_cap

theorem buggy_legalizeLoadedPermissions_no_LM_caught :
    ¬ (∀ (loaded auth : Capability) (s : State) (res : Capability) (s' : State),
        (canLM auth).run s = .ok false s → (legalizeLoadedPermissions_buggy_no_LM loaded auth).run s = .ok res s' →
        loaded.tag = true → capIsSealed loaded = false →
          (canW res).run s' = .ok false s' ∧ (canLM res).run s' = .ok false s' ∧ (canSL res).run s' = .ok false s') := by
  intro hspec
  let expected : Capability := { root_cap with g := 0#1, ap_p := 0b101111111#9 }
  have ⟨hW, _, _⟩ := hspec root_cap capRCNoLGLM default expected default rfl rfl rfl rfl
  have hWtrue : (match (canW expected).run default with | .ok b _ => b | .error _ _ => false) = true := by decide
  rw [hW] at hWtrue; cases hWtrue

/-! ### 2. Bug Injections — CHERI PTE `Y=0`, `AMOSWAP.Y`, Svade & Svadu `update_pte` -/

/-- **Injected Bug (`pte_permission_ok`, `pte.Y = 0`)**: leaves
    `cap_load_behaviour = CapLoadOk` instead of `CapLoadClear` when `pte.Y = 0`. -/
def pte_permission_ok_buggy_y0_no_clear (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (pte_ext : Option (BitVec 10)) (ptw : ext_ptw) : SailM (Bool × ext_ptw) := do
  let (ok, ptw') ← pte_permission_ok ac priv mxr do_sum pte pte_ext ptw
  pure (ok, { ptw' with cap_load_behaviour := .CapLoadOk })

theorem buggy_pte_y0_no_cap_load_clear_caught :
    ¬ (∀ (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
          (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State),
        s.regs.get? Register.mstatus = some ms → _get_Mstatus_YRGE ms = 0#1 →
        _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) = 0#1 →
        (pte_permission_ok_buggy_y0_no_clear (.Read .Tagged) priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s' →
        ptw'.cap_load_behaviour = .CapLoadClear) := by
  intro hspec
  let s0 := singleRegState Register.mstatus 0#64
  have hms : s0.regs.get? Register.mstatus = some 0#64 := singleRegState_get Register.mstatus 0#64
  have hrun : (pte_permission_ok_buggy_y0_no_clear (.Read .Tagged) .User false false 0xFF#8 (some 0#10) init_ext_ptw).run s0 =
      .ok (true, { cap_load_behaviour := .CapLoadOk, cheri_page_fault := none }) s0 := by
    unfold pte_permission_ok_buggy_y0_no_clear pte_permission_ok pte_rwxu_permission_ok; sail_run_simp; simp only [hms]; rfl
  cases hspec .User false false 0xFF#8 0#10 init_ext_ptw s0 0#64 true _ s0 hms (by decide) (by decide) hrun

/-- **Injected Bug (`AMOSWAP.Y` `else if`)**: checks `isTaggedRead` in an
    `else if` after `isTaggedWrite`, skipping `CapLoadClear` on `ReadWrite`. -/
def pte_permission_ok_buggy_pr44 (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : Option (BitVec 10)) (ptw : ext_ptw) : SailM (Bool × ext_ptw) := do
  let non_cheri_page_ok := (← pte_rwxu_permission_ok ac priv mxr do_sum pte) &&
    (plat_enable_dirty_update || (((_get_PTE_Flags_A pte) == 1#1) && (((_get_PTE_Flags_D pte) == 1#1) || Functions.not (isWriteAc ac))))
  let pte_u_ok ← match (ac, priv) with
    | (_, Privilege.User) => pure (_get_PTE_Flags_U pte == 1#1)
    | (AccessType.InstructionFetch (), Privilege.Supervisor) => pure (_get_PTE_Flags_U pte == 0#1)
    | (_, Privilege.Supervisor) => pure (_get_PTE_Flags_U pte == 0#1 || do_sum)
    | (_, Privilege.Machine) => internal_error "buggy_pr44" 0 "m-mode"
  let (cap_load_behaviour, cheri_page_fault) ← match ext with
    | some ext =>
      if (_get_Mstatus_YRGE (← readReg Register.mstatus)) == 0#1 then pure (.CapLoadOk, none)
      else
        let pte_rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)
        if isTaggedWrite ac then
          pure (.CapLoadOk, if pte_u_ok && (_get_PTE_RVY_SVYRG_YW pte_rvy == 0#1) then some .CheriPage_St else none)
        else if isTaggedRead ac then
          match (_get_PTE_RVY_SVYRG_YR pte_rvy, _get_PTE_RVY_SVYRG_YRG pte_rvy) with
          | (0#1, 0#1) => pure (.CapLoadClear, none) | _ => pure (.CapLoadOk, none)
        else pure (.CapLoadOk, none)
    | none => pure (.CapLoadOk, none)
  pure (non_cheri_page_ok && (cheri_page_fault == none),
        { ptw with cap_load_behaviour := cap_load_behaviour, cheri_page_fault := cheri_page_fault })

theorem buggy_amoswap_pte_elseif_caught :
    ¬ (∀ (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
        (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State),
        (∃ ms, s.regs.get? Register.mstatus = some ms ∧ _get_Mstatus_YRGE ms = 1#1) →
        _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1 →
        _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1 →
        (pte_permission_ok_buggy_pr44 (.ReadWrite (.Tagged, .Tagged)) priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s' →
        ptw'.cap_load_behaviour = .CapLoadClear) := by
  intro hspec
  let ms : BitVec 64 := _update_Mstatus_YRGE 0#64 1#1
  let s0 := singleRegState Register.mstatus ms
  have hms : s0.regs.get? Register.mstatus = some ms := singleRegState_get Register.mstatus ms
  have hrun : (pte_permission_ok_buggy_pr44 (.ReadWrite (.Tagged, .Tagged)) .User false false 0xFF#8 (some 0#10) init_ext_ptw).run s0 =
      .ok (false, { cap_load_behaviour := .CapLoadOk, cheri_page_fault := some .CheriPage_St }) s0 := by
    unfold pte_permission_ok_buggy_pr44 pte_rwxu_permission_ok
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
               hms, show (_get_Mstatus_YRGE ms == 0#1) = false by decide,
               show isTaggedWrite (.ReadWrite (.Tagged, .Tagged)) = true from rfl,
               show (_get_PTE_Flags_U 0xFF#8 == 1#1) = true by decide,
               show (_get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy 0#10)) == 0#1) = true by decide,
               Bool.false_eq_true, Bool.true_and, ↓reduceIte]; rfl
  cases hspec .User false false 0xFF#8 0#10 init_ext_ptw s0 false _ s0 ⟨ms, hms, by decide⟩ (by decide) (by decide) hrun

/-- **Real Sail Bug Witness (Svade `pte.YD = 0` + `pte.D = 0`)**:
    When `plat_enable_dirty_update = false`, Sail's `pte_permission_ok` returns
    `cheri_page_fault = none` on `YD = 0 ∧ D = 0`, raising `E_SAMO_Page_Fault`
    instead of `CheriPage_St` (contradicting `cheri-pte-ext.adoc` Step 10). -/
theorem real_svade_yd0_d0_violates_svyrg_step10
    (hSvade : Functions.plat_enable_dirty_update = false) :
    ¬ (∀ (pte_flags : BitVec 8) (pte_ext : BitVec 10) (s : State) (ms : BitVec 64)
          (ok : Bool) (ptw' : ext_ptw) (s' : State) (exc : ExceptionType) (s'' : State),
        s.regs.get? Register.mstatus = some ms → _get_Mstatus_YRGE ms = 1#1 →
        _get_PTE_Flags_V pte_flags = 1#1 → _get_PTE_Flags_U pte_flags = 1#1 →
        _get_PTE_Flags_R pte_flags = 1#1 → _get_PTE_Flags_W pte_flags = 1#1 →
        _get_PTE_Flags_A pte_flags = 1#1 → _get_PTE_Flags_D pte_flags = 0#1 →
        _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy pte_ext)) = 1#1 →
        _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy pte_ext)) = 0#1 →
        (pte_permission_ok (.Write .Tagged) .User false false pte_flags (some pte_ext) init_ext_ptw).run s = .ok (ok, ptw') s' →
        (translationException (.Write .Tagged) (.PTW_No_Permission ()) ptw').run s' = .ok exc s'' →
        exc = .E_Extension (.EXC_CHERI (.CapCheckType_Pte .CheriPage_St))) := by
  intro hspec
  let ms : BitVec 64 := _update_Mstatus_YRGE 0#64 1#1
  let s0 := singleRegState Register.mstatus ms
  have hms := singleRegState_get Register.mstatus ms
  obtain ⟨ptw', hperm, _, hexc⟩ := bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st s0 ms hms (by decide) hSvade
  cases hspec 0x57#8 0x008#10 s0 ms false ptw' s0 (.E_SAMO_Page_Fault ()) s0
    hms (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hperm hexc

/-- **Injected Svadu Bug (`update_pte`)**: forgets to call `updated_cheri_pte_bits`
    under Svadu, so when `A=1, D=1` and `YD=0` on a tagged store (`YRGE=1`), it
    returns `Ok none` instead of updating bit 58 (`YD`). -/
noncomputable def update_pte_svadu_buggy_no_yd (pteAddr : physaddr) (pte : BitVec 64)
    (ac : AccessType ext_access_type) (ptw : ext_ptw) :
    SailM (Result (Option (BitVec 64)) PTW_Error × ext_ptw) := do
  match ← updated_pte_bits pte ac with
  | none => pure (.Ok none, ptw)
  | some pte1 =>
    match ← write_pte pteAddr 8 pte1 with
    | .Ok _ => pure (.Ok (some pte1), ptw)
    | .Err _ => pure (.Err (.PTW_Access ()), ptw)

theorem buggy_update_pte_svadu_no_yd_caught :
    ¬ (∀ (pteAddr : physaddr) (pte : BitVec 64) (ac : AccessType ext_access_type)
          (ptw : ext_ptw) (s : State) (ms : BitVec 64),
        s.regs.get? Register.mstatus = some ms →
        isTaggedWrite ac = true →
        _get_Mstatus_YRGE ms = 1#1 →
        _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)))) = 0#1 →
        let pte_new := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
        ∀ (res : Result (Option (BitVec 64)) PTW_Error) (ptw' : ext_ptw) (s' : State),
          (update_pte_svadu_buggy_no_yd pteAddr pte ac ptw).run s = .ok (res, ptw') s' →
          res = .Ok (some pte_new) ∨ res = .Err (.PTW_Access ())) := by
  intro hspec
  let ms : BitVec 64 := _update_Mstatus_YRGE 0#64 1#1
  let s0 := singleRegState Register.mstatus ms
  -- 64-bit PTE with A=1, D=1 (0xD7), YW=1, YD=0: `updated_pte_bits` returns `none`.
  let pte_ad1_yd0 : BitVec 64 := 0x02000000000000D7#64
  have hrun : (update_pte_svadu_buggy_no_yd (.Physaddr 0#64) pte_ad1_yd0 (.Write .Tagged) init_ext_ptw).run s0 =
      .ok (.Ok none, init_ext_ptw) s0 := by
    unfold update_pte_svadu_buggy_no_yd updated_pte_bits
    have hupd :
      (Sail.BitVec.updateSubrange pte_ad1_yd0 7 0
        (_update_PTE_Flags_D (_update_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb pte_ad1_yd0 7 0)) 1#1)
          (_get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb pte_ad1_yd0 7 0)) ||| bool_to_bits true)) !=
        pte_ad1_yd0) = false := by decide
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, hupd, Bool.false_eq_true, ↓reduceIte]
  rcases hspec (.Physaddr 0#64) pte_ad1_yd0 (.Write .Tagged) init_ext_ptw s0 ms
    (singleRegState_get Register.mstatus ms) rfl (by decide) (by decide) (.Ok none) init_ext_ptw s0 hrun with h | h
  · cases h
  · cases h

end CheriProofs.Tests.LoadStoreAndPte
