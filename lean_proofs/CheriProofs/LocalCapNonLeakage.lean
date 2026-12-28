/-
  CheriProofs.LocalCapNonLeakage
  ==============================
  Full-ISA (all 386 instructions) local-capability (`G` / `SL` / `LG` / `LM`)
  non-leakage theorems:

  1. Single-step region-scoped local-capability non-leakage
     (`execute_all_preserves_ramGlobalOn`, `execute_all_local_cap_non_leakage`):
     Given a shared/global-only physical memory region `SharedPAddr` and virtual
     address region `SharedVAddr` such that:
     - `SharedAddrTranslation TransInv SharedVAddr SharedPAddr`: any `translateAddr`
       landing in `SharedPAddr` came from `SharedVAddr`, and
     - `AuthHasNoSLOn Auth SharedVAddr`: no tagged, unsealed, non-malformed capability
       in `Auth` with `SL = true` authorizes a 16-byte access to `SharedVAddr`,
     if every tagged 16-byte RAM slot in `SharedPAddr` initially holds a global
     capability (`g = 1#1`, `RamGlobalOn SharedPAddr s`), then executing ANY of the
     386 instructions cannot store a local capability (`g = 0#1`) with its tag set
     into `SharedPAddr`.
  2. Multi-step `try_step` trace theorems (`try_step_user_preserves_ramGlobalOn`,
     `user_sandbox_local_non_leakage`, `user_sandbox_no_SL_ram_global`,
     `try_step_supervisor_preserves_ramGlobalOn`, `supervisor_sandbox_local_non_leakage`,
     `supervisor_sandbox_no_SL_ram_global`) live in `CheriProofs.Sandboxing`.
  3. Load-side `¬LG` / `¬LM` companions (`CapLoadStorePermissions.execute_LoadCapImm_no_LG`,
     `execute_LoadCapImm_no_LM`).
-/

import Lean
import CheriProofs.NonCapAuto
import CheriProofs.CapMonotonicity
import CheriProofs.CsrAndTraps
import CheriProofs.CapLoadStorePermissions

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType physaddr

/-! ### 1. Region & Authority Predicates -/

/-- Every 16-byte aligned physical RAM slot in `SharedPAddr` that holds a tagged
    capability has `g = 1#1` (global). -/
abbrev RamGlobalOn (SharedPAddr : BitVec 64 → Prop) : State → Prop :=
  RamCapsPredOn SharedPAddr (fun c => c.g = 1#1)

/-- No tagged, unsealed, non-malformed capability in `Auth` with `SL = true` authorizes
    a 16-byte memory access to any virtual address in `SharedVAddr`. -/
def AuthHasNoSLOn (Auth : AuthoritySet) (SharedVAddr : BitVec 64 → Prop) : Prop :=
  ∀ (c : Capability) (va : BitVec 64),
    Auth.holds c →
    SharedVAddr va →
    CapMemAuthorised c va Cap_Write ∨ CapMemAuthorised c va Cap_ReadWrite →
    (canSL c).run default = .ok false default

/-- Stronger global policy: no tagged capability in `Auth` has `SL = true`. -/
def AuthHasNoSL (Auth : AuthoritySet) : Prop :=
  ∀ c : Capability, Auth.holds c → c.tag = true → (canSL c).run default = .ok false default

theorem AuthHasNoSL.toNoSLOn {Auth : AuthoritySet} (h : AuthHasNoSL Auth)
    (SharedVAddr : BitVec 64 → Prop) : AuthHasNoSLOn Auth SharedVAddr := by
  intro c va hc _ hauth
  rcases hauth with ha | ha <;> exact h c hc ha.1

/-- Translation soundness for the shared region relative to a translation invariant
    `TransInv` (e.g., pinned `satp`/page tables or bare mode): whenever `s` satisfies
    `TransInv`, any `translateAddr` succeeding with a physical address in `SharedPAddr`
    originated from a virtual address in `SharedVAddr`. -/
def SharedAddrTranslation (TransInv : State → Prop)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop) : Prop :=
  ∀ (vaddr : virtaddr) (typ : AccessType ext_access_type) (s s' : State)
    (pa : physaddr) (pbmt : PBMT) (ext_ptw : ext_ptw),
    TransInv s →
    (translateAddr vaddr typ).run s = .ok (.Ok (pa, pbmt, ext_ptw)) s' →
    SharedPAddr (bits_of_physaddr pa) →
    SharedVAddr (bits_of_virtaddr vaddr)

/-! ### 2. `NonCapRel`, `writeReg`, & `mem_write_cap` Preservation of `RamGlobalOn` -/

theorem NonCapRel.toPreservesRamGlobalOn {α : Type} {m : SailM α}
    (SharedPAddr : BitVec 64 → Prop) (h : NonCapRel m) :
    PreservesInv (RamGlobalOn SharedPAddr) m :=
  h.toPreservesRamCapsPredOn

private theorem writeReg_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (r : Register) (v : RegisterType r) :
    PreservesInv (RamGlobalOn SharedPAddr) (writeReg r v) := by
  intro s _ s' hram hrun
  rw [writeReg_ok_elim hrun]
  exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩

/-- **Region-Aware `mem_write_cap` Preservation of `RamGlobalOn`**:
    Writing any capability `cap` that is global whenever `SharedPAddr paddr` and `cap.tag = true`
    preserves `RamGlobalOn SharedPAddr`. -/
theorem mem_write_cap_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (hglobal : SharedPAddr (bits_of_physaddr paddr) → cap.tag = true → cap.g = 1#1) :
    PreservesInv (RamGlobalOn SharedPAddr) (mem_write_cap paddr pbmt cap aq rl con) := by
  have hpred := mem_write_cap_predOn (Region := SharedPAddr) (R := fun _ => True)
    (P := fun c => c.g = 1#1) (fun _ _ _ _ _ => trivial) htag hplat paddr pbmt cap aq rl con hglobal
  intro s r s' hram hrun
  exact ⟨(hpred s r s' ⟨trivial, hram⟩ hrun).1.2, trivial⟩

/-! ### 3. `UnprivCapInv` for `RamGlobalOn` & Capability Load/Store Proofs -/

private def UnprivCapInv.ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) : UnprivCapInv where
  inv := RamGlobalOn SharedPAddr
  cap := fun _ => True
  pccCap := fun _ => True
  pccToCap _ := trivial
  untagged _ _ _ := trivial
  downwardOf _ _ _ _ := trivial
  downwardOfCanon _ _ _ _ _ _ := trivial
  downwardPair _ _ _ _ _ _ _ _ := trivial
  downwardPcc _ _ _ _ _ _ := trivial
  rX_full r := fun s c s' hram hrun => by
    rw [stateEq_rX_full r s c s' hrun]; exact ⟨hram, trivial⟩
  wX_full r {_} _ := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact writeReg_preserves_ramGlobalOn SharedPAddr htag _ _
  readPCC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  readNextPCC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  readDDC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  writeNextPC pc := writeReg_preserves_ramGlobalOn SharedPAddr htag Register.nextPC pc
  writeNextPCC {c} _ := writeReg_preserves_ramGlobalOn SharedPAddr htag Register.nextPCC c

private theorem mem_read_cap_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (typ : AccessType ext_access_type)
    (paddr : physaddr) (pbmt : PBMT) (aq rl res : Bool) :
    PreservesInv (RamGlobalOn SharedPAddr) (mem_read_cap typ paddr pbmt aq rl res) := by
  have hpred := mem_read_cap_pred (R := RamGlobalOn SharedPAddr) (P := fun _ => True)
    (fun _ _ => trivial) htag typ paddr pbmt aq rl res
  intro s r s' hram hrun
  exact ⟨(hpred s r s' ⟨hram, fun _ _ _ _ _ _ _ => trivial⟩ hrun).1.1, trivial⟩

private theorem load_reservation_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (hplat : PlatformExterns) (addr : BitVec 64) :
    PreservesInv (RamGlobalOn SharedPAddr) (load_reservation addr) :=
  (hplat.load_reservation_capState addr).toNonCapRel.toPreservesRamGlobalOn SharedPAddr

private theorem cancel_reservation_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (hplat : PlatformExterns) :
    PreservesInv (RamGlobalOn SharedPAddr) (cancel_reservation ()) :=
  (hplat.cancel_reservation_capState).toNonCapRel.toPreservesRamGlobalOn SharedPAddr

private theorem translateAddr_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (vaddr : virtaddr) (typ : AccessType ext_access_type) :
    PreservesInv (RamGlobalOn SharedPAddr) (translateAddr vaddr typ) :=
  (by noncap_auto : NonCapRel (translateAddr vaddr typ)).toPreservesRamGlobalOn SharedPAddr

private theorem execute_LoadCapImm_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns) (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute_LoadCapImm rd rs1 imm) := by
  let U := UnprivCapInv.ramGlobalOn SharedPAddr htag
  unfold execute_LoadCapImm
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun p _ => ?_
  rcases p with ⟨auth_val, vaddr⟩
  refine PreservesInv.bind (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read).toPreservesInvAny fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (PureSail.bind (pureSail_canC auth_val) fun b _ => by
      cases b <;> exact PureSail.pure (Q := fun _ => True) trivial).toPreservesInvAny fun _ _ => ?_
    refine PreservesInv.bind (PreservesInv.pure (Q := fun _ => True) trivial) fun _ _ => ?_
    refine PreservesInv.bind (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok t =>
      refine PreservesInv.bind (mem_read_cap_preserves_ramGlobalOn SharedPAddr htag _ t.1 t.2.1 false false false) fun mr _ => ?_
      dsimp only
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind (PureSail.orM (PureSail.pure trivial)
            (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial)).toPreservesInvAny fun _ _ => ?_
          refine PreservesInv.bind (pureSail_legalizeLoadedPermissions _ auth_val).toPreservesInvAny fun _ _ => ?_
          refine PreservesInv.bind (U.wY_bits rd trivial) fun _ _ => ?_
          exact PreservesInv.pure trivial

private theorem execute_C_LYSP_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns) (rd : regidx) (uimm : BitVec 10) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute_C_LYSP rd uimm) := by
  unfold execute_C_LYSP
  exact execute_LoadCapImm_ramGlobalOn SharedPAddr htag hplat rd _ _

private theorem execute_C_LY_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns) (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute_C_LY rdc rsc1 uimm) := by
  unfold execute_C_LY
  exact execute_LoadCapImm_ramGlobalOn SharedPAddr htag hplat _ _ _

private theorem execute_LoadResCap_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns) (rd rs1 : regidx) (aq rl : Bool) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute_LoadResCap rd rs1 aq rl) := by
  let U := UnprivCapInv.ramGlobalOn SharedPAddr htag
  unfold execute_LoadResCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun p _ => ?_
  rcases p with ⟨auth_val, vaddr⟩
  refine PreservesInv.bind (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read).toPreservesInvAny fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (PureSail.bind (pureSail_canC auth_val) fun b _ => by
      cases b <;> exact PureSail.pure (Q := fun _ => True) trivial).toPreservesInvAny fun _ _ => ?_
    refine PreservesInv.bind (PreservesInv.pure (Q := fun _ => True) trivial) fun _ _ => ?_
    refine PreservesInv.bind (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok t =>
      refine PreservesInv.bind (mem_read_cap_preserves_ramGlobalOn SharedPAddr htag _ t.1 t.2.1 aq (aq && rl) true) fun mr _ => ?_
      dsimp only
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind (load_reservation_preserves_ramGlobalOn SharedPAddr hplat _) fun _ _ => ?_
          refine PreservesInv.bind (PureSail.orM (PureSail.pure trivial)
            (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial)).toPreservesInvAny fun _ _ => ?_
          refine PreservesInv.bind (pureSail_legalizeLoadedPermissions _ auth_val).toPreservesInvAny fun _ _ => ?_
          refine PreservesInv.bind (U.wY_bits rd trivial) fun _ _ => ?_
          exact PreservesInv.pure trivial

/-- Core SL-check helper: if `(canSL auth_val).run default = .ok false default`, then any
    capability returned by `legalizeStoredPermissions c auth_val` with `tag = true` MUST
    be global (`g = 1#1`). -/
private theorem legalized_stored_global_of_no_SL (c auth_val res : Capability) (s s' : State)
    (hnoSL : (canSL auth_val).run default = .ok false default)
    (hrun : (legalizeStoredPermissions c auth_val).run s = .ok res s')
    (htag : res.tag = true) :
    res.g = 1#1 := by
  have hcanSL : (canSL auth_val).run s = .ok false s :=
    (pureSail_canSL auth_val).transfer hnoSL s
  have h01 : c.g = 0#1 ∨ c.g = 1#1 := by bv_decide
  rcases h01 with hg | hg
  · have := (legalizeStoredPermissions_spec c auth_val s res s' hrun).2.2 hcanSL hg
    rw [this] at htag; cases htag
  · unfold legalizeStoredPermissions legalizeSL clearTagIf at hrun
    rw [show sys_cheri_zylg = true from rfl] at hrun
    simp only [andM, toBool, pure_bind, bind_assoc] at hrun
    rw [esm_bind_ok hcanSL] at hrun
    obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
    subst hres; exact hg

private theorem execute_StoreCapImm_local_non_leakage
    (Auth : AuthoritySet) (s0 : State) (TransInv : State → Prop)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation TransInv SharedVAddr SharedPAddr)
    (rs2 rs1 : regidx) (imm : BitVec 12)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : UnprivInv Auth s0 s)
    (htrans_s : TransInv s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute_StoreCapImm rs2 rs1 imm).run s = .ok res s') :
    RamGlobalOn SharedPAddr s' := by
  let U := UnprivCapInv.unpriv Auth s0
  unfold execute_StoreCapImm at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨_, hauth_in⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hinv h1
  have hram1 := ((UnprivCapInv.ramGlobalOn SharedPAddr htag).get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hram h1).1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ =>
    rw [← (pure_ok_iff.mp hrun).2]; exact hram1
  | none =>
    have hauth_ok : CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_Write := (hspec2.2.1 rfl).1
    sail_step hrun => rs2_cap, s3, h3
    rw [stateEq_rY_bits rs2 s1 rs2_cap s3 h3] at hrun
    sail_step hrun => b_canC, s4, h4
    have hs4 : s4 = s1 := (pureSail_canC auth_val).stateEq h4
    rw [hs4] at hrun
    sail_step hrun => c1, s4b, h4b
    rw [← (pure_ok_iff.mp h4b).2] at hrun
    sail_step hrun => c2, s5, h5
    have hs5 := (pureSail_legalizeStoredPermissions c1 auth_val).stateEq h5
    rw [hs5] at hrun
    sail_step hrun => tr, s6, h6
    have hram6 := (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr _ s1 tr s6 hram1 h6).1
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram6
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      dsimp only at hrun
      cases h_ea : mem_write_ea_cap pa (false && false) false false with
      | Err _ => simp only [h_ea] at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram6
      | Ok _ =>
        simp only [h_ea] at hrun
        sail_step hrun => wr, s7, h7
        have hglobal : SharedPAddr (bits_of_physaddr pa) → c2.tag = true → c2.g = 1#1 := by
          intro hsh htag_c2
          have hva_sh : SharedVAddr (bits_of_virtaddr vaddr) :=
            htrans vaddr _ s1 s6 pa pbmt ext_ptw (hs1 ▸ htrans_s) h6 hsh
          have hnoSL_auth := hnoSL auth_val (bits_of_virtaddr vaddr) hauth_in.1 hva_sh (Or.inl hauth_ok)
          exact legalized_stored_global_of_no_SL c1 auth_val c2 s1 s5 hnoSL_auth h5 htag_c2
        have hram7 := (mem_write_cap_preserves_ramGlobalOn SharedPAddr htag hplat pa pbmt c2 (false && false) false false hglobal s6 wr s7 hram6 h7).1
        cases wr with
        | Ok b =>
          cases b with
          | true => rw [← (pure_ok_iff.mp hrun).2]; exact hram7
          | false => exact False.elim (internal_error_not_ok hrun)
        | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram7

private theorem execute_StoreCondCap_local_non_leakage
    (Auth : AuthoritySet) (s0 : State) (TransInv : State → Prop)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation TransInv SharedVAddr SharedPAddr)
    (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : UnprivInv Auth s0 s)
    (htrans_s : TransInv s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute_StoreCondCap rd rs2 rs1 aq rl).run s = .ok res s') :
    RamGlobalOn SharedPAddr s' := by
  let U := UnprivCapInv.unpriv Auth s0
  let UR := UnprivCapInv.ramGlobalOn SharedPAddr htag
  unfold execute_StoreCondCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨_, hauth_in⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hinv h1
  have hram1 := (UR.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hram h1).1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram1
  | none =>
    have hauth_ok : CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_Write := (hspec2.2.1 rfl).1
    sail_step hrun => rs2_cap, s3, h3
    rw [stateEq_rY_bits rs2 s1 rs2_cap s3 h3] at hrun
    sail_step hrun => b_canC, s4, h4
    have hs4 : s4 = s1 := (pureSail_canC auth_val).stateEq h4
    rw [hs4] at hrun
    sail_step hrun => c1, s4b, h4b
    rw [← (pure_ok_iff.mp h4b).2] at hrun
    sail_step hrun => c2, s5, h5
    have hs5 := (pureSail_legalizeStoredPermissions c1 auth_val).stateEq h5
    rw [hs5] at hrun
    sail_step hrun => tr, s6, h6
    have hram6 := (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr _ s1 tr s6 hram1 h6).1
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram6
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      dsimp only at hrun
      split at hrun
      · sail_step hrun => _, s7, h7
        have hram7 := (UR.wX_bits rd _ s6 _ s7 hram6 h7).1
        sail_step hrun => _, s8, h8
        have hram8 := (cancel_reservation_preserves_ramGlobalOn SharedPAddr hplat s7 _ s8 hram7 h8).1
        rw [← (pure_ok_iff.mp hrun).2]; exact hram8
      · cases h_ea : mem_write_ea_cap pa (aq && rl) rl true with
        | Err _ => simp only [h_ea] at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram6
        | Ok _ =>
          simp only [h_ea] at hrun
          sail_step hrun => wr, s7, h7
          have hglobal : SharedPAddr (bits_of_physaddr pa) → c2.tag = true → c2.g = 1#1 := by
            intro hsh htag_c2
            have hva_sh : SharedVAddr (bits_of_virtaddr vaddr) :=
              htrans vaddr _ s1 s6 pa pbmt ext_ptw (hs1 ▸ htrans_s) h6 hsh
            have hnoSL_auth := hnoSL auth_val (bits_of_virtaddr vaddr) hauth_in.1 hva_sh (Or.inl hauth_ok)
            exact legalized_stored_global_of_no_SL c1 auth_val c2 s1 s5 hnoSL_auth h5 htag_c2
          have hram7 := (mem_write_cap_preserves_ramGlobalOn SharedPAddr htag hplat pa pbmt c2 (aq && rl) rl true hglobal s6 wr s7 hram6 h7).1
          cases wr with
          | Ok b =>
            cases b <;> (
              sail_step hrun => _, s8, h8
              have hram8 := (UR.wX_bits rd _ s7 _ s8 hram7 h8).1
              sail_step hrun => _, s9, h9
              have hram9 := (cancel_reservation_preserves_ramGlobalOn SharedPAddr hplat s8 _ s9 hram8 h9).1
              rw [← (pure_ok_iff.mp hrun).2]; exact hram9)
          | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram7

private theorem execute_AMOSwapCap_local_non_leakage
    (Auth : AuthoritySet) (s0 : State) (TransInv : State → Prop)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation TransInv SharedVAddr SharedPAddr)
    (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : UnprivInv Auth s0 s)
    (htrans_s : TransInv s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = .ok res s') :
    RamGlobalOn SharedPAddr s' := by
  let U := UnprivCapInv.unpriv Auth s0
  let UR := UnprivCapInv.ramGlobalOn SharedPAddr htag
  unfold execute_AMOSwapCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨_, hauth_in⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hinv h1
  have hram1 := (UR.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hram h1).1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram1
  | none =>
    have hauth_ok : CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_ReadWrite := (hspec2.2.1 rfl).1
    sail_step hrun => rs2_cap, s3, h3
    rw [stateEq_rY_bits rs2 s1 rs2_cap s3 h3] at hrun
    sail_step hrun => b_canC, s4, h4
    have hs4 : s4 = s1 := (pureSail_canC auth_val).stateEq h4
    rw [hs4] at hrun
    sail_step hrun => c1, s4b, h4b
    rw [← (pure_ok_iff.mp h4b).2] at hrun
    sail_step hrun => c2, s5, h5
    have hs5 := (pureSail_legalizeStoredPermissions c1 auth_val).stateEq h5
    rw [hs5] at hrun
    sail_step hrun => typ, s5b, h5b
    have hs5b : s5b = s1 :=
      (PureSail.bind (pureSail_canC auth_val) fun b _ => by
        cases b <;> exact PureSail.pure (Q := fun _ => True) trivial).stateEq h5b
    rw [hs5b] at hrun
    sail_step hrun => acc, s5c, h5c
    rw [← (pure_ok_iff.mp h5c).2] at hrun
    sail_step hrun => tr, s6, h6
    have hram6 := (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr acc s1 tr s6 hram1 h6).1
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram6
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      dsimp only at hrun
      cases h_ea : mem_write_ea_cap pa (aq && rl) rl false with
      | Err _ => simp only [h_ea] at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram6
      | Ok _ =>
        simp only [h_ea] at hrun
        sail_step hrun => mr, s7, h7
        have hram7 := (mem_read_cap_preserves_ramGlobalOn SharedPAddr htag acc pa pbmt aq (aq && rl) false s6 mr s7 hram6 h7).1
        cases mr with
        | Err _ => dsimp only at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram7
        | Ok v =>
          dsimp only at hrun
          split at hrun
          · rw [← (pure_ok_iff.mp hrun).2]; exact hram7
          · sail_step hrun => wr, s8, h8
            have hglobal : SharedPAddr (bits_of_physaddr pa) → c2.tag = true → c2.g = 1#1 := by
              intro hsh htag_c2
              have hva_sh : SharedVAddr (bits_of_virtaddr vaddr) :=
                htrans vaddr acc s1 s6 pa pbmt ext_ptw (hs1 ▸ htrans_s) h6 hsh
              have hnoSL_auth := hnoSL auth_val (bits_of_virtaddr vaddr) hauth_in.1 hva_sh (Or.inr hauth_ok)
              exact legalized_stored_global_of_no_SL c1 auth_val c2 s1 s5 hnoSL_auth h5 htag_c2
            have hram8 := (mem_write_cap_preserves_ramGlobalOn SharedPAddr htag hplat pa pbmt c2 (aq && rl) rl false hglobal s7 wr s8 hram7 h8).1
            cases wr with
            | Err _ => dsimp only at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram8
            | Ok _ =>
              dsimp only at hrun
              sail_step hrun => ct, s9, h9
              have hs9 : s9 = s8 :=
                (PureSail.orM (PureSail.pure trivial)
                  (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial)).stateEq h9
              rw [hs9] at hrun
              sail_step hrun => cl, s10, h10
              rw [(pureSail_legalizeLoadedPermissions _ auth_val).stateEq h10] at hrun
              sail_step hrun => _, s11, h11
              have hram11 := (UR.wY_bits rd trivial s8 _ s11 hram8 h11).1
              rw [← (pure_ok_iff.mp hrun).2]; exact hram11

/-! ### 4. O(1) Dispatcher for All 377 Non-Store, Non-Privileged Instructions -/

section RamGlobalDispatch

open Lean Meta Elab Tactic

private inductive RamGlobalArgKind
  | capOnly
  | clearG
  | bounds
  | unseal
  | ramGlobal
  deriving BEq

private def cheriRegOnlyTable : Std.HashMap Name (Name × RamGlobalArgKind) :=
  Std.HashMap.ofList [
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
    (``LeanRV64D.Functions.execute_C_JALR_capmode, (``execute_C_JALR_capmode_inv, .unseal)),
    (``LeanRV64D.Functions.execute_LoadCapImm, (``execute_LoadCapImm_ramGlobalOn, .ramGlobal)),
    (``LeanRV64D.Functions.execute_LoadResCap, (``execute_LoadResCap_ramGlobalOn, .ramGlobal)),
    (``LeanRV64D.Functions.execute_C_LYSP, (``execute_C_LYSP_ramGlobalOn, .ramGlobal)),
    (``LeanRV64D.Functions.execute_C_LY, (``execute_C_LY_ramGlobalOn, .ramGlobal))
  ]

private theorem ramGlobalOn_bounds_closed (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract) :
    BoundsNarrowingClosed (UnprivCapInv.ramGlobalOn SharedPAddr htag) :=
  fun _ _ _ _ _ _ _ _ _ _ _ => trivial

private theorem ramGlobalOn_unseal_closed (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract) :
    ∀ c, (UnprivCapInv.ramGlobalOn SharedPAddr htag).cap c →
      (UnprivCapInv.ramGlobalOn SharedPAddr htag).cap (unsealCap c) :=
  fun _ _ => trivial

private theorem ramGlobalOn_clearG (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract) :
    ClosedUnderClearGlobal (UnprivCapInv.ramGlobalOn SharedPAddr htag) :=
  fun _ _ _ _ => trivial

elab "dispatch_ram_global_o1 " uTerm:term ", " shTerm:term : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let tFn := target.getAppFn
    let tArgs := target.getAppArgs
    if !tFn.isConstOf ``PreservesInv || tArgs.size < 4 then return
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
    let env ← getEnv
    let some c := mFn.constName? | return
    if let some thmName := (NonCapAuto.nonCapExt.getState env)[c]? then
      let (htag, hplat) ← NonCapAuto.findContextHypotheses
      let ncPrf ← mkAppM thmName (#[htag, hplat] ++ mArgs)
      let shExpr ← Term.elabTerm shTerm none
      let prf ← mkAppM ``NonCapRel.toPreservesRamGlobalOn #[shExpr, ncPrf]
      goal.assign prf
      return
    if let some (thmName, kind) := cheriRegOnlyTable[c]? then
      let uExpr ← Term.elabTerm uTerm none
      let (htag, hplat) ← NonCapAuto.findContextHypotheses
      let shExpr ← Term.elabTerm shTerm none
      let leadArgs ← match kind with
        | .capOnly => pure #[uExpr]
        | .bounds => pure #[uExpr, ← mkAppM ``ramGlobalOn_bounds_closed #[shExpr, htag]]
        | .clearG => pure #[uExpr, ← mkAppM ``ramGlobalOn_clearG #[shExpr, htag]]
        | .ramGlobal => pure #[shExpr, htag, hplat]
        | .unseal => pure #[uExpr, ← mkAppM ``ramGlobalOn_unseal_closed #[shExpr, htag]]
      let prf ← mkAppM thmName (leadArgs ++ mArgs)
      goal.assign prf
      return

end RamGlobalDispatch

/-- Capability-store instruction predicate (the 5 instructions that call `mem_write_cap`). -/
def isCapStoreInstr : instruction → Bool
  | .Make_instruction_S (.StoreCapImm _) => true
  | .Make_instruction_S (.StoreCondCap _) => true
  | .Make_instruction_A (.AMOSwapCap _) => true
  | .Make_instruction_C (.C_SYSP _) => true
  | .Make_instruction_C (.C_SY _) => true
  | _ => false

set_option maxHeartbeats 2000000 in
/-- All 377 non-privileged, non-capability-store instructions unconditionally preserve
    `RamGlobalOn SharedPAddr`. -/
theorem execute_all_non_capstore_ramGlobalOn
    (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction)
    (hNotPriv : isPrivInstr instr = false)
    (hNotCapStore : isCapStoreInstr instr = false) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute instr) := by
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_ram_global_o1 (UnprivCapInv.ramGlobalOn SharedPAddr htag), SharedPAddr
  all_goals first
    | exact Bool.noConfusion hNotPriv
    | exact Bool.noConfusion hNotCapStore

/-! ### 5. Privileged Instructions (`MRET`, `SRET`, `CSRReg`, `CSRImm`) Preserve `RamGlobalOn` -/

private def allCapInv_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) : AllCapInv where
  inv := RamGlobalOn SharedPAddr
  cap := fun _ => True
  readY r := by
    cases r <;> exact fun s _ s' hram hrun => by
      obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  writeY r _ _ := by
    cases r <;> exact writeReg_preserves_ramGlobalOn SharedPAddr htag _ _
  downward _ _ _ _ _ _ := trivial
  downwardOf _ _ _ _ _ _ := trivial

private theorem read_ylen_csr_ramGlobalOn (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract)
    (csr : BitVec 12) (w : Capability) :
    PreservesInv (RamGlobalOn SharedPAddr) (read_ylen_csr csr w) := by
  unfold read_ylen_csr
  let A := allCapInv_ramGlobalOn SharedPAddr htag
  split
  · exact A.readY .mtvec_y
  · exact A.readY .mscratch_y
  · exact get_epc_y_inv A .mepc_y
  · exact A.readY .stvec_y
  · exact A.readY .sscratch_y
  · exact get_epc_y_inv A .sepc_y
  · exact A.readY .ddc
  · exact A.readY .mtidc
  · exact A.readY .stidc
  · exact A.readY .utidc
  · exact preservesInv_internal_error _ _ _ _

private theorem handle_csr_op_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PreservesInv (RamGlobalOn SharedPAddr) (handle_csr_op csr rs1 rd is_imm op isW isR) := by
  unfold handle_csr_op
  cases hyl : is_ylen_csr csr with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (noncap_default_handle_csr_op_non_ylen htag hplat csr hyl rs1 rd is_imm op isW isR).toPreservesRamGlobalOn SharedPAddr
  | true =>
    simp only [↓reduceIte]
    let U := UnprivCapInv.ramGlobalOn SharedPAddr htag
    let A := allCapInv_ramGlobalOn SharedPAddr htag
    refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
    refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun yw _ => ?_
    cases is_imm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (refine PreservesInv.bind (P := fun _ => True) ?_ fun wv _ => ?_;
       · first
         | exact PreservesInv.pure trivial
         | (cases yw
            · exact PreservesInv.bind (stateEq_rX_bits rs1).toPreservesInv fun _ _ => PreservesInv.pure trivial
            · exact (stateEq_rY_bits rs1).toPreservesInv)
       · cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
           (refine PreservesInv.bind (P := fun _ => True) ?_ fun cv _ => ?_;
            · first
              | exact PreservesInv.pure trivial
              | exact read_ylen_csr_ramGlobalOn SharedPAddr htag csr wv
            · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
              · cases isW
                · exact PreservesInv.pure trivial
                · cases yw
                  · exact write_ylen_csr_with_xlen_inv A csr _
                  · exact write_ylen_csr_inv A csr wv trivial
              · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
                refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
                split
                · exact U.wY_bits rd trivial
                · exact (NonCapRel.wX_bits htag rd cv.address).toPreservesRamGlobalOn SharedPAddr))

private theorem doCSR_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool) :
    PreservesInv (RamGlobalOn SharedPAddr) (doCSR csr rs1 rd op isW isImm) := by
  unfold doCSR
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind ((noncap_check_CSR htag hplat csr p isW).toPreservesRamGlobalOn SharedPAddr) fun ok _ => ?_
  split
  · exact PreservesInv.pure trivial
  · exact handle_csr_op_ramGlobalOn SharedPAddr htag hplat csr rs1 rd isImm op isW _

private theorem set_mepc_ramGlobalOn (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract)
    (val : BitVec 64) :
    PreservesInv (RamGlobalOn SharedPAddr) (set_mepc val) := by
  unfold set_mepc
  let A := allCapInv_ramGlobalOn SharedPAddr htag
  refine PreservesInv.bind (A.readY .mepc_y) fun c _ => ?_
  refine PreservesInv.bind (pureSail_setCapCSRAddr c _).toPreservesInvAny fun c' _ => ?_
  exact A.writeY .mepc_y c' trivial

private theorem set_sepc_ramGlobalOn (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract)
    (val : BitVec 64) :
    PreservesInv (RamGlobalOn SharedPAddr) (set_sepc val) := by
  unfold set_sepc
  let A := allCapInv_ramGlobalOn SharedPAddr htag
  refine PreservesInv.bind (A.readY .sepc_y) fun c _ => ?_
  refine PreservesInv.bind (pureSail_setCapCSRAddr c _).toPreservesInvAny fun c' _ => ?_
  exact A.writeY .sepc_y c' trivial

private theorem set_cur_privilege_ramGlobalOn (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract)
    (p : Privilege) :
    PreservesInv (RamGlobalOn SharedPAddr) (set_cur_privilege p) :=
  fun s _ s' hr hrun =>
    ⟨by rw [writeReg_ok_elim hrun]; exact ramCapsPredOn_of_regs_update htag s _ hr, trivial⟩

/-- `trap_handler` never modifies RAM, so it preserves `RamGlobalOn SharedPAddr`. -/
theorem trap_handler_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64) (info : Option (BitVec 64)) :
    PreservesInv (RamGlobalOn SharedPAddr) (trap_handler del_priv intr c pc info) := by
  have hptv : ∀ (p : Privilege) (cause : BitVec 64),
      PreservesInv (RamGlobalOn SharedPAddr) (prepare_trap_vector p cause) := fun p cause =>
    prepare_trap_vector_inv (allCapInv_ramGlobalOn SharedPAddr htag) p cause fun _ _ _ _ => trivial
  unfold trap_handler get_config_print_platform
  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
  · cases del_priv with
    | Machine =>
      repeat (first
        | exact hptv _ _
        | exact (by noncap_auto : NonCapRel _).toPreservesRamGlobalOn SharedPAddr
        | (refine PreservesInv.bind (set_mepc_ramGlobalOn SharedPAddr htag _) fun _ _ => ?_)
        | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
           · first
             | exact (by noncap_auto : NonCapRel _).toPreservesRamGlobalOn SharedPAddr
             | exact set_cur_privilege_ramGlobalOn SharedPAddr htag _))
    | Supervisor =>
      repeat (first
        | exact hptv _ _
        | exact (by noncap_auto : NonCapRel _).toPreservesRamGlobalOn SharedPAddr
        | (refine PreservesInv.bind (set_sepc_ramGlobalOn SharedPAddr htag _) fun _ _ => ?_)
        | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
           · first
             | exact (by noncap_auto : NonCapRel _).toPreservesRamGlobalOn SharedPAddr
             | exact set_cur_privilege_ramGlobalOn SharedPAddr htag _))
    | User =>
      exact fun _ _ _ _ h => False.elim (internal_error_not_ok h)
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
    unfold handle_trap_extension
    let A := allCapInv_ramGlobalOn SharedPAddr htag
    refine PreservesInv.bind (A.liftStateEq (StateEq.readReg Register.debug_mode_active)) fun dbg _ => ?_
    cases dbg with
    | true => exact PreservesInv.pure trivial
    | false =>
      refine PreservesInv.bind (A.liftStateEq (StateEq.readReg Register.PCC)) fun pcc _ => ?_
      refine PreservesInv.bind (A.liftPure (pureSail_setCapAddr pcc pc)) fun ⟨_, newXepc⟩ _ => ?_
      cases del_priv with
      | Machine => exact set_epc_y_inv A .mepc_y newXepc (fun _ _ _ _ => trivial)
      | Supervisor => exact set_epc_y_inv A .sepc_y newXepc (fun _ _ _ _ => trivial)
      | User => exact preservesInv_internal_error _ _ _ _

/-- `exception_handler` never modifies RAM, preserving `RamGlobalOn SharedPAddr` for
    `CTL_TRAP`, `CTL_MRET`, and `CTL_SRET`. -/
theorem exception_handler_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (cur_priv : Privilege) (ctl : ctl_result) (pc : BitVec 64) :
    PreservesInv (RamGlobalOn SharedPAddr) (exception_handler cur_priv ctl pc) := by
  let U := UnprivCapInv.ramGlobalOn SharedPAddr htag
  cases ctl with
  | CTL_TRAP e =>
    unfold exception_handler get_config_print_platform
    refine PreservesInv.bind (P := fun _ => True)
      ((by noncap_auto : NonCapRel _).toPreservesRamGlobalOn SharedPAddr) fun del_priv _ => ?_
    exact trap_handler_preserves_ramGlobalOn SharedPAddr htag hplat del_priv false
      (exceptionType_to_bits e.trap) pc e.excinfo
  | CTL_MRET u =>
    cases u
    unfold exception_handler get_config_print_platform
    repeat (first
      | exact prepare_xret_target_wf_inv (allCapInv_ramGlobalOn SharedPAddr htag) (fun _ _ => trivial) _
      | (refine PreservesInv.bind (U.set_next_pcc trivial) fun _ _ => PreservesInv.pure trivial)
      | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
         · first
           | exact (by noncap_auto : NonCapRel _).toPreservesRamGlobalOn SharedPAddr
           | exact set_cur_privilege_ramGlobalOn SharedPAddr htag _))
  | CTL_SRET u =>
    cases u
    unfold exception_handler get_config_print_platform
    repeat (first
      | exact prepare_xret_target_wf_inv (allCapInv_ramGlobalOn SharedPAddr htag) (fun _ _ => trivial) _
      | (refine PreservesInv.bind (U.set_next_pcc trivial) fun _ _ => PreservesInv.pure trivial)
      | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
         · first
           | exact (by noncap_auto : NonCapRel _).toPreservesRamGlobalOn SharedPAddr
           | exact set_cur_privilege_ramGlobalOn SharedPAddr htag _))

private theorem priv_instr_preserves_ramGlobalOn
    (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (hpriv : isPrivInstr instr = true) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute instr) := by
  cases instr with
  | Make_instruction_M sub =>
    cases sub with
    | MRET arg =>
      unfold execute execute_MRET
      refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
      have hcond : NonCapRel (pure (p != Privilege.Machine) <||>
          (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
        unfold ext_check_system_priv pcc_access_system_regs
        noncap_auto
      refine PreservesInv.bind (hcond.toPreservesRamGlobalOn SharedPAddr) fun c _ => ?_
      split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p2 _ => ?_
        refine PreservesInv.bind ((NonCapRel.readReg Register.PC).toPreservesRamGlobalOn SharedPAddr) fun pc _ => ?_
        refine PreservesInv.bind (exception_handler_preserves_ramGlobalOn SharedPAddr htag hplat p2 (.CTL_MRET ()) pc) fun npc _ => ?_
        refine PreservesInv.bind ((NonCapRel.set_next_pc htag npc).toPreservesRamGlobalOn SharedPAddr) fun _ _ => ?_
        exact PreservesInv.pure trivial
    | _ => simp [isPrivInstr] at hpriv
  | Make_instruction_S sub =>
    cases sub with
    | SRET arg =>
      unfold execute execute_SRET
      have hcond : NonCapRel ((do
          match ← cur_privilege () with
          | Privilege.User => pure true
          | Privilege.Supervisor =>
            pure (Functions.not (← currentlyEnabled extension.Ext_S)) <||>
            (do pure (_get_Mstatus_TSR (← readReg Register.mstatus) == 1#1))
          | Privilege.Machine => pure (Functions.not (← currentlyEnabled extension.Ext_S))) <||>
          (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
        unfold ext_check_system_priv pcc_access_system_regs
        noncap_auto
      refine PreservesInv.bind (hcond.toPreservesRamGlobalOn SharedPAddr) fun c _ => ?_
      dsimp only
      split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
        refine PreservesInv.bind ((NonCapRel.readReg Register.PC).toPreservesRamGlobalOn SharedPAddr) fun pc _ => ?_
        refine PreservesInv.bind (exception_handler_preserves_ramGlobalOn SharedPAddr htag hplat p (.CTL_SRET ()) pc) fun npc _ => ?_
        refine PreservesInv.bind ((NonCapRel.set_next_pc htag npc).toPreservesRamGlobalOn SharedPAddr) fun _ _ => ?_
        exact PreservesInv.pure trivial
    | _ => simp [isPrivInstr] at hpriv
  | Make_instruction_C sub =>
    cases sub with
    | CSRReg arg =>
      exact doCSR_preserves_ramGlobalOn SharedPAddr htag hplat arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false
    | CSRImm arg =>
      exact doCSR_preserves_ramGlobalOn SharedPAddr htag hplat arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true
    | _ => simp [isPrivInstr] at hpriv
  | _ => simp [isPrivInstr] at hpriv

/-! ### 6. Headline Full-ISA & Trace Local-Capability Non-Leakage Theorems -/

/-- `tick_pc ()` preserves `RamGlobalOn SharedPAddr` (never writes RAM). -/
theorem tick_pc_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract) :
    PreservesInv (RamGlobalOn SharedPAddr) (tick_pc ()) :=
  (UnprivCapInv.ramGlobalOn SharedPAddr htag).tick_pc
    (fun pc => writeReg_preserves_ramGlobalOn SharedPAddr htag Register.PC pc)
    (fun _ _ => writeReg_preserves_ramGlobalOn SharedPAddr htag Register.PCC _)

/-- Single-step `RamGlobalOn SharedPAddr` preservation for ALL 386 instructions
    with ZERO `hUnsealClosed`, `AuthHasNoASR`, `ReadableTidcBounded`, or RAM-auth assumptions
    (only requires register-level `UnprivInv Auth s0 s` to bound cap-store authorizing caps). -/
theorem execute_all_preserves_ramGlobalOn
    (Auth : AuthoritySet) (s0 : State) (TransInv : State → Prop)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation TransInv SharedVAddr SharedPAddr)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : UnprivInv Auth s0 s)
    (htrans_s : TransInv s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute instr).run s = .ok res s') :
    RamGlobalOn SharedPAddr s' := by
  cases hpriv : isPrivInstr instr with
  | true =>
    exact (priv_instr_preserves_ramGlobalOn SharedPAddr htag hplat instr hpriv s res s' hram hrun).1
  | false =>
    cases hcs : isCapStoreInstr instr with
    | false =>
      exact (execute_all_non_capstore_ramGlobalOn SharedPAddr htag hplat instr hpriv hcs s res s' hram hrun).1
    | true =>
      cases instr with
      | Make_instruction_S sub =>
        cases sub with
        | StoreCapImm arg =>
          exact execute_StoreCapImm_local_non_leakage Auth s0 TransInv SharedVAddr SharedPAddr htag hplat hnoSL htrans arg.1 arg.2.1 arg.2.2 s res s' hinv htrans_s hram hrun
        | StoreCondCap arg =>
          rcases arg with ⟨rd, rs2, rs1, aq, rl⟩
          exact execute_StoreCondCap_local_non_leakage Auth s0 TransInv SharedVAddr SharedPAddr htag hplat hnoSL htrans rd rs2 rs1 aq rl s res s' hinv htrans_s hram hrun
        | _ => simp [isCapStoreInstr] at hcs
      | Make_instruction_A sub =>
        cases sub with
        | AMOSwapCap arg =>
          rcases arg with ⟨rd, rs2, rs1, aq, rl⟩
          exact execute_AMOSwapCap_local_non_leakage Auth s0 TransInv SharedVAddr SharedPAddr htag hplat hnoSL htrans rd rs2 rs1 aq rl s res s' hinv htrans_s hram hrun
        | _ => simp [isCapStoreInstr] at hcs
      | Make_instruction_C sub =>
        cases sub with
        | C_SYSP arg =>
          unfold execute execute_C_SYSP at hrun
          exact execute_StoreCapImm_local_non_leakage Auth s0 TransInv SharedVAddr SharedPAddr htag hplat hnoSL htrans arg.1 _ _ s res s' hinv htrans_s hram hrun
        | C_SY arg =>
          unfold execute execute_C_SY at hrun
          exact execute_StoreCapImm_local_non_leakage Auth s0 TransInv SharedVAddr SharedPAddr htag hplat hnoSL htrans _ _ _ s res s' hinv htrans_s hram hrun
        | _ => simp [isCapStoreInstr] at hcs
      | _ => simp [isCapStoreInstr] at hcs

/-- **Full-ISA Single-Step Local-Capability Non-Leakage (ALL 386 Instructions)**:
    Starting from a compartment state satisfying `FullUnprivInv Auth s0 s`, `TransInv s`,
    and `RamGlobalOn SharedPAddr s` (every tagged slot in `SharedPAddr` is global) with
    `AuthHasNoASR Auth`, `AuthHasNoSLOn Auth SharedVAddr`, and
    `SharedAddrTranslation TransInv SharedVAddr SharedPAddr`,
    EVERY instruction `instr : LeanRV64D.instruction` preserves BOTH `FullUnprivInv Auth s0`
    and `RamGlobalOn SharedPAddr` — no local capability (`g = 0#1`) can ever be stored
    with its tag set into `SharedPAddr`. -/
theorem execute_all_local_cap_non_leakage
    (Auth : AuthoritySet) (s0 : State) (TransInv : State → Prop)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation TransInv SharedVAddr SharedPAddr)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (htidc : ReadableTidcBounded Auth s)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (htrans_s : TransInv s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' ∧ RamGlobalOn SharedPAddr s' :=
  ⟨execute_all_unpriv_monotonicity Auth s0 htag hplat hno_asr hUnsealClosed instr s res s' htidc hfull hpcc_tag hrun,
   execute_all_preserves_ramGlobalOn Auth s0 TransInv SharedVAddr SharedPAddr htag hplat hnoSL htrans instr s res s' hfull.unpriv htrans_s hram hrun⟩

end CheriProofs
