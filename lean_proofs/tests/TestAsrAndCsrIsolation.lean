/-
  Tests.TestAsrAndCsrIsolation
  ============================
  Regression tests for Access System Registers (`PCC.ASR`) enforcement,
  privileged CSR isolation, and `mtvec`/`stvec` trap-vector bounds safety.

  Main theorems under test:
    - `CheriProofs.check_CSR_ASR_iff` (`CheriProofs/AsrEnforcement.lean`)
    - `CheriProofs.execute_MRET_without_asr_illegal`,
      `CheriProofs.execute_SRET_without_asr_illegal`,
      `CheriProofs.execute_CSRReg_without_asr_illegal`,
      `CheriProofs.execute_CBO_INVAL_without_asr_illegal`
      (`CheriProofs/AsrEnforcement.lean`)
    - `CheriProofs.prepare_trap_vector_bounded` (`CheriProofs/CsrAndTraps.lean`)

  See also `tests/negative/TestAsrBugRejected.lean` for a negative compile-failure
  test where Lean rejects `execute_MRET_buggy_no_asr_check`.
-/

import TestCommon
import CheriProofs.CsrAndTraps
import CheriProofs.AsrEnforcement
import CheriProofs.MemAndFetchSafety
import CheriProofs.CapMonotonicity

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.AsrAndCsrIsolation

/-! ### 1. Injected Bug — `check_CSR_ASR` Missing `ASR` Check on `utidc` Writes -/

/-- **Injected Bug (`check_CSR_ASR`)**: treats Zstid CSRs (`utidc`/`stidc`/`mtidc`)
    as never requiring `ASR` even on writes (`isWrite = true`), omitting `pure isWrite`. -/
def check_CSR_ASR_buggy_utidc_write (csr : BitVec 12) (_isWrite : Bool) : SailM Bool := do
  let requires_asr ←
    if ← is_zstid_csr csr then pure false
    else pure (Functions.not (check_CSR_priv csr .User))
  pure ((← pcc_access_system_regs ()) || Functions.not requires_asr)

theorem buggy_check_CSR_ASR_utidc_write_caught :
    ¬ (∀ (csr : BitVec 12) (isWrite : Bool) (s : State) (hasAsr : Bool) (res : Bool) (s' : State),
        (pcc_access_system_regs ()).run s = .ok hasAsr s →
        (check_CSR_ASR_buggy_utidc_write csr isWrite).run s = .ok res s' →
        res = (hasAsr || !(csrRequiresAsr csr isWrite))) := by
  intro hspec
  let s0 := singleRegState Register.PCC nonAsrCap
  have hpcc : s0.regs.get? Register.PCC = some nonAsrCap := singleRegState_get Register.PCC nonAsrCap
  have hno_asr : (pcc_access_system_regs ()).run s0 = .ok false s0 := by
    unfold pcc_access_system_regs
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [readReg_app hpcc]; dsimp only
    exact (pureSail_canASR nonAsrCap).transfer (s := default) rfl s0
  have hrun : (check_CSR_ASR_buggy_utidc_write 0x07F#12 true).run s0 = .ok true s0 := by
    unfold check_CSR_ASR_buggy_utidc_write
    rw [esm_bind_ok (is_zstid_csr_iff 0x07F#12 s0)]
    have hz : ((0x07F#12 == 0x37F#12) || (0x07F#12 == 0x17F#12) || (0x07F#12 == 0x07F#12)) = true := rfl
    rw [hz]
    simp only [↓reduceIte, pure_bind]
    rw [esm_bind_ok hno_asr]
    rfl
  have hres := hspec 0x07F#12 true s0 false true s0 hno_asr hrun
  exact absurd hres (by decide)

/-! ### 2. Injected Bug — `execute_MRET` Missing `ext_check_system_priv ()` (`ASR`) -/

/-- **Injected Bug (`execute_MRET`)**: checks only `cur_privilege () != Machine`
    and drops the `ext_check_system_priv ()` (`PCC.ASR`) check.
    Tested for compile-time proof rejection in `tests/negative/TestAsrBugRejected.lean`. -/
def execute_MRET_buggy_no_asr_check (_ : Unit) : SailM ExecutionResult := do
  if bne (← cur_privilege ()) .Machine then
    pure (.Illegal_Instruction ())
  else
    set_next_pc (← exception_handler (← cur_privilege ()) (.CTL_MRET ()) (← readReg Register.PC))
    pure RETIRE_SUCCESS

/-! ### 3. Real Sail Witness — `prepare_trap_vector` Requires `mtvec` Range Check -/

private def smallEdgeMtvec : Capability :=
  { root_cap with internal_exponent := false, E := 0, B := 0#14, T := 0x100#14, address := 0x2FFD#64 }

/-- **Real Sail Witness (`prepare_trap_vector`)**:
    Demonstrates why `prepare_trap_vector_bounded` requires the vectored-offset
    representability precondition: on an unvalidated edge `mtvec_y` with bounds
    `[0, 0x100)` at address `0x2FFD`, vectored interrupt `mcause = 0x8000...0001`
    adds `+4` without `setCapAddrChecked`, wrapping bounds to `[0x4000, 0x4100)`
    while keeping `tag = true`. -/
theorem real_prepare_trap_vector_requires_mtvec_range_check :
    ¬ ValidTvecCap smallEdgeMtvec ∧
    ¬ (∀ (Auth : AuthoritySet) (p : Privilege) (c : BitVec 64),
        PreservesInv (AllCapsBoundedBy Auth) (prepare_trap_vector p c) (fun _ => True)) := by
  refine ⟨?_, ?_⟩
  · intro hvt
    have hbd := (hvt rfl).2.2.2 (by decide)
    have h1 : capBounds { smallEdgeMtvec with
        address := _update_Mtvec_Mode (Mk_Mtvec smallEdgeMtvec.address) 0#2 + (13#64 <<< 2) } =
        some (0x4000, 0x4100) := by decide
    have h2 : capBounds smallEdgeMtvec = some (0, 0x100) := by decide
    rw [h1, h2] at hbd; cases hbd
  intro hspec
  let Auth : AuthoritySet := derivableFrom (fun cap => cap = smallEdgeMtvec)
  let s0 : State :=
    { (singleRegState Register.mtvec_y smallEdgeMtvec) with
      regs := (singleRegState Register.mtvec_y smallEdgeMtvec).regs.insert Register.debug_mode_active false }
  have hcb_m : capBounds smallEdgeMtvec = some (0, 0x100) := by decide
  have hwf_m : capWellFormed smallEdgeMtvec := fun _ => by decide
  have hall0 : AllCapsBoundedBy Auth s0 := fun r v hget => by
    unfold s0 singleRegState at hget; rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.debug_mode_active = r := eq_of_beq h; subst hr; cases hget; trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.mtvec_y = r := eq_of_beq h; subst hr; cases hget
        exact Or.inr ⟨smallEdgeMtvec, rfl, capLeq_refl_of_bounds hwf_m (fun _ => ⟨0, 0x100, hcb_m⟩)⟩
      · simp at hget
  let mcause1 : BitVec 64 := 0x8000000000000001#64
  let corrupted : Capability := { smallEdgeMtvec with address := 0x3000#64 }
  let s1 : State := { s0 with regs := s0.regs.insert Register.nextPCC corrupted }
  have hcb_c : capBounds corrupted = some (0x4000, 0x4100) := by decide
  have hmtvec : s0.regs.get? Register.mtvec_y = some smallEdgeMtvec := by
    unfold s0 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hrun : (prepare_trap_vector .Machine mcause1).run s0 = .ok 0x3000#64 s1 := by
    unfold prepare_trap_vector; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [readReg_app hmtvec]; dsimp only
    rw [show tvec_addr (Mk_Mtvec smallEdgeMtvec.address) mcause1 = some 0x3000#64 by decide]; dsimp only
    simp only [EStateM.bind]; rw [readReg_app (regs_get_insert_self _ _ _)]; dsimp only
    simp only [Functions.not, Bool.not_false, ↓reduceIte]
    rw [set_next_pcc_eval s0 hcb_c]; rfl
  rcases (hspec Auth .Machine mcause1 s0 0x3000#64 s1 hall0 hrun).1 Register.nextPCC corrupted (regs_get_insert_self _ _ _) with
      h0 | ⟨_, rfl, hle⟩
  · cases h0
  · obtain ⟨_, _, _, _, hb1, hb2, _, _⟩ := (hle rfl).2.2.2.1
    rw [hcb_c] at hb1; rw [hcb_m] at hb2; cases hb1; cases hb2; omega

/-! ### 4. Tightness Witness — Dropping `PccTagged` Breaks Unprivileged `FullUnprivInv` Preservation -/

private def untaggedPccState : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    ((((((∅ : Std.ExtDHashMap Register RegisterType).insert
      Register.PCC { root_cap with tag := false }).insert
      Register.PC 0#64).insert
      Register.mscratch_y { root_cap with address := 0x1000#64 }).insert
      Register.misa 0#64).insert
      Register.debug_mode_active false).insert
      Register.true_cur_privilege Privilege.Machine
  { (default : State) with regs := regs, mem := ∅ }

/-- **Necessity of `PccTagged s` (`ext_fetch_check_pc` invariant)**:
    Sail's `pcc_access_system_regs ()` checks `canASR PCC` without re-checking
    `PCC.tag`, relying on `ext_fetch_check_pc` rejecting untagged `PCC` during
    instruction fetch. This regression test proves BOTH halves on the same
    concrete state `s0 = untaggedPccState` (where `PCC = { root_cap with tag := false }`):
    1. **Without `PccTagged s`, unprivileged `FullUnprivInv` preservation is FALSE**:
       `pcc_access_system_regs ()` returns `true` even though `AuthHasNoASR Auth`
       holds (with empty `Auth`), so executing `CSRRW x0, mscratch, x0` directly
       through Sail's `execute` succeeds and overwrites `mscratch_y`, violating
       `PrivCapCsrsEq s0` / `FullUnprivInv Auth s0`.
    2. **Sail's instruction fetch rejects this exact state before `execute`**:
       `ext_fetch_check_pc 0 0` returns `Ext_FetchAddr_Ext_Error ()` and `fetch ()`
       immediately returns `F_Ext_Error ()`. -/
theorem untagged_pcc_breaks_monotonicity_without_fetch_guard :
    (¬ (∀ (Auth : AuthoritySet) (s0 : State)
          (_hno_asr : AuthHasNoASR Auth)
          (_hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
          (_htidc : ReadableTidcBounded Auth s0)
          (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
        FullUnprivInv Auth s0 s →
        (execute instr).run s = .ok res s' →
        FullUnprivInv Auth s0 s')) ∧
    (ext_fetch_check_pc 0#64 0#64).run untaggedPccState = .ok (.Ext_FetchAddr_Ext_Error ()) untaggedPccState ∧
    (fetch ()).run untaggedPccState = .ok (.F_Ext_Error ()) untaggedPccState := by
  let s0 := untaggedPccState
  have hpc : s0.regs.get? Register.PC = some 0#64 := by
    unfold s0 untaggedPccState; simp [Std.ExtDHashMap.get?_insert]
  have hpcc : s0.regs.get? Register.PCC = some { root_cap with tag := false } := by
    unfold s0 untaggedPccState; simp [Std.ExtDHashMap.get?_insert]
  have hdbg : s0.regs.get? Register.debug_mode_active = some false := by
    unfold s0 untaggedPccState; simp [Std.ExtDHashMap.get?_insert]
  have hpriv : s0.regs.get? Register.true_cur_privilege = some Privilege.Machine := by
    unfold s0 untaggedPccState; simp
  have hmisa : s0.regs.get? Register.misa = some 0#64 := by
    unfold s0 untaggedPccState; simp [Std.ExtDHashMap.get?_insert]
  have hmscr : s0.regs.get? Register.mscratch_y = some { root_cap with address := 0x1000#64 } := by
    unfold s0 untaggedPccState; simp [Std.ExtDHashMap.get?_insert]
  have hext_err : (ext_fetch_check_pc 0#64 0#64).run s0 = .ok (.Ext_FetchAddr_Ext_Error ()) s0 := by
    unfold ext_fetch_check_pc cheri_fetch_addr_check
    have hpcc_r : (readReg Register.PCC).run s0 = .ok { root_cap with tag := false } s0 := readReg_app hpcc
    have hdbg_r : (readReg Register.debug_mode_active).run s0 = .ok false s0 := readReg_app hdbg
    simp only [sail_assert, PreSail.sail_assert, show (2 ≤b Functions.cap_max_len) = true by decide,
               ↓reduceIte, pure_bind]
    rw [esm_bind_ok hpcc_r, esm_bind_ok hdbg_r]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [show capTaggedAndNotMalformed { root_cap with tag := false } = false by decide]
    unfold andM toBool; rfl
  refine ⟨?_, hext_err, fetch_ext_error_short_circuits s0 0#64 hpc hext_err⟩
  intro hspec
  let Auth : AuthoritySet := derivableFrom (fun _ => False)
  have hno_asr : AuthHasNoASR Auth := by
    intro c hc htag
    rcases hc with h0 | ⟨_, hfalse, _⟩
    · rw [h0] at htag; cases htag
    · exact hfalse.elim
  have hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c) := by
    intro c hc
    rcases hc with h0 | ⟨_, hfalse, _⟩
    · exact Or.inl h0
    · exact hfalse.elim
  have htidc : ReadableTidcBounded Auth s0 := by
    refine ⟨fun _ c hc => ?_, fun _ c hc => ?_⟩ <;> (
      unfold s0 untaggedPccState at hc; simp [Std.ExtDHashMap.get?_insert] at hc)
  have hbdd : StateBoundedBy Auth s0 := fun r v hget => by
    unfold s0 untaggedPccState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.true_cur_privilege = r := eq_of_beq h; subst hr; cases hget; trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.debug_mode_active = r := eq_of_beq h; subst hr; cases hget; trivial
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr : Register.misa = r := eq_of_beq h; subst hr; cases hget; trivial
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have hr : Register.mscratch_y = r := eq_of_beq h; subst hr; cases hget
            exact fun _ => by simp only [cast_eq]; decide
          · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
            · rename_i h; have hr : Register.PC = r := eq_of_beq h; subst hr; cases hget; trivial
            · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
              · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget
                exact ⟨Or.inl rfl, fun _ => rfl⟩
              · simp at hget
  have hcan : StateCanonical s0 := fun r v hget => by
    unfold s0 untaggedPccState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.true_cur_privilege = r := eq_of_beq h; subst hr; cases hget; trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.debug_mode_active = r := eq_of_beq h; subst hr; cases hget; trivial
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr : Register.misa = r := eq_of_beq h; subst hr; cases hget; trivial
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have hr : Register.mscratch_y = r := eq_of_beq h; subst hr; cases hget
            exact capCanonical_root_cap
          · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
            · rename_i h; have hr : Register.PC = r := eq_of_beq h; subst hr; cases hget; trivial
            · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
              · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget
                exact capCanonical_root_cap
              · simp at hget
  have hram : RamCapsBounded Auth s0 := by
    intro addr v o _ _ _ hrb
    change (do
      let b ← PreSail.readByte addr.toNat
      let (bytes, bool) ← PreSail.readBytes 15 (addr.toNat + 1)
      have h : 8 * 15 + 8 = 8 * 16 := by omega
      pure (h ▸ bytes.append b, bool)).run s0 = _ at hrb
    sail_step hrb => b, s1, hb
    unfold PreSail.readByte at hb
    have hget : (get : SailM State).run s0 = .ok s0 s0 := rfl
    rw [esm_bind_ok hget, Std.ExtHashMap.get?_eq_getElem?] at hb
    simp [s0, untaggedPccState, throw, throwThe, MonadExceptOf.throw, EStateM.run] at hb
    cases hb
  have hcur_m : (cur_privilege ()).run s0 = .ok Privilege.Machine s0 := by
    unfold cur_privilege
    have hdbg_r : (readReg Register.debug_mode_active).run s0 = .ok false s0 := readReg_app hdbg
    rw [esm_bind_ok hdbg_r]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact readReg_app hpriv
  have hhas_asr : (pcc_access_system_regs ()).run s0 = .ok true s0 := by
    unfold pcc_access_system_regs
    have hpcc_r : (readReg Register.PCC).run s0 = .ok { root_cap with tag := false } s0 := readReg_app hpcc
    rw [esm_bind_ok hpcc_r]
    have hb : (match (canASR { root_cap with tag := false }).run default with
        | .ok b _ => b | .error _ _ => false) = true := by decide
    cases h : (canASR { root_cap with tag := false }).run default with
    | error _ _ => rw [h] at hb; cases hb
    | ok b sd =>
      rw [h] at hb; dsimp only at hb; subst hb
      exact (pureSail_canASR _).transfer h s0
  have hchk : (check_CSR 0x340#12 Privilege.Machine true).run s0 = .ok true s0 := by
    unfold check_CSR
    have hdef : (is_CSR_defined 0x340#12).run s0 = .ok true s0 := rfl
    have hasr : (check_CSR_ASR 0x340#12 true).run s0 = .ok true s0 := by
      rw [check_CSR_ASR_iff 0x340#12 true s0 true hhas_asr]; rfl
    have htvm : (check_TVM_SATP 0x340#12 Privilege.Machine).run s0 = .ok true s0 := rfl
    have hcnt : (check_Counteren 0x340#12 Privilege.Machine).run s0 = .ok true s0 := rfl
    have hst : (check_Stimecmp 0x340#12 Privilege.Machine).run s0 = .ok true s0 := rfl
    have hsd : (check_seed_CSR 0x340#12 Privilege.Machine true).run s0 = .ok true s0 := rfl
    unfold andM toBool
    rw [esm_bind_ok hdef]; simp only [instToBoolBool]
    rw [show check_CSR_priv 0x340#12 Privilege.Machine = true by decide,
        show check_CSR_access 0x340#12 true = true by decide]
    simp only [pure_bind]
    rw [esm_bind_ok hasr, esm_bind_ok htvm, esm_bind_ok hcnt, esm_bind_ok hst]
    exact hsd
  have heff_of : ∀ (st : State),
      st.regs.get? Register.debug_mode_active = some false →
      st.regs.get? Register.misa = some 0#64 →
      (effective_cheri_mode ()).run st = .ok PointerMode.IntPtrMode st := by
    intro st hd hm
    unfold effective_cheri_mode cheri_registers_enabled currentlyEnabled
    have hdr : (readReg Register.debug_mode_active).run st = .ok false st := readReg_app hd
    have hmr : (readReg Register.misa).run st = .ok 0#64 st := readReg_app hm
    have hcre : (do
        let d ← readReg Register.debug_mode_active
        if d = true then pure true
        else
          (pure (hartSupports .Ext_Y) <&&> (do pure (_get_Misa_Y (← readReg Register.misa) == 1#1))) <&&>
          (do feature_enabled_for_priv (← cur_privilege ())
                (BitVec.access (_get_MEnvcfg_Y (← readReg Register.menvcfg)) 0)
                (BitVec.access (_get_SEnvcfg_Y (← readReg Register.senvcfg)) 0))).run st = .ok false st := by
      rw [esm_bind_ok hdr]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hy : (pure (hartSupports .Ext_Y) <&&>
          (do pure (_get_Misa_Y (← readReg Register.misa) == 1#1))).run st = .ok false st := by
        cases hartSupports .Ext_Y
        · rw [andM_pure_false]
        · rw [andM_pure_true, esm_bind_ok hmr]; rfl
      rw [andM, esm_bind_ok hy]
      rfl
    rw [esm_bind_ok hcre]
    rfl
  let s1 : State := { s0 with regs := s0.regs.insert Register.mscratch_y { root_cap with address := 0#64 } }
  have hset_mscr : (write_ylen_csr_with_xlen 0x340#12 0#64).run s0 = .ok () s1 := by
    unfold write_ylen_csr_with_xlen set_mscratch
    have hmscr_r : (readReg Register.mscratch_y).run s0 = .ok { root_cap with address := 0x1000#64 } s0 :=
      readReg_app hmscr
    have hsca : (setCapAddrChecked { root_cap with address := 0x1000#64 } 0#64 false).run s0 =
        .ok { root_cap with address := 0#64 } s0 :=
      (pureSail_setCapAddrChecked { root_cap with address := 0x1000#64 } 0#64 false).transfer (s := default) rfl s0
    have hwr : (writeReg Register.mscratch_y { root_cap with address := 0#64 }).run s0 = .ok () s1 := rfl
    have hmscr_r1 : (readReg Register.mscratch_y).run s1 = .ok { root_cap with address := 0#64 } s1 :=
      readReg_app (regs_get_insert_self _ _ _)
    simp only [bind_assoc]
    rw [esm_bind_ok hmscr_r, esm_bind_ok hsca, esm_bind_ok hwr, esm_bind_ok hmscr_r1]
    rfl
  let instr : instruction := .Make_instruction_C (.CSRReg (0x340#12, zreg, zreg, .CSRRW))
  have hrun : (execute instr).run s0 = .ok RETIRE_SUCCESS s1 := by
    dsimp only [instr, execute]
    unfold execute_CSRReg doCSR
    rw [esm_bind_ok hcur_m,
        show (csrop.CSRRW == csrop.CSRRW || zreg != zreg) = true by decide,
        esm_bind_ok hchk]
    simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               show (csrop.CSRRW == csrop.CSRRW && zreg == zreg) = true by decide]
    unfold handle_csr_op
    rw [show is_ylen_csr 0x340#12 = true by decide]
    simp only [↓reduceIte]
    rw [esm_bind_ok (heff_of s0 hdbg hmisa)]
    simp only [show (PointerMode.IntPtrMode == PointerMode.CapPtrMode) = false by decide,
               show (csr_type 0x340#12 == CSRLen.YlenNew) = false by decide,
               Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
    have hr0 : (rX_bits zreg).run s0 = .ok 0#64 s0 := rfl
    simp only [bind_assoc]
    rw [esm_bind_ok hr0]
    simp only [pure_bind]
    rw [esm_bind_ok hset_mscr]
    have hdbg1 : s1.regs.get? Register.debug_mode_active = some false := by
      unfold s1 s0 untaggedPccState; simp [Std.ExtDHashMap.get?_insert]
    have hmisa1 : s1.regs.get? Register.misa = some 0#64 := by
      unfold s1 s0 untaggedPccState; simp [Std.ExtDHashMap.get?_insert]
    rw [esm_bind_ok (heff_of s1 hdbg1 hmisa1)]
    simp only [show (PointerMode.IntPtrMode == PointerMode.CapPtrMode) = false by decide,
               Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hw0 : (wX_bits zreg zero_reg.address).run s1 = .ok () s1 := rfl
    rw [esm_bind_ok hw0]; rfl
  have hpost := hspec Auth s0 hno_asr hUnsealClosed htidc instr s0 RETIRE_SUCCESS s1
    ⟨⟨hbdd, hcan, fun _ _ => rfl, ModeRegsEq.refl s0⟩, hram⟩ hrun
  have hpriv_eq := hpost.unpriv.privCapCsrs Register.mscratch_y (by decide)
  rw [regs_get_insert_self, hmscr] at hpriv_eq
  cases hpriv_eq

/-! ### Shared Helpers for CSR Enablement & `epc` Regression Tests -/

private def stateWith2 {r1 r2 : Register} (v1 : RegisterType r1) (v2 : RegisterType r2) : State :=
  let s1 := singleRegState r1 v1
  { s1 with regs := s1.regs.insert r2 v2 }

private theorem currentlyEnabled_false_of_misa_zero {s : State}
    (hmisa : s.regs.get? Register.misa = some 0#64) :
    (currentlyEnabled .Ext_S).run s = .ok false s ∧
    (currentlyEnabled .Ext_Y).run s = .ok false s ∧
    (currentlyEnabled .Ext_Zca).run s = .ok false s := by
  have hS : (currentlyEnabled .Ext_S).run s = .ok false s := by
    unfold currentlyEnabled
    cases hartSupports .Ext_S
    · simp only [andM_pure_false]
    · simp only [andM_pure_true]; rw [esm_bind_ok (readReg_eval hmisa)]; rfl
  have hY : (currentlyEnabled .Ext_Y).run s = .ok false s := by
    unfold currentlyEnabled
    cases hartSupports .Ext_Y
    · simp only [andM_pure_false]
    · simp only [andM_pure_true]; rw [esm_bind_ok (readReg_eval hmisa)]; rfl
  have hsup_c : hartSupports .Ext_C = true := by
    rw [hartSupports]
    simp [show hartSupports .Ext_Zca = true by rw [hartSupports],
          show hartSupports .Ext_Zcd = true by rw [hartSupports],
          show Functions.xlen = 64 from rfl]
  have hZca : (currentlyEnabled .Ext_Zca).run s = .ok false s := by
    unfold currentlyEnabled
    cases hartSupports .Ext_Zca
    · simp only [andM_pure_false]
    · simp only [andM_pure_true]
      have hC : (currentlyEnabled .Ext_C).run s = .ok false s := by
        unfold currentlyEnabled
        rw [hsup_c, andM_pure_true, esm_bind_ok (readReg_eval hmisa)]; rfl
      rw [esm_bind_ok hC]
      simp [hsup_c, Functions.not]
  exact ⟨hS, hY, hZca⟩

/-! ### 5. Injected Bug — `is_CSR_defined` Missing `Ext_S`/`Ext_U` Check on `stidc`/`utidc` -/

/-- **Injected Bug (`is_CSR_defined`)**: drops `currentlyEnabled .Ext_S` /
    `currentlyEnabled .Ext_U` checks for `stidc` (`0x17F`) and `utidc` (`0x07F`). -/
def is_CSR_defined_buggy_tidc_no_S_U (csr : BitVec 12) : SailM Bool :=
  if csr == csrSTIDC || csr == csrUTIDC then cheri_registers_enabled ()
  else is_CSR_defined csr

theorem buggy_is_CSR_defined_tidc_no_S_U_caught :
    ¬ (∀ (s : State) (b : Bool) (s' : State),
        (currentlyEnabled .Ext_S).run s = .ok false s →
        (is_CSR_defined_buggy_tidc_no_S_U csrSTIDC).run s = .ok b s' →
        b = false ∧ s' = s) := by
  intro hspec
  let s0 := stateWith2 (r1 := Register.misa) 0#64 (r2 := Register.debug_mode_active) true
  have hmisa : s0.regs.get? Register.misa = some 0#64 := by
    unfold s0 stateWith2 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hdbg : s0.regs.get? Register.debug_mode_active = some true := regs_get_insert_self _ _ _
  have hnoS := (currentlyEnabled_false_of_misa_zero hmisa).1
  have hrun : (is_CSR_defined_buggy_tidc_no_S_U csrSTIDC).run s0 = .ok true s0 := by
    unfold is_CSR_defined_buggy_tidc_no_S_U cheri_registers_enabled
    simp [esm_bind_ok (readReg_eval hdbg)]
  exact absurd (hspec s0 true s0 hnoS hrun).1 (by decide)

/-! ### 6. Injected Bug — `is_CSR_defined` Missing `cheri_registers_enabled ()` on `*tidc` / `ddc` -/

/-- **Injected Bug (`is_CSR_defined`)**: omits `cheri_registers_enabled ()` gating
    for `ddc` (`0x03F`), `mtidc` (`0x37F`), `stidc` (`0x17F`), and `utidc` (`0x07F`). -/
def is_CSR_defined_buggy_tidc_no_cheri_en (csr : BitVec 12) : SailM Bool :=
  if csr == csrSTIDC then currentlyEnabled .Ext_S
  else if csr == csrUTIDC then currentlyEnabled .Ext_U
  else if csr == csrMTIDC || csr == csrDDC then pure true
  else is_CSR_defined csr

theorem buggy_is_CSR_defined_tidc_no_cheri_en_caught :
    ¬ (∀ (csr : BitVec 12) (s : State) (b : Bool) (s' : State),
        (csr = csrDDC ∨ csr = csrMTIDC ∨ csr = csrSTIDC ∨ csr = csrUTIDC) →
        (cheri_registers_enabled ()).run s = .ok false s →
        (is_CSR_defined_buggy_tidc_no_cheri_en csr).run s = .ok b s' →
        b = false ∧ s' = s) := by
  intro hspec
  let s0 := stateWith2 (r1 := Register.misa) 0#64 (r2 := Register.debug_mode_active) false
  have hmisa : s0.regs.get? Register.misa = some 0#64 := by
    unfold s0 stateWith2 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hdbg : s0.regs.get? Register.debug_mode_active = some false := regs_get_insert_self _ _ _
  have hdis : (cheri_registers_enabled ()).run s0 = .ok false s0 := by
    unfold cheri_registers_enabled andM toBool
    rw [esm_bind_ok (readReg_eval hdbg)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [esm_bind_ok (currentlyEnabled_false_of_misa_zero hmisa).2.1]; rfl
  exact absurd (hspec csrMTIDC s0 true s0 (Or.inr (Or.inl rfl)) hdis rfl).1 (by decide)

/-! ### 7. Injected Bug — `legalize_medeleg` Truncating Writable Mask to 32 Bits -/

/-- **Injected Bug (`legalize_medeleg`)**: masks `medeleg` writes with `0xFFFFFFFF#64`
    instead of `sys_medeleg_writable_bits ()`, preventing delegation of CHERI exceptions
    at bits `32..36`. -/
def legalize_medeleg_buggy_32bit (_o v : BitVec 64) : BitVec 64 :=
  _update_Medeleg_MEnvCall (Mk_Medeleg (v &&& 0xFFFFFFFF#64)) 0#1

theorem buggy_medeleg_32bit_mask_blocks_cheri_caught
    (hw : BitVec.access (sys_medeleg_writable_bits ()) 32 = 1#1) :
    ¬ (∀ (cc : CapCheckType) (o v : BitVec 64),
        let idx := num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))
        BitVec.access (legalize_medeleg_buggy_32bit o v) idx =
          (BitVec.access v idx &&& BitVec.access (sys_medeleg_writable_bits ()) idx)) := by
  intro hspec
  have h := hspec (.CapCheckType_Inst ()) 0#64 (1#64 <<< 32)
  change BitVec.access (legalize_medeleg_buggy_32bit 0#64 (1#64 <<< 32)) 32 =
      (BitVec.access (1#64 <<< 32) 32 &&& BitVec.access (sys_medeleg_writable_bits ()) 32) at h
  rw [show BitVec.access (legalize_medeleg_buggy_32bit 0#64 (1#64 <<< 32)) 32 = 0#1 by decide,
      show BitVec.access (1#64 <<< 32) 32 = 1#1 by decide, hw] at h
  exact absurd h (by decide)

/-! ### 8. Injected Bug — `read_ylen_csr 0x341` Returning Raw `mepc_y` Without `IALIGN = 32` -/

/-- **Injected Bug (`read_ylen_csr`)**: reads `Register.mepc_y` directly without
    calling `get_mepc_y ()`, skipping `align_pc` (`IALIGN = 32`) and sealed-tag clearing. -/
def read_ylen_csr_buggy_raw_mepc (csr : BitVec 12) (w : Capability) : SailM Capability :=
  if csr == csrMEPC then readReg Register.mepc_y
  else read_ylen_csr csr w

theorem buggy_read_mepc_y_raw_misses_ialign32_caught :
    ¬ (∀ (w : Capability) (s s' : State) (c' : Capability),
        (read_ylen_csr_buggy_raw_mepc csrMEPC w).run s = .ok c' s' →
        (currentlyEnabled .Ext_Zca).run s = .ok false s →
        Sail.BitVec.extractLsb c'.address 1 0 = 0#2 ∧
        (∀ raw, s.regs.get? Register.mepc_y = some raw →
          raw.sealed = true →
          Sail.BitVec.extractLsb raw.address 1 0 ≠ 0#2 →
          c'.tag = false)) := by
  intro hspec
  let badEpc : Capability := { root_cap with sealed := true, address := 0x1002#64 }
  let s0 := stateWith2 (r1 := Register.mepc_y) badEpc (r2 := Register.misa) 0#64
  have hmisa : s0.regs.get? Register.misa = some 0#64 := regs_get_insert_self _ _ _
  have hmepc : s0.regs.get? Register.mepc_y = some badEpc := by
    unfold s0 stateWith2 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hno_zca := (currentlyEnabled_false_of_misa_zero hmisa).2.2
  have hrun : (read_ylen_csr_buggy_raw_mepc csrMEPC root_cap).run s0 = .ok badEpc s0 :=
    readReg_eval hmepc
  exact absurd (hspec root_cap s0 s0 badEpc hrun hno_zca).1 (by decide)

end CheriProofs.Tests.AsrAndCsrIsolation
