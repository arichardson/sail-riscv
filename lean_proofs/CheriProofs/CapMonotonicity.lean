/-
  CheriProofs.CapMonotonicity
  ===========================
  Full-ISA closed-loop capability authority monotonicity and privileged CSR
  isolation directly over Sail's top-level executor
  `LeanRV64D.Functions.execute (instr : instruction)` — covering ALL 386
  constructors of `LeanRV64D.instruction` with zero hand-maintained opcode
  exclusion list:

    - `execute_all_monotonicity`: single-step closed-loop monotonicity and
      privileged CSR isolation across all 386 opcodes (any privilege mode).
    - `execute_all_user_step_monotonicity`: U-mode single-step monotonicity
      with ZERO assumption on `mtidc`/`stidc`.

  For multi-step traces over Sail's `try_step` (including
  hardware interrupts, fetch faults, and traps), see `CheriProofs.Sandboxing`.
-/

import CheriProofs.AllInstructions
import CheriProofs.AsrEnforcement

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open NonCapAuto

/-! ### 0. Closed-Loop `FullUnprivInv` Instances (Registers + RAM) -/

/-- Region-scoped closed-loop `UnprivCapInv` instance for `FullUnprivInvOn Region Auth s0`. -/
def UnprivCapInv.fullUnprivOn (Region : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s0 : State) (htag : TagRamContract) : UnprivCapInv where
  inv := FullUnprivInvOn Region Auth s0
  cap c := Auth.holds c ∧ CapCanonical c
  pcc_cap c := (Auth.holds c ∧ PccNotSealed c) ∧ CapCanonical c
  pcc_to_cap h := ⟨h.1.1, h.2⟩
  untagged c h hcan := ⟨Auth.untagged c h, hcan⟩
  downwardOf c1 c2 hc2 hm :=
    ⟨Auth.downward c1 c2 hc2.1 (hm.2.2 (Auth.wellFormed c2 hc2.1) (Auth.hasBounds c2 hc2.1)), hm.2.1 hc2.2⟩
  downward_pair _ _ _ ha hc _ hcan hle := ⟨Auth.downward _ _ ha.1 hle, hcan hc.2⟩
  downward_pcc c1 pcc hpcc _ hcan hle :=
    ⟨Auth.downward c1 pcc hpcc.1.1 (hle (Auth.wellFormed pcc hpcc.1.1) (Auth.hasBounds pcc hpcc.1.1) hpcc.1.2),
     hcan hpcc.2⟩
  rX_full r := fun s c s' hfull hrun => by
    have ⟨_, hc⟩ := (UnprivCapInv.unpriv Auth s0).rX_full r s c s' hfull.1 hrun
    rw [stateEq_rX_full r s c s' hrun]
    exact ⟨hfull, hc⟩
  wX_full r {v} hv := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply fullUnprivInvOn_writeReg Region Auth s0 htag _ (by decide); exact hv.1; exact hv.2)
  readPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.1.1 Register.PCC c hget, hfull.1.2.1 Register.PCC c hget⟩⟩
  readNextPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.1.1 Register.nextPCC c hget, hfull.1.2.1 Register.nextPCC c hget⟩⟩
  readDDC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.1.1 Register.ddc c hget, hfull.1.2.1 Register.ddc c hget⟩⟩
  writePC v := fullUnprivInvOn_writeReg Region Auth s0 htag Register.PC (by decide) v trivial trivial
  writeNextPC v := fullUnprivInvOn_writeReg Region Auth s0 htag Register.nextPC (by decide) v trivial trivial
  writePCC {_} hv hns := fullUnprivInvOn_writeReg Region Auth s0 htag Register.PCC (by decide) _ ⟨hv.1, hns⟩ hv.2
  writeNextPCC {_} hv := fullUnprivInvOn_writeReg Region Auth s0 htag Register.nextPCC (by decide) _ hv.1 hv.2

/-- Closed-loop `UnprivCapInv` instance for `FullUnprivInv Auth s0` (registers + RAM). -/
abbrev UnprivCapInv.fullUnpriv (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract) : UnprivCapInv :=
  UnprivCapInv.fullUnprivOn (fun _ => True) Auth s0 htag

/-- Closed-loop `UnprivMemInv` instance for `FullUnprivInv Auth s0`, assuming ONLY
    `TagRamContract` and `PlatformExterns`. Every loaded capability is `bitsToCap t b`,
    which is automatically `CapCanonical` by `capCanonical_bitsToCap`. -/
theorem UnprivMemInv.fullUnpriv (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns) :
    UnprivMemInv (UnprivCapInv.fullUnpriv Auth s0 htag) where
  auth_vaddr_ok _ _ _ _ _ := trivial
  translateAddr_inv vaddr typ :=
    ((preservesCapRegsAndRam_translateAddr htag hplat vaddr typ).toPreservesInv
      (capModeRegOnly_unprivInv Auth s0)).weaken fun tr _ => by
      cases tr with | Ok _ => exact fun _ => trivial | Err _ => exact trivial
  mem_write_cap_inv addr pbmt cap aq rl con hc :=
    mem_write_cap_pred (capModeRegOnly_unprivInv Auth s0) htag hplat addr pbmt cap aq rl con hc.1
  mem_read_cap_inv typ addr pbmt aq rl res _ :=
    (mem_read_cap_pred (R := UnprivInv Auth s0) Auth.untagged htag typ addr pbmt aq rl res).weaken
      fun r hr => by
        cases r with
        | Err _ => exact trivial
        | Ok c =>
          obtain ⟨hauth, t, b, rfl⟩ := hr
          exact ⟨hauth, capCanonical_bitsToCap t b⟩
  load_reservation_inv addr :=
    (hplat.load_reservation_capState addr).toPreservesInv (capModeRegOnly_unprivInv Auth s0)
  cancel_reservation_inv :=
    hplat.cancel_reservation_capState.toPreservesInv (capModeRegOnly_unprivInv Auth s0)

/-! ### 1. Preconditions & Privileged Instruction Monotonicity (`MRET`, `SRET`, `doCSR`) -/

/-- Authority set `Auth` grants no `ASR` (Access System Registers) permission on
    any **tagged** capability it contains. -/
def AuthHasNoASR (Auth : AuthoritySet) : Prop :=
  ∀ c, Auth.holds c → c.tag = true → ∀ s b s', (canASR c).run s = .ok b s' → b = false

/-- `PCC` is tagged — enforced by Sail's instruction fetch check
    (`ext_fetch_check_pc`; see `fetch_rvc_or_base_requires_pcc_bounds`) before
    `execute` runs whenever `debug_mode_active = false`.
    (Sail's `pcc_access_system_regs` checks `canASR PCC` without re-checking
    `PCC.tag`, relying on fetch having already rejected an untagged `PCC`.) -/
def PccTagged (s : State) : Prop :=
  ∀ c, s.regs.get? Register.PCC = some c → c.tag = true

/-- Privilege-aware read-only bound on `mtidc` and `stidc`:
    `utidc` is always readable and is already bounded in `StateBoundedBy Auth`;
    `mtidc` is readable without `ASR` only in M-mode, and `stidc` only in M/S-mode.
    In U-mode this predicate holds trivially with zero assumption on `mtidc`/`stidc`. -/
def ReadableTidcBounded (Auth : AuthoritySet) (s : State) : Prop :=
  ((cur_privilege ()).run s = .ok Privilege.Machine s →
    ∀ c, s.regs.get? Register.mtidc = some c → Auth.holds c) ∧
  (((cur_privilege ()).run s = .ok Privilege.Machine s ∨
    (cur_privilege ()).run s = .ok Privilege.Supervisor s) →
    ∀ c, s.regs.get? Register.stidc = some c → Auth.holds c)

/-- Architectural U-mode predicate: debug mode inactive and true privilege is `User`. -/
def UserMode (s : State) : Prop :=
  s.regs.get? Register.debug_mode_active = some false ∧
  s.regs.get? Register.true_cur_privilege = some Privilege.User

theorem cur_privilege_congr {s1 s2 : State}
    (hdbg : s1.regs.get? Register.debug_mode_active = s2.regs.get? Register.debug_mode_active)
    (hpriv : s1.regs.get? Register.true_cur_privilege = s2.regs.get? Register.true_cur_privilege)
    {p : Privilege} :
    (cur_privilege ()).run s1 = .ok p s1 ↔ (cur_privilege ()).run s2 = .ok p s2 := by
  have hstep : ∀ sa sb : State,
      sa.regs.get? Register.debug_mode_active = sb.regs.get? Register.debug_mode_active →
      sa.regs.get? Register.true_cur_privilege = sb.regs.get? Register.true_cur_privilege →
      (cur_privilege ()).run sa = .ok p sa → (cur_privilege ()).run sb = .ok p sb := by
    intro sa sb hd hp hr
    unfold cur_privilege at hr ⊢
    sail_step hr => dbg, s1, h1
    obtain ⟨hg1, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hr
    rw [esm_bind_ok (readReg_eval (hd ▸ hg1))]
    cases dbg with
    | true =>
      obtain ⟨rfl, _⟩ := pure_ok_iff.mp hr
      rfl
    | false =>
      obtain ⟨hg2, _⟩ := readReg_ok_elim hr
      exact readReg_eval (hp ▸ hg2)
  exact ⟨hstep s1 s2 hdbg hpriv, hstep s2 s1 hdbg.symm hpriv.symm⟩

theorem readableTidcBounded_of_eq {Auth : AuthoritySet} {s1 s2 : State}
    (h : ReadableTidcBounded Auth s1)
    (hdbg : s2.regs.get? Register.debug_mode_active = s1.regs.get? Register.debug_mode_active)
    (hpriv : s2.regs.get? Register.true_cur_privilege = s1.regs.get? Register.true_cur_privilege)
    (hmt : s2.regs.get? Register.mtidc = s1.regs.get? Register.mtidc)
    (hst : s2.regs.get? Register.stidc = s1.regs.get? Register.stidc) :
    ReadableTidcBounded Auth s2 :=
  ⟨fun hM c hc => h.1 ((cur_privilege_congr hdbg hpriv).mp hM) c (hmt ▸ hc),
   fun hMS c hc =>
     h.2 (hMS.imp (cur_privilege_congr hdbg hpriv).mp (cur_privilege_congr hdbg hpriv).mp) c (hst ▸ hc)⟩

theorem readableTidcBounded_of_userMode (Auth : AuthoritySet) {s : State} (huser : UserMode s) :
    ReadableTidcBounded Auth s := by
  have hcur_u : (cur_privilege ()).run s = .ok Privilege.User s := by
    unfold cur_privilege
    rw [esm_bind_ok (readReg_eval huser.1)]
    exact readReg_eval huser.2
  refine ⟨fun hM => ?_, fun hMS => ?_⟩
  · rw [hcur_u] at hM; cases hM
  · rcases hMS with hM | hS <;> (rw [hcur_u] at *; cases ‹_›)

private theorem pcc_access_system_regs_of_no_asr {Auth : AuthoritySet} {s : State}
    (hb : StateBoundedBy Auth s) (hpcc_tag : PccTagged s) (hno_asr : AuthHasNoASR Auth)
    {b : Bool} {s1 : State}
    (hrun : (pcc_access_system_regs ()).run s = .ok b s1) :
    b = false ∧ s1 = s := by
  unfold pcc_access_system_regs at hrun
  sail_step hrun => pcc, s0, hpcc
  obtain ⟨hget, hs0⟩ := readReg_ok_elim hpcc
  rw [hs0] at hrun
  have hpcc_auth : Auth.holds pcc := (hb Register.PCC pcc hget).1
  have hs1 : s1 = s := (pureSail_canASR pcc).toStateEq s b s1 hrun
  exact ⟨hno_asr pcc hpcc_auth (hpcc_tag pcc hget) s b s1 hrun, hs1⟩

theorem execute_MRET_full_unpriv {Region : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (hno_asr : AuthHasNoASR Auth) (u : Unit)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn Region Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute_MRET u).run s = .ok res s') :
    FullUnprivInvOn Region Auth s0 s' := by
  cases h : (pcc_access_system_regs ()).run s with
  | ok b s1 =>
    obtain ⟨hb, hs1⟩ := pcc_access_system_regs_of_no_asr hfull.1.1 hpcc_tag hno_asr h
    have hfalse : (pcc_access_system_regs ()).run s = .ok false s := by rwa [hb, hs1] at h
    have ⟨_, hs'⟩ := execute_MRET_without_asr_illegal s res s' hfalse hrun
    exact hs' ▸ hfull
  | error e s1 =>
    unfold execute_MRET at hrun
    sail_step hrun => p, s_p, hp
    rw [stateEq_cur_privilege s p s_p hp] at hrun
    sail_step hrun => cond, s_c, hcond
    rcases orM_ok_elim hcond with ⟨h1, rfl⟩ | ⟨s2, h1, h2⟩
    · rw [(pure_ok_iff.mp h1).2.symm] at hrun
      simp only [↓reduceIte, pure_ok_iff] at hrun
      exact hrun.2 ▸ hfull
    · rw [(pure_ok_iff.mp h1).2.symm] at h2
      sail_step h2 => a, sa, ha
      rw [ext_check_system_priv_eq, h] at ha; cases ha

theorem execute_SRET_full_unpriv {Region : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (hno_asr : AuthHasNoASR Auth) (u : Unit)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn Region Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute_SRET u).run s = .ok res s') :
    FullUnprivInvOn Region Auth s0 s' := by
  cases h : (pcc_access_system_regs ()).run s with
  | ok b s1 =>
    obtain ⟨hb, hs1⟩ := pcc_access_system_regs_of_no_asr hfull.1.1 hpcc_tag hno_asr h
    have hfalse : (pcc_access_system_regs ()).run s = .ok false s := by rwa [hb, hs1] at h
    have ⟨_, hs'⟩ := execute_SRET_without_asr_illegal s res s' hfalse hrun
    exact hs' ▸ hfull
  | error e s1 =>
    unfold execute_SRET at hrun
    have hfirst_eq : StateEq (do
        match ← cur_privilege () with
        | .User => pure true
        | .Supervisor =>
          pure (Functions.not (← currentlyEnabled .Ext_S)) <||>
          (do pure (_get_Mstatus_TSR (← readReg Register.mstatus) == 1#1))
        | .Machine => pure (Functions.not (← currentlyEnabled .Ext_S))) := by
      refine StateEq.bind stateEq_cur_privilege fun p => ?_
      cases p with
      | User => exact StateEq.pure _
      | Machine => exact StateEq.bind (stateEq_currentlyEnabled .Ext_S) fun _ => StateEq.pure _
      | Supervisor =>
        exact StateEq.bind (stateEq_currentlyEnabled .Ext_S) fun _ =>
          StateEq.orM (StateEq.pure _) (StateEq.bind (StateEq.readReg Register.mstatus) fun _ => StateEq.pure _)
    sail_step hrun => cond, s_c, hcond
    rcases orM_ok_elim hcond with ⟨h1, rfl⟩ | ⟨s2, h1, h2⟩
    · rw [hfirst_eq s true s_c h1] at hrun
      simp only [↓reduceIte, pure_ok_iff] at hrun
      exact hrun.2 ▸ hfull
    · rw [hfirst_eq s false s2 h1] at h2
      sail_step h2 => a, sa, ha
      rw [ext_check_system_priv_eq, h] at ha; cases ha

theorem check_CSR_err_pcc_of_requires_asr (csr : BitVec 12) (p : Privilege) (isWrite : Bool)
    (s : State) (e : Sail.Error exception) (s_err : State)
    (herr : (pcc_access_system_regs ()).run s = .error e s_err)
    (b : Bool) (s' : State)
    (hrun : (check_CSR csr p isWrite).run s = .ok b s') :
    b = false ∧ s' = s := by
  unfold check_CSR at hrun
  rcases andM_ok_elim hrun with ⟨hdef, rfl⟩ | ⟨s1, hdef, h2⟩
  · exact ⟨rfl, stateEq_is_CSR_defined csr s false s' hdef⟩
  · rw [stateEq_is_CSR_defined csr s true s1 hdef] at h2
    rcases andM_ok_elim h2 with ⟨hpriv, rfl⟩ | ⟨s2, hpriv, h3⟩
    · exact ⟨rfl, (pure_ok_iff.mp hpriv).2.symm⟩
    · rw [(pure_ok_iff.mp hpriv).2.symm] at h3
      rcases andM_ok_elim h3 with ⟨hacc, rfl⟩ | ⟨s3, hacc, h4⟩
      · exact ⟨rfl, (pure_ok_iff.mp hacc).2.symm⟩
      · rw [(pure_ok_iff.mp hacc).2.symm] at h4
        have hbad : ∀ bv s4, (check_CSR_ASR csr isWrite).run s = .ok bv s4 → False := by
          intro bv s4 hasr
          unfold check_CSR_ASR at hasr
          rw [esm_bind_ok (is_zstid_csr_iff csr s)] at hasr
          split at hasr <;> (
            simp only [pure_bind] at hasr
            sail_step hasr => a, sa, ha
            rw [herr] at ha; cases ha)
        rcases andM_ok_elim h4 with ⟨hasr, rfl⟩ | ⟨s4, hasr, _⟩
        · exact False.elim (hbad false s' hasr)
        · exact False.elim (hbad true s4 hasr)

private theorem doCSR_requires_asr_full_unpriv {Region : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (hreq : csrRequiresAsr csr isW = true)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn Region Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    FullUnprivInvOn Region Auth s0 s' := by
  cases h : (pcc_access_system_regs ()).run s with
  | ok b s1 =>
    obtain ⟨hb, hs1⟩ := pcc_access_system_regs_of_no_asr hfull.1.1 hpcc_tag hno_asr h
    have hfalse : (pcc_access_system_regs ()).run s = .ok false s := by rwa [hb, hs1] at h
    have ⟨_, hs'⟩ := doCSR_without_asr_illegal csr rs1 rd op isW isImm s res s' hreq hfalse hrun
    exact hs' ▸ hfull
  | error e s1 =>
    unfold doCSR at hrun
    sail_step hrun => p, sp, hp
    rw [stateEq_cur_privilege s p sp hp] at hrun
    sail_step hrun => ok, sok, hok
    obtain ⟨rfl, hsok⟩ := check_CSR_err_pcc_of_requires_asr csr p isW s e s1 h ok sok hok
    rw [hsok] at hrun
    simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
    exact hrun.2 ▸ hfull

private theorem is_ylen_csr_cases (csr : BitVec 12) (h : is_ylen_csr csr = true) :
    csr = 0x03F#12 ∨ csr = 0x07F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨
    (csrRequiresAsr csr false = true ∧ csrRequiresAsr csr true = true) := by
  by_cases h1 : csr = 0x03F#12; · exact Or.inl h1
  by_cases h2 : csr = 0x07F#12; · exact Or.inr (Or.inl h2)
  by_cases h3 : csr = 0x37F#12; · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : csr = 0x17F#12; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  right; right; right; right
  unfold is_ylen_csr csr_type at h
  split at h <;> first
    | exact absurd h (by decide)
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact absurd rfl h4
    | exact ⟨by decide, by decide⟩

private theorem capCanonical_with_tag (c : Capability) (t : Bool) (h : CapCanonical c) :
    CapCanonical { c with tag := t } := h

private theorem capCanonical_null_with_addr (addr : BitVec 64) :
    CapCanonical { null_cap with address := addr } := by
  dsimp only [CapCanonical, null_cap]
  decide

private theorem handle_csr_op_ddc_full_unpriv {Region : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PreservesInv (FullUnprivInvOn Region Auth s0) (handle_csr_op 0x03F#12 rs1 rd is_imm op isW isR) := by
  unfold handle_csr_op
  have hyl : is_ylen_csr 0x03F#12 = true := by decide
  simp only [hyl, ↓reduceIte]
  let U := UnprivCapInv.fullUnprivOn Region Auth s0 htag
  refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
  refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun yw _ => ?_
  cases is_imm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun wv hwv => ?_;
     · first
       | exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr _⟩
       | (cases yw
          · refine PreservesInv.bind (stateEq_rX_bits rs1).toPreservesInv fun v _ => ?_
            exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr v⟩
          · exact U.rY_bits rs1)
     · cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
         (refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun cv hcv => ?_;
          · first
            | exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr _⟩
            | exact U.readDDC
          · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
            · cases isW
              · exact PreservesInv.pure trivial
              · cases yw
                · unfold write_ylen_csr_with_xlen set_ddc_xlen
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun res _ =>
                    (by noncap_auto : NonCapRel _).toPreservesFullUnprivOn Region Auth s0
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => U.readDDC.weaken fun _ _ => trivial
                  refine PreservesInv.bind U.readDDC fun old hold => ?_
                  refine PreservesInv.bind (pureSail_setCapCSRAddr old _).toPreservesInvAny fun c' ⟨_, hle, hcan⟩ => ?_
                  exact fullUnprivInvOn_writeReg Region Auth s0 htag Register.ddc (by decide) c'
                    (Auth.downward c' old hold.1 hle) (hcan hold.2)
                · unfold write_ylen_csr set_ddc
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun res _ =>
                    (by noncap_auto : NonCapRel _).toPreservesFullUnprivOn Region Auth s0
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => U.readDDC.weaken fun _ _ => trivial
                  let stripped := { wv with tag := (wv.tag && Functions.not
                    (boundsMalformed wv || (permsMalformed wv || Functions.not (capReservedValid wv)))) }
                  have hstr_auth : Auth.holds stripped := by
                    dsimp only [stripped]
                    cases (boundsMalformed wv || (permsMalformed wv || Functions.not (capReservedValid wv)))
                    · have : { wv with tag := wv.tag && Functions.not false } = wv := by
                        cases wv; simp [Functions.not]
                      rw [this]; exact hwv.1
                    · exact Auth.untagged _ (by simp [Functions.not])
                  have hstr_can : CapCanonical stripped := capCanonical_with_tag wv _ hwv.2
                  refine PreservesInv.bind (pureSail_convertInvalidAddrCap stripped).toPreservesInvAny fun _ hc' => ?_
                  subst hc'
                  exact fullUnprivInvOn_writeReg Region Auth s0 htag Register.ddc (by decide) stripped
                    hstr_auth hstr_can
            · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
              refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
              split
              · exact U.wY_bits rd hcv
              · exact (NonCapRel.wX_bits htag rd cv.address).toPreservesFullUnprivOn Region Auth s0))

private theorem handle_csr_op_readonly_tidc_full_unpriv {Region : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (csr : BitVec 12) (hyl : is_ylen_csr csr = true)
    (hread_ok : ∀ w, PreservesInv (FullUnprivInvOn Region Auth s0) (read_ylen_csr csr w)
      (fun c => Auth.holds c ∧ CapCanonical c))
    (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isR : Bool) :
    PreservesInv (FullUnprivInvOn Region Auth s0) (handle_csr_op csr rs1 rd is_imm op false isR) := by
  unfold handle_csr_op
  simp only [hyl, ↓reduceIte]
  let U := UnprivCapInv.fullUnprivOn Region Auth s0 htag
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
         (refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun cv hcv => ?_;
          · first
            | exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr _⟩
            | exact hread_ok wv
          · refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun _ _ => ?_
            refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
            refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
            split
            · exact U.wY_bits rd hcv
            · exact (NonCapRel.wX_bits htag rd cv.address).toPreservesFullUnprivOn Region Auth s0))

theorem doCSR_full_unpriv {Region : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (htidc : ReadableTidcBounded Auth s)
    (hfull : FullUnprivInvOn Region Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    FullUnprivInvOn Region Auth s0 s' := by
  have hpriv_block : ∀ (c : BitVec 12) (p : Privilege),
      (cur_privilege ()).run s = .ok p s →
      check_CSR_priv c p = false →
      (doCSR c rs1 rd op isW isImm).run s = .ok res s' →
      FullUnprivInvOn Region Auth s0 s' := by
    intro c p hcur hpriv hrun_c
    unfold doCSR at hrun_c
    rw [esm_bind_ok hcur] at hrun_c
    sail_step hrun_c => ok, sok, hok
    have hfalse : ok = false ∧ sok = s := by
      unfold check_CSR at hok
      rcases andM_ok_elim hok with ⟨hdef, rfl⟩ | ⟨s1, hdef, h2⟩
      · exact ⟨rfl, stateEq_is_CSR_defined c s false sok hdef⟩
      · rw [stateEq_is_CSR_defined c s true s1 hdef] at h2
        rcases andM_ok_elim h2 with ⟨hp, rfl⟩ | ⟨_, hp, _⟩
        · exact ⟨rfl, (pure_ok_iff.mp hp).2.symm⟩
        · have := (pure_ok_iff.mp hp).1; rw [hpriv] at this; cases this
    obtain ⟨rfl, hsok⟩ := hfalse
    rw [hsok] at hrun_c
    simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun_c
    exact hrun_c.2 ▸ hfull
  cases hyl : is_ylen_csr csr with
  | false =>
    have hpres : PreservesInv (FullUnprivInvOn Region Auth s0) (doCSR csr rs1 rd op isW isImm) := by
      unfold doCSR
      refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
      refine PreservesInv.bind ((noncap_check_CSR htag hplat csr p isW).toPreservesFullUnprivOn Region Auth s0) fun ok _ => ?_
      split
      · exact PreservesInv.pure trivial
      · unfold handle_csr_op
        simp only [hyl, Bool.false_eq_true, ↓reduceIte]
        exact (noncap_default_handle_csr_op_non_ylen htag hplat csr hyl rs1 rd isImm op isW _).toPreservesFullUnprivOn Region Auth s0
    exact (hpres s res s' hfull hrun).1
  | true =>
    rcases is_ylen_csr_cases csr hyl with rfl | rfl | rfl | rfl | ⟨hreqF, hreqT⟩
    · have hpres : PreservesInv (FullUnprivInvOn Region Auth s0) (doCSR 0x03F#12 rs1 rd op isW isImm) := by
        unfold doCSR
        refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
        refine PreservesInv.bind ((noncap_check_CSR htag hplat 0x03F#12 p isW).toPreservesFullUnprivOn Region Auth s0) fun ok _ => ?_
        split
        · exact PreservesInv.pure trivial
        · exact handle_csr_op_ddc_full_unpriv htag hplat rs1 rd isImm op isW _
      exact (hpres s res s' hfull hrun).1
    · cases isW
      · have hpres : PreservesInv (FullUnprivInvOn Region Auth s0) (doCSR 0x07F#12 rs1 rd op false isImm) := by
          unfold doCSR
          refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
          refine PreservesInv.bind ((noncap_check_CSR htag hplat 0x07F#12 p false).toPreservesFullUnprivOn Region Auth s0) fun ok _ => ?_
          split
          · exact PreservesInv.pure trivial
          · refine handle_csr_op_readonly_tidc_full_unpriv htag 0x07F#12 (by decide) ?_ rs1 rd isImm op _
            intro _ sa c sa' hfa hra
            obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
            exact ⟨hfa, ⟨hfa.1.1 Register.utidc c hget, hfa.1.2.1 Register.utidc c hget⟩⟩
        exact (hpres s res s' hfull hrun).1
      · exact doCSR_requires_asr_full_unpriv hno_asr 0x07F#12 rs1 rd op true isImm (by decide) s res s' hfull hpcc_tag hrun
    · cases isW
      · cases hp : (cur_privilege ()).run s with
        | error e sp =>
          unfold doCSR at hrun
          simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun hp
          rw [hp] at hrun; cases hrun
        | ok p sp =>
          have hsp : sp = s := stateEq_cur_privilege s p sp hp
          rw [hsp] at hp
          cases p with
          | User => exact hpriv_block 0x37F#12 .User hp (by decide) hrun
          | Supervisor => exact hpriv_block 0x37F#12 .Supervisor hp (by decide) hrun
          | Machine =>
            unfold doCSR at hrun
            rw [esm_bind_ok hp] at hrun
            sail_step hrun => ok, sok, hok
            have hsok := (noncap_check_CSR htag hplat 0x37F#12 .Machine false).toPreservesFullUnprivOn Region Auth s0 s ok sok hfull hok
            split at hrun
            · exact (pure_ok_iff.mp hrun).2 ▸ hsok.1
            · refine (handle_csr_op_readonly_tidc_full_unpriv htag 0x37F#12 (by decide) ?_ rs1 rd isImm op _
                sok res s' hsok.1 hrun).1
              intro _ sa c sa' hfa hra
              obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
              have hget_s : s.regs.get? Register.mtidc = some c := by
                rw [hfull.1.2.2.1 Register.mtidc (by decide), ← hfa.1.2.2.1 Register.mtidc (by decide)]; exact hget
              exact ⟨hfa, ⟨htidc.1 hp c hget_s, hfa.1.2.1 Register.mtidc c hget⟩⟩
      · exact doCSR_requires_asr_full_unpriv hno_asr 0x37F#12 rs1 rd op true isImm (by decide) s res s' hfull hpcc_tag hrun
    · cases isW
      · cases hp : (cur_privilege ()).run s with
        | error e sp =>
          unfold doCSR at hrun
          simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun hp
          rw [hp] at hrun; cases hrun
        | ok p sp =>
          have hsp : sp = s := stateEq_cur_privilege s p sp hp
          rw [hsp] at hp
          cases p with
          | User => exact hpriv_block 0x17F#12 .User hp (by decide) hrun
          | Supervisor =>
            unfold doCSR at hrun
            rw [esm_bind_ok hp] at hrun
            sail_step hrun => ok, sok, hok
            have hsok := (noncap_check_CSR htag hplat 0x17F#12 .Supervisor false).toPreservesFullUnprivOn Region Auth s0 s ok sok hfull hok
            split at hrun
            · exact (pure_ok_iff.mp hrun).2 ▸ hsok.1
            · refine (handle_csr_op_readonly_tidc_full_unpriv htag 0x17F#12 (by decide) ?_ rs1 rd isImm op _
                sok res s' hsok.1 hrun).1
              intro _ sa c sa' hfa hra
              obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
              have hget_s : s.regs.get? Register.stidc = some c := by
                rw [hfull.1.2.2.1 Register.stidc (by decide), ← hfa.1.2.2.1 Register.stidc (by decide)]; exact hget
              exact ⟨hfa, ⟨htidc.2 (Or.inr hp) c hget_s, hfa.1.2.1 Register.stidc c hget⟩⟩
          | Machine =>
            unfold doCSR at hrun
            rw [esm_bind_ok hp] at hrun
            sail_step hrun => ok, sok, hok
            have hsok := (noncap_check_CSR htag hplat 0x17F#12 .Machine false).toPreservesFullUnprivOn Region Auth s0 s ok sok hfull hok
            split at hrun
            · exact (pure_ok_iff.mp hrun).2 ▸ hsok.1
            · refine (handle_csr_op_readonly_tidc_full_unpriv htag 0x17F#12 (by decide) ?_ rs1 rd isImm op _
                sok res s' hsok.1 hrun).1
              intro _ sa c sa' hfa hra
              obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
              have hget_s : s.regs.get? Register.stidc = some c := by
                rw [hfull.1.2.2.1 Register.stidc (by decide), ← hfa.1.2.2.1 Register.stidc (by decide)]; exact hget
              exact ⟨hfa, ⟨htidc.2 (Or.inl hp) c hget_s, hfa.1.2.1 Register.stidc c hget⟩⟩
      · exact doCSR_requires_asr_full_unpriv hno_asr 0x17F#12 rs1 rd op true isImm (by decide) s res s' hfull hpcc_tag hrun
    · cases isW
      · exact doCSR_requires_asr_full_unpriv hno_asr csr rs1 rd op false isImm hreqF s res s' hfull hpcc_tag hrun
      · exact doCSR_requires_asr_full_unpriv hno_asr csr rs1 rd op true isImm hreqT s res s' hfull hpcc_tag hrun

theorem execute_CSRReg_full_unpriv {Region : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (s : State) (res : ExecutionResult) (s' : State)
    (htidc : ReadableTidcBounded Auth s)
    (hfull : FullUnprivInvOn Region Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute_CSRReg csr rs1 rd op).run s = .ok res s') :
    FullUnprivInvOn Region Auth s0 s' :=
  doCSR_full_unpriv htag hplat hno_asr csr rs1 rd op _ false s res s' htidc hfull hpcc_tag hrun

theorem execute_CSRImm_full_unpriv {Region : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (imm : BitVec 5) (rd : regidx) (op : csrop)
    (s : State) (res : ExecutionResult) (s' : State)
    (htidc : ReadableTidcBounded Auth s)
    (hfull : FullUnprivInvOn Region Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute_CSRImm csr imm rd op).run s = .ok res s') :
    FullUnprivInvOn Region Auth s0 s' :=
  doCSR_full_unpriv htag hplat hno_asr csr (.Regidx imm) rd op _ true s res s' htidc hfull hpcc_tag hrun

/-! ### 2. Full-ISA Headline Monotonicity & Privileged CSR Isolation Theorems -/

private theorem execute_all_non_priv_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) (hnot_priv : isPrivInstr instr = false) :
    PreservesInv (FullUnprivInv Auth s0) (execute instr) := by
  let ctx : UnprivStepCtx (UnprivCapInv.fullUnpriv Auth s0 htag) :=
    ⟨UnprivMemInv.fullUnpriv Auth s0 htag hplat,
     boundsNarrowingClosed_unpriv Auth s0,
     fun _ ⟨ha, hc⟩ => ⟨hsentry _ ha, hc⟩⟩
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_execute_o1 (UnprivCapInv.fullUnpriv Auth s0 htag), ctx
  all_goals (simp [isPrivInstr] at hnot_priv)

/-- Shared case split for the 4 privileged instructions (`MRET`, `SRET`, `CSRReg`, `CSRImm`). -/
private theorem execute_priv_dispatch (Auth : AuthoritySet) (s0 : State)
    (hno_asr : AuthHasNoASR Auth)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hcsr_reg : ∀ csr rs1 rd op,
      (execute (.Make_instruction_C (.CSRReg (csr, rs1, rd, op)))).run s = .ok res s' →
      FullUnprivInv Auth s0 s')
    (hcsr_imm : ∀ csr imm rd op,
      (execute (.Make_instruction_C (.CSRImm (csr, imm, rd, op)))).run s = .ok res s' →
      FullUnprivInv Auth s0 s')
    (instr : instruction) (hpriv : isPrivInstr instr = true)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
  cases instr with
  | Make_instruction_M sub =>
    cases sub with
    | MRET arg => exact execute_MRET_full_unpriv hno_asr arg s res s' hfull hpcc_tag hrun
    | _ => simp [isPrivInstr] at hpriv
  | Make_instruction_S sub =>
    cases sub with
    | SRET arg => exact execute_SRET_full_unpriv hno_asr arg s res s' hfull hpcc_tag hrun
    | _ => simp [isPrivInstr] at hpriv
  | Make_instruction_C sub =>
    cases sub with
    | CSRReg arg =>
      rcases arg with ⟨csr, rs1, rd, op⟩
      exact hcsr_reg csr rs1 rd op hrun
    | CSRImm arg =>
      rcases arg with ⟨csr, imm, rd, op⟩
      exact hcsr_imm csr imm rd op hrun
    | _ => simp [isPrivInstr] at hpriv
  | _ => simp [isPrivInstr] at hpriv

/-- **Full-ISA Single-Step Authority Monotonicity & Privileged CSR Isolation
    (ALL 386 Instructions)**:
    Executing ANY instruction `instr : LeanRV64D.instruction` via Sail's top-level
    executor `execute instr` preserves `FullUnprivInv Auth s0` (`StateBoundedBy Auth`,
    `StateCanonical`, all 8 M/S-mode privileged capability CSRs equal to `s0`,
    `ModeRegsEq s0`, AND `RamCapsBounded Auth` across every tagged 16-byte RAM slot),
    assuming only:
    - `TagRamContract` and `PlatformExterns` (fault-free memory/platform hardware),
    - `AuthHasNoASR Auth` (no reachable tagged capability grants `ASR`),
    - `PccTagged s` (enforced by Sail's `ext_fetch_check_pc` before `execute`),
    - `hsentry` (sentry unsealing closure for `JALR_capmode`; see `SentryDiscipline`
      for single-step `JALR_capmode` without `hsentry`), and
    - `ReadableTidcBounded Auth s` (`mtidc` in `Auth` if M-mode, `stidc` in `Auth`
      if M/S-mode; holds trivially in U-mode). -/
theorem execute_all_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (htidc : ReadableTidcBounded Auth s)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
  cases hpriv : isPrivInstr instr with
  | false =>
    exact (execute_all_non_priv_monotonicity Auth s0 htag hplat hsentry instr hpriv s res s' hfull hrun).1
  | true =>
    exact execute_priv_dispatch Auth s0 hno_asr s res s' hfull hpcc_tag
      (fun csr rs1 rd op hr => execute_CSRReg_full_unpriv htag hplat hno_asr csr rs1 rd op s res s' htidc hfull hpcc_tag hr)
      (fun csr imm rd op hr => execute_CSRImm_full_unpriv htag hplat hno_asr csr imm rd op s res s' htidc hfull hpcc_tag hr)
      instr hpriv hrun

/-- **Full-ISA U-Mode Single-Step Authority Monotonicity (ALL 386 Instructions,
    Zero `mtidc`/`stidc` Assumption)**:
    In U-mode (`UserMode s`) with a tagged `PCC` (`PccTagged s`), EVERY instruction
    `instr : LeanRV64D.instruction` preserves `FullUnprivInv Auth s0` with NO
    assumption on `mtidc` or `stidc`, because `ReadableTidcBounded Auth s` holds
    trivially in U-mode (`check_CSR_priv` blocks U-mode reads of `mtidc`/`stidc`). -/
theorem execute_all_user_step_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s) (huser : UserMode s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' :=
  execute_all_monotonicity Auth s0 htag hplat hno_asr hsentry
    instr s res s' (readableTidcBounded_of_userMode Auth huser) hfull hpcc_tag hrun

end CheriProofs
