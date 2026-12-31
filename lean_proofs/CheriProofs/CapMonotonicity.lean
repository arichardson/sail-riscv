/-
  CheriProofs.CapMonotonicity
  ===========================
  Full-ISA closed-loop capability authority monotonicity and privileged CSR
  isolation directly over Sail's top-level executor
  `LeanRV64D.Functions.execute (instr : instruction)` — covering ALL 386
  constructors of `LeanRV64D.instruction` with zero hand-maintained opcode
  exclusion list:

    - `execute_all_monotonicity`: unconstrained full-machine monotonicity
      across all 386 opcodes and all 43 capability registers (any privilege mode).
    - `execute_all_unpriv_monotonicity` / `execute_all_user_step_monotonicity`:
      sandbox-scoped variants (the latter with ZERO assumption on `mtidc`/`stidc`).

  For unconstrained multi-step `try_step` monotonicity, see `CheriProofs.StepAndDecode`.
  For region-scoped sandboxing traces over Sail's `try_step`, see `CheriProofs.Sandboxing`.
-/

import CheriProofs.Auto.AllInstructions
import CheriProofs.AsrEnforcement
import CheriProofs.TrapAndXret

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
  pccCap c := (Auth.holds c ∧ PccNotSealed c) ∧ CapCanonical c
  pccToCap h := ⟨h.1.1, h.2⟩
  untagged c h hcan := ⟨Auth.untagged c h, hcan⟩
  downwardOf c1 c2 hc2 hm :=
    ⟨Auth.downward c1 c2 hc2.1 (hm.authorityLeStrict (Auth.wellFormed c2 hc2.1) (Auth.hasBounds c2 hc2.1)).toCapLeq, hm.preservesCanonical hc2.2⟩
  downwardOfCanon c1 c2 hc2 _ hcan hle :=
    ⟨Auth.downward c1 c2 hc2.1 (hle (Auth.wellFormed c2 hc2.1) hc2.2 (Auth.hasBounds c2 hc2.1)).1, hcan hc2.2⟩
  downwardPair _ _ _ ha hc _ hcan hle := ⟨Auth.downward _ _ ha.1 hle.1, hcan hc.2⟩
  downwardPcc c1 pcc hpcc _ hcan hle :=
    ⟨Auth.downward c1 pcc hpcc.1.1 (hle (Auth.wellFormed pcc hpcc.1.1) (Auth.hasBounds pcc hpcc.1.1) hpcc.1.2).1,
     hcan hpcc.2⟩
  rX_full r := fun s c s' hfull hrun => by
    have ⟨_, hc⟩ := (UnprivCapInv.unpriv Auth s0).rX_full r s c s' hfull.unpriv hrun
    rw [stateEq_rX_full r s c s' hrun]
    exact ⟨hfull, hc⟩
  wX_full r {v} hv := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply fullUnprivInvOn_writeReg Region Auth s0 htag _ (by decide); exact hv.1; exact hv.2)
  readPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.unpriv.bounded Register.PCC c hget, hfull.unpriv.canonical Register.PCC c hget⟩⟩
  readNextPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.unpriv.bounded Register.nextPCC c hget, hfull.unpriv.canonical Register.nextPCC c hget⟩⟩
  readDDC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.unpriv.bounded Register.ddc c hget, hfull.unpriv.canonical Register.ddc c hget⟩⟩
  writeNextPC v := fullUnprivInvOn_writeReg Region Auth s0 htag Register.nextPC (by decide) v trivial trivial
  writeNextPCC {_} hv := fullUnprivInvOn_writeReg Region Auth s0 htag Register.nextPCC (by decide) _ hv.1 hv.2

theorem UnprivCapInv.fullUnprivOn_clearG (Region : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s0 : State) (htag : TagRamContract) :
    ClosedUnderClearGlobal (UnprivCapInv.fullUnprivOn Region Auth s0 htag) :=
  fun c1 c2 hc2 hm =>
    ⟨Auth.downward c1 c2 hc2.1 (hm.authorityLe (Auth.wellFormed c2 hc2.1) (Auth.hasBounds c2 hc2.1)), hm.preservesCanonical hc2.2⟩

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
    PreservesInv.ofEquiv (fullUnprivInvOn_iff (fun _ => True) Auth s0)
      (((preservesCapRegsAndRam_translateAddr htag hplat vaddr typ).toPreservesInv
        (capModeRegOnly_unprivInv Auth s0)).weaken fun tr _ => by
        cases tr with | Ok _ => exact fun _ => trivial | Err _ => exact trivial)
  mem_write_cap_inv addr pbmt cap aq rl con hc :=
    PreservesInv.ofEquiv (fullUnprivInvOn_iff (fun _ => True) Auth s0)
      (mem_write_cap_pred (capModeRegOnly_unprivInv Auth s0) htag hplat addr pbmt cap aq rl con hc.1)
  mem_read_cap_inv typ addr pbmt aq rl res _ :=
    PreservesInv.ofEquiv (fullUnprivInvOn_iff (fun _ => True) Auth s0)
      ((mem_read_cap_pred (R := UnprivInv Auth s0) Auth.untagged htag typ addr pbmt aq rl res).weaken
        fun r hr => by
          cases r with
          | Err _ => exact trivial
          | Ok c =>
            obtain ⟨hauth, t, b, rfl⟩ := hr
            exact ⟨hauth, capCanonical_bitsToCap t b⟩)
  load_reservation_inv addr :=
    PreservesInv.ofEquiv (fullUnprivInvOn_iff (fun _ => True) Auth s0)
      ((hplat.load_reservation_capState addr).toPreservesInv (capModeRegOnly_unprivInv Auth s0))
  cancel_reservation_inv :=
    PreservesInv.ofEquiv (fullUnprivInvOn_iff (fun _ => True) Auth s0)
      (hplat.cancel_reservation_capState.toPreservesInv (capModeRegOnly_unprivInv Auth s0))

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
    obtain ⟨hb, hs1⟩ := pcc_access_system_regs_of_no_asr hfull.unpriv.bounded hpcc_tag hno_asr h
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
    obtain ⟨hb, hs1⟩ := pcc_access_system_regs_of_no_asr hfull.unpriv.bounded hpcc_tag hno_asr h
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
    obtain ⟨hb, hs1⟩ := pcc_access_system_regs_of_no_asr hfull.unpriv.bounded hpcc_tag hno_asr h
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

theorem capCanonical_null_with_addr (addr : BitVec 64) :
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
                    (Auth.downward c' old hold.1 (hle (Auth.wellFormed old hold.1)).1) (hcan hold.2)
                · unfold write_ylen_csr set_ddc
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun res _ =>
                    (by noncap_auto : NonCapRel _).toPreservesFullUnprivOn Region Auth s0
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => U.readDDC.weaken fun _ _ => trivial
                  let stripped := { wv with tag := (wv.tag && Functions.not
                    (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed wv)) }
                  have hstr_auth : Auth.holds stripped := by
                    dsimp only [stripped]
                    cases (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed wv)
                    · have : { wv with tag := wv.tag && Functions.not false } = wv := by
                        cases wv; simp [Functions.not]
                      rw [this]; exact hwv.1
                    · exact Auth.untagged _ (by simp [Functions.not])
                  have hstr_can : CapCanonical stripped := capCanonical_with_tag wv _ hwv.2
                  refine PreservesInv.bind (pureSail_convertInvalidAddrCap stripped).toPreservesInvAny
                    fun c' ⟨_, _, _, _, hwf', hcan', hle'⟩ => ?_
                  have hstr_wf : capWellFormed stripped := Auth.wellFormed stripped hstr_auth
                  have hc'_auth : Auth.holds c' :=
                    Auth.downward c' stripped hstr_auth (hle' hstr_wf hstr_can (Auth.hasBounds stripped hstr_auth)).1
                  exact fullUnprivInvOn_writeReg Region Auth s0 htag Register.ddc (by decide) c'
                    hc'_auth (hcan' hstr_can)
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
            exact ⟨hfa, ⟨hfa.unpriv.bounded Register.utidc c hget, hfa.unpriv.canonical Register.utidc c hget⟩⟩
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
                rw [hfull.unpriv.privCapCsrs Register.mtidc (by decide), ← hfa.unpriv.privCapCsrs Register.mtidc (by decide)]; exact hget
              exact ⟨hfa, ⟨htidc.1 hp c hget_s, hfa.unpriv.canonical Register.mtidc c hget⟩⟩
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
                rw [hfull.unpriv.privCapCsrs Register.stidc (by decide), ← hfa.unpriv.privCapCsrs Register.stidc (by decide)]; exact hget
              exact ⟨hfa, ⟨htidc.2 (Or.inr hp) c hget_s, hfa.unpriv.canonical Register.stidc c hget⟩⟩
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
                rw [hfull.unpriv.privCapCsrs Register.stidc (by decide), ← hfa.unpriv.privCapCsrs Register.stidc (by decide)]; exact hget
              exact ⟨hfa, ⟨htidc.2 (Or.inl hp) c hget_s, hfa.unpriv.canonical Register.stidc c hget⟩⟩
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
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) (hnot_priv : isPrivInstr instr = false) :
    PreservesInv (FullUnprivInv Auth s0) (execute instr) := by
  let ctx : UnprivStepCtx (UnprivCapInv.fullUnpriv Auth s0 htag) :=
    ⟨UnprivMemInv.fullUnpriv Auth s0 htag hplat,
     UnprivCapInv.fullUnprivOn_clearG (fun _ => True) Auth s0 htag,
     boundsNarrowingClosed_unpriv Auth s0,
     fun _ ⟨ha, hc⟩ => ⟨hUnsealClosed _ ha, hc⟩⟩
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
    - `hUnsealClosed` (sentry unsealing closure for `JALR_capmode`; see `SentryDiscipline`
      for single-step `JALR_capmode` without `hUnsealClosed`), and
    - `ReadableTidcBounded Auth s` (`mtidc` in `Auth` if M-mode, `stidc` in `Auth`
      if M/S-mode; holds trivially in U-mode). -/
theorem execute_all_unpriv_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (htidc : ReadableTidcBounded Auth s)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
  cases hpriv : isPrivInstr instr with
  | false =>
    exact (execute_all_non_priv_monotonicity Auth s0 htag hplat hUnsealClosed instr hpriv s res s' hfull hrun).1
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
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s) (huser : UserMode s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' :=
  execute_all_unpriv_monotonicity Auth s0 htag hplat hno_asr hUnsealClosed
    instr s res s' (readableTidcBounded_of_userMode Auth huser) hfull hpcc_tag hrun

/-! ### 3. Unconstrained Full-Machine Capability Monotonicity (`FullCapStateInv`) -/

/-- `PCC` is unsealed whenever present (established by `tick_pc`/`force_pc` and
    preserved by every `execute` instruction). -/
def PccUnsealed (s : State) : Prop :=
  ∀ pcc, s.regs.get? Register.PCC = some pcc → PccNotSealed pcc

/-- Unconstrained full-machine capability state invariant across ALL privilege
    modes (M/S/U), ALL 12-bit CSRs, with or without `ASR`, and with or without
    `debug_mode_active`:
    - `regsBounded`: every capability register (all 43, including
      `mtvec_y`, `stvec_y`, `mepc_y`, `sepc_y`, `mscratch_y`, `sscratch_y`,
      `mtidc`, `stidc`, `utidc`, `ddc`, `PCC`, `nextPCC`, and GPRs) satisfies `P`.
    - `canonical`: every capability register is canonically represented.
    - `ramBounded`: every tagged 16-byte RAM slot satisfies `P`.
    - `validTvec`: `mtvec_y` and `stvec_y` have bounded `TV_Vector` ranges.
    - `pcPccCoupled`: `PCC.address = PC`.
    - `pccUnsealed`: `PCC` is unsealed. -/
structure MachineCapStateInv (P : Capability → Prop) (s : State) : Prop where
  regsBounded : RegPredInv (RegCapProp P P) s
  canonical : StateCanonical s
  ramBounded : RamCapsPredOn (fun _ => True) P s
  validTvec : ValidTvec s
  pcPccCoupled : PcPccCoupled s
  pccUnsealed : PccUnsealed s

/-- Minimal capability-set closure required by `MachineCapStateInv` preservation proofs:
    satisfied by both `AuthoritySet` (via `capLeqStrict.toCapLeq`) and `StrictAuthoritySet`. -/
structure CapPredicateSpec (P : Capability → Prop) : Prop where
  untagged : ∀ c, c.tag = false → P c
  wellFormed : ∀ c, P c → capWellFormed c
  hasBounds : ∀ c, P c → c.tag = true → ∃ b t, capBounds c = some (b, t)
  downwardStrict : ∀ c1 c2, P c2 → capLeqStrict c1 c2 → P c1

theorem AuthoritySet.toCapPredicateSpec (Auth : AuthoritySet) : CapPredicateSpec Auth.holds where
  untagged := Auth.untagged
  wellFormed := Auth.wellFormed
  hasBounds := Auth.hasBounds
  downwardStrict c1 c2 hc2 hle := Auth.downward c1 c2 hc2 hle.toCapLeq

theorem StrictAuthoritySet.toCapPredicateSpec (strictAuth : StrictAuthoritySet) :
    CapPredicateSpec strictAuth.holds where
  untagged := strictAuth.untagged
  wellFormed := strictAuth.wellFormed
  hasBounds := strictAuth.hasBounds
  downwardStrict := strictAuth.downward

/-- Full-machine capability monotonicity invariant instantiated with `Auth.holds` (`capLeq`). -/
abbrev FullCapStateInv (Auth : AuthoritySet) (s : State) : Prop :=
  MachineCapStateInv Auth.holds s

theorem MachineCapStateInv.toRegCanon {P : Capability → Prop} {s : State}
    (h : MachineCapStateInv P s) : RegPredInv (RegCapProp P P) s ∧ StateCanonical s :=
  ⟨h.regsBounded, h.canonical⟩

theorem FullCapStateInv.toAllCapsBoundedCanon {Auth : AuthoritySet} {s : State}
    (h : FullCapStateInv Auth s) : AllCapsBoundedCanon Auth s :=
  h.toRegCanon

theorem NonCapStep.preserves_machineCapStateInv {P : Capability → Prop}
    (huntag : ∀ c, c.tag = false → P c) {s s' : State}
    (hstep : NonCapStep s s') (hinv : MachineCapStateInv P s) :
    MachineCapStateInv P s' := by
  have hmt : s'.regs.get? Register.mtvec_y = s.regs.get? Register.mtvec_y := by
    rcases hstep.1 Register.mtvec_y rfl with heq | ⟨_, _, huc⟩
    · exact heq
    · exact False.elim huc
  have hst : s'.regs.get? Register.stvec_y = s.regs.get? Register.stvec_y := by
    rcases hstep.1 Register.stvec_y rfl with heq | ⟨_, _, huc⟩
    · exact heq
    · exact False.elim huc
  have hpcc : s'.regs.get? Register.PCC = s.regs.get? Register.PCC := by
    rcases hstep.1 Register.PCC rfl with heq | ⟨_, _, huc⟩
    · exact heq
    · exact False.elim huc
  refine ⟨fun r v hget => ?_, fun r v hget => ?_,
          hstep.preserves_ramCapsPredOn hinv.ramBounded,
          ⟨fun v hv => hinv.validTvec.mtvec v (hmt ▸ hv),
           fun v hv => hinv.validTvec.stvec v (hst ▸ hv)⟩,
          hstep.preserves_pcPccCoupled hinv.pcPccCoupled,
          fun pcc hp => hinv.pccUnsealed pcc (hpcc ▸ hp)⟩
  · cases hcap : isCapReg r with
    | false => cases r <;> first | trivial | (simp [isCapReg] at hcap)
    | true =>
      rcases hstep.1 r hcap with heq | ⟨v0, hget0, huc⟩
      · exact hinv.regsBounded r v (heq ▸ hget)
      · rw [hget] at hget0; cases hget0
        cases r <;> first | exact False.elim huc | exact huntag _ huc.1
  · cases hcap : isCapReg r with
    | false => cases r <;> first | trivial | (simp [isCapReg] at hcap)
    | true =>
      rcases hstep.1 r hcap with heq | ⟨v0, hget0, huc⟩
      · exact hinv.canonical r v (heq ▸ hget)
      · rw [hget] at hget0; cases hget0
        cases r <;> first | exact False.elim huc | exact huc.2

theorem NonCapStep.preserves_fullCapStateInv {Auth : AuthoritySet} {s s' : State}
    (hstep : NonCapStep s s') (hinv : FullCapStateInv Auth s) :
    FullCapStateInv Auth s' :=
  hstep.preserves_machineCapStateInv Auth.untagged hinv

theorem NonCapRel.toPreservesMachineCapState {α : Type} {m : SailM α}
    (h : NonCapRel m) {P : Capability → Prop} (huntag : ∀ c, c.tag = false → P c) :
    PreservesInv (MachineCapStateInv P) m :=
  fun s a s' hinv hrun => ⟨(h s a s' hrun).preserves_machineCapStateInv huntag hinv, trivial⟩

theorem NonCapRel.toPreservesFullCapState {α : Type} {m : SailM α}
    (h : NonCapRel m) (Auth : AuthoritySet) : PreservesInv (FullCapStateInv Auth) m :=
  h.toPreservesMachineCapState Auth.untagged

theorem machineCapStateInv_writeReg_nonTvec_nonPcPcc {P : Capability → Prop} (htag : TagRamContract)
    (r : Register)
    (hnt_m : r ≠ Register.mtvec_y) (hnt_s : r ≠ Register.stvec_y)
    (hnpc : r ≠ Register.PC) (hnpcc : r ≠ Register.PCC)
    (v : RegisterType r)
    (hb : RegCapProp P P r v)
    (hc : RegCapProp CapCanonical CapCanonical r v) :
    PreservesInv (MachineCapStateInv P) (writeReg r v) := by
  intro s _ s' hinv hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs']
  have hne_m : (r == Register.mtvec_y) = false := beq_false_of_ne hnt_m
  have hne_s : (r == Register.stvec_y) = false := beq_false_of_ne hnt_s
  have hne_pc : (r == Register.PC) = false := beq_false_of_ne hnpc
  have hne_pcc : (r == Register.PCC) = false := beq_false_of_ne hnpcc
  refine ⟨⟨(writeReg_regPred (RegCapProp P P) r v hb s () _ hinv.regsBounded rfl).1,
           (writeReg_regPred (RegCapProp CapCanonical CapCanonical) r v hc s () _ hinv.canonical rfl).1,
           ramCapsPredOn_of_regs_update htag s _ hinv.ramBounded,
           ⟨fun c hg => hinv.validTvec.mtvec c (by simpa [Std.ExtDHashMap.get?_insert, hne_m] using hg),
            fun c hg => hinv.validTvec.stvec c (by simpa [Std.ExtDHashMap.get?_insert, hne_s] using hg)⟩,
           fun pc pcc h1 h2 => hinv.pcPccCoupled pc pcc
             (by simpa [Std.ExtDHashMap.get?_insert, hne_pc] using h1)
             (by simpa [Std.ExtDHashMap.get?_insert, hne_pcc] using h2),
           fun pcc hg => hinv.pccUnsealed pcc (by simpa [Std.ExtDHashMap.get?_insert, hne_pcc] using hg)⟩,
          trivial⟩

theorem fullCapStateInv_writeReg_nonTvec_nonPcPcc (Auth : AuthoritySet) (htag : TagRamContract)
    (r : Register)
    (hnt_m : r ≠ Register.mtvec_y) (hnt_s : r ≠ Register.stvec_y)
    (hnpc : r ≠ Register.PC) (hnpcc : r ≠ Register.PCC)
    (v : RegisterType r)
    (hb : AllCapRegBounded Auth r v)
    (hc : RegCapProp CapCanonical CapCanonical r v) :
    PreservesInv (FullCapStateInv Auth) (writeReg r v) :=
  machineCapStateInv_writeReg_nonTvec_nonPcPcc htag r hnt_m hnt_s hnpc hnpcc v hb hc

theorem machineCapStateInv_of_capRegsEq_pcEq {P : Capability → Prop} {s s' : State}
    (hinv : MachineCapStateInv P s)
    (hcap : CapRegsEq s s')
    (hpc : s'.regs.get? Register.PC = s.regs.get? Register.PC)
    (hram : RamCapsPredOn (fun _ => True) P s') :
    MachineCapStateInv P s' :=
  ⟨fun r v hget => by
      cases hr : isCapReg r with
      | false => cases r <;> first | trivial | (simp [isCapReg] at hr)
      | true => exact hinv.regsBounded r v ((hcap r hr).trans hget),
   capRegOnly_stateCanonical s s' hcap hinv.canonical,
   hram,
   ⟨fun v hg => hinv.validTvec.mtvec v ((hcap Register.mtvec_y rfl).trans hg),
    fun v hg => hinv.validTvec.stvec v ((hcap Register.stvec_y rfl).trans hg)⟩,
   fun pc pcc h1 h2 => hinv.pcPccCoupled pc pcc (hpc ▸ h1) ((hcap Register.PCC rfl).trans h2),
   fun pcc hg => hinv.pccUnsealed pcc ((hcap Register.PCC rfl).trans hg)⟩

/-- Unconstrained closed-loop `UnprivCapInv` instance for any `MachineCapStateInv P`
    whose predicate `P` satisfies `CapPredicateSpec P`. -/
def UnprivCapInv.machineCap {P : Capability → Prop} (hP : CapPredicateSpec P)
    (htag : TagRamContract) : UnprivCapInv where
  inv := MachineCapStateInv P
  cap c := P c ∧ CapCanonical c
  pccCap c := (P c ∧ PccNotSealed c) ∧ CapCanonical c
  pccToCap h := ⟨h.1.1, h.2⟩
  untagged c h hcan := ⟨hP.untagged c h, hcan⟩
  downwardOf c1 c2 hc2 hm :=
    ⟨hP.downwardStrict c1 c2 hc2.1 (hm.authorityLeStrict (hP.wellFormed c2 hc2.1) (hP.hasBounds c2 hc2.1)),
     hm.preservesCanonical hc2.2⟩
  downwardOfCanon c1 c2 hc2 _ hcan hle :=
    ⟨hP.downwardStrict c1 c2 hc2.1 (hle (hP.wellFormed c2 hc2.1) hc2.2 (hP.hasBounds c2 hc2.1)),
     hcan hc2.2⟩
  downwardPair _ _ _ ha hc _ hcan hle := ⟨hP.downwardStrict _ _ ha.1 hle, hcan hc.2⟩
  downwardPcc c1 pcc hpcc _ hcan hle :=
    ⟨hP.downwardStrict c1 pcc hpcc.1.1 (hle (hP.wellFormed pcc hpcc.1.1) (hP.hasBounds pcc hpcc.1.1) hpcc.1.2),
     hcan hpcc.2⟩
  rX_full r := fun s c s' hinv hrun => by
    have hr := stateEq_rX_full r s c s' hrun
    rw [hr] at hrun ⊢
    refine ⟨hinv, ?_⟩
    cases r; unfold LeanRV64D.Functions.rX_full at hrun; dsimp only at hrun; split at hrun
    · obtain ⟨rfl, _⟩ := pure_ok_iff.mp hrun
      exact ⟨hP.untagged zero_reg rfl, capCanonical_null_cap⟩
    all_goals
      obtain ⟨hget, _⟩ := readReg_ok_elim hrun
      exact ⟨hinv.regsBounded _ _ hget, hinv.canonical _ _ hget⟩
  wX_full r {v} hv := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply machineCapStateInv_writeReg_nonTvec_nonPcPcc htag _ (by decide) (by decide) (by decide) (by decide); exact hv.1; exact hv.2)
  readPCC := fun s c s' hinv hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hinv, ⟨hinv.regsBounded Register.PCC c hget, hinv.pccUnsealed c hget⟩, hinv.canonical Register.PCC c hget⟩
  readNextPCC := fun s c s' hinv hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hinv, hinv.regsBounded Register.nextPCC c hget, hinv.canonical Register.nextPCC c hget⟩
  readDDC := fun s c s' hinv hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hinv, hinv.regsBounded Register.ddc c hget, hinv.canonical Register.ddc c hget⟩
  writeNextPC v := machineCapStateInv_writeReg_nonTvec_nonPcPcc htag Register.nextPC
    (by decide) (by decide) (by decide) (by decide) v trivial trivial
  writeNextPCC {_} hv := machineCapStateInv_writeReg_nonTvec_nonPcPcc htag Register.nextPCC
    (by decide) (by decide) (by decide) (by decide) _ hv.1 hv.2

/-- Unconstrained closed-loop `UnprivCapInv` instance for `FullCapStateInv Auth`. -/
def UnprivCapInv.fullCap (Auth : AuthoritySet) (htag : TagRamContract) : UnprivCapInv :=
  UnprivCapInv.machineCap Auth.toCapPredicateSpec htag

theorem mem_write_cap_preserves_capRegs_pc (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (s : State) (r : MemoryOpResult Bool) (s' : State)
    (hrun : (mem_write_cap paddr pbmt cap aq rl con).run s = .ok r s') :
    CapRegsEq s s' ∧ s'.regs.get? Register.PC = s.regs.get? Register.PC := by
  unfold mem_write_cap mem_write_value_meta mem_write_value_priv_meta at hrun
  dsimp only at hrun
  generalize (capToMetadataBits cap +++ cap.address) = cb at hrun
  sail_step hrun => _, s1, h1
  have hs1 : s1 = s := by
    unfold sail_assert PreSail.sail_assert at h1
    split at h1
    · exact (pure_ok_iff.mp h1).2.symm
    · simp [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at h1
  rw [hs1] at hrun
  sail_step hrun => m, s2, h2; obtain ⟨_, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => priv, s3, h3; rw [stateEq_cur_privilege s priv s3 h3] at hrun
  sail_step hrun => ep, s4, h4
  have hs4 : s4 = s := stateEq_effectivePrivilege _ m priv s ep s4 h4
  rw [hs4] at hrun
  split at hrun
  · rw [(pure_ok_iff.mp hrun).2.symm]; exact ⟨fun _ _ => rfl, rfl⟩
  · sail_step hrun => res', s5, h5
    rw [(pure_ok_iff.mp hrun).2.symm]
    unfold checked_mem_write at h5
    split at h5
    · rw [(pure_ok_iff.mp h5).2.symm]; exact ⟨fun _ _ => rfl, rfl⟩
    · sail_step h5 => pac, s6, h6; rw [stateEq_phys_access_check _ ep pbmt paddr 16 con s pac s6 h6] at h5
      cases pac with
      | some _ => rw [(pure_ok_iff.mp h5).2.symm]; exact ⟨fun _ _ => rfl, rfl⟩
      | none =>
        sail_step h5 => mmio, s7, h7; rw [stateEq_within_mmio_writable paddr 16 s mmio s7 h7] at h5
        cases mmio with
        | true =>
          simp only [↓reduceIte] at h5
          obtain ⟨hcap, hpc, _, _, _, _⟩ := capState_mmio_write htag hplat paddr 16 _ s res' s5 h5
          exact ⟨hcap, hpc⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h5
          sail_step h5 => wk, s8, h8; rw [stateEq_write_kind_of_flags aq rl con s wk s8 h8] at h5
          simp only [ext_check_phys_mem_write] at h5
          unfold phys_mem_write at h5
          split at h5
          · rw [(pure_ok_iff.mp h5).2.symm]; exact ⟨fun _ _ => rfl, rfl⟩
          · sail_step h5 => u, s9, h9
            rw [(pure_ok_iff.mp h5).2.symm]
            cases htg : cap.tag with
            | false =>
              rw [htg] at h9
              obtain ⟨hregs, _⟩ := write_ram_tag_false_effect htag wk paddr 16 (by decide) _ s u s9 h9
              exact ⟨fun reg _ => by rw [hregs], by rw [hregs]⟩
            | true =>
              rw [htg] at h9
              have hwr : ∀ {w : Nat} (hw : w = 16) (d : BitVec (8 * w)),
                  (write_ram wk paddr w d true).run s = .ok u s9 → s9.regs = s.regs := by
                intro w hw d hr; subst hw
                cases paddr with | Physaddr waddr =>
                unfold write_ram at hr; dsimp only at hr
                sail_step hr => smw, s10, hsmw
                unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write at hsmw
                dsimp only at hsmw
                obtain ⟨mem', hwb, _, _⟩ := writeBytes_spec (n := 16) waddr.toNat d s
                rw [esm_bind_ok hwb] at hsmw
                obtain ⟨hsmw_val, hs10⟩ := pure_ok_iff.mp hsmw
                rw [← hsmw_val, ← hs10] at hr; dsimp only at hr
                sail_step hr => u', sm, hmeta
                rw [(pure_ok_iff.mp hr).2.symm]
                by_cases halign_w : Sail.BitVec.extractLsb waddr 3 0 = 0#4
                · rw [WriteRAM_Meta_tag_true_aligned_eval waddr _ halign_w] at hmeta
                  sail_step hmeta => tgb, sm1, htgb
                  rw [stateEq_is_taggable (physaddr.Physaddr waddr) 16 _ tgb sm1 htgb] at hmeta
                  exact (htag.write_regs_mem _ tgb _ () sm hmeta).1
                · exact absurd hmeta (WriteRAM_Meta_tag_true_fails_unaligned waddr 16 _ sm (Or.inr halign_w))
              have hregs := hwr rfl cb h9
              exact ⟨fun reg _ => by rw [hregs], by rw [hregs]⟩

/-- Unconstrained closed-loop `UnprivMemInv` instance for any `MachineCapStateInv P`. -/
theorem UnprivMemInv.machineCap {P : Capability → Prop} (hP : CapPredicateSpec P)
    (htag : TagRamContract) (hplat : PlatformExterns) :
    UnprivMemInv (UnprivCapInv.machineCap hP htag) where
  auth_vaddr_ok _ _ _ _ _ := trivial
  translateAddr_inv vaddr typ :=
    ((preservesCapRegsAndRam_translateAddr htag hplat vaddr typ).toNonCapRel.toPreservesMachineCapState hP.untagged).weaken
      fun tr _ => by cases tr with | Ok _ => exact fun _ => trivial | Err _ => exact trivial
  mem_write_cap_inv addr pbmt cap aq rl con hc := by
    intro s res s' hinv hrun
    have ⟨_, hram'⟩ := (mem_write_cap_pred (R := fun _ => True) (fun _ _ _ _ _ => trivial) htag hplat
      addr pbmt cap aq rl con hc.1 s res s' ⟨trivial, hinv.ramBounded⟩ hrun).1
    obtain ⟨hcap, hpc⟩ := mem_write_cap_preserves_capRegs_pc htag hplat addr pbmt cap aq rl con s res s' hrun
    exact ⟨machineCapStateInv_of_capRegsEq_pcEq hinv hcap hpc hram', trivial⟩
  mem_read_cap_inv typ addr pbmt aq rl res _ := by
    let R : State → Prop := fun s =>
      RegPredInv (RegCapProp P P) s ∧ StateCanonical s ∧ ValidTvec s ∧ PcPccCoupled s ∧ PccUnsealed s
    intro s r s' hinv hrun
    have ⟨⟨hR', hram'⟩, hr⟩ := mem_read_cap_pred (R := R) hP.untagged htag typ addr pbmt aq rl res
      s r s' ⟨⟨hinv.regsBounded, hinv.canonical, hinv.validTvec, hinv.pcPccCoupled, hinv.pccUnsealed⟩, hinv.ramBounded⟩ hrun
    exact ⟨⟨hR'.1, hR'.2.1, hram', hR'.2.2.1, hR'.2.2.2.1, hR'.2.2.2.2⟩, by
      cases r with
      | Err _ => exact trivial
      | Ok c =>
        obtain ⟨hauth, t, b, rfl⟩ := hr
        exact ⟨hauth, capCanonical_bitsToCap t b⟩⟩
  load_reservation_inv addr :=
    (hplat.load_reservation_capState addr).toNonCapRel.toPreservesMachineCapState hP.untagged
  cancel_reservation_inv :=
    hplat.cancel_reservation_capState.toNonCapRel.toPreservesMachineCapState hP.untagged

/-- Unconstrained closed-loop `UnprivMemInv` instance for `FullCapStateInv Auth`. -/
theorem UnprivMemInv.fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns) :
    UnprivMemInv (UnprivCapInv.fullCap Auth htag) :=
  UnprivMemInv.machineCap Auth.toCapPredicateSpec htag hplat

theorem machineCapStateInv_write_tvec_helper {P : Capability → Prop} (_htag : TagRamContract)
    {m : SailM Unit}
    (hb : PreservesInv (fun s => RegPredInv (RegCapProp P P) s ∧ StateCanonical s) m)
    (hvt : ∀ s s', StateCanonical s → ValidTvec s → m.run s = .ok () s' → ValidTvec s')
    (hother : ∀ s s', m.run s = .ok () s' →
      s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
      s'.regs.get? Register.PCC = s.regs.get? Register.PCC ∧
      s'.mem = s.mem ∧
      (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s)) :
    PreservesInv (MachineCapStateInv P) m := fun s _ s' hinv hrun => by
  have ⟨hbc', _⟩ := hb s () s' hinv.toRegCanon hrun
  have hvt' := hvt s s' hinv.canonical hinv.validTvec hrun
  obtain ⟨hpc, hpcc, hmem, htags⟩ := hother s s' hrun
  refine ⟨⟨hbc'.1, hbc'.2, fun addr v o _ halign hrt hrb =>
      hinv.ramBounded addr v o trivial halign ((htags _ true).mp hrt)
        ((readBytes_congr 16 addr.toNat s' s (fun _ _ => by rw [hmem]) (v, o)).mp hrb),
    hvt',
    fun pc pcc h1 h2 => hinv.pcPccCoupled pc pcc (hpc ▸ h1) (hpcc ▸ h2),
    fun pcc hg => hinv.pccUnsealed pcc (hpcc ▸ hg)⟩, trivial⟩

theorem fullCapStateInv_write_tvec_helper (Auth : AuthoritySet) (htag : TagRamContract)
    {m : SailM Unit}
    (hb : PreservesInv (AllCapsBoundedCanon Auth) m)
    (hvt : ∀ s s', StateCanonical s → ValidTvec s → m.run s = .ok () s' → ValidTvec s')
    (hother : ∀ s s', m.run s = .ok () s' →
      s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
      s'.regs.get? Register.PCC = s.regs.get? Register.PCC ∧
      s'.mem = s.mem ∧
      (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s)) :
    PreservesInv (FullCapStateInv Auth) m :=
  machineCapStateInv_write_tvec_helper htag hb hvt hother

def AllCapInv.ofSpec {P : Capability → Prop} (hP : CapPredicateSpec P) : AllCapInv where
  inv s := RegPredInv (RegCapProp P P) s ∧ StateCanonical s
  cap c := P c ∧ CapCanonical c
  downward c1 c2 hc2 _ hcan hle := ⟨hP.downwardStrict c1 c2 hc2.1 hle, hcan hc2.2⟩
  downwardOf c1 c2 hc2 _ hcan hle :=
    ⟨hP.downwardStrict c1 c2 hc2.1 (hle (hP.wellFormed c2 hc2.1) hc2.2 (hP.hasBounds c2 hc2.1)), hcan hc2.2⟩
  readY r := by
    cases r <;> exact fun s c s' ⟨hb, hc⟩ hrun => by
      obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
      exact ⟨⟨hb, hc⟩, hb _ _ hget, hc _ _ hget⟩
  writeY r v hv := by
    have hwr : ∀ (reg : Register) (val : RegisterType reg),
        RegCapProp P P reg val → RegCapProp CapCanonical CapCanonical reg val →
        PreservesInv (fun s => RegPredInv (RegCapProp P P) s ∧ StateCanonical s) (writeReg reg val) :=
      fun reg val hb hc s _ s' ⟨hsb, hsc⟩ hrun =>
        ⟨⟨(writeReg_regPred (RegCapProp P P) reg val hb s () s' hsb hrun).1,
          (writeReg_regPred (RegCapProp CapCanonical CapCanonical) reg val hc s () s' hsc hrun).1⟩, trivial⟩
    cases r with
    | mtvec_y => exact hwr .mtvec_y v hv.1 hv.2
    | stvec_y => exact hwr .stvec_y v hv.1 hv.2
    | mepc_y => exact hwr .mepc_y v hv.1 hv.2
    | sepc_y => exact hwr .sepc_y v hv.1 hv.2
    | mscratch_y => exact hwr .mscratch_y v hv.1 hv.2
    | sscratch_y => exact hwr .sscratch_y v hv.1 hv.2
    | ddc => exact hwr .ddc v hv.1 hv.2
    | mtidc => exact hwr .mtidc v hv.1 hv.2
    | stidc => exact hwr .stidc v hv.1 hv.2
    | utidc => exact hwr .utidc v hv.1 hv.2
    | nextPCC => exact hwr .nextPCC v hv.1 hv.2

theorem set_mtvec_y_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P) (htag : TagRamContract)
    (v : Capability) (hv : P v) (hcan : CapCanonical v) :
    PreservesInv (MachineCapStateInv P) (set_mtvec_y v) :=
  machineCapStateInv_write_tvec_helper htag
    (set_tvec_y_inv (AllCapInv.ofSpec hP) .mtvec_y v fun c _ hcc hle =>
      ⟨hP.downwardStrict c v hv (hle (hP.wellFormed v hv) hcan (hP.hasBounds v hv)), hcc hcan⟩)
    (fun s s' _ hvt hrun => set_mtvec_y_preserves_validTvec v s s' hcan hvt hrun)
    (fun s s' hrun => by
      unfold set_mtvec_y legalize_tvec_y at hrun; simp only [bind_assoc] at hrun
      sail_step hrun => old, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
      sail_step hrun => v', s2, h2; rw [(pureSail_convertInvalidAddrCap v s v' s2 h2).1] at hrun
      sail_step hrun => cm, s3, h3; rw [(pureSail_setCapAddrChecked v' _ false s cm s3 h3).1] at hrun
      sail_step hrun => t', s4, h4; rw [stateEq_tvec_y_vector_range_check cm s t' s4 h4] at hrun
      rw [writeReg_ok_elim hrun]
      exact ⟨by simp [Std.ExtDHashMap.get?_insert], by simp [Std.ExtDHashMap.get?_insert], rfl,
             fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)

theorem set_stvec_y_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P) (htag : TagRamContract)
    (v : Capability) (hv : P v) (hcan : CapCanonical v) :
    PreservesInv (MachineCapStateInv P) (set_stvec_y v) :=
  machineCapStateInv_write_tvec_helper htag
    (set_tvec_y_inv (AllCapInv.ofSpec hP) .stvec_y v fun c _ hcc hle =>
      ⟨hP.downwardStrict c v hv (hle (hP.wellFormed v hv) hcan (hP.hasBounds v hv)), hcc hcan⟩)
    (fun s s' _ hvt hrun => set_stvec_y_preserves_validTvec v s s' hcan hvt hrun)
    (fun s s' hrun => by
      unfold set_stvec_y legalize_tvec_y at hrun; simp only [bind_assoc] at hrun
      sail_step hrun => old, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
      sail_step hrun => v', s2, h2; rw [(pureSail_convertInvalidAddrCap v s v' s2 h2).1] at hrun
      sail_step hrun => cm, s3, h3; rw [(pureSail_setCapAddrChecked v' _ false s cm s3 h3).1] at hrun
      sail_step hrun => t', s4, h4; rw [stateEq_tvec_y_vector_range_check cm s t' s4 h4] at hrun
      rw [writeReg_ok_elim hrun]
      exact ⟨by simp [Std.ExtDHashMap.get?_insert], by simp [Std.ExtDHashMap.get?_insert], rfl,
             fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)

theorem set_mtvec_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P) (htag : TagRamContract) (v : BitVec 64) :
    PreservesInv (MachineCapStateInv P) (set_mtvec v) :=
  machineCapStateInv_write_tvec_helper htag
    (set_tvec_xlen_inv (AllCapInv.ofSpec hP) .mtvec_y v)
    (fun s s' hc hvt hrun => set_mtvec_preserves_validTvec v s s' hc hvt hrun)
    (fun s s' hrun => by
      unfold set_mtvec at hrun
      sail_step hrun => old1, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
      simp only [pure_bind] at hrun
      sail_step hrun => old2, s2, h2; rw [(readReg_ok_elim h2).2] at hrun
      sail_step hrun => cm, s3, h3; rw [(pureSail_setCapCSRAddr old2 _ s cm s3 h3).1] at hrun
      sail_step hrun => t', s4, h4; rw [stateEq_tvec_y_vector_range_check cm s t' s4 h4] at hrun
      rw [writeReg_ok_elim hrun]
      exact ⟨by simp [Std.ExtDHashMap.get?_insert], by simp [Std.ExtDHashMap.get?_insert], rfl,
             fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)

theorem set_stvec_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P) (htag : TagRamContract) (v : BitVec 64) :
    PreservesInv (MachineCapStateInv P) (set_stvec v) :=
  machineCapStateInv_write_tvec_helper htag
    (set_tvec_xlen_inv (AllCapInv.ofSpec hP) .stvec_y v)
    (fun s s' hc hvt hrun => set_stvec_preserves_validTvec v s s' hc hvt hrun)
    (fun s s' hrun => by
      unfold set_stvec at hrun
      sail_step hrun => old1, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
      simp only [pure_bind] at hrun
      sail_step hrun => old2, s2, h2; rw [(readReg_ok_elim h2).2] at hrun
      sail_step hrun => cm, s3, h3; rw [(pureSail_setCapCSRAddr old2 _ s cm s3 h3).1] at hrun
      sail_step hrun => t', s4, h4; rw [stateEq_tvec_y_vector_range_check cm s t' s4 h4] at hrun
      rw [writeReg_ok_elim hrun]
      exact ⟨by simp [Std.ExtDHashMap.get?_insert], by simp [Std.ExtDHashMap.get?_insert], rfl,
             fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)

theorem set_mtvec_y_fullCap (Auth : AuthoritySet) (htag : TagRamContract)
    (v : Capability) (hv : Auth.holds v) (hcan : CapCanonical v) :
    PreservesInv (FullCapStateInv Auth) (set_mtvec_y v) :=
  set_mtvec_y_machineCap Auth.toCapPredicateSpec htag v hv hcan

theorem set_stvec_y_fullCap (Auth : AuthoritySet) (htag : TagRamContract)
    (v : Capability) (hv : Auth.holds v) (hcan : CapCanonical v) :
    PreservesInv (FullCapStateInv Auth) (set_stvec_y v) :=
  set_stvec_y_machineCap Auth.toCapPredicateSpec htag v hv hcan

theorem set_mtvec_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (v : BitVec 64) :
    PreservesInv (FullCapStateInv Auth) (set_mtvec v) :=
  set_mtvec_machineCap Auth.toCapPredicateSpec htag v

theorem set_stvec_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (v : BitVec 64) :
    PreservesInv (FullCapStateInv Auth) (set_stvec v) :=
  set_stvec_machineCap Auth.toCapPredicateSpec htag v

theorem readY_machineCap {P : Capability → Prop} (r : YlenReg) :
    PreservesInv (MachineCapStateInv P) r.read (fun c => P c ∧ CapCanonical c) := by
  cases r <;> exact fun s c s' hinv hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hinv, hinv.regsBounded _ _ hget, hinv.canonical _ _ hget⟩

theorem readY_fullCap (Auth : AuthoritySet) (r : YlenReg) :
    PreservesInv (FullCapStateInv Auth) r.read (fun c => Auth.holds c ∧ CapCanonical c) :=
  readY_machineCap r

theorem writeY_nonTvec_machineCap {P : Capability → Prop} (htag : TagRamContract)
    (r : YlenReg) (hnm : r ≠ .mtvec_y) (hns : r ≠ .stvec_y)
    (v : Capability) (hv : P v ∧ CapCanonical v) :
    PreservesInv (MachineCapStateInv P) (r.write v) := by
  cases r with
  | mtvec_y => exact absurd rfl hnm
  | stvec_y => exact absurd rfl hns
  | mepc_y => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .mepc_y (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2
  | sepc_y => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .sepc_y (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2
  | mscratch_y => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .mscratch_y (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2
  | sscratch_y => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .sscratch_y (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2
  | ddc => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .ddc (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2
  | mtidc => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .mtidc (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2
  | stidc => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .stidc (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2
  | utidc => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .utidc (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2
  | nextPCC => exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag .nextPCC (by decide) (by decide) (by decide) (by decide) v hv.1 hv.2

theorem writeY_nonTvec_fullCap (Auth : AuthoritySet) (htag : TagRamContract)
    (r : YlenReg) (hnm : r ≠ .mtvec_y) (hns : r ≠ .stvec_y)
    (v : Capability) (hv : Auth.holds v ∧ CapCanonical v) :
    PreservesInv (FullCapStateInv Auth) (r.write v) :=
  writeY_nonTvec_machineCap htag r hnm hns v hv

theorem set_epc_y_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P) (htag : TagRamContract)
    (r : YlenReg) (hnm : r ≠ .mtvec_y) (hns : r ≠ .stvec_y)
    (v : Capability) (hv : P v) (hcan : CapCanonical v) :
    PreservesInv (MachineCapStateInv P)
      (do let v1 ← convertInvalidAddrCap v; let c' ← legalize_epc_y v1; r.write c') :=
  PreservesInv.bind (pureSail_convertInvalidAddrCap v).toPreservesInvAny fun v1 ⟨_, _, _, _, hwf1, hcan1, hle1⟩ => by
    unfold legalize_epc_y
    exact PreservesInv.bind (pureSail_setCapAddrChecked v1 _ true).toPreservesInvAny fun c' ⟨_, hle', _, _, hcan'⟩ =>
      writeY_nonTvec_machineCap htag r hnm hns c'
        ⟨hP.downwardStrict c' v hv (capLeqStrict_trans (hle' (hwf1 (hP.wellFormed v hv))) (hle1 (hP.wellFormed v hv) hcan (hP.hasBounds v hv))),
         hcan' (hcan1 hcan)⟩

theorem set_mepc_y_fullCap (Auth : AuthoritySet) (htag : TagRamContract)
    (v : Capability) (hv : Auth.holds v) (hcan : CapCanonical v) :
    PreservesInv (FullCapStateInv Auth) (set_mepc_y v) :=
  set_epc_y_machineCap Auth.toCapPredicateSpec htag .mepc_y (by decide) (by decide) v hv hcan

theorem set_sepc_y_fullCap (Auth : AuthoritySet) (htag : TagRamContract)
    (v : Capability) (hv : Auth.holds v) (hcan : CapCanonical v) :
    PreservesInv (FullCapStateInv Auth) (set_sepc_y v) :=
  set_epc_y_machineCap Auth.toCapPredicateSpec htag .sepc_y (by decide) (by decide) v hv hcan

theorem read_ylen_csr_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P)
    (csr : BitVec 12) (w : Capability) :
    PreservesInv (MachineCapStateInv P) (read_ylen_csr csr w) (fun c => P c ∧ CapCanonical c) := by
  unfold read_ylen_csr
  have hep : ∀ r : YlenReg, PreservesInv (MachineCapStateInv P)
      (do setCapAddrChecked (← r.read) (← align_pc (← r.read).address) true)
      (fun c => P c ∧ CapCanonical c) := fun r =>
    PreservesInv.bind (readY_machineCap r) fun c hc =>
    PreservesInv.bind (readY_machineCap r) fun _ _ =>
    PreservesInv.bind (stateEq_align_pc _).toPreservesInv fun addr _ =>
    (pureSail_setCapAddrChecked c addr true).toPreservesInvAny.weaken
      fun c' ⟨_, hle, _, _, hcan'⟩ => ⟨hP.downwardStrict c' c hc.1 (hle (hP.wellFormed c hc.1)), hcan' hc.2⟩
  split
  · exact readY_machineCap .mtvec_y
  · exact readY_machineCap .mscratch_y
  · exact hep .mepc_y
  · exact readY_machineCap .stvec_y
  · exact readY_machineCap .sscratch_y
  · exact hep .sepc_y
  · exact readY_machineCap .ddc
  · exact readY_machineCap .mtidc
  · exact readY_machineCap .stidc
  · exact readY_machineCap .utidc
  · exact preservesInv_internal_error _ _ _ _

theorem read_ylen_csr_fullCap (Auth : AuthoritySet) (csr : BitVec 12) (w : Capability) :
    PreservesInv (FullCapStateInv Auth) (read_ylen_csr csr w) (fun c => Auth.holds c ∧ CapCanonical c) :=
  read_ylen_csr_machineCap Auth.toCapPredicateSpec csr w

theorem write_ylen_csr_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P)
    (htag : TagRamContract) (csr : BitVec 12) (value : Capability) (hv : P value) (hcan : CapCanonical value) :
    PreservesInv (MachineCapStateInv P) (write_ylen_csr csr value) := by
  unfold write_ylen_csr
  let stripped := { value with tag := (value.tag && Functions.not
    (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed value)) }
  have hstr : P stripped ∧ CapCanonical stripped := by
    refine ⟨?_, hcan⟩
    dsimp only [stripped]
    cases (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed value)
    · have : { value with tag := value.tag && Functions.not false } = value := by cases value; simp [Functions.not]
      rw [this]; exact hv
    · exact hP.untagged _ (by simp [Functions.not])
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    (stateEq_csr_id_write_callback_ylen csr res.address hcsr).toPreservesInv
  have ret : ∀ r : YlenReg, isYlenCsrAddr csr → PreservesInv (MachineCapStateInv P) r.read (fun _ => isYlenCsrAddr csr) :=
    fun r hc => (readY_machineCap r).weaken fun _ _ => hc
  split
  · exact PreservesInv.bind (set_mtvec_y_machineCap hP htag stripped hstr.1 hstr.2) fun _ _ => ret .mtvec_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (writeY_nonTvec_machineCap htag .mscratch_y (by decide) (by decide) stripped hstr) fun _ _ => ret .mscratch_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (set_epc_y_machineCap hP htag .mepc_y (by decide) (by decide) stripped hstr.1 hstr.2) fun _ _ => ret .mepc_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (set_stvec_y_machineCap hP htag stripped hstr.1 hstr.2) fun _ _ => ret .stvec_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (writeY_nonTvec_machineCap htag .sscratch_y (by decide) (by decide) stripped hstr) fun _ _ => ret .sscratch_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (set_epc_y_machineCap hP htag .sepc_y (by decide) (by decide) stripped hstr.1 hstr.2) fun _ _ => ret .sepc_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind
      (PreservesInv.bind (pureSail_convertInvalidAddrCap stripped).toPreservesInvAny fun c' ⟨_, _, _, _, _, hcan', hle'⟩ =>
        writeY_nonTvec_machineCap htag .ddc (by decide) (by decide) c'
          ⟨hP.downwardStrict c' stripped hstr.1 (hle' (hP.wellFormed stripped hstr.1) hstr.2 (hP.hasBounds stripped hstr.1)), hcan' hstr.2⟩)
      fun _ _ => ret .ddc (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (writeY_nonTvec_machineCap htag .mtidc (by decide) (by decide) stripped hstr) fun _ _ => ret .mtidc (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (writeY_nonTvec_machineCap htag .stidc (by decide) (by decide) stripped hstr) fun _ _ => ret .stidc (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (writeY_nonTvec_machineCap htag .utidc (by decide) (by decide) stripped hstr) fun _ _ => ret .utidc (by simp [isYlenCsrAddr])
  · exact preservesInv_internal_error _ _ _ _

theorem write_ylen_csr_fullCap (Auth : AuthoritySet) (htag : TagRamContract)
    (csr : BitVec 12) (value : Capability) (hv : Auth.holds value) (hcan : CapCanonical value) :
    PreservesInv (FullCapStateInv Auth) (write_ylen_csr csr value) :=
  write_ylen_csr_machineCap Auth.toCapPredicateSpec htag csr value hv hcan

theorem write_ylen_csr_with_xlen_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P)
    (htag : TagRamContract) (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv (MachineCapStateInv P) (write_ylen_csr_with_xlen csr value) := by
  unfold write_ylen_csr_with_xlen
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    (stateEq_csr_id_write_callback_ylen csr res.address hcsr).toPreservesInv
  have ret : ∀ r : YlenReg, isYlenCsrAddr csr → PreservesInv (MachineCapStateInv P) r.read (fun _ => isYlenCsrAddr csr) :=
    fun r hc => (readY_machineCap r).weaken fun _ _ => hc
  have haddr : ∀ (r : YlenReg) (hnm : r ≠ .mtvec_y) (hns : r ≠ .stvec_y) (a : BitVec 64),
      PreservesInv (MachineCapStateInv P) (do let c ← r.read; r.write (← setCapAddrChecked c a false)) :=
    fun r hnm hns a => PreservesInv.bind (readY_machineCap r) fun c hc =>
      PreservesInv.bind (pureSail_setCapAddrChecked c a false).toPreservesInvAny fun c' ⟨_, hle, _, _, hcan'⟩ =>
        writeY_nonTvec_machineCap htag r hnm hns c' ⟨hP.downwardStrict c' c hc.1 (hle (hP.wellFormed c hc.1)), hcan' hc.2⟩
  have hcsr_addr : ∀ (r : YlenReg) (hnm : r ≠ .mtvec_y) (hns : r ≠ .stvec_y) (a : BitVec 64),
      PreservesInv (MachineCapStateInv P) (do let c ← r.read; r.write (← setCapCSRAddr c a)) :=
    fun r hnm hns a => PreservesInv.bind (readY_machineCap r) fun c hc =>
      PreservesInv.bind (pureSail_setCapCSRAddr c a).toPreservesInvAny fun c' ⟨_, hle, hcan'⟩ =>
        writeY_nonTvec_machineCap htag r hnm hns c' ⟨hP.downwardStrict c' c hc.1 (hle (hP.wellFormed c hc.1)), hcan' hc.2⟩
  split
  · exact PreservesInv.bind (set_mtvec_machineCap hP htag value) fun _ _ => ret .mtvec_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (haddr .mscratch_y (by decide) (by decide) value) fun _ _ => ret .mscratch_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (hcsr_addr .mepc_y (by decide) (by decide) _) fun _ _ => ret .mepc_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (set_stvec_machineCap hP htag value) fun _ _ => ret .stvec_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (haddr .sscratch_y (by decide) (by decide) value) fun _ _ => ret .sscratch_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (hcsr_addr .sepc_y (by decide) (by decide) _) fun _ _ => ret .sepc_y (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (hcsr_addr .ddc (by decide) (by decide) _) fun _ _ => ret .ddc (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (haddr .mtidc (by decide) (by decide) value) fun _ _ => ret .mtidc (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (haddr .stidc (by decide) (by decide) value) fun _ _ => ret .stidc (by simp [isYlenCsrAddr])
  · exact PreservesInv.bind (haddr .utidc (by decide) (by decide) value) fun _ _ => ret .utidc (by simp [isYlenCsrAddr])
  · exact preservesInv_internal_error _ _ _ _

theorem write_ylen_csr_with_xlen_fullCap (Auth : AuthoritySet) (htag : TagRamContract)
    (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv (FullCapStateInv Auth) (write_ylen_csr_with_xlen csr value) :=
  write_ylen_csr_with_xlen_machineCap Auth.toCapPredicateSpec htag csr value

private theorem handle_csr_op_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PreservesInv (MachineCapStateInv P) (handle_csr_op csr rs1 rd is_imm op isW isR) := by
  unfold handle_csr_op
  cases hyl : is_ylen_csr csr with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (noncap_default_handle_csr_op_non_ylen htag hplat csr hyl rs1 rd is_imm op isW isR).toPreservesMachineCapState hP.untagged
  | true =>
    simp only [↓reduceIte]
    let U := UnprivCapInv.machineCap hP htag
    refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
    refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun yw _ => ?_
    cases is_imm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (refine PreservesInv.bind (P := fun c => P c ∧ CapCanonical c) ?_ fun wv hwv => ?_;
       · first
         | exact PreservesInv.pure ⟨hP.untagged _ rfl, capCanonical_null_with_addr _⟩
         | (cases yw
            · refine PreservesInv.bind (stateEq_rX_bits rs1).toPreservesInv fun v _ => ?_
              exact PreservesInv.pure ⟨hP.untagged _ rfl, capCanonical_null_with_addr v⟩
            · exact U.rY_bits rs1)
       · cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
           (refine PreservesInv.bind (P := fun c => P c ∧ CapCanonical c) ?_ fun cv hcv => ?_;
            · first
              | exact PreservesInv.pure ⟨hP.untagged _ rfl, capCanonical_null_with_addr _⟩
              | exact read_ylen_csr_machineCap hP csr wv
            · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
              · cases isW
                · exact PreservesInv.pure trivial
                · cases yw
                  · exact write_ylen_csr_with_xlen_machineCap hP htag csr _
                  · exact write_ylen_csr_machineCap hP htag csr wv hwv.1 hwv.2
              · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
                refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
                split
                · exact U.wY_bits rd hcv
                · exact (NonCapRel.wX_bits htag rd cv.address).toPreservesMachineCapState hP.untagged))

/-- Unconstrained CSR execution for any `MachineCapStateInv P`: covers ALL 12-bit CSRs
    across ALL privilege modes (M/S/U), with or without `ASR`. -/
theorem doCSR_machineCap {P : Capability → Prop} (hP : CapPredicateSpec P)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool) :
    PreservesInv (MachineCapStateInv P) (doCSR csr rs1 rd op isW isImm) := by
  unfold doCSR
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind ((noncap_check_CSR htag hplat csr p isW).toPreservesMachineCapState hP.untagged) fun ok _ => ?_
  split
  · exact PreservesInv.pure trivial
  · exact handle_csr_op_machineCap hP htag hplat csr rs1 rd isImm op isW _

/-- Unconstrained CSR execution: covers ALL 12-bit CSRs across ALL privilege modes
    (M/S/U), with or without `ASR`, with ZERO `AuthHasNoASR`, `PccTagged`, or
    `ReadableTidcBounded` assumptions. -/
theorem doCSR_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool) :
    PreservesInv (FullCapStateInv Auth) (doCSR csr rs1 rd op isW isImm) :=
  doCSR_machineCap Auth.toCapPredicateSpec htag hplat csr rs1 rd op isW isImm

theorem prepare_xret_target_fullCap (Auth : AuthoritySet) (htag : TagRamContract)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c)) (p : Privilege) :
    PreservesInv (FullCapStateInv Auth) (prepare_xret_target p) := by
  unfold prepare_xret_target
  refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun epc_y hepc => ?_
  · cases p with
    | Machine =>
      refine PreservesInv.bind (readY_fullCap Auth .mepc_y) fun c hc =>
      PreservesInv.bind (readY_fullCap Auth .mepc_y) fun _ _ =>
      PreservesInv.bind (stateEq_align_pc _).toPreservesInv fun addr _ =>
      (pureSail_setCapAddrChecked c addr true).toPreservesInvAny.weaken
        fun c' ⟨_, hle, _, _, hcan'⟩ => ⟨Auth.downward c' c hc.1 (hle (Auth.wellFormed c hc.1)).toCapLeq, hcan' hc.2⟩
    | Supervisor =>
      refine PreservesInv.bind (readY_fullCap Auth .sepc_y) fun c hc =>
      PreservesInv.bind (readY_fullCap Auth .sepc_y) fun _ _ =>
      PreservesInv.bind (stateEq_align_pc _).toPreservesInv fun addr _ =>
      (pureSail_setCapAddrChecked c addr true).toPreservesInvAny.weaken
        fun c' ⟨_, hle, _, _, hcan'⟩ => ⟨Auth.downward c' c hc.1 (hle (Auth.wellFormed c hc.1)).toCapLeq, hcan' hc.2⟩
    | User => exact preservesInv_internal_error _ _ _ _
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
    unfold set_next_pcc
    have huns : Auth.holds (unsealCap epc_y) ∧ CapCanonical (unsealCap epc_y) := ⟨hUnsealClosed _ hepc.1, hepc.2⟩
    refine PreservesInv.bind (pureSail_convertInvalidAddrCap (unsealCap epc_y)).toPreservesInvAny
      fun c' ⟨_, _, _, _, _, hcan', hle'⟩ => ?_
    exact writeY_nonTvec_fullCap Auth htag .nextPCC (by decide) (by decide) c'
      ⟨Auth.downward c' _ huns.1 (hle' (Auth.wellFormed _ huns.1) huns.2 (Auth.hasBounds _ huns.1)).1, hcan' huns.2⟩

theorem exception_handler_xret_fullCap (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (cur_priv : Privilege) (ctl : ctl_result)
    (hctl : ctl = .CTL_MRET () ∨ ctl = .CTL_SRET ()) (pc : BitVec 64) :
    PreservesInv (FullCapStateInv Auth) (exception_handler cur_priv ctl pc) := by
  rcases hctl with rfl | rfl <;> (
    unfold exception_handler get_config_print_platform; dsimp only
    repeat (first
      | exact prepare_xret_target_fullCap Auth htag hUnsealClosed _
      | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
         · first
           | exact (by noncap_auto : NonCapRel _).toPreservesFullCapState Auth
           | exact fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.true_cur_privilege (by decide) (by decide) (by decide) (by decide) _ trivial trivial)))

theorem execute_MRET_fullCap (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c)) (u : Unit) :
    PreservesInv (FullCapStateInv Auth) (execute_MRET u) := by
  unfold execute_MRET
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  have hcond : NonCapRel (pure (p != Privilege.Machine) <||>
      (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
    unfold ext_check_system_priv pcc_access_system_regs
    noncap_auto
  refine PreservesInv.bind (hcond.toPreservesFullCapState Auth) fun c _ => ?_
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p2 _ => ?_
    refine PreservesInv.bind ((NonCapRel.readReg Register.PC).toPreservesFullCapState Auth) fun pc _ => ?_
    refine PreservesInv.bind (exception_handler_xret_fullCap Auth htag hplat hUnsealClosed p2 (.CTL_MRET ()) (.inl rfl) pc) fun npc _ => ?_
    refine PreservesInv.bind ((NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth) fun _ _ => ?_
    exact PreservesInv.pure trivial

theorem execute_SRET_fullCap (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c)) (u : Unit) :
    PreservesInv (FullCapStateInv Auth) (execute_SRET u) := by
  unfold execute_SRET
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
  refine PreservesInv.bind (hcond.toPreservesFullCapState Auth) fun c _ => ?_
  dsimp only
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
    refine PreservesInv.bind ((NonCapRel.readReg Register.PC).toPreservesFullCapState Auth) fun pc _ => ?_
    refine PreservesInv.bind (exception_handler_xret_fullCap Auth htag hplat hUnsealClosed p (.CTL_SRET ()) (.inr rfl) pc) fun npc _ => ?_
    refine PreservesInv.bind ((NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth) fun _ _ => ?_
    exact PreservesInv.pure trivial

theorem execute_CSRReg_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) :
    PreservesInv (FullCapStateInv Auth) (execute_CSRReg csr rs1 rd op) :=
  doCSR_fullCap Auth htag hplat csr rs1 rd op _ false

theorem execute_CSRImm_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (imm : BitVec 5) (rd : regidx) (op : csrop) :
    PreservesInv (FullCapStateInv Auth) (execute_CSRImm csr imm rd op) :=
  doCSR_fullCap Auth htag hplat csr (.Regidx imm) rd op _ true

/-- **Unconstrained Full-ISA Capability Monotonicity (ALL 386 Instructions)**:
    Executing ANY instruction `instr : LeanRV64D.instruction` via Sail's top-level
    executor `execute instr` preserves `FullCapStateInv Auth` across ALL privilege
    modes (M/S/U), ALL 12-bit CSRs, with or without `PCC.ASR`, and with or without
    `debug_mode_active` — assuming only `TagRamContract`, `PlatformExterns`, and
    sentry-unsealing closure `hUnsealClosed`. -/
theorem execute_all_monotonicity (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) :
    PreservesInv (FullCapStateInv Auth) (execute instr) := by
  let ctx : UnprivStepCtx (UnprivCapInv.fullCap Auth htag) :=
    ⟨UnprivMemInv.fullCap Auth htag hplat,
     fun c1 c2 hc2 hm =>
       ⟨Auth.downward c1 c2 hc2.1 (hm.authorityLe (Auth.wellFormed c2 hc2.1) (Auth.hasBounds c2 hc2.1)), hm.preservesCanonical hc2.2⟩,
     fun c newCap len exact s s' extra => boundsNarrowingClosed_unpriv Auth s c newCap len exact s s' extra,
     fun _ ⟨ha, hc⟩ => ⟨hUnsealClosed _ ha, hc⟩⟩
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_execute_o1_with (UnprivCapInv.fullCap Auth htag), ctx, CheriProofs.NonCapRel.toPreservesFullCapState
  all_goals first
    | exact execute_MRET_fullCap Auth htag hplat hUnsealClosed _
    | exact execute_SRET_fullCap Auth htag hplat hUnsealClosed _
    | exact execute_CSRReg_fullCap Auth htag hplat _ _ _ _
    | exact execute_CSRImm_fullCap Auth htag hplat _ _ _ _

end CheriProofs
