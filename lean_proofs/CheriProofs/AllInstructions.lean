/-
  CheriProofs.AllInstructions
  ===========================
  Full-ISA closed-loop security proofs directly over Sail's top-level executor
  `LeanRV64D.Functions.execute (instr : instruction)` — covering ALL 386
  constructors of `LeanRV64D.instruction` (RV64GCBVK + Zicond + Zicbo + Zicsr
  + Zfh + Zfa + Zb* + CHERI RVY64D), with ZERO hand-maintained opcode exclusion
  list:

  1. **Fast-path non-capability proof generation (`derive_noncap_execute`)**:
     Automatically proves and caches `NonCapRel` for all 335 non-capability
     `SailM` instructions (plus `read_CSR`, `check_CSR`, and `write_CSR` /
     `default_handle_csr_op` for non-YLEN CSRs) in a single bottom-up pass.
  2. **Explicit privileged instruction proofs**: `MRET`, `SRET`, and `doCSR`
     (`CSRReg` / `CSRImm`) for both `FullWellFormed` (unconditional) and
     `FullUnprivInv Auth s0` (under `AuthHasNoASR Auth`).
  3. **Exhaustive 386-instruction dispatchers over `execute (instr : instruction)`**:
     - `execute_all_well_formed` & `execute_all_trace_well_formed`
     - `execute_all_monotonicity` & `execute_all_trace_monotonicity`
     - `execute_all_user_step_monotonicity` (U-mode single-step with zero
       assumption on `mtidc`/`stidc`)
-/

import CheriProofs.NonCapAuto
import CheriProofs.MainTheorems
import CheriProofs.AsrEnforcement
import CheriProofs.TrapAndXret

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open NonCapAuto

/-! ### 0. Shared `AllCapInv` Instance for `FullWellFormed` -/

def AllCapInv.fullWF (htag : TagRamContract) : AllCapInv where
  inv := FullWellFormed
  cap := capWellFormed
  untagged _ := capWellFormed_of_tag_false
  readY r := by
    cases r <;> exact fun s c s' hfull hrun => by
      obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
      exact ⟨hfull, hfull.1 _ _ hget⟩
  writeY r v hv := by
    cases r <;> exact (by apply fullWellFormed_writeReg htag; exact hv)
  downward _ _ _ hw _ := hw

/-! ### 1. Automatic Fast-Path Non-Capability Proofs (335 Instructions + Non-YLEN CSRs) -/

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

/-! ### 2. `AuthHasNoASR`, `MRET`, and `SRET` -/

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

private theorem exception_handler_xret_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (cur_priv : Privilege) (ctl : ctl_result)
    (hctl : ctl = .CTL_MRET () ∨ ctl = .CTL_SRET ()) (pc : BitVec 64) :
    PreservesInv FullWellFormed (exception_handler cur_priv ctl pc) := by
  rcases hctl with rfl | rfl <;> (
    unfold exception_handler; dsimp only
    repeat (first
      | exact prepare_xret_target_wf_inv (AllCapInv.fullWF htag) (fun _ => capWellFormed_unsealCap) _
      | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
         · exact (by noncap_auto : NonCapRel _).toPreservesFullWF)))

theorem execute_MRET_full_wf (htag : TagRamContract) (hplat : PlatformExterns) (u : Unit) :
    PreservesInv FullWellFormed (execute_MRET u) := by
  unfold execute_MRET
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  have hcond : NonCapRel (pure (p != Privilege.Machine) <||>
      (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
    unfold ext_check_system_priv pcc_access_system_regs
    noncap_auto
  refine PreservesInv.bind hcond.toPreservesFullWF fun c _ => ?_
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p2 _ => ?_
    refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
    refine PreservesInv.bind (exception_handler_xret_full_wf htag hplat p2 (.CTL_MRET ()) (.inl rfl) pc) fun npc _ => ?_
    refine PreservesInv.bind (NonCapRel.set_next_pc htag npc).toPreservesFullWF fun _ _ => ?_
    exact PreservesInv.pure trivial

theorem execute_SRET_full_wf (htag : TagRamContract) (hplat : PlatformExterns) (u : Unit) :
    PreservesInv FullWellFormed (execute_SRET u) := by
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
  refine PreservesInv.bind hcond.toPreservesFullWF fun c _ => ?_
  dsimp only
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
    refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
    refine PreservesInv.bind (exception_handler_xret_full_wf htag hplat p (.CTL_SRET ()) (.inr rfl) pc) fun npc _ => ?_
    refine PreservesInv.bind (NonCapRel.set_next_pc htag npc).toPreservesFullWF fun _ _ => ?_
    exact PreservesInv.pure trivial

theorem execute_MRET_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (hno_asr : AuthHasNoASR Auth) (u : Unit)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute_MRET u).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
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

theorem execute_SRET_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (hno_asr : AuthHasNoASR Auth) (u : Unit)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute_SRET u).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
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

/-! ### 3. `doCSR`, `execute_CSRReg`, and `execute_CSRImm` -/

private theorem read_ylen_csr_full_wf (htag : TagRamContract) (csr : BitVec 12) (w : Capability) :
    PreservesInv FullWellFormed (read_ylen_csr csr w) capWellFormed := by
  unfold read_ylen_csr
  let A := AllCapInv.fullWF htag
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

private theorem handle_csr_op_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PreservesInv FullWellFormed (handle_csr_op csr rs1 rd is_imm op isW isR) := by
  unfold handle_csr_op
  cases hyl : is_ylen_csr csr with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (noncap_default_handle_csr_op_non_ylen htag hplat csr hyl rs1 rd is_imm op isW isR).toPreservesFullWF
  | true =>
    simp only [↓reduceIte]
    let U := UnprivCapInv.fullWF htag
    let A := AllCapInv.fullWF htag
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
           (refine PreservesInv.bind (P := capWellFormed) ?_ fun cv hwf_cv => ?_;
            · first
              | exact PreservesInv.pure (capWellFormed_of_tag_false rfl)
              | exact read_ylen_csr_full_wf htag csr wv
            · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
              · cases isW
                · exact PreservesInv.pure trivial
                · cases yw
                  · exact write_ylen_csr_with_xlen_inv A csr _
                  · refine write_ylen_csr_inv A csr wv fun ht => ?_
                    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true',
                               Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
                    change capIsMalformed wv = false
                    unfold capIsMalformed; simp [Functions.not, ht.2.1, ht.2.2.1, ht.2.2.2]
              · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
                refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
                split
                · exact U.wY_bits rd hwf_cv
                · exact (NonCapRel.wX_bits htag rd cv.address).toPreservesFullWF))

theorem doCSR_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool) :
    PreservesInv FullWellFormed (doCSR csr rs1 rd op isW isImm) := by
  unfold doCSR
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind (noncap_check_CSR htag hplat csr p isW).toPreservesFullWF fun ok _ => ?_
  split
  · exact PreservesInv.pure trivial
  · exact handle_csr_op_full_wf htag hplat csr rs1 rd isImm op isW _

theorem execute_CSRReg_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) :
    PreservesInv FullWellFormed (execute_CSRReg csr rs1 rd op) :=
  doCSR_full_wf htag hplat csr rs1 rd op _ false

theorem execute_CSRImm_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (imm : BitVec 5) (rd : regidx) (op : csrop) :
    PreservesInv FullWellFormed (execute_CSRImm csr imm rd op) :=
  doCSR_full_wf htag hplat csr (.Regidx imm) rd op _ true

/-- Because RVY Zstid permits M-mode and S-mode code to read `mtidc` and `stidc`
    without `PCC.ASR`, any-mode monotonicity over `doCSR` requires `mtidc`/`stidc`
    in the initial state `s0` to lie within `Auth` (preserved across traces because
    `FullUnprivInv Auth s0` keeps all 8 M/S-mode privileged CSRs equal to `s0`).
    For U-mode execution, `execute_all_user_step_monotonicity` drops this hypothesis
    entirely because `check_CSR_priv` blocks U-mode reads of `mtidc`/`stidc`. -/
def TidcReadableBounded (Auth : AuthoritySet) (s0 : State) : Prop :=
  (∀ c, s0.regs.get? Register.mtidc = some c → Auth.holds c) ∧
  (∀ c, s0.regs.get? Register.stidc = some c → Auth.holds c)

/-- Architectural U-mode predicate: debug mode inactive and true privilege is `User`. -/
def UserMode (s : State) : Prop :=
  s.regs.get? Register.debug_mode_active = some false ∧
  s.regs.get? Register.true_cur_privilege = some Privilege.User

private theorem stateEq_is_CSR_defined_local (csr : BitVec 12) : StateEq (is_CSR_defined csr) := by
  unfold is_CSR_defined
  repeat (first
    | apply StateEq.ite
    | exact StateEq.pure _
    | exact StateEq.readReg _
    | exact stateEq_currentlyEnabled _
    | exact stateEq_cheri_registers_enabled
    | (refine StateEq.andM ?_ ?_)
    | (refine StateEq.orM ?_ ?_)
    | (refine StateEq.bind ?_ fun _ => ?_)
    | dsimp only)

private theorem check_CSR_err_pcc_of_requires_asr (csr : BitVec 12) (p : Privilege) (isWrite : Bool)
    (s : State) (e : Sail.Error exception) (s_err : State)
    (herr : (pcc_access_system_regs ()).run s = .error e s_err)
    (b : Bool) (s' : State)
    (hrun : (check_CSR csr p isWrite).run s = .ok b s') :
    b = false ∧ s' = s := by
  unfold check_CSR at hrun
  rcases andM_ok_elim hrun with ⟨hdef, rfl⟩ | ⟨s1, hdef, h2⟩
  · exact ⟨rfl, stateEq_is_CSR_defined_local csr s false s' hdef⟩
  · rw [stateEq_is_CSR_defined_local csr s true s1 hdef] at h2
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

private theorem doCSR_requires_asr_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (hreq : csrRequiresAsr csr isW = true)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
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

private theorem handle_csr_op_ddc_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PreservesInv (FullUnprivInv Auth s0) (handle_csr_op 0x03F#12 rs1 rd is_imm op isW isR) := by
  unfold handle_csr_op
  have hyl : is_ylen_csr 0x03F#12 = true := by decide
  simp only [hyl, ↓reduceIte]
  let U := UnprivCapInv.fullUnpriv Auth s0 htag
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
                    (by noncap_auto : NonCapRel _).toPreservesFullUnpriv Auth s0
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => U.readDDC.weaken fun _ _ => trivial
                  refine PreservesInv.bind U.readDDC fun old hold => ?_
                  refine PreservesInv.bind (pureSail_setCapCSRAddr old _).toPreservesInvAny fun c' ⟨_, hle, hcan⟩ => ?_
                  exact fullUnprivInv_writeReg Auth s0 htag Register.ddc (by decide) c'
                    (Auth.downward c' old hold.1 hle) (hcan hold.2)
                · unfold write_ylen_csr set_ddc
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun res _ =>
                    (by noncap_auto : NonCapRel _).toPreservesFullUnpriv Auth s0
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
                  exact fullUnprivInv_writeReg Auth s0 htag Register.ddc (by decide) stripped
                    hstr_auth hstr_can
            · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
              refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
              split
              · exact U.wY_bits rd hcv
              · exact (NonCapRel.wX_bits htag rd cv.address).toPreservesFullUnpriv Auth s0))

private theorem handle_csr_op_readonly_tidc_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (csr : BitVec 12) (hyl : is_ylen_csr csr = true)
    (hread_ok : ∀ w, PreservesInv (FullUnprivInv Auth s0) (read_ylen_csr csr w)
      (fun c => Auth.holds c ∧ CapCanonical c))
    (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isR : Bool) :
    PreservesInv (FullUnprivInv Auth s0) (handle_csr_op csr rs1 rd is_imm op false isR) := by
  unfold handle_csr_op
  simp only [hyl, ↓reduceIte]
  let U := UnprivCapInv.fullUnpriv Auth s0 htag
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
            · exact (NonCapRel.wX_bits htag rd cv.address).toPreservesFullUnpriv Auth s0))

theorem doCSR_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth) (htidc : TidcReadableBounded Auth s0)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
  cases hyl : is_ylen_csr csr with
  | false =>
    have hpres : PreservesInv (FullUnprivInv Auth s0) (doCSR csr rs1 rd op isW isImm) := by
      unfold doCSR
      refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
      refine PreservesInv.bind ((noncap_check_CSR htag hplat csr p isW).toPreservesFullUnpriv Auth s0) fun ok _ => ?_
      split
      · exact PreservesInv.pure trivial
      · unfold handle_csr_op
        simp only [hyl, Bool.false_eq_true, ↓reduceIte]
        exact (noncap_default_handle_csr_op_non_ylen htag hplat csr hyl rs1 rd isImm op isW _).toPreservesFullUnpriv Auth s0
    exact (hpres s res s' hfull hrun).1
  | true =>
    rcases is_ylen_csr_cases csr hyl with rfl | rfl | rfl | rfl | ⟨hreqF, hreqT⟩
    · -- `ddc` (`0x03F`): unprivileged capability CSR
      have hpres : PreservesInv (FullUnprivInv Auth s0) (doCSR 0x03F#12 rs1 rd op isW isImm) := by
        unfold doCSR
        refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
        refine PreservesInv.bind ((noncap_check_CSR htag hplat 0x03F#12 p isW).toPreservesFullUnpriv Auth s0) fun ok _ => ?_
        split
        · exact PreservesInv.pure trivial
        · exact handle_csr_op_ddc_full_unpriv htag hplat rs1 rd isImm op isW _
      exact (hpres s res s' hfull hrun).1
    · -- `utidc` (`0x07F`): writes require ASR; reads return unprivileged `utidc`
      cases isW
      · have hpres : PreservesInv (FullUnprivInv Auth s0) (doCSR 0x07F#12 rs1 rd op false isImm) := by
          unfold doCSR
          refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
          refine PreservesInv.bind ((noncap_check_CSR htag hplat 0x07F#12 p false).toPreservesFullUnpriv Auth s0) fun ok _ => ?_
          split
          · exact PreservesInv.pure trivial
          · refine handle_csr_op_readonly_tidc_full_unpriv htag 0x07F#12 (by decide) ?_ rs1 rd isImm op _
            intro _ sa c sa' hfa hra
            obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
            exact ⟨hfa, ⟨hfa.1.1 Register.utidc c hget, hfa.1.2.1 Register.utidc c hget⟩⟩
        exact (hpres s res s' hfull hrun).1
      · exact doCSR_requires_asr_full_unpriv hno_asr 0x07F#12 rs1 rd op true isImm (by decide) s res s' hfull hpcc_tag hrun
    · -- `mtidc` (`0x37F`): writes require ASR; reads bounded by `htidc.1` + `PrivCsrsEq`
      cases isW
      · have hpres : PreservesInv (FullUnprivInv Auth s0) (doCSR 0x37F#12 rs1 rd op false isImm) := by
          unfold doCSR
          refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
          refine PreservesInv.bind ((noncap_check_CSR htag hplat 0x37F#12 p false).toPreservesFullUnpriv Auth s0) fun ok _ => ?_
          split
          · exact PreservesInv.pure trivial
          · refine handle_csr_op_readonly_tidc_full_unpriv htag 0x37F#12 (by decide) ?_ rs1 rd isImm op _
            intro _ sa c sa' hfa hra
            obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
            have hget0 : s0.regs.get? Register.mtidc = some c := by
              rw [← hfa.1.2.2 Register.mtidc (by decide)]; exact hget
            exact ⟨hfa, ⟨htidc.1 c hget0, hfa.1.2.1 Register.mtidc c hget⟩⟩
        exact (hpres s res s' hfull hrun).1
      · exact doCSR_requires_asr_full_unpriv hno_asr 0x37F#12 rs1 rd op true isImm (by decide) s res s' hfull hpcc_tag hrun
    · -- `stidc` (`0x17F`): writes require ASR; reads bounded by `htidc.2` + `PrivCsrsEq`
      cases isW
      · have hpres : PreservesInv (FullUnprivInv Auth s0) (doCSR 0x17F#12 rs1 rd op false isImm) := by
          unfold doCSR
          refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
          refine PreservesInv.bind ((noncap_check_CSR htag hplat 0x17F#12 p false).toPreservesFullUnpriv Auth s0) fun ok _ => ?_
          split
          · exact PreservesInv.pure trivial
          · refine handle_csr_op_readonly_tidc_full_unpriv htag 0x17F#12 (by decide) ?_ rs1 rd isImm op _
            intro _ sa c sa' hfa hra
            obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
            have hget0 : s0.regs.get? Register.stidc = some c := by
              rw [← hfa.1.2.2 Register.stidc (by decide)]; exact hget
            exact ⟨hfa, ⟨htidc.2 c hget0, hfa.1.2.1 Register.stidc c hget⟩⟩
        exact (hpres s res s' hfull hrun).1
      · exact doCSR_requires_asr_full_unpriv hno_asr 0x17F#12 rs1 rd op true isImm (by decide) s res s' hfull hpcc_tag hrun
    · -- All 6 privileged YLEN CSRs + 4 debug YLEN CSRs require ASR for both reads and writes
      cases isW
      · exact doCSR_requires_asr_full_unpriv hno_asr csr rs1 rd op false isImm hreqF s res s' hfull hpcc_tag hrun
      · exact doCSR_requires_asr_full_unpriv hno_asr csr rs1 rd op true isImm hreqT s res s' hfull hpcc_tag hrun

theorem execute_CSRReg_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth) (htidc : TidcReadableBounded Auth s0)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute_CSRReg csr rs1 rd op).run s = .ok res s') :
    FullUnprivInv Auth s0 s' :=
  doCSR_full_unpriv htag hplat hno_asr htidc csr rs1 rd op _ false s res s' hfull hpcc_tag hrun

theorem execute_CSRImm_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth) (htidc : TidcReadableBounded Auth s0)
    (csr : BitVec 12) (imm : BitVec 5) (rd : regidx) (op : csrop)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute_CSRImm csr imm rd op).run s = .ok res s') :
    FullUnprivInv Auth s0 s' :=
  doCSR_full_unpriv htag hplat hno_asr htidc csr (.Regidx imm) rd op _ true s res s' hfull hpcc_tag hrun

/-- In U-mode (`UserMode s`), `mtidc` (`0x37F`) and `stidc` (`0x17F`) reads are
    blocked by `check_CSR_priv`, so `doCSR` preserves `FullUnprivInv Auth s0` with
    ZERO assumption on `mtidc`/`stidc`. -/
theorem doCSR_user_full_unpriv {Auth : AuthoritySet} {s0 : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s) (huser : UserMode s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
  have hcur_u : (cur_privilege ()).run s = .ok Privilege.User s := by
    unfold cur_privilege
    have hdbg : (readReg Register.debug_mode_active).run s = .ok false s := by
      sail_run_simp; simp [huser.1]; rfl
    have htr : (readReg Register.true_cur_privilege).run s = .ok Privilege.User s := by
      sail_run_simp; simp [huser.2]; rfl
    rw [esm_bind_ok hdbg]; simp only [Bool.false_eq_true, ↓reduceIte]; exact htr
  have hpriv_block : ∀ (c : BitVec 12), check_CSR_priv c Privilege.User = false →
      (doCSR c rs1 rd op isW isImm).run s = .ok res s' → FullUnprivInv Auth s0 s' := by
    intro c hpriv hrun_c
    unfold doCSR at hrun_c
    rw [esm_bind_ok hcur_u] at hrun_c
    sail_step hrun_c => ok, sok, hok
    have hfalse : ok = false ∧ sok = s := by
      unfold check_CSR at hok
      rcases andM_ok_elim hok with ⟨hdef, rfl⟩ | ⟨s1, hdef, h2⟩
      · exact ⟨rfl, stateEq_is_CSR_defined_local c s false sok hdef⟩
      · rw [stateEq_is_CSR_defined_local c s true s1 hdef] at h2
        rcases andM_ok_elim h2 with ⟨hp, rfl⟩ | ⟨_, hp, _⟩
        · exact ⟨rfl, (pure_ok_iff.mp hp).2.symm⟩
        · have := (pure_ok_iff.mp hp).1; rw [hpriv] at this; cases this
    obtain ⟨rfl, hsok⟩ := hfalse
    rw [hsok] at hrun_c
    simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun_c
    exact hrun_c.2 ▸ hfull
  cases hyl : is_ylen_csr csr with
  | false =>
    unfold doCSR at hrun
    sail_step hrun => p, sp, hp
    rw [stateEq_cur_privilege s p sp hp] at hrun
    sail_step hrun => ok, sok, hok
    have hsok := (noncap_check_CSR htag hplat csr p isW).toPreservesFullUnpriv Auth s0 s ok sok hfull hok
    split at hrun
    · exact (pure_ok_iff.mp hrun).2 ▸ hsok.1
    · unfold handle_csr_op at hrun
      simp only [hyl, Bool.false_eq_true, ↓reduceIte] at hrun
      exact ((noncap_default_handle_csr_op_non_ylen htag hplat csr hyl rs1 rd isImm op isW _).toPreservesFullUnpriv Auth s0
        sok res s' hsok.1 hrun).1
  | true =>
    rcases is_ylen_csr_cases csr hyl with rfl | rfl | rfl | rfl | ⟨hreqF, hreqT⟩
    · unfold doCSR at hrun
      sail_step hrun => p, sp, hp
      rw [stateEq_cur_privilege s p sp hp] at hrun
      sail_step hrun => ok, sok, hok
      have hsok := (noncap_check_CSR htag hplat 0x03F#12 p isW).toPreservesFullUnpriv Auth s0 s ok sok hfull hok
      split at hrun
      · exact (pure_ok_iff.mp hrun).2 ▸ hsok.1
      · exact (handle_csr_op_ddc_full_unpriv htag hplat rs1 rd isImm op isW _ sok res s' hsok.1 hrun).1
    · cases isW
      · unfold doCSR at hrun
        sail_step hrun => p, sp, hp
        rw [stateEq_cur_privilege s p sp hp] at hrun
        sail_step hrun => ok, sok, hok
        have hsok := (noncap_check_CSR htag hplat 0x07F#12 p false).toPreservesFullUnpriv Auth s0 s ok sok hfull hok
        split at hrun
        · exact (pure_ok_iff.mp hrun).2 ▸ hsok.1
        · refine (handle_csr_op_readonly_tidc_full_unpriv htag 0x07F#12 (by decide) ?_ rs1 rd isImm op _
            sok res s' hsok.1 hrun).1
          intro _ sa c sa' hfa hra
          obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
          exact ⟨hfa, ⟨hfa.1.1 Register.utidc c hget, hfa.1.2.1 Register.utidc c hget⟩⟩
      · exact doCSR_requires_asr_full_unpriv hno_asr 0x07F#12 rs1 rd op true isImm (by decide) s res s' hfull hpcc_tag hrun
    · exact hpriv_block 0x37F#12 (by decide) hrun
    · exact hpriv_block 0x17F#12 (by decide) hrun
    · cases isW
      · exact doCSR_requires_asr_full_unpriv hno_asr csr rs1 rd op false isImm hreqF s res s' hfull hpcc_tag hrun
      · exact doCSR_requires_asr_full_unpriv hno_asr csr rs1 rd op true isImm hreqT s res s' hfull hpcc_tag hrun

/-! ### 4. Exhaustive 386-Instruction Dispatchers over `LeanRV64D.Functions.execute` -/

-- 1-line compressed CHERI wrapper theorems matching `execute_C_*` head constants directly
private theorem execute_C_LYSP_inv (U : UnprivCapInv) (M : UnprivMemInv U) (rd : regidx) (uimm : BitVec 10) :
    PreservesInv U.inv (execute_C_LYSP rd uimm) := execute_LoadCapImm_inv U M rd sp _
private theorem execute_C_LY_inv (U : UnprivCapInv) (M : UnprivMemInv U) (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv U.inv (execute_C_LY rdc rsc1 uimm) := execute_LoadCapImm_inv U M _ _ _
private theorem execute_C_SYSP_inv (U : UnprivCapInv) (M : UnprivMemInv U) (rs2 : regidx) (uimm : BitVec 10) :
    PreservesInv U.inv (execute_C_SYSP rs2 uimm) := execute_StoreCapImm_inv U M rs2 sp _
private theorem execute_C_SY_inv (U : UnprivCapInv) (M : UnprivMemInv U) (rsc2 rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv U.inv (execute_C_SY rsc2 rsc1 uimm) := execute_StoreCapImm_inv U M _ _ _
private theorem execute_C_YMV_inv (U : UnprivCapInv) (rd rs2 : regidx) :
    PreservesInv U.inv (execute_C_YMV rd rs2) := execute_YMV_inv U rd rs2
private theorem execute_C_ADDI4SPN_capmode_inv (U : UnprivCapInv) (rdc : cregidx) (nzuimm : BitVec 10) :
    PreservesInv U.inv (execute_C_ADDI4SPN_capmode rdc nzuimm) := execute_YADDI_inv U _ sp _
private theorem execute_C_ADDI16SP_capmode_inv (U : UnprivCapInv) (nzimm : BitVec 10) :
    PreservesInv U.inv (execute_C_ADDI16SP_capmode nzimm) := execute_YADDI_inv U sp sp _
private theorem execute_C_JAL_capmode_inv (U : UnprivCapInv) (imm : BitVec 12) :
    PreservesInv U.inv (execute_C_JAL_capmode imm) := execute_JAL_capmode_inv U _ ra
private theorem execute_C_JR_capmode_inv (U : UnprivCapInv) (hunseal : ∀ c, U.cap c → U.cap (unsealCap c))
    (rs1 : regidx) : PreservesInv U.inv (execute_C_JR_capmode rs1) :=
  execute_JALR_capmode_inv U hunseal _ rs1 zreg
private theorem execute_C_JALR_capmode_inv (U : UnprivCapInv) (hunseal : ∀ c, U.cap c → U.cap (unsealCap c))
    (rs1 : regidx) : PreservesInv U.inv (execute_C_JALR_capmode rs1) :=
  execute_JALR_capmode_inv U hunseal _ rs1 ra

section ExecuteDispatch

open Lean Meta Elab Tactic

/-- O(1) lookup table for all 34 capability-modifying unprivileged CHERI instructions:
    maps `execute_<OP>` to `(thmName, extraArgKind)` where `extraArgKind` is
    `0` (only `U`), `1` (`U, ctx.memInv`), `2` (`U, ctx.bounds`), or `3` (`U, ctx.unsealOk`). -/
private def cheriUnprivTable : Std.HashMap Name (Name × Nat) :=
  Std.HashMap.ofList [
    (``LeanRV64D.Functions.execute_LoadCapImm, (``execute_LoadCapImm_inv, 1)),
    (``LeanRV64D.Functions.execute_LoadResCap, (``execute_LoadResCap_inv, 1)),
    (``LeanRV64D.Functions.execute_StoreCapImm, (``execute_StoreCapImm_inv, 1)),
    (``LeanRV64D.Functions.execute_StoreCondCap, (``execute_StoreCondCap_inv, 1)),
    (``LeanRV64D.Functions.execute_AMOSwapCap, (``execute_AMOSwapCap_inv, 1)),
    (``LeanRV64D.Functions.execute_C_LYSP, (``execute_C_LYSP_inv, 1)),
    (``LeanRV64D.Functions.execute_C_LY, (``execute_C_LY_inv, 1)),
    (``LeanRV64D.Functions.execute_C_SYSP, (``execute_C_SYSP_inv, 1)),
    (``LeanRV64D.Functions.execute_C_SY, (``execute_C_SY_inv, 1)),
    (``LeanRV64D.Functions.execute_YHIW, (``execute_YHIW_inv, 0)),
    (``LeanRV64D.Functions.execute_YMV, (``execute_YMV_inv, 0)),
    (``LeanRV64D.Functions.execute_C_YMV, (``execute_C_YMV_inv, 0)),
    (``LeanRV64D.Functions.execute_YADDRW, (``execute_YADDRW_inv, 0)),
    (``LeanRV64D.Functions.execute_YADDI, (``execute_YADDI_inv, 0)),
    (``LeanRV64D.Functions.execute_C_ADDI4SPN_capmode, (``execute_C_ADDI4SPN_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_C_ADDI16SP_capmode, (``execute_C_ADDI16SP_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_YADD, (``execute_YADD_inv, 0)),
    (``LeanRV64D.Functions.execute_ZBA_Y_RTYPE, (``execute_ZBA_Y_RTYPE_inv, 0)),
    (``LeanRV64D.Functions.execute_ZBA_Y_RTYPEUW, (``execute_ZBA_Y_RTYPEUW_inv, 0)),
    (``LeanRV64D.Functions.execute_YSEALE, (``execute_YSEALE_inv, 0)),
    (``LeanRV64D.Functions.execute_YBLD, (``execute_YBLD_inv, 0)),
    (``LeanRV64D.Functions.execute_YUNSEALS, (``execute_YUNSEALS_inv, 0)),
    (``LeanRV64D.Functions.execute_YMODEW, (``execute_YMODEW_inv, 0)),
    (``LeanRV64D.Functions.execute_YMODESW, (``execute_YMODESW_inv, 0)),
    (``LeanRV64D.Functions.execute_YPERMC, (``execute_YPERMC_inv, 0)),
    (``LeanRV64D.Functions.execute_YBNDSWI, (``execute_YBNDSWI_inv, 2)),
    (``LeanRV64D.Functions.execute_YBNDSW, (``execute_YBNDSW_inv, 2)),
    (``LeanRV64D.Functions.execute_YBNDSRW, (``execute_YBNDSRW_inv, 2)),
    (``LeanRV64D.Functions.execute_AUIPC_capmode, (``execute_AUIPC_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_JAL_capmode, (``execute_JAL_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_C_JAL_capmode, (``execute_C_JAL_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_JALR_capmode, (``execute_JALR_capmode_inv, 3)),
    (``LeanRV64D.Functions.execute_C_JR_capmode, (``execute_C_JR_capmode_inv, 3)),
    (``LeanRV64D.Functions.execute_C_JALR_capmode, (``execute_C_JALR_capmode_inv, 3))
  ]

/-- O(1) per-branch dispatcher for `PreservesInv FullWellFormed (execute ...)` and
    `PreservesInv (FullUnprivInv Auth s0) (execute ...)`. Dispatches all 12 pure-return
    instructions, all 335 `nonCapExt` instructions, and all 34 unprivileged CHERI
    instructions in O(1) with zero backtracking, leaving ONLY the 4 privileged
    instructions (`MRET`, `SRET`, `CSRReg`, `CSRImm`) open. -/
elab "dispatch_execute_o1 " uTerm:term ", " ctxTerm:term : tactic => do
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
    -- Case A: `Pure.pure _` (12 pure-return instructions)
    if mFn.isConstOf ``Pure.pure || mFn.isConstOf ``EStateM.pure then
      let valExpr := mArgs[mArgs.size - 1]!
      let prf ← mkAppOptM ``PreservesInv.pure #[some invExpr, some retTy, some valExpr, some postExpr, some (mkConst ``True.intro)]
      goal.assign prf
      return
    let some c := mFn.constName? | return
    -- Case B: `execute_*` cached in `nonCapExt` (335 non-capability instructions)
    let env ← getEnv
    if let some thmName := (nonCapExt.getState env)[c]? then
      let (htag, hplat) ← findContextHypotheses
      let ncPrf ← mkAppM thmName (#[htag, hplat] ++ mArgs)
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
    -- Case C: 34 capability-modifying unprivileged CHERI instructions (O(1) lookup)
    if let some (thmName, kind) := cheriUnprivTable[c]? then
      let uExpr ← Term.elabTerm uTerm none
      let ctxExpr ← Term.elabTerm ctxTerm none
      let leadArgs ← match kind with
        | 0 => pure #[uExpr]
        | 1 => pure #[uExpr, ← mkAppM ``UnprivStepCtx.memInv #[ctxExpr]]
        | 2 => pure #[uExpr, ← mkAppM ``UnprivStepCtx.bounds #[ctxExpr]]
        | _ => pure #[uExpr, ← mkAppM ``UnprivStepCtx.unsealOk #[ctxExpr]]
      let prf ← mkAppM thmName (leadArgs ++ mArgs)
      goal.assign prf
      return

end ExecuteDispatch

/-- **Full-ISA Single-Step Well-Formedness (ALL 386 Instructions)**:
    Executing ANY instruction `instr : LeanRV64D.instruction` via Sail's top-level
    executor `execute instr` (in any privilege mode U/S/M, with or without `PCC.ASR`)
    preserves `FullWellFormed` across all 43 capability registers and all tagged
    16-byte RAM slots, assuming only `TagRamContract` and `PlatformExterns`. -/
theorem execute_all_well_formed (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) :
    PreservesInv FullWellFormed (execute instr) := by
  let ctx : UnprivStepCtx (UnprivCapInv.fullWF htag) :=
    ⟨UnprivMemInv.fullWF htag hplat,
     fun _ _ _ _ _ _ _ _ _ _ _ => capWellFormed_clearTagIf_malformed_mid _ _ _,
     fun _ => capWellFormed_unsealCap⟩
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_execute_o1 (UnprivCapInv.fullWF htag), ctx
  all_goals first
    | exact execute_MRET_full_wf htag hplat _
    | exact execute_SRET_full_wf htag hplat _
    | exact execute_CSRReg_full_wf htag hplat _ _ _ _
    | exact execute_CSRImm_full_wf htag hplat _ _ _ _

private def isPrivInstr : instruction → Bool
  | .Make_instruction_M (.MRET _) => true
  | .Make_instruction_S (.SRET _) => true
  | .Make_instruction_C (.CSRReg _) => true
  | .Make_instruction_C (.CSRImm _) => true
  | _ => false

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

/-- **Full-ISA Single-Step Authority Monotonicity & Privileged CSR Isolation
    (ALL 386 Instructions)**:
    Executing ANY instruction `instr : LeanRV64D.instruction` via Sail's top-level
    executor `execute instr` preserves `FullUnprivInv Auth s0` (`StateBoundedBy Auth`,
    `StateCanonical`, all 8 M/S-mode privileged capability CSRs equal to `s0`, AND
    `RamCapsBounded Auth` across every tagged 16-byte RAM slot), assuming only:
    - `TagRamContract` and `PlatformExterns` (fault-free memory/platform hardware),
    - `AuthHasNoASR Auth` (no reachable tagged capability grants `ASR`),
    - `PccTagged s` (enforced by Sail's `ext_fetch_check_pc` before `execute`),
    - `hsentry` (sentry unsealing closure for `JALR_capmode`), and
    - `TidcReadableBounded Auth s0` (`mtidc`/`stidc` in `s0` lie in `Auth`, since
      RVY Zstid allows M/S-mode reads without `ASR`; see
      `execute_all_user_step_monotonicity` for U-mode without this assumption). -/
theorem execute_all_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (htidc : TidcReadableBounded Auth s0)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
  cases hpriv : isPrivInstr instr with
  | false =>
    exact (execute_all_non_priv_monotonicity Auth s0 htag hplat hsentry instr hpriv s res s' hfull hrun).1
  | true =>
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
      | CSRReg arg => exact execute_CSRReg_full_unpriv htag hplat hno_asr htidc arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 s res s' hfull hpcc_tag hrun
      | CSRImm arg => exact execute_CSRImm_full_unpriv htag hplat hno_asr htidc arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 s res s' hfull hpcc_tag hrun
      | _ => simp [isPrivInstr] at hpriv
    | _ => simp [isPrivInstr] at hpriv

/-- **Full-ISA U-Mode Single-Step Authority Monotonicity (ALL 386 Instructions,
    Zero `mtidc`/`stidc` Assumption)**:
    In U-mode (`UserMode s`) with a tagged `PCC` (`PccTagged s`), EVERY instruction
    `instr : LeanRV64D.instruction` preserves `FullUnprivInv Auth s0` with NO
    assumption on `mtidc` or `stidc`, because `check_CSR_priv` blocks U-mode reads
    of `mtidc`/`stidc`. -/
theorem execute_all_user_step_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s) (huser : UserMode s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' := by
  cases hpriv : isPrivInstr instr with
  | false =>
    exact (execute_all_non_priv_monotonicity Auth s0 htag hplat hsentry instr hpriv s res s' hfull hrun).1
  | true =>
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
        exact doCSR_user_full_unpriv htag hplat hno_asr arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false s res s' hfull hpcc_tag huser hrun
      | CSRImm arg =>
        exact doCSR_user_full_unpriv htag hplat hno_asr arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true s res s' hfull hpcc_tag huser hrun
      | _ => simp [isPrivInstr] at hpriv
    | _ => simp [isPrivInstr] at hpriv

/-! ### 5. Full-ISA Multi-Step Trace Theorems (Fetch-Guarded `execute instr` + `tick_pc`) -/

/-- Fetch-guarded execution of one architectural instruction followed by `tick_pc ()`:
    only dispatches `execute instr` when `PCC.tag = true` (mirroring Sail's
    `ext_fetch_check_pc`, which traps on fetch before `execute` whenever `PCC.tag = false`). -/
noncomputable def execInstrStep (instr : instruction) : SailM Unit := do
  let pcc ← readReg Register.PCC
  if pcc.tag then
    let _ ← execute instr
    tick_pc ()
  else
    pure ()

/-- Execute an arbitrary finite sequence of RV64GCBVK + CHERI instructions. -/
noncomputable def execInstrTrace : List instruction → SailM Unit
  | [] => pure ()
  | instr :: rest => do execInstrStep instr; execInstrTrace rest

/-- **Full-ISA Trace Well-Formedness**: Any finite trace of arbitrary instructions
    from `LeanRV64D.instruction` (all 386 opcodes) preserves `FullWellFormed`. -/
theorem execute_all_trace_well_formed (htag : TagRamContract) (hplat : PlatformExterns)
    (trace : List instruction) :
    PreservesInv FullWellFormed (execInstrTrace trace) := by
  induction trace with
  | nil => exact PreservesInv.pure trivial
  | cons instr rest ih =>
    refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ih
    unfold execInstrStep
    refine PreservesInv.bind (StateEq.readReg Register.PCC).toPreservesInv fun pcc _ => ?_
    split
    · exact PreservesInv.bind (execute_all_well_formed htag hplat instr) fun _ _ =>
        (UnprivCapInv.fullWF htag).tick_pc
    · exact PreservesInv.pure trivial

/-- **Full-ISA Trace Authority Monotonicity & Privileged CSR Isolation**:
    Any finite trace of arbitrary instructions from `LeanRV64D.instruction` (all
    386 opcodes) starting in a canonical state bounded by `Auth` (with no `ASR`
    on any tagged capability) ends in a canonical state bounded by `Auth` (both
    registers and RAM) with all 8 M/S-mode privileged CSRs unchanged. -/
theorem execute_all_trace_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (htidc : TidcReadableBounded Auth s0)
    (trace : List instruction)
    (hinit : StateBoundedBy Auth s0) (hcan0 : StateCanonical s0) (hram0 : RamCapsBounded Auth s0)
    (s' : State) (hrun : (execInstrTrace trace).run s0 = .ok () s') :
    StateBoundedBy Auth s' ∧ StateCanonical s' ∧ PrivCsrsEq s0 s' ∧ RamCapsBounded Auth s' := by
  have hstep : ∀ instr, PreservesInv (FullUnprivInv Auth s0) (execInstrStep instr) := by
    intro instr s u s1 hfull hstep_run
    unfold execInstrStep at hstep_run
    obtain ⟨pcc, s_pcc, hpcc, hcont⟩ := bind_ok_elim hstep_run
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hpcc
    split at hcont
    · rename_i htag_pcc
      obtain ⟨res, s2, hexec, htick⟩ := bind_ok_elim hcont
      have hpcc_tag : PccTagged s_pcc := fun c hc => by rw [hget] at hc; cases hc; exact htag_pcc
      have hs2 := execute_all_monotonicity Auth s0 htag hplat hno_asr hsentry htidc instr s_pcc res s2 hfull hpcc_tag hexec
      exact (UnprivCapInv.fullUnpriv Auth s0 htag).tick_pc s2 u s1 hs2 htick
    · exact ⟨(pure_ok_iff.mp hcont).2 ▸ hfull, trivial⟩
  have htrace : ∀ t, PreservesInv (FullUnprivInv Auth s0) (execInstrTrace t) := by
    intro t
    induction t with
    | nil => exact PreservesInv.pure trivial
    | cons instr rest ih =>
      exact PreservesInv.bind (hstep instr) fun _ _ => ih
  have ⟨⟨hb, hc, hp⟩, hr⟩ :=
    (htrace trace s0 () s' ⟨⟨hinit, hcan0, fun _ _ => rfl⟩, hram0⟩ hrun).1
  exact ⟨hb, hc, hp, hr⟩

end CheriProofs
