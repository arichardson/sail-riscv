/-
  CheriProofs.StepAndDecode
  =========================
  End-to-end verification of Sail's full fetch -> decode -> execute -> trap -> tick_pc
  step loop (`run_hart_active` and `try_step`) and CHERI decode gating (`ext_decode`,
  `ext_decode_compressed`, `NOT_CAPMODE`, `NOT_C_CAPMODE`):

  1. Decode gating (`cheri_decode_ext.sail`):
     - `ext_decode_int_ptr_mode` / `ext_decode_compressed_int_ptr_mode`: in `IntPtrMode`,
       `ext_decode` and `ext_decode_compressed` dispatch directly to the standard decoders
       and never invoke `encdec_capmode_backwards` / `encdec_compressed_capmode_backwards`.
     - `ext_decode_cap_ptr_mode` / `ext_decode_compressed_cap_ptr_mode`: in `CapPtrMode`,
       `NOT_CAPMODE` / `NOT_C_CAPMODE` sentinels fall back to standard decode.
     - `execute_NOT_CAPMODE_unreachable` / `execute_NOT_C_CAPMODE_unreachable`: executing
       the sentinels directly always fails (`internal_error`).
  2. Whole-step well-formedness directly on Sail's `run_hart_active` and `try_step`
     (no manual wrapper):
     - `run_hart_waiting_spec`: exact specification for waiting-hart steps.
     - `run_hart_active_full_wf`: `PreservesInv FullWellFormed (run_hart_active step_no)`.
     - `try_step_full_wf`: `PreservesInv FullWellFormed (try_step step_no exit_wait)` across
       active/waiting hart states, interrupts, fetch, decode, all 386 execute opcodes, all
       trap/exception handlers, and `tick_pc`.
     - `try_step_trace_full_wf`: arbitrary multi-step trace preservation of `FullWellFormed`.
  3. Whole-step monotonicity:
     - `try_step_monotonicity` / `try_step_trace_monotonicity`: unconstrained full-machine
       capability monotonicity across single and multi-step `try_step` traces.
     - `run_hart_active_unpriv_monotonicity`: derives `PccTagged` directly from
       `fetch_rvc_or_base_requires_pcc_bounds` (outside debug mode) and proves that every
       retiring `run_hart_active` step preserves `FullUnprivInv Auth s0`.
-/

import CheriProofs.CapMonotonicity
import CheriProofs.NoMalformedTag
import CheriProofs.MemAndFetchSafety
import CheriProofs.NotXret
import LeanRV64D.RiscvStep

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege PointerMode ExecutionResult Step

/-! ### 1. Decode Gating (`ext_decode`, `ext_decode_compressed`) -/

/-- In `IntPtrMode`, `ext_decode bv` dispatches directly to `encdec_backwards bv`
    and never invokes `encdec_capmode_backwards`. -/
theorem ext_decode_int_ptr_mode (bv : BitVec 32) (s : State)
    (hmode : (effective_cheri_mode ()).run s = .ok .IntPtrMode s) :
    (ext_decode bv).run s = (encdec_backwards bv).run s := by
  unfold ext_decode
  rw [esm_bind_ok hmode]

/-- In `IntPtrMode`, `ext_decode_compressed bv` dispatches directly to
    `encdec_compressed_backwards bv` and never invokes `encdec_compressed_capmode_backwards`. -/
theorem ext_decode_compressed_int_ptr_mode (bv : BitVec 16) (s : State)
    (hmode : (effective_cheri_mode ()).run s = .ok .IntPtrMode s) :
    (ext_decode_compressed bv).run s = (encdec_compressed_backwards bv).run s := by
  unfold ext_decode_compressed
  rw [esm_bind_ok hmode]

/-- In `CapPtrMode`, `ext_decode bv` consults `encdec_capmode_backwards bv`: if it returns
    a `NOT_CAPMODE` sentinel, it falls back to `encdec_backwards bv`; otherwise it returns
    the capmode instruction directly. -/
theorem ext_decode_cap_ptr_mode (bv : BitVec 32) (s s1 : State) (inst : instruction)
    (hmode : (effective_cheri_mode ()).run s = .ok .CapPtrMode s)
    (hcap : (encdec_capmode_backwards bv).run s = .ok inst s1) :
    (ext_decode bv).run s =
      match inst with
      | .Make_instruction_N (.NOT_CAPMODE _) => (encdec_backwards bv).run s1
      | _ => .ok inst s1 := by
  unfold ext_decode
  rw [esm_bind_ok hmode, esm_bind_ok hcap]
  cases inst with
  | Make_instruction_N n => cases n <;> rfl
  | _ => rfl

/-- In `CapPtrMode`, `ext_decode_compressed bv` consults `encdec_compressed_capmode_backwards bv`:
    if it returns a `NOT_C_CAPMODE` sentinel, it falls back to `encdec_compressed_backwards bv`;
    otherwise it returns the compressed capmode instruction directly. -/
theorem ext_decode_compressed_cap_ptr_mode (bv : BitVec 16) (s s1 : State) (inst : instruction)
    (hmode : (effective_cheri_mode ()).run s = .ok .CapPtrMode s)
    (hcap : (encdec_compressed_capmode_backwards bv).run s = .ok inst s1) :
    (ext_decode_compressed bv).run s =
      match inst with
      | .Make_instruction_N (.NOT_C_CAPMODE _) => (encdec_compressed_backwards bv).run s1
      | _ => .ok inst s1 := by
  unfold ext_decode_compressed
  rw [esm_bind_ok hmode, esm_bind_ok hcap]
  cases inst with
  | Make_instruction_N n => cases n <;> rfl
  | _ => rfl

/-- `execute_NOT_CAPMODE` is unreachable (`internal_error`) and never returns `.ok`. -/
theorem execute_NOT_CAPMODE_unreachable (bv : BitVec 32) (s s' : State) (r : ExecutionResult)
    (hrun : (execute_NOT_CAPMODE bv).run s = .ok r s') : False := by
  unfold execute_NOT_CAPMODE at hrun
  sail_step hrun => _, _, herr
  exact internal_error_not_ok herr

/-- `execute_NOT_C_CAPMODE` is unreachable (`internal_error`) and never returns `.ok`. -/
theorem execute_NOT_C_CAPMODE_unreachable (bv : BitVec 16) (s s' : State) (r : ExecutionResult)
    (hrun : (execute_NOT_C_CAPMODE bv).run s = .ok r s') : False := by
  unfold execute_NOT_C_CAPMODE at hrun
  sail_step hrun => _, _, herr
  exact internal_error_not_ok herr

/-! ### 2. `NonCapRel` for Decode, Fetch, Interrupts, Waiting, and Trap Handlers -/

theorem stateEq_ext_print_instr {n : Nat} (step_no : Int) (inst : instruction) (op : BitVec n) :
    StateEq (ext_print_instr step_no inst op) := by
  unfold ext_print_instr get_config_print_instr
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact StateEq.pure ()

theorem noncap_ext_print_instr {n : Nat} (step_no : Int) (inst : instruction) (op : BitVec n) :
    NonCapRel (ext_print_instr step_no inst op) :=
  (stateEq_ext_print_instr step_no inst op).toNonCapRel

private theorem noncap_encdec_capmode_backwards (_htag : TagRamContract) (_hplat : PlatformExterns)
    (bv : BitVec 32) :
    NonCapRel (encdec_capmode_backwards bv) := by
  noncap_auto

private theorem noncap_encdec_compressed_capmode_backwards (_htag : TagRamContract) (_hplat : PlatformExterns)
    (bv : BitVec 16) :
    NonCapRel (encdec_compressed_capmode_backwards bv) := by
  noncap_auto

private theorem noncap_encdec_compressed_backwards (_htag : TagRamContract) (_hplat : PlatformExterns)
    (bv : BitVec 16) :
    NonCapRel (encdec_compressed_backwards bv) := by
  noncap_auto

private theorem noncap_encdec_backwards (_htag : TagRamContract) (_hplat : PlatformExterns)
    (bv : BitVec 32) :
    NonCapRel (encdec_backwards bv) := by
  noncap_auto

/-- `ext_decode` never modifies capability registers or tagged RAM. -/
theorem noncap_ext_decode (htag : TagRamContract) (hplat : PlatformExterns)
    (bv : BitVec 32) : NonCapRel (ext_decode bv) := by
  unfold ext_decode
  refine NonCapRel.bind stateEq_effective_cheri_mode.toNonCapRel fun m => ?_
  cases m with
  | IntPtrMode => exact noncap_encdec_backwards htag hplat bv
  | CapPtrMode =>
    refine NonCapRel.bind (noncap_encdec_capmode_backwards htag hplat bv) fun inst => ?_
    cases inst with
    | Make_instruction_N n =>
      cases n with
      | NOT_CAPMODE _ => exact noncap_encdec_backwards htag hplat bv
      | _ => exact NonCapRel.pure _
    | _ => exact NonCapRel.pure _

/-- `ext_decode_compressed` never modifies capability registers or tagged RAM. -/
theorem noncap_ext_decode_compressed (htag : TagRamContract) (hplat : PlatformExterns)
    (bv : BitVec 16) :
    NonCapRel (ext_decode_compressed bv) := by
  unfold ext_decode_compressed
  refine NonCapRel.bind stateEq_effective_cheri_mode.toNonCapRel fun m => ?_
  cases m with
  | IntPtrMode => exact noncap_encdec_compressed_backwards htag hplat bv
  | CapPtrMode =>
    refine NonCapRel.bind (noncap_encdec_compressed_capmode_backwards htag hplat bv) fun inst => ?_
    cases inst with
    | Make_instruction_N n =>
      cases n with
      | NOT_C_CAPMODE _ => exact noncap_encdec_compressed_backwards htag hplat bv
      | _ => exact NonCapRel.pure _
    | _ => exact NonCapRel.pure _

/-- `fetch ()` never modifies capability registers or tagged RAM (under both Svade and Svadu). -/
theorem noncap_fetch (htag : TagRamContract) (hplat : PlatformExterns) :
    NonCapRel (fetch ()) := by
  unfold fetch get_config_rvfi
  simp only [Bool.false_eq_true, ↓reduceIte]
  noncap_auto

private theorem stateEq_getPendingSet (p : Privilege) :
    StateEq (getPendingSet p) := by
  intro s r s' h
  unfold getPendingSet at h
  sail_step h => _, s1, h1
  have hs1 := (StateEq.orM (stateEq_currentlyEnabled .Ext_S)
    (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)) s _ s1 h1
  rw [hs1] at h
  sail_step h => _, s2, h2; rw [(sail_assert_ok_elim h2).2] at h
  sail_step h => _, s3, h3; rw [(readReg_ok_elim h3).2] at h
  sail_step h => _, s4, h4; rw [(readReg_ok_elim h4).2] at h
  sail_step h => _, s5, h5; rw [(readReg_ok_elim h5).2] at h
  sail_step h => _, s6, h6; rw [← (pure_ok_iff.mp h6).2] at h
  dsimp only at h
  sail_step h => _, s7, h7; rw [(readReg_ok_elim h7).2] at h
  sail_step h => _, s8, h8; rw [(readReg_ok_elim h8).2] at h
  sail_step h => _, s9, h9; rw [(readReg_ok_elim h9).2] at h
  sail_step h => _, s10, h10; rw [← (pure_ok_iff.mp h10).2] at h
  sail_step h => _, s11, h11
  have hs11 := (StateEq.andM (StateEq.pure _)
    (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)) s _ s11 h11
  rw [hs11] at h
  sail_step h => _, s12, h12; rw [← (pure_ok_iff.mp h12).2] at h
  sail_step h => _, s13, h13
  have hs13 := (StateEq.andM (StateEq.pure _)
    (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)) s _ s13 h13
  rw [hs13] at h
  sail_step h => _, s14, h14; rw [← (pure_ok_iff.mp h14).2] at h
  split at h
  · exact (pure_ok_iff.mp h).2.symm
  · split at h
    · exact (pure_ok_iff.mp h).2.symm
    · exact (pure_ok_iff.mp h).2.symm

theorem stateEq_dispatchInterrupt (p : Privilege) :
    StateEq (dispatchInterrupt p) := by
  intro s r s' h
  unfold dispatchInterrupt at h
  sail_step h => pending, s1, h1
  have hs1 := stateEq_getPendingSet p s pending s1 h1
  rw [hs1] at h
  cases pending with
  | none => exact (pure_ok_iff.mp h).2.symm
  | some pr =>
    dsimp only at h
    split at h
    · exact (pure_ok_iff.mp h).2.symm
    · exact (pure_ok_iff.mp h).2.symm

theorem stateEq_should_inc_minstret (p : Privilege) :
    StateEq (should_inc_minstret p) := by
  unfold should_inc_minstret get_countinhibit
  exact StateEq.bind
    (StateEq.bind (StateEq.readReg Register.mcountinhibit) fun _ => StateEq.pure _)
    fun _ => StateEq.andM (StateEq.pure _)
      (StateEq.bind (StateEq.readReg Register.minstretcfg) fun _ => StateEq.pure _)

theorem noncap_should_inc_minstret (_htag : TagRamContract) (_hplat : PlatformExterns)
    (p : Privilege) :
    NonCapRel (should_inc_minstret p) :=
  (stateEq_should_inc_minstret p).toNonCapRel

private theorem set_cur_privilege_full_wf (htag : TagRamContract) (p : Privilege) :
    PreservesInv FullWellFormed (set_cur_privilege p) :=
  fullWellFormed_writeReg htag Register.true_cur_privilege p trivial

private theorem writeReg_hart_state_full_wf (htag : TagRamContract) (hs : HartState) :
    PreservesInv FullWellFormed (LeanRV64D.writeReg Register.hart_state hs) :=
  fullWellFormed_writeReg htag Register.hart_state hs trivial

/-- Exact effect of `run_hart_waiting`: either leaves the entire state unchanged while
    returning `.Step_Waiting _`, or sets `hart_state := .HART_ACTIVE ()` and returns
    `.Step_Execute (.Retire_Success () | .Illegal_Instruction (), instbits)`. -/
theorem run_hart_waiting_spec (step_no : Int)
    (wr : WaitReason) (instbits : BitVec 32) (exit_wait : Bool)
    (s s' : State) (res : Step)
    (hrun : (run_hart_waiting step_no wr instbits exit_wait).run s = .ok res s') :
    ((∃ w, res = .Step_Waiting w) ∧ s' = s) ∨
    ((res = .Step_Execute (.Retire_Success (), instbits) ∨
      res = .Step_Execute (.Illegal_Instruction (), instbits)) ∧
     s' = { s with regs := s.regs.insert Register.hart_state (.HART_ACTIVE ()) }) := by
  have htw_branch : ∀ (sa sb : State),
      (do
        if ((←((pure ((← (cur_privilege ())) == Privilege.Machine)) <||> (do
             (pure ((_get_Mstatus_TW (← readReg Register.mstatus)) == 0#1))))) : Bool)
        then pure (Step.Step_Execute (.Retire_Success (), instbits))
        else pure (Step.Step_Execute (.Illegal_Instruction (), instbits))).run sa = .ok res sb →
      sb = sa ∧ (res = .Step_Execute (.Retire_Success (), instbits) ∨
                 res = .Step_Execute (.Illegal_Instruction (), instbits)) := by
    intro sa sb hbr
    sail_step hbr => p, sp, hp
    rw [stateEq_cur_privilege sa p sp hp] at hbr
    sail_step hbr => cond, sc, hcond
    have hsc : sc = sa :=
      (StateEq.orM (StateEq.pure _)
        (StateEq.bind (StateEq.readReg Register.mstatus) fun _ => StateEq.pure _)) sa cond sc hcond
    rw [hsc] at hbr
    cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hbr <;>
      exact ⟨hbr.2.symm, by simp [hbr.1]⟩
  unfold run_hart_waiting get_config_print_instr at hrun
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hrun
  sail_step hrun => wake, s1, hwake
  have hs1 : s1 = s := by
    unfold shouldWakeForInterrupt at hwake
    exact (StateEq.bind (StateEq.readReg Register.mip) fun _ =>
      StateEq.bind (StateEq.readReg Register.mie) fun _ => StateEq.pure _) s wake s1 hwake
  rw [hs1] at hrun
  cases wake with
  | true =>
    simp only [↓reduceIte] at hrun
    sail_step hrun => _, s2, hwr
    have hs2 := writeReg_ok_elim hwr
    obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
    subst hs'; subst hres
    exact Or.inr ⟨Or.inl rfl, hs2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    cases hv : valid_reservation () <;> cases wr <;> cases exit_wait
    all_goals (simp only [hv] at hrun; try simp only [pure_bind] at hrun)
    all_goals first
      | (obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hs'; subst hres
         exact Or.inl ⟨⟨_, rfl⟩, rfl⟩)
      | (sail_step hrun => _, s2, hwr
         have hs2 := writeReg_ok_elim hwr
         obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hs'; subst hres
         exact Or.inr ⟨Or.inl rfl, hs2⟩)
      | (sail_step hrun => _, s2, hwr
         have hs2 := writeReg_ok_elim hwr
         obtain ⟨hs', hres⟩ := htw_branch s2 s' hrun
         subst hs'; exact Or.inr ⟨hres, hs2⟩)

private theorem run_hart_waiting_full_wf (htag : TagRamContract) (step_no : Int)
    (wr : WaitReason) (instbits : BitVec 32) (exit_wait : Bool) :
    PreservesInv FullWellFormed (run_hart_waiting step_no wr instbits exit_wait) := by
  intro s res s' hwf hrun
  rcases run_hart_waiting_spec step_no wr instbits exit_wait s s' res hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨hwf, trivial⟩
  · exact ⟨⟨(writeReg_regPred _ Register.hart_state (.HART_ACTIVE ()) trivial s () _ hwf.1 rfl).1,
            ramCapsPredOn_of_regs_update htag s _ hwf.2⟩, trivial⟩

private theorem tick_pc_full_wf (htag : TagRamContract) :
    PreservesInv FullWellFormed (tick_pc ()) :=
  (UnprivCapInv.fullWF htag).tick_pc
    (fun v => fullWellFormed_writeReg htag Register.PC v trivial)
    (fun hv _ => fullWellFormed_writeReg htag Register.PCC _ hv)

private theorem set_mepc_full_wf (htag : TagRamContract) (val : BitVec 64) :
    PreservesInv FullWellFormed (set_mepc val) := by
  unfold set_mepc
  let A := AllCapInv.fullWF htag
  refine PreservesInv.bind (A.readY .mepc_y) fun c hc => ?_
  refine PreservesInv.bind (pureSail_setCapCSRAddr c _).toPreservesInvAny fun c' ⟨hwf', _, _⟩ => ?_
  exact A.writeY .mepc_y c' (hwf' hc)

private theorem set_sepc_full_wf (htag : TagRamContract) (val : BitVec 64) :
    PreservesInv FullWellFormed (set_sepc val) := by
  unfold set_sepc
  let A := AllCapInv.fullWF htag
  refine PreservesInv.bind (A.readY .sepc_y) fun c hc => ?_
  refine PreservesInv.bind (pureSail_setCapCSRAddr c _).toPreservesInvAny fun c' ⟨hwf', _, _⟩ => ?_
  exact A.writeY .sepc_y c' (hwf' hc)

/-- `trap_handler` preserves `FullWellFormed` for every privilege level and trap cause. -/
theorem trap_handler_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64) (info : Option (BitVec 64)) :
    PreservesInv FullWellFormed (trap_handler del_priv intr c pc info) := by
  have hptv : ∀ (p : Privilege) (cause : BitVec 64),
      PreservesInv FullWellFormed (prepare_trap_vector p cause) := fun p cause =>
    prepare_trap_vector_inv (AllCapInv.fullWF htag) p cause fun _ addr _ hwf =>
      capWellFormed_with_address hwf addr
  unfold trap_handler get_config_print_platform
  refine PreservesInv.bind (P := fun _ => True) ?_ fun newPc _ => ?_
  · cases del_priv with
    | Machine =>
      repeat (first
        | exact hptv _ _
        | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
        | (refine PreservesInv.bind (set_mepc_full_wf htag _) fun _ _ => ?_)
        | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
           · first
             | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
             | exact set_cur_privilege_full_wf htag _))
    | Supervisor =>
      repeat (first
        | exact hptv _ _
        | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
        | (refine PreservesInv.bind (set_sepc_full_wf htag _) fun _ _ => ?_)
        | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
           · first
             | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
             | exact set_cur_privilege_full_wf htag _))
    | User =>
      exact fun _ _ _ _ h => False.elim (internal_error_not_ok h)
  · refine PreservesInv.bind (handle_trap_extension_wf_inv (AllCapInv.fullWF htag)
      (fun _ h => h) (fun _ _ h hget => h.1 _ _ hget) del_priv pc) fun _ _ => ?_
    exact PreservesInv.pure trivial

/-- `exception_handler` preserves `FullWellFormed` for ALL control transfers
    (`CTL_TRAP`, `CTL_MRET`, and `CTL_SRET`). -/
theorem exception_handler_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (cur_priv : Privilege) (ctl : ctl_result) (pc : BitVec 64) :
    PreservesInv FullWellFormed (exception_handler cur_priv ctl pc) := by
  cases ctl with
  | CTL_TRAP e =>
    unfold exception_handler get_config_print_platform
    refine PreservesInv.bind (P := fun _ => True)
      (by noncap_auto : NonCapRel _).toPreservesFullWF fun del_priv _ => ?_
    exact trap_handler_full_wf htag hplat del_priv false (exceptionType_to_bits e.trap) pc e.excinfo
  | CTL_MRET u =>
    cases u
    unfold exception_handler get_config_print_platform
    repeat (first
      | exact prepare_xret_target_wf_inv (AllCapInv.fullWF htag) (fun _ => capWellFormed_unsealCap) _
      | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
         · first
           | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
           | exact set_cur_privilege_full_wf htag _))
  | CTL_SRET u =>
    cases u
    unfold exception_handler get_config_print_platform
    repeat (first
      | exact prepare_xret_target_wf_inv (AllCapInv.fullWF htag) (fun _ => capWellFormed_unsealCap) _
      | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
         · first
           | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
           | exact set_cur_privilege_full_wf htag _))

private theorem handle_cheri_exception_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (ty : CapCheckType) (va : virtaddr) :
    PreservesInv FullWellFormed (handle_cheri_exception ty va) := by
  cases va with | Virtaddr addr =>
  unfold handle_cheri_exception get_config_print_platform
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
  refine PreservesInv.bind (exception_handler_full_wf htag hplat p _ pc) fun npc _ => ?_
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullWF

private theorem handle_mem_exception_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (va : virtaddr) (e : ExceptionType) :
    PreservesInv FullWellFormed (handle_mem_exception va e) := by
  cases va with | Virtaddr addr =>
  unfold handle_mem_exception
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
  refine PreservesInv.bind (exception_handler_full_wf htag hplat p _ pc) fun npc _ => ?_
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullWF

private theorem handle_translate_exception_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (va : virtaddr) (e : ExceptionType) :
    PreservesInv FullWellFormed (handle_translate_exception va e) := by
  cases va with | Virtaddr addr =>
  unfold handle_translate_exception
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
  refine PreservesInv.bind (exception_handler_full_wf htag hplat p _ pc) fun npc _ => ?_
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullWF

private theorem handle_illegal_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (instbits : BitVec 32) :
    PreservesInv FullWellFormed (handle_illegal instbits) := by
  unfold handle_illegal
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
  refine PreservesInv.bind (exception_handler_full_wf htag hplat p _ pc) fun npc _ => ?_
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullWF

private theorem handle_interrupt_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (i : InterruptType) (del_priv : Privilege) :
    PreservesInv FullWellFormed (handle_interrupt i del_priv) := by
  unfold handle_interrupt
  refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
  refine PreservesInv.bind (trap_handler_full_wf htag hplat del_priv true (interruptType_to_bits i) pc none) fun npc _ => ?_
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullWF

/-! ### 3. Whole-Step Well-Formedness Directly on `run_hart_active` and `try_step` -/

/-- **Full `run_hart_active` Well-Formedness**:
    Every active-hart step (interrupt check → `fetch ()` → `ext_decode`/`ext_decode_compressed`
    → `execute instruction`) preserves `FullWellFormed` unconditionally across all 386 opcodes. -/
theorem run_hart_active_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (step_no : Nat) :
    PreservesInv FullWellFormed (run_hart_active step_no) := by
  unfold run_hart_active get_config_print_instr ext_fetch_hook
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun priv _ => ?_
  refine PreservesInv.bind (stateEq_dispatchInterrupt priv).toPreservesInv fun intr _ => ?_
  cases intr with
  | some p => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (noncap_fetch htag hplat).toPreservesFullWF fun f _ => ?_
    cases f with
    | F_Ext_Error _ => exact PreservesInv.pure trivial
    | F_Error _ => exact PreservesInv.pure trivial
    | F_RVC h =>
      refine PreservesInv.bind (noncap_ext_decode_compressed htag hplat h).toPreservesFullWF fun inst _ => ?_
      refine PreservesInv.bind (PreservesInv.pure (Q := fun _ => True) trivial) fun _ _ => ?_
      refine PreservesInv.bind (stateEq_currentlyEnabled .Ext_Zca).toPreservesInv fun en _ => ?_
      cases en with
      | false => exact PreservesInv.pure trivial
      | true =>
        refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
        refine PreservesInv.bind (NonCapRel.writeReg_nonCap htag Register.nextPC rfl _).toPreservesFullWF fun _ _ => ?_
        refine PreservesInv.bind (execute_all_well_formed htag hplat inst) fun _ _ => ?_
        exact PreservesInv.pure trivial
    | F_Base w =>
      refine PreservesInv.bind (noncap_ext_decode htag hplat w).toPreservesFullWF fun inst _ => ?_
      refine PreservesInv.bind (noncap_ext_print_instr step_no inst w).toPreservesFullWF fun _ _ => ?_
      refine PreservesInv.bind (NonCapRel.readReg Register.PC).toPreservesFullWF fun pc _ => ?_
      refine PreservesInv.bind (NonCapRel.writeReg_nonCap htag Register.nextPC rfl _).toPreservesFullWF fun _ _ => ?_
      refine PreservesInv.bind (execute_all_well_formed htag hplat inst) fun _ _ => ?_
      exact PreservesInv.pure trivial

/-- **Full `try_step` Well-Formedness**:
    Directly on Sail's top-level `try_step`, every step — active or waiting, interrupt, fetch
    fault, decode, execute (all 386 opcodes), CHERI/memory/translate/illegal trap handler,
    `tick_pc`, and `minstret` update — preserves `FullWellFormed` unconditionally. -/
theorem try_step_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (step_no : Nat) (exit_wait : Bool) :
    PreservesInv FullWellFormed (try_step step_no exit_wait) := by
  unfold try_step get_config_print_instr get_config_rvfi
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind (noncap_should_inc_minstret htag hplat p).toPreservesFullWF fun inc _ => ?_
  refine PreservesInv.bind (NonCapRel.writeReg_nonCap htag Register.minstret_increment rfl inc).toPreservesFullWF fun _ _ => ?_
  refine PreservesInv.bind (P := fun _ => True) ?_ fun step_val _ => ?_
  · refine PreservesInv.bind (NonCapRel.readReg Register.hart_state).toPreservesFullWF fun hs _ => ?_
    cases hs with
    | HART_WAITING w => exact run_hart_waiting_full_wf htag step_no w.1 w.2 exit_wait
    | HART_ACTIVE u => exact run_hart_active_full_wf htag hplat step_no
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
    · cases step_val with
      | Step_Pending_Interrupt p => exact handle_interrupt_full_wf htag hplat p.1 p.2
      | Step_Ext_Fetch_Failure e =>
        unfold ext_handle_fetch_check_error
        exact handle_cheri_exception_full_wf htag hplat _ _
      | Step_Fetch_Failure p => exact handle_mem_exception_full_wf htag hplat p.1 p.2
      | Step_Waiting _ => dsimp only; exact (by noncap_auto : NonCapRel _).toPreservesFullWF
      | Step_Execute p =>
        rcases p with ⟨ex, instbits⟩
        cases ex with
        | Retire_Success u => cases u; dsimp only; exact (by noncap_auto : NonCapRel _).toPreservesFullWF
        | Trap t =>
          dsimp only
          refine PreservesInv.bind (exception_handler_full_wf htag hplat t.1 t.2.1 t.2.2) fun npc _ => ?_
          exact (NonCapRel.set_next_pc htag npc).toPreservesFullWF
        | Memory_Exception m => exact handle_mem_exception_full_wf htag hplat m.1 m.2
        | Illegal_Instruction u => cases u; exact handle_illegal_full_wf htag hplat instbits
        | Translate_Exception t => exact handle_translate_exception_full_wf htag hplat t.1 t.2.1
        | CHERI_Exception c => exact handle_cheri_exception_full_wf htag hplat c.1 c.2
        | Enter_Wait wr =>
          dsimp only
          split
          · exact (by noncap_auto : NonCapRel _).toPreservesFullWF
          · exact writeReg_hart_state_full_wf htag _
        | Ext_DataAddr_Check_Failure e =>
          unfold ext_handle_data_check_error
          exact handle_cheri_exception_full_wf htag hplat e.cause e.addr
    · refine PreservesInv.bind (NonCapRel.readReg Register.hart_state).toPreservesFullWF fun hs _ => ?_
      cases hs with
      | HART_WAITING _ => exact PreservesInv.pure trivial
      | HART_ACTIVE _ =>
        refine PreservesInv.bind (tick_pc_full_wf htag) fun _ _ => ?_
        exact (by noncap_auto : NonCapRel _).toPreservesFullWF

/-- Multi-step trace relation for `try_step`. -/
inductive TryStepTrace : State → State → Prop where
  | refl (s : State) : TryStepTrace s s
  | step {s s' s'' : State} (step_no : Nat) (exit_wait : Bool) (b : Bool) :
      (try_step step_no exit_wait).run s = .ok b s' →
      TryStepTrace s' s'' →
      TryStepTrace s s''

/-- **Multi-Step `try_step` Trace Well-Formedness**:
    Across any finite sequence of `try_step` transitions, no tagged malformed capability can
    ever appear in any architectural register or 16-byte RAM slot. -/
theorem try_step_trace_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    {s s' : State} (htr : TryStepTrace s s') (hwf : FullWellFormed s) :
    FullWellFormed s' := by
  induction htr with
  | refl _ => exact hwf
  | step step_no exit_wait b hstep _ ih =>
    exact ih (try_step_full_wf htag hplat step_no exit_wait _ _ _ hwf hstep).1

/-! ### 4. Whole-Step Unprivileged Monotonicity (Deriving `PccTagged` from `fetch`) -/

private theorem noncap_preserves_pccTagged {s s' : State}
    (hstep : NonCapStep s s') (hpcc : PccTagged s) : PccTagged s' := by
  intro c hget
  rcases hstep.1 Register.PCC rfl with heq | ⟨_, _, huc⟩
  · exact hpcc c (heq ▸ hget)
  · exact False.elim huc

/-- **End-to-End `run_hart_active` Unprivileged Authority Monotonicity**:
    Outside debug mode (`debug_mode_active = false`), if `run_hart_active` retires an
    instruction (`Step_Execute (.Retire_Success (), _)`), then `FullUnprivInv Auth s0` is
    preserved across fetch, decode, and execute — with **NO manual `PccTagged` hypothesis**
    (`PccTagged` is derived directly from `fetch_rvc_or_base_requires_pcc_bounds`). -/
theorem run_hart_active_unpriv_monotonicity (htag : TagRamContract) (hplat : PlatformExterns)
    (Auth : AuthoritySet) (s0 s s' : State) (step_no : Nat) (instbits : BitVec 32)
    (hnoasr : AuthHasNoASR Auth)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (htidc : ReadableTidcBounded Auth s)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hinv : FullUnprivInv Auth s0 s)
    (hrun : (run_hart_active step_no).run s = .ok (.Step_Execute (.Retire_Success (), instbits)) s') :
    FullUnprivInv Auth s0 s' := by
  unfold run_hart_active get_config_print_instr ext_fetch_hook at hrun
  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
  sail_step hrun => priv, s1, h1
  have hs1 := stateEq_cur_privilege s priv s1 h1; rw [hs1] at hrun
  sail_step hrun => intr, s2, h2
  have hs2 := stateEq_dispatchInterrupt priv s intr s2 h2; rw [hs2] at hrun
  cases intr with
  | some p =>
    obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
    cases hres
  | none =>
    sail_step hrun => f, s3, hf
    have hnc3 : NonCapStep s s3 := noncap_fetch htag hplat s f s3 hf
    have hinv3 := hnc3.preserves_fullUnpriv hinv
    have hfetch := fetch_rvc_or_base_requires_pcc_bounds htag hplat s s3 f hdbg hf
    cases f with
    | F_Ext_Error _ => obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; cases hres
    | F_Error _ => obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; cases hres
    | F_RVC h =>
      obtain ⟨hcap_eq, _, _, pc, pcc, _, hpcc_get, hpcc_nm, _, _, _⟩ := hfetch
      have hpcc3 : PccTagged s3 := by
        intro c hget
        rw [← hcap_eq Register.PCC rfl] at hget
        rw [hpcc_get] at hget; cases hget
        exact (Bool.and_eq_true _ _ ▸ hpcc_nm).1
      sail_step hrun => inst, s4, h4
      have hnc4 := noncap_ext_decode_compressed htag hplat h s3 inst s4 h4
      have hinv4 := hnc4.preserves_fullUnpriv hinv3
      have hpcc4 := noncap_preserves_pccTagged hnc4 hpcc3
      sail_step hrun => _, s5, h5; rw [← (pure_ok_iff.mp h5).2] at hrun
      sail_step hrun => en, s6, h6
      have hs6 := stateEq_currentlyEnabled .Ext_Zca s4 en s6 h6; rw [hs6] at hrun
      cases en with
      | false => obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; cases hres
      | true =>
        sail_step hrun => _, s7, h7; rw [(readReg_ok_elim h7).2] at hrun
        sail_step hrun => _, s8, h8
        have hnc8 := NonCapRel.writeReg_nonCap htag Register.nextPC rfl _ s4 () s8 h8
        have hinv8 := hnc8.preserves_fullUnpriv hinv4
        have hpcc8 := noncap_preserves_pccTagged hnc8 hpcc4
        have htidc8 : ReadableTidcBounded Auth s8 :=
          readableTidcBounded_of_eq htidc
            ((hnc3.trans (hnc4.trans hnc8)).2.1.debugModeEq.symm)
            ((hnc3.trans (hnc4.trans hnc8)).2.1.privilegeEq.symm)
            ((hinv8.unpriv.privCapCsrs Register.mtidc (by decide)).trans (hinv.unpriv.privCapCsrs Register.mtidc (by decide)).symm)
            ((hinv8.unpriv.privCapCsrs Register.stidc (by decide)).trans (hinv.unpriv.privCapCsrs Register.stidc (by decide)).symm)
        sail_step hrun => r, s9, h9
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
        injection hres with hp; injection hp with hr _
        subst hr; subst hs'
        exact execute_all_unpriv_monotonicity Auth s0 htag hplat hnoasr hUnsealClosed inst s8
          (.Retire_Success ()) s9 htidc8 hinv8 hpcc8 h9
    | F_Base w =>
      obtain ⟨hcap_eq, _, _, pc, pcc, _, hpcc_get, hpcc_nm, _, _, _, _⟩ := hfetch
      have hpcc3 : PccTagged s3 := by
        intro c hget
        rw [← hcap_eq Register.PCC rfl] at hget
        rw [hpcc_get] at hget; cases hget
        exact (Bool.and_eq_true _ _ ▸ hpcc_nm).1
      sail_step hrun => inst, s4, h4
      have hnc4 := noncap_ext_decode htag hplat w s3 inst s4 h4
      have hinv4 := hnc4.preserves_fullUnpriv hinv3
      have hpcc4 := noncap_preserves_pccTagged hnc4 hpcc3
      sail_step hrun => _, s5, h5
      have hnc5 := noncap_ext_print_instr step_no inst w s4 () s5 h5
      have hinv5 := hnc5.preserves_fullUnpriv hinv4
      have hpcc5 := noncap_preserves_pccTagged hnc5 hpcc4
      sail_step hrun => _, s6, h6; rw [(readReg_ok_elim h6).2] at hrun
      sail_step hrun => _, s7, h7
      have hnc7 := NonCapRel.writeReg_nonCap htag Register.nextPC rfl _ s5 () s7 h7
      have hinv7 := hnc7.preserves_fullUnpriv hinv5
      have hpcc7 := noncap_preserves_pccTagged hnc7 hpcc5
      have htidc7 : ReadableTidcBounded Auth s7 :=
        readableTidcBounded_of_eq htidc
          ((hnc3.trans (hnc4.trans (hnc5.trans hnc7))).2.1.debugModeEq.symm)
          ((hnc3.trans (hnc4.trans (hnc5.trans hnc7))).2.1.privilegeEq.symm)
          ((hinv7.unpriv.privCapCsrs Register.mtidc (by decide)).trans (hinv.unpriv.privCapCsrs Register.mtidc (by decide)).symm)
          ((hinv7.unpriv.privCapCsrs Register.stidc (by decide)).trans (hinv.unpriv.privCapCsrs Register.stidc (by decide)).symm)
      sail_step hrun => r, s8, h8
      obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
      injection hres with hp; injection hp with hr _
      subst hr; subst hs'
      exact execute_all_unpriv_monotonicity Auth s0 htag hplat hnoasr hUnsealClosed inst s7
        (.Retire_Success ()) s8 htidc7 hinv7 hpcc7 h8

/-! ### 5. Unconstrained Full-Machine `try_step` & Trace Capability Monotonicity -/

theorem interruptType_to_bits_le_13 (i : InterruptType) :
    (zero_extend (m := 63) (interruptType_to_bits i)).toNat ≤ 13 := by
  cases i <;> decide

private theorem mcause_is_interrupt_zero (old : BitVec 64) (c : BitVec 8) :
    _get_Mcause_IsInterrupt (Mk_Mcause
      (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange old (64 -i 1) (64 -i 1) (bool_to_bits false))
        (64 -i 2) 0 (zero_extend (m := 64 -i 1) c))) = 0#1 := by
  have h1 : Sail.BitVec.updateSubrange old (64 -i 1) (64 -i 1) (bool_to_bits false) =
      Sail.BitVec.updateSubrange' old 63 1 0#1 := rfl
  have h2 : ∀ x : BitVec 64,
      Sail.BitVec.updateSubrange x (64 -i 2) 0 (zero_extend (m := 64 -i 1) c) =
      Sail.BitVec.updateSubrange' x 0 63 (BitVec.setWidth 63 c) := fun _ => rfl
  have h3 : ∀ x : BitVec 64,
      _get_Mcause_IsInterrupt (Mk_Mcause x) = BitVec.extractLsb' 63 1 x := fun _ => rfl
  rw [h1, h2, h3]
  unfold Sail.BitVec.updateSubrange'
  bv_decide

private theorem mcause_cause_le_13 (old : BitVec 64) (intr : Bool) (c : BitVec 8)
    (hc : (zero_extend (m := 63) c).toNat ≤ 13) :
    (_get_Mcause_Cause (Mk_Mcause
      (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange old (64 -i 1) (64 -i 1) (bool_to_bits intr))
        (64 -i 2) 0 (zero_extend (m := 64 -i 1) c)))).toNat ≤ 13 := by
  have hval : _get_Mcause_Cause (Mk_Mcause
      (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange old (64 -i 1) (64 -i 1) (bool_to_bits intr))
        (64 -i 2) 0 (zero_extend (m := 64 -i 1) c))) = zero_extend (m := 63) c := by
    have h1 : Sail.BitVec.updateSubrange old (64 -i 1) (64 -i 1) (bool_to_bits intr) =
        Sail.BitVec.updateSubrange' old 63 1 (bool_bits_forwards intr) := rfl
    have h2 : ∀ x : BitVec 64,
        Sail.BitVec.updateSubrange x (64 -i 2) 0 (zero_extend (m := 64 -i 1) c) =
        Sail.BitVec.updateSubrange' x 0 63 (BitVec.setWidth 63 c) := fun _ => rfl
    have h3 : ∀ x : BitVec 64,
        _get_Mcause_Cause (Mk_Mcause x) = BitVec.extractLsb' 0 63 x := fun _ => rfl
    have h4 : zero_extend (m := 63) c = BitVec.setWidth 63 c := rfl
    rw [h1, h2, h3, h4]
    unfold Sail.BitVec.updateSubrange' bool_bits_forwards
    cases intr <;> bv_decide
  rw [hval]; exact hc

private theorem cause_valid_of_bool_le_13 (old : BitVec 64) (intr : Bool) (c : BitVec 8)
    (hc : intr = false ∨ (zero_extend (m := 63) c).toNat ≤ 13) :
    let cause := Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange old (64 -i 1) (64 -i 1) (bool_to_bits intr))
      (64 -i 2) 0 (zero_extend (m := 64 -i 1) c)
    _get_Mcause_IsInterrupt (Mk_Mcause cause) = 0#1 ∨
    (_get_Mcause_Cause (Mk_Mcause cause)).toNat ≤ 13 := by
  rcases hc with rfl | hle
  · exact Or.inl (mcause_is_interrupt_zero old c)
  · exact Or.inr (mcause_cause_le_13 old intr c hle)

private theorem set_cur_privilege_strict (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (p : Privilege) :
    PreservesInv (MachineCapStateInv strictAuth.holds) (set_cur_privilege p) :=
  machineCapStateInv_writeReg_nonTvec_nonPcPcc htag Register.true_cur_privilege
    (by decide) (by decide) (by decide) (by decide) p trivial trivial

private theorem set_cur_privilege_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (p : Privilege) :
    PreservesInv (FullCapStateInv Auth) (set_cur_privilege p) :=
  set_cur_privilege_strict Auth.toStrict htag p

theorem writeReg_hart_state_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hs : HartState) :
    PreservesInv (FullCapStateInv Auth) (LeanRV64D.writeReg Register.hart_state hs) :=
  fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.hart_state
    (by decide) (by decide) (by decide) (by decide) hs trivial trivial

theorem tick_pc_fullCap (Auth : AuthoritySet) (htag : TagRamContract) :
    PreservesInv (FullCapStateInv Auth) (tick_pc ()) := by
  intro s _ s' hinv hrun
  unfold tick_pc at hrun
  sail_step hrun => npcc, s1, h1; obtain ⟨hget_npcc, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => npc, s2, h2; obtain ⟨hget_npc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => newPcc, s3, h3
  obtain ⟨hs3, ⟨_, hle_new, haddr_new, huns_new, hcan_new⟩, _⟩ :=
    pureSail_setCapAddrChecked npcc npc false s newPcc s3 h3
  rw [hs3] at hrun
  sail_step hrun => _, s4, h4; rw [writeReg_ok_elim h4] at hrun
  sail_step hrun => npc2, s5, h5; obtain ⟨hget_npc2, hs5⟩ := readReg_ok_elim h5; rw [hs5] at hrun
  have hnpc_eq : npc2 = npc := by
    have hne : (Register.PCC == Register.nextPC) = false := rfl
    simp only [Std.ExtDHashMap.get?_insert, hne, Bool.false_eq_true, ↓reduceDIte] at hget_npc2
    rw [hget_npc] at hget_npc2; cases hget_npc2; rfl
  rw [hnpc_eq] at hrun
  sail_step hrun => _, s6, h6; rw [writeReg_ok_elim h6] at hrun
  sail_step hrun => _, s7, h7; rw [(readReg_ok_elim h7).2] at hrun
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']
  have hb_new : Auth.holds newPcc :=
    Auth.downward newPcc npcc (hinv.regsBounded Register.nextPCC npcc hget_npcc)
      (hle_new (Auth.wellFormed npcc (hinv.regsBounded Register.nextPCC npcc hget_npcc))).toCapLeq
  have hc_new : CapCanonical newPcc := hcan_new (hinv.canonical Register.nextPCC npcc hget_npcc)
  have hb1 := (writeReg_regPred (AllCapRegBounded Auth) Register.PCC newPcc hb_new s () _ hinv.regsBounded rfl).1
  have hb2 := (writeReg_regPred (AllCapRegBounded Auth) Register.PC npc trivial _ () _ hb1 rfl).1
  have hc1 := (writeReg_regPred (RegCapProp CapCanonical CapCanonical) Register.PCC newPcc hc_new s () _ hinv.canonical rfl).1
  have hc2 := (writeReg_regPred (RegCapProp CapCanonical CapCanonical) Register.PC npc trivial _ () _ hc1 rfl).1
  have hne_pc_pcc : (Register.PC == Register.PCC) = false := rfl
  refine ⟨⟨hb2, hc2, ramCapsPredOn_of_regs_update htag s _ hinv.ramBounded,
    ⟨fun v hv => hinv.validTvec.mtvec v (by simpa [Std.ExtDHashMap.get?_insert] using hv),
     fun v hv => hinv.validTvec.stvec v (by simpa [Std.ExtDHashMap.get?_insert] using hv)⟩,
    fun pc pcc hpc hpcc => by
      simp only [Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hpc
      rw [Std.ExtDHashMap.get?_insert] at hpcc
      simp only [hne_pc_pcc, Bool.false_eq_true, ↓reduceDIte, Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hpcc
      rw [← hpcc, ← hpc, haddr_new],
    fun pcc hpcc => by
      rw [Std.ExtDHashMap.get?_insert] at hpcc
      simp only [hne_pc_pcc, Bool.false_eq_true, ↓reduceDIte, Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hpcc
      exact hpcc ▸ huns_new rfl⟩, trivial⟩

private theorem prepare_trap_vector_strict (strictAuth : StrictAuthoritySet) (htag : TagRamContract)
    (p : Privilege) (cause : BitVec 64)
    (hcause : _get_Mcause_IsInterrupt (Mk_Mcause cause) = 0#1 ∨
              (_get_Mcause_Cause (Mk_Mcause cause)).toNat ≤ 13) :
    PreservesInv (MachineCapStateInv strictAuth.holds) (prepare_trap_vector p cause) := by
  intro s addr s' hinv hrun
  have ⟨hbc', hvt'⟩ := prepare_trap_vector_bounded_of_validTvec_strict strictAuth p cause hcause s addr s'
    hinv.toRegCanon hinv.validTvec hrun
  have hkeep : s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
      s'.regs.get? Register.PCC = s.regs.get? Register.PCC ∧
      s'.mem = s.mem ∧
      (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s) := by
    unfold prepare_trap_vector at hrun
    have htail : ∀ (tvec : Capability),
        (do
          if ((Functions.not (← readReg Register.debug_mode_active)) : Bool)
          then set_next_pcc { tvec with address := addr }
          else pure ()).run s = .ok () s' →
        s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
        s'.regs.get? Register.PCC = s.regs.get? Register.PCC ∧
        s'.mem = s.mem ∧
        (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s) := by
      intro tvec hr
      sail_step hr => dbg, s1, h1; rw [(readReg_ok_elim h1).2] at hr
      cases dbg
      · simp only [Functions.not, Bool.not_false, ↓reduceIte] at hr
        unfold set_next_pcc at hr
        sail_step hr => c', s2, h2; rw [(pureSail_convertInvalidAddrCap _ s c' s2 h2).1] at hr
        rw [writeReg_ok_elim hr]
        exact ⟨by simp [Std.ExtDHashMap.get?_insert], by simp [Std.ExtDHashMap.get?_insert], rfl,
               fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩
      · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hr
        rw [← hr.2]; exact ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl⟩
    cases p with
    | User => simp [internal_error, sail_assert, PreSail.sail_assert] at hrun
    | Machine =>
      sail_step hrun => tvec, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
      cases hta : tvec_addr (Mk_Mtvec tvec.address) cause with
      | none => rw [hta] at hrun; simp [internal_error, sail_assert, PreSail.sail_assert] at hrun
      | some a =>
        rw [hta] at hrun
        sail_step hrun => u, s2, h2; cases u
        obtain ⟨ha, hs2⟩ := pure_ok_iff.mp hrun
        subst ha; subst hs2; exact htail tvec h2
    | Supervisor =>
      sail_step hrun => tvec, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
      cases hta : tvec_addr (Mk_Mtvec tvec.address) cause with
      | none => rw [hta] at hrun; simp [internal_error, sail_assert, PreSail.sail_assert] at hrun
      | some a =>
        rw [hta] at hrun
        sail_step hrun => u, s2, h2; cases u
        obtain ⟨ha, hs2⟩ := pure_ok_iff.mp hrun
        subst ha; subst hs2; exact htail tvec h2
  obtain ⟨hpc, hpcc, hmem, htags⟩ := hkeep
  refine ⟨⟨hbc'.1, hbc'.2, fun a v o _ halign hrt hrb =>
      hinv.ramBounded a v o trivial halign ((htags _ true).mp hrt)
        ((readBytes_congr 16 a.toNat s' s (fun _ _ => by rw [hmem]) (v, o)).mp hrb),
    hvt',
    fun pc pcc h1 h2 => hinv.pcPccCoupled pc pcc (hpc ▸ h1) (hpcc ▸ h2),
    fun pcc hg => hinv.pccUnsealed pcc (hpcc ▸ hg)⟩, trivial⟩

private theorem handle_trap_extension_strict (strictAuth : StrictAuthoritySet) (htag : TagRamContract)
    (p : Privilege) (pc : BitVec 64)
    (s s' : State) (hinv : MachineCapStateInv strictAuth.holds s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (handle_trap_extension p pc).run s = .ok () s') :
    MachineCapStateInv strictAuth.holds s' := by
  have hbc' := handle_trap_extension_bounded_of_coupled_strict strictAuth p pc s s' hinv.toRegCanon hcoupled hrun
  unfold handle_trap_extension at hrun
  sail_step hrun => dbg, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
  cases dbg
  · simp only [Functions.not, Bool.not_false, ↓reduceIte] at hrun
    sail_step hrun => pcc, s2, h2; rw [(readReg_ok_elim h2).2] at hrun
    sail_step hrun => pair, s3, h3; rw [(pureSail_setCapAddr pcc pc s pair s3 h3).1] at hrun
    cases p with
    | User => exact absurd hrun internal_error_not_ok
    | Machine =>
      unfold set_mepc_y legalize_epc_y at hrun
      sail_step hrun => v', s4, h4; rw [(pureSail_convertInvalidAddrCap _ s v' s4 h4).1] at hrun
      sail_step hrun => c', s5, h5; rw [(pureSail_setCapAddrChecked v' _ true s c' s5 h5).1] at hrun
      have hs' := writeReg_ok_elim hrun
      rw [hs'] at hbc' ⊢
      exact ⟨hbc'.1, hbc'.2, ramCapsPredOn_of_regs_update htag s _ hinv.ramBounded,
        ⟨fun v hv => hinv.validTvec.mtvec v (by simpa [Std.ExtDHashMap.get?_insert] using hv),
         fun v hv => hinv.validTvec.stvec v (by simpa [Std.ExtDHashMap.get?_insert] using hv)⟩,
        fun pc' pcc' h1 h2 => hinv.pcPccCoupled pc' pcc'
          (by simpa [Std.ExtDHashMap.get?_insert] using h1)
          (by simpa [Std.ExtDHashMap.get?_insert] using h2),
        fun pcc' hpcc' => hinv.pccUnsealed pcc' (by simpa [Std.ExtDHashMap.get?_insert] using hpcc')⟩
    | Supervisor =>
      unfold set_sepc_y legalize_epc_y at hrun
      sail_step hrun => v', s4, h4; rw [(pureSail_convertInvalidAddrCap _ s v' s4 h4).1] at hrun
      sail_step hrun => c', s5, h5; rw [(pureSail_setCapAddrChecked v' _ true s c' s5 h5).1] at hrun
      have hs' := writeReg_ok_elim hrun
      rw [hs'] at hbc' ⊢
      exact ⟨hbc'.1, hbc'.2, ramCapsPredOn_of_regs_update htag s _ hinv.ramBounded,
        ⟨fun v hv => hinv.validTvec.mtvec v (by simpa [Std.ExtDHashMap.get?_insert] using hv),
         fun v hv => hinv.validTvec.stvec v (by simpa [Std.ExtDHashMap.get?_insert] using hv)⟩,
        fun pc' pcc' h1 h2 => hinv.pcPccCoupled pc' pcc'
          (by simpa [Std.ExtDHashMap.get?_insert] using h1)
          (by simpa [Std.ExtDHashMap.get?_insert] using h2),
        fun pcc' hpcc' => hinv.pccUnsealed pcc' (by simpa [Std.ExtDHashMap.get?_insert] using hpcc')⟩
  · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    rw [← hrun.2]; exact hinv

private theorem set_mepc_strict (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (val : BitVec 64) :
    PreservesInv (MachineCapStateInv strictAuth.holds) (set_mepc val) := by
  unfold set_mepc
  refine PreservesInv.bind (P := fun c => strictAuth.holds c ∧ CapCanonical c) (fun s c s' hinv hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hinv, hinv.regsBounded Register.mepc_y c hget, hinv.canonical Register.mepc_y c hget⟩) fun c hc => ?_
  refine PreservesInv.bind (pureSail_setCapCSRAddr c _).toPreservesInvAny fun c' ⟨_, hle, hcan'⟩ => ?_
  exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag Register.mepc_y
    (by decide) (by decide) (by decide) (by decide) c' (strictAuth.downward c' c hc.1 (hle (strictAuth.wellFormed c hc.1))) (hcan' hc.2)

private theorem set_sepc_strict (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (val : BitVec 64) :
    PreservesInv (MachineCapStateInv strictAuth.holds) (set_sepc val) := by
  unfold set_sepc
  refine PreservesInv.bind (P := fun c => strictAuth.holds c ∧ CapCanonical c) (fun s c s' hinv hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hinv, hinv.regsBounded Register.sepc_y c hget, hinv.canonical Register.sepc_y c hget⟩) fun c hc => ?_
  refine PreservesInv.bind (pureSail_setCapCSRAddr c _).toPreservesInvAny fun c' ⟨_, hle, hcan'⟩ => ?_
  exact machineCapStateInv_writeReg_nonTvec_nonPcPcc htag Register.sepc_y
    (by decide) (by decide) (by decide) (by decide) c' (strictAuth.downward c' c hc.1 (hle (strictAuth.wellFormed c hc.1))) (hcan' hc.2)

private theorem stateEq_track_trap (p : Privilege) : StateEq (track_trap p) := by
  have hcb : ∀ (n : String) (v : BitVec 64), n = "mstatus" ∨ n = "mcause" ∨ n = "mtval" ∨
      n = "mepc" ∨ n = "scause" ∨ n = "stval" ∨ n = "sepc" →
      StateEq (csr_name_write_callback n v) := by
    intro n v hn
    unfold csr_name_write_callback
    have hm : ∃ c, csr_name_map_backwards n = pure c := by
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by unfold csr_name_map_backwards; rfl⟩
    obtain ⟨c, hc⟩ := hm; rw [hc]
    exact StateEq.bind (StateEq.pure c) fun _ => StateEq.pure _
  unfold track_trap long_csr_write_callback
  refine StateEq.bind (StateEq.readReg Register.mstatus) fun _ => ?_
  refine StateEq.bind (hcb "mstatus" _ (by simp)) fun _ => ?_
  cases p with
  | User => exact fun _ _ _ h => False.elim (internal_error_not_ok h)
  | Machine =>
    refine StateEq.bind (StateEq.readReg Register.mcause) fun _ => ?_
    refine StateEq.bind (hcb "mcause" _ (by simp)) fun _ => ?_
    refine StateEq.bind (StateEq.readReg Register.mtval) fun _ => ?_
    refine StateEq.bind (hcb "mtval" _ (by simp)) fun _ => ?_
    refine StateEq.bind (StateEq.readReg Register.mepc) fun _ => ?_
    exact hcb "mepc" _ (by simp)
  | Supervisor =>
    refine StateEq.bind (StateEq.readReg Register.scause) fun _ => ?_
    refine StateEq.bind (hcb "scause" _ (by simp)) fun _ => ?_
    refine StateEq.bind (StateEq.readReg Register.stval) fun _ => ?_
    refine StateEq.bind (hcb "stval" _ (by simp)) fun _ => ?_
    refine StateEq.bind (StateEq.readReg Register.sepc) fun _ => ?_
    exact hcb "sepc" _ (by simp)

private theorem strictCap_writeReg_ctrl (strictAuth : StrictAuthoritySet) (htag : TagRamContract)
    (r : Register) (hr : r = .mstatus ∨ r = .mtval ∨ r = .stval ∨ r = .mcause ∨ r = .scause)
    (v : RegisterType r) (s s' : State)
    (hinv : MachineCapStateInv strictAuth.holds s) (hrun : (writeReg r v).run s = .ok () s') :
    MachineCapStateInv strictAuth.holds s' ∧
    (∀ pcc, s'.regs.get? Register.PCC = some pcc ↔ s.regs.get? Register.PCC = some pcc) ∧
    (∀ rc, rc ≠ r → s'.regs.get? rc = s.regs.get? rc) := by
  have hne_m : r ≠ .mtvec_y := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hne_s : r ≠ .stvec_y := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hne_pc : r ≠ .PC := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hne_pcc : r ≠ .PCC := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb : RegCapProp strictAuth.holds strictAuth.holds r v := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> trivial
  have hc : RegCapProp CapCanonical CapCanonical r v := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> trivial
  have hinv' := (machineCapStateInv_writeReg_nonTvec_nonPcPcc htag r hne_m hne_s hne_pc hne_pcc v hb hc s () s' hinv hrun).1
  have hs' := writeReg_ok_elim hrun
  refine ⟨hinv', fun pcc => by rw [hs']; simp [Std.ExtDHashMap.get?_insert, beq_false_of_ne hne_pcc],
          fun rc hne => by rw [hs']; simp [Std.ExtDHashMap.get?_insert, beq_false_of_ne hne.symm]⟩

theorem trap_handler_strict (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (_hplat : PlatformExterns)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64) (info : Option (BitVec 64))
    (hc : intr = false ∨ (zero_extend (m := 63) c).toNat ≤ 13)
    (s : State) (newPc : BitVec 64) (s' : State)
    (hinv : MachineCapStateInv strictAuth.holds s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (trap_handler del_priv intr c pc info).run s = .ok newPc s') :
    MachineCapStateInv strictAuth.holds s' := by
  have hptv_pcc : ∀ (p : Privilege) (cause : BitVec 64) sa sb,
      (prepare_trap_vector p cause).run sa = .ok newPc sb →
      ∀ pcc, sb.regs.get? Register.PCC = some pcc → sa.regs.get? Register.PCC = some pcc := by
    intro p cause sa sb hr pcc hg
    unfold prepare_trap_vector at hr
    have htail : ∀ (tvec : Capability),
        (do
          if ((Functions.not (← readReg Register.debug_mode_active)) : Bool)
          then set_next_pcc { tvec with address := newPc }
          else pure ()).run sa = .ok () sb →
        sa.regs.get? Register.PCC = some pcc := by
      intro tvec ht
      sail_step ht => dbg, sd, hd; rw [(readReg_ok_elim hd).2] at ht
      cases dbg
      · simp only [Functions.not, Bool.not_false, ↓reduceIte] at ht
        unfold set_next_pcc at ht
        sail_step ht => c', sc', hcc; rw [(pureSail_convertInvalidAddrCap _ sa c' sc' hcc).1] at ht
        rw [writeReg_ok_elim ht] at hg
        simpa [Std.ExtDHashMap.get?_insert] using hg
      · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at ht
        rw [← ht.2] at hg; exact hg
    cases p with
    | User => simp [internal_error, sail_assert, PreSail.sail_assert] at hr
    | Machine =>
      sail_step hr => tv, st1, ht1; rw [(readReg_ok_elim ht1).2] at hr
      cases hta : tvec_addr (Mk_Mtvec tv.address) cause with
      | none => rw [hta] at hr; simp [internal_error, sail_assert, PreSail.sail_assert] at hr
      | some a =>
        rw [hta] at hr
        sail_step hr => _, st2, ht2
        obtain ⟨ha, hsb⟩ := pure_ok_iff.mp hr
        subst ha; subst hsb; exact htail tv ht2
    | Supervisor =>
      sail_step hr => tv, st1, ht1; rw [(readReg_ok_elim ht1).2] at hr
      cases hta : tvec_addr (Mk_Mtvec tv.address) cause with
      | none => rw [hta] at hr; simp [internal_error, sail_assert, PreSail.sail_assert] at hr
      | some a =>
        rw [hta] at hr
        sail_step hr => _, st2, ht2
        obtain ⟨ha, hsb⟩ := pure_ok_iff.mp hr
        subst ha; subst hsb; exact htail tv ht2
  have hrd_ms : ∀ sa (b : BitVec 64) sb, (readReg Register.mstatus).run sa = .ok b sb → sb = sa :=
    fun _ _ _ h => (readReg_ok_elim h).2
  unfold trap_handler get_config_print_platform at hrun
  sail_step hrun => npc, s_mid, hmid
  have heq_npc : npc = newPc := by
    sail_step hrun => _, _, _
    exact (pure_ok_iff.mp hrun).1
  subst heq_npc
  have htail_res : MachineCapStateInv strictAuth.holds s_mid ∧
      (∀ pcc, s_mid.regs.get? Register.PCC = some pcc → pcc.address = pc) := by
    cases del_priv with
    | User => exact absurd hmid internal_error_not_ok
    | Machine =>
      sail_step hmid => old_mc, s1, h1; rw [(readReg_ok_elim h1).2] at hmid
      sail_step hmid => _, s2, h2
      obtain ⟨hi2, hp2, _⟩ := strictCap_writeReg_ctrl strictAuth htag .mcause (by simp) _ s s2 hinv h2
      sail_step hmid => mc1_rd, s2a, h2a; rw [(readReg_ok_elim h2a).2] at hmid
      have hmc2a : mc1_rd = Sail.BitVec.updateSubrange old_mc (64 -i 1) (64 -i 1) (bool_to_bits intr) := by
        have hg := (readReg_ok_elim h2a).1
        rw [writeReg_ok_elim h2] at hg; simpa [Std.ExtDHashMap.get?_insert] using hg.symm
      subst hmc2a
      sail_step hmid => _, s3, h3
      obtain ⟨hi3, hp3, _⟩ := strictCap_writeReg_ctrl strictAuth htag .mcause (by simp) _ s2 s3 hi2 h3
      have hmc3 : s3.regs.get? Register.mcause = some (Sail.BitVec.updateSubrange
          (Sail.BitVec.updateSubrange old_mc (64 -i 1) (64 -i 1) (bool_to_bits intr))
          (64 -i 2) 0 (zero_extend (m := 64 -i 1) c)) := by
        rw [writeReg_ok_elim h3]; simp
      sail_step hmid => ms1, s3a, h3a; rw [hrd_ms _ _ _ h3a] at hmid
      sail_step hmid => ms2, s3b, h3b; rw [hrd_ms _ _ _ h3b] at hmid
      sail_step hmid => _, s4, h4
      obtain ⟨hi4, hp4, he4⟩ := strictCap_writeReg_ctrl strictAuth htag .mstatus (by simp) _ s3 s4 hi3 h4
      sail_step hmid => ms3, s4a, h4a; rw [hrd_ms _ _ _ h4a] at hmid
      sail_step hmid => _, s5, h5
      obtain ⟨hi5, hp5, he5⟩ := strictCap_writeReg_ctrl strictAuth htag .mstatus (by simp) _ s4 s5 hi4 h5
      sail_step hmid => ms4, s5a, h5a; rw [hrd_ms _ _ _ h5a] at hmid
      sail_step hmid => cp, s5b, h5b; rw [stateEq_cur_privilege s5 cp s5b h5b] at hmid
      sail_step hmid => _, s6, h6
      obtain ⟨hi6, hp6, he6⟩ := strictCap_writeReg_ctrl strictAuth htag .mstatus (by simp) _ s5 s6 hi5 h6
      sail_step hmid => _, s7, h7
      obtain ⟨hi7, hp7, he7⟩ := strictCap_writeReg_ctrl strictAuth htag .mtval (by simp) _ s6 s7 hi6 h7
      sail_step hmid => _, s8, h8
      have hi8 := (set_mepc_strict strictAuth htag pc s7 () s8 hi7 h8).1
      have hp8 : ∀ pcc, s8.regs.get? Register.PCC = some pcc ↔ s7.regs.get? Register.PCC = some pcc := by
        intro pcc; unfold set_mepc at h8
        sail_step h8 => ep, se1, he1; rw [(readReg_ok_elim he1).2] at h8
        sail_step h8 => ep', se2, he2; rw [(pureSail_setCapCSRAddr ep _ s7 ep' se2 he2).1] at h8
        rw [writeReg_ok_elim h8]; simp [Std.ExtDHashMap.get?_insert]
      have hmc8 : s8.regs.get? Register.mcause = s7.regs.get? Register.mcause := by
        unfold set_mepc at h8
        sail_step h8 => ep, se1, he1; rw [(readReg_ok_elim he1).2] at h8
        sail_step h8 => ep', se2, he2; rw [(pureSail_setCapCSRAddr ep _ s7 ep' se2 he2).1] at h8
        rw [writeReg_ok_elim h8]; simp [Std.ExtDHashMap.get?_insert]
      sail_step hmid => _, s9, h9
      have hi9 := (set_cur_privilege_strict strictAuth htag .Machine s8 () s9 hi8 h9).1
      have hp9 : ∀ pcc, s9.regs.get? Register.PCC = some pcc ↔ s8.regs.get? Register.PCC = some pcc := by
        intro pcc; rw [writeReg_ok_elim h9]; simp [Std.ExtDHashMap.get?_insert]
      have hmc9 : s9.regs.get? Register.mcause = s8.regs.get? Register.mcause := by
        rw [writeReg_ok_elim h9]; simp [Std.ExtDHashMap.get?_insert]
      sail_step hmid => _, s10, h10
      rw [stateEq_track_trap .Machine s9 () s10 h10] at hmid
      sail_step hmid => cause_val, s11, h11
      obtain ⟨hget_mc, hs11⟩ := readReg_ok_elim h11; rw [hs11] at hmid
      have hmc_eq : s9.regs.get? Register.mcause = some (Sail.BitVec.updateSubrange
          (Sail.BitVec.updateSubrange old_mc (64 -i 1) (64 -i 1) (bool_to_bits intr))
          (64 -i 2) 0 (zero_extend (m := 64 -i 1) c)) := by
        rw [hmc9, hmc8, he7 .mcause (by decide), he6 .mcause (by decide),
            he5 .mcause (by decide), he4 .mcause (by decide), hmc3]
      rw [hmc_eq] at hget_mc; cases hget_mc
      have hptv := (prepare_trap_vector_strict strictAuth htag .Machine _ (cause_valid_of_bool_le_13 old_mc intr c hc) s9 npc s_mid hi9 hmid).1
      exact ⟨hptv, fun pcc hg =>
        hcoupled pcc ((hp2 pcc).mp ((hp3 pcc).mp ((hp4 pcc).mp ((hp5 pcc).mp ((hp6 pcc).mp ((hp7 pcc).mp ((hp8 pcc).mp ((hp9 pcc).mp (hptv_pcc .Machine _ s9 s_mid hmid pcc hg)))))))))⟩
    | Supervisor =>
      sail_step hmid => en, s_en, h_en; rw [stateEq_currentlyEnabled .Ext_S s en s_en h_en] at hmid
      sail_step hmid => _, s0, h0
      have hs0 : s0 = s := by
        unfold sail_assert PreSail.sail_assert at h0
        split at h0
        · exact (pure_ok_iff.mp h0).2.symm
        · simp [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at h0
      rw [hs0] at hmid
      sail_step hmid => old_sc, s1, h1; rw [(readReg_ok_elim h1).2] at hmid
      sail_step hmid => _, s2, h2
      obtain ⟨hi2, hp2, _⟩ := strictCap_writeReg_ctrl strictAuth htag .scause (by simp) _ s s2 hinv h2
      sail_step hmid => sc1_rd, s2a, h2a; rw [(readReg_ok_elim h2a).2] at hmid
      have hsc2a : sc1_rd = Sail.BitVec.updateSubrange old_sc (64 -i 1) (64 -i 1) (bool_to_bits intr) := by
        have hg := (readReg_ok_elim h2a).1
        rw [writeReg_ok_elim h2] at hg; simpa [Std.ExtDHashMap.get?_insert] using hg.symm
      subst hsc2a
      sail_step hmid => _, s3, h3
      obtain ⟨hi3, hp3, _⟩ := strictCap_writeReg_ctrl strictAuth htag .scause (by simp) _ s2 s3 hi2 h3
      have hsc3 : s3.regs.get? Register.scause = some (Sail.BitVec.updateSubrange
          (Sail.BitVec.updateSubrange old_sc (64 -i 1) (64 -i 1) (bool_to_bits intr))
          (64 -i 2) 0 (zero_extend (m := 64 -i 1) c)) := by
        rw [writeReg_ok_elim h3]; simp
      sail_step hmid => ms1, s3a, h3a; rw [hrd_ms _ _ _ h3a] at hmid
      sail_step hmid => ms2, s3b, h3b; rw [hrd_ms _ _ _ h3b] at hmid
      sail_step hmid => _, s4, h4
      obtain ⟨hi4, hp4, he4⟩ := strictCap_writeReg_ctrl strictAuth htag .mstatus (by simp) _ s3 s4 hi3 h4
      sail_step hmid => ms3, s4a, h4a; rw [hrd_ms _ _ _ h4a] at hmid
      sail_step hmid => _, s5, h5
      obtain ⟨hi5, hp5, he5⟩ := strictCap_writeReg_ctrl strictAuth htag .mstatus (by simp) _ s4 s5 hi4 h5
      sail_step hmid => ms4, s5a, h5a; rw [hrd_ms _ _ _ h5a] at hmid
      sail_step hmid => spp, s5b, h5b
      have hs5b : s5b = s5 := by
        sail_step h5b => cp, scp, hcp; rw [stateEq_cur_privilege s5 cp scp hcp] at h5b
        cases cp with
        | User => exact (pure_ok_iff.mp h5b).2.symm
        | Supervisor => exact (pure_ok_iff.mp h5b).2.symm
        | Machine => exact absurd h5b internal_error_not_ok
      rw [hs5b] at hmid
      sail_step hmid => _, s6, h6
      obtain ⟨hi6, hp6, he6⟩ := strictCap_writeReg_ctrl strictAuth htag .mstatus (by simp) _ s5 s6 hi5 h6
      sail_step hmid => _, s7, h7
      obtain ⟨hi7, hp7, he7⟩ := strictCap_writeReg_ctrl strictAuth htag .stval (by simp) _ s6 s7 hi6 h7
      sail_step hmid => _, s8, h8
      have hi8 := (set_sepc_strict strictAuth htag pc s7 () s8 hi7 h8).1
      have hp8 : ∀ pcc, s8.regs.get? Register.PCC = some pcc ↔ s7.regs.get? Register.PCC = some pcc := by
        intro pcc; unfold set_sepc at h8
        sail_step h8 => ep, se1, he1; rw [(readReg_ok_elim he1).2] at h8
        sail_step h8 => ep', se2, he2; rw [(pureSail_setCapCSRAddr ep _ s7 ep' se2 he2).1] at h8
        rw [writeReg_ok_elim h8]; simp [Std.ExtDHashMap.get?_insert]
      have hsc8 : s8.regs.get? Register.scause = s7.regs.get? Register.scause := by
        unfold set_sepc at h8
        sail_step h8 => ep, se1, he1; rw [(readReg_ok_elim he1).2] at h8
        sail_step h8 => ep', se2, he2; rw [(pureSail_setCapCSRAddr ep _ s7 ep' se2 he2).1] at h8
        rw [writeReg_ok_elim h8]; simp [Std.ExtDHashMap.get?_insert]
      sail_step hmid => _, s9, h9
      have hi9 := (set_cur_privilege_strict strictAuth htag .Supervisor s8 () s9 hi8 h9).1
      have hp9 : ∀ pcc, s9.regs.get? Register.PCC = some pcc ↔ s8.regs.get? Register.PCC = some pcc := by
        intro pcc; rw [writeReg_ok_elim h9]; simp [Std.ExtDHashMap.get?_insert]
      have hsc9 : s9.regs.get? Register.scause = s8.regs.get? Register.scause := by
        rw [writeReg_ok_elim h9]; simp [Std.ExtDHashMap.get?_insert]
      sail_step hmid => _, s10, h10
      rw [stateEq_track_trap .Supervisor s9 () s10 h10] at hmid
      sail_step hmid => cause_val, s11, h11
      obtain ⟨hget_sc, hs11⟩ := readReg_ok_elim h11; rw [hs11] at hmid
      have hsc_eq : s9.regs.get? Register.scause = some (Sail.BitVec.updateSubrange
          (Sail.BitVec.updateSubrange old_sc (64 -i 1) (64 -i 1) (bool_to_bits intr))
          (64 -i 2) 0 (zero_extend (m := 64 -i 1) c)) := by
        rw [hsc9, hsc8, he7 .scause (by decide), he6 .scause (by decide),
            he5 .scause (by decide), he4 .scause (by decide), hsc3]
      rw [hsc_eq] at hget_sc; cases hget_sc
      have hptv := (prepare_trap_vector_strict strictAuth htag .Supervisor _ (cause_valid_of_bool_le_13 old_sc intr c hc) s9 npc s_mid hi9 hmid).1
      exact ⟨hptv, fun pcc hg =>
        hcoupled pcc ((hp2 pcc).mp ((hp3 pcc).mp ((hp4 pcc).mp ((hp5 pcc).mp ((hp6 pcc).mp ((hp7 pcc).mp ((hp8 pcc).mp ((hp9 pcc).mp (hptv_pcc .Supervisor _ s9 s_mid hmid pcc hg)))))))))⟩
  sail_step hrun => _, s_end, hend
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  exact handle_trap_extension_strict strictAuth htag del_priv pc s_mid s' htail_res.1 htail_res.2 (hs' ▸ hend)

theorem trap_handler_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64) (info : Option (BitVec 64))
    (hc : intr = false ∨ (zero_extend (m := 63) c).toNat ≤ 13)
    (s : State) (newPc : BitVec 64) (s' : State)
    (hinv : FullCapStateInv Auth s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (trap_handler del_priv intr c pc info).run s = .ok newPc s') :
    FullCapStateInv Auth s' :=
  trap_handler_strict Auth.toStrict htag hplat del_priv intr c pc info hc s newPc s' hinv hcoupled hrun

theorem exception_handler_trap_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (cur_priv : Privilege) (e : sync_exception) (pc : BitVec 64)
    (s : State) (npc : BitVec 64) (s' : State)
    (hinv : FullCapStateInv Auth s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (exception_handler cur_priv (.CTL_TRAP e) pc).run s = .ok npc s') :
    FullCapStateInv Auth s' := by
  unfold exception_handler get_config_print_platform at hrun
  sail_step hrun => del_priv, s1, h1
  have hstep1 := (by noncap_auto : NonCapRel _).toPreservesFullCapState Auth s del_priv s1 hinv h1
  have hcp1 : ∀ pcc, s1.regs.get? Register.PCC = some pcc → pcc.address = pc := by
    intro pcc hg
    rcases ((by noncap_auto : NonCapRel _) s del_priv s1 h1).1 Register.PCC rfl with heq | ⟨_, _, huc⟩
    · exact hcoupled pcc (heq ▸ hg)
    · exact False.elim huc
  exact trap_handler_fullCap Auth htag hplat del_priv false (exceptionType_to_bits e.trap) pc e.excinfo
    (Or.inl rfl) s1 npc s' hstep1.1 hcp1 hrun

private theorem exception_handler_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (cur_priv : Privilege) (ctl : ctl_result) (pc : BitVec 64)
    (s : State) (npc : BitVec 64) (s' : State)
    (hinv : FullCapStateInv Auth s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (exception_handler cur_priv ctl pc).run s = .ok npc s') :
    FullCapStateInv Auth s' := by
  cases ctl with
  | CTL_TRAP e =>
    exact exception_handler_trap_fullCap Auth htag hplat cur_priv e pc s npc s' hinv hcoupled hrun
  | CTL_MRET u =>
    cases u
    exact (exception_handler_xret_fullCap Auth htag hplat hUnsealClosed cur_priv (.CTL_MRET ()) (.inl rfl) pc s npc s' hinv hrun).1
  | CTL_SRET u =>
    cases u
    exact (exception_handler_xret_fullCap Auth htag hplat hUnsealClosed cur_priv (.CTL_SRET ()) (.inr rfl) pc s npc s' hinv hrun).1

theorem handle_cheri_exception_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (ty : CapCheckType) (va : virtaddr) :
    PreservesInv (FullCapStateInv Auth) (handle_cheri_exception ty va) := by
  cases va with | Virtaddr addr =>
  intro s _ s' hinv hrun
  unfold handle_cheri_exception get_config_print_platform at hrun
  sail_step hrun => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hrun
  sail_step hrun => pc, s2, h2; obtain ⟨hpc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => npc, s3, h3
  have hi3 := exception_handler_trap_fullCap Auth htag hplat p _ pc s npc s3 hinv
    (fun pcc hpcc => hinv.pcPccCoupled pc pcc hpc hpcc) h3
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth s3 _ s' hi3 hrun

theorem handle_mem_exception_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (va : virtaddr) (e : ExceptionType) :
    PreservesInv (FullCapStateInv Auth) (handle_mem_exception va e) := by
  cases va with | Virtaddr addr =>
  intro s _ s' hinv hrun
  unfold handle_mem_exception at hrun
  sail_step hrun => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hrun
  sail_step hrun => pc, s2, h2; obtain ⟨hpc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => npc, s3, h3
  have hi3 := exception_handler_trap_fullCap Auth htag hplat p _ pc s npc s3 hinv
    (fun pcc hpcc => hinv.pcPccCoupled pc pcc hpc hpcc) h3
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth s3 _ s' hi3 hrun

theorem handle_translate_exception_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (va : virtaddr) (e : ExceptionType) :
    PreservesInv (FullCapStateInv Auth) (handle_translate_exception va e) := by
  cases va with | Virtaddr addr =>
  intro s _ s' hinv hrun
  unfold handle_translate_exception at hrun
  sail_step hrun => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hrun
  sail_step hrun => pc, s2, h2; obtain ⟨hpc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => npc, s3, h3
  have hi3 := exception_handler_trap_fullCap Auth htag hplat p _ pc s npc s3 hinv
    (fun pcc hpcc => hinv.pcPccCoupled pc pcc hpc hpcc) h3
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth s3 _ s' hi3 hrun

theorem handle_illegal_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (instbits : BitVec 32) :
    PreservesInv (FullCapStateInv Auth) (handle_illegal instbits) := by
  intro s _ s' hinv hrun
  unfold handle_illegal at hrun
  sail_step hrun => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hrun
  sail_step hrun => pc, s2, h2; obtain ⟨hpc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => npc, s3, h3
  have hi3 := exception_handler_trap_fullCap Auth htag hplat p _ pc s npc s3 hinv
    (fun pcc hpcc => hinv.pcPccCoupled pc pcc hpc hpcc) h3
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth s3 _ s' hi3 hrun

theorem handle_interrupt_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (i : InterruptType) (del_priv : Privilege) :
    PreservesInv (FullCapStateInv Auth) (handle_interrupt i del_priv) := by
  intro s _ s' hinv hrun
  unfold handle_interrupt at hrun
  sail_step hrun => pc, s1, h1; obtain ⟨hpc, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => npc, s2, h2
  have hi2 := trap_handler_fullCap Auth htag hplat del_priv true (interruptType_to_bits i) pc none
    (Or.inr (interruptType_to_bits_le_13 i)) s npc s2 hinv
    (fun pcc hpcc => hinv.pcPccCoupled pc pcc hpc hpcc) h2
  exact (NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth s2 _ s' hi2 hrun

private def StepTrapPcCoupled (s' : State) : Step → Prop
  | .Step_Execute (.Trap (_, _, pc), _) => s'.regs.get? Register.PC = some pc
  | _ => True

private theorem run_hart_active_fullCap (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (step_no : Nat) (s : State) (res : Step) (s' : State)
    (hinv : FullCapStateInv Auth s)
    (hrun : (run_hart_active step_no).run s = .ok res s') :
    FullCapStateInv Auth s' ∧ StepTrapPcCoupled s' res := by
  unfold run_hart_active get_config_print_instr ext_fetch_hook at hrun
  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
  sail_step hrun => priv, s1, h1; rw [stateEq_cur_privilege s priv s1 h1] at hrun
  sail_step hrun => intr, s2, h2; rw [stateEq_dispatchInterrupt priv s intr s2 h2] at hrun
  cases intr with
  | some p =>
    obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
    exact ⟨hs' ▸ hinv, trivial⟩
  | none =>
    sail_step hrun => f, s3, hf
    have hi3 := (noncap_fetch htag hplat s f s3 hf).preserves_fullCapStateInv hinv
    cases f with
    | F_Ext_Error _ => obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun; exact ⟨hs' ▸ hi3, trivial⟩
    | F_Error _ => obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun; exact ⟨hs' ▸ hi3, trivial⟩
    | F_RVC h =>
      sail_step hrun => inst, s4, h4
      have hi4 := (noncap_ext_decode_compressed htag hplat h s3 inst s4 h4).preserves_fullCapStateInv hi3
      sail_step hrun => _, s5, h5; rw [← (pure_ok_iff.mp h5).2] at hrun
      sail_step hrun => en, s6, h6; rw [stateEq_currentlyEnabled .Ext_Zca s4 en s6 h6] at hrun
      cases en with
      | false => obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun; exact ⟨hs' ▸ hi4, trivial⟩
      | true =>
        sail_step hrun => _, s7, h7; rw [(readReg_ok_elim h7).2] at hrun
        sail_step hrun => _, s8, h8
        have hi8 := (fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.nextPC
          (by decide) (by decide) (by decide) (by decide) _ trivial trivial s4 () s8 hi4 h8).1
        sail_step hrun => r, s9, h9
        obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
        refine ⟨hs' ▸ (execute_all_monotonicity Auth htag hplat hUnsealClosed inst s8 r s9 hi8 h9).1, ?_⟩
        cases r with
        | Trap t => exact hs' ▸ (execute_trap_pc_eq_PC inst s8 t.1 t.2.1 t.2.2 s9 h9).1
        | _ => trivial
    | F_Base w =>
      sail_step hrun => inst, s4, h4
      have hi4 := (noncap_ext_decode htag hplat w s3 inst s4 h4).preserves_fullCapStateInv hi3
      sail_step hrun => _, s5, h5
      have hi5 := (noncap_ext_print_instr step_no inst w s4 () s5 h5).preserves_fullCapStateInv hi4
      sail_step hrun => _, s6, h6; rw [(readReg_ok_elim h6).2] at hrun
      sail_step hrun => _, s7, h7
      have hi7 := (fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.nextPC
        (by decide) (by decide) (by decide) (by decide) _ trivial trivial s5 () s7 hi5 h7).1
      sail_step hrun => r, s8, h8
      obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
      refine ⟨hs' ▸ (execute_all_monotonicity Auth htag hplat hUnsealClosed inst s7 r s8 hi7 h8).1, ?_⟩
      cases r with
      | Trap t => exact hs' ▸ (execute_trap_pc_eq_PC inst s7 t.1 t.2.1 t.2.2 s8 h8).1
      | _ => trivial

/-- **Unconstrained Full-Machine `try_step` Capability Monotonicity**:
    Directly on Sail's top-level `try_step`, EVERY step — active or waiting,
    interrupt, fetch fault, decode, execute (all 386 opcodes), all 12-bit CSRs,
    all privilege modes (M/S/U), with or without `ASR`, with or without
    `debug_mode_active`, CHERI/memory/translate/illegal/ECALL trap handlers,
    `MRET`/`SRET`, `tick_pc`, and `minstret` update — preserves
    `FullCapStateInv Auth`. -/
theorem try_step_monotonicity (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (step_no : Nat) (exit_wait : Bool) :
    PreservesInv (FullCapStateInv Auth) (try_step step_no exit_wait) := by
  intro s b s' hinv hrun
  unfold try_step get_config_print_instr get_config_rvfi at hrun
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hrun
  sail_step hrun => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hrun
  sail_step hrun => inc, s2, h2; rw [stateEq_should_inc_minstret p s inc s2 h2] at hrun
  sail_step hrun => _, s3, h3
  have hi3 := (fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.minstret_increment
    (by decide) (by decide) (by decide) (by decide) inc trivial trivial s () s3 hinv h3).1
  sail_step hrun => step_val, s4, h4
  have ⟨hi4, htc4⟩ : FullCapStateInv Auth s4 ∧ StepTrapPcCoupled s4 step_val := by
    sail_step h4 => hs, s4a, h4a; rw [(readReg_ok_elim h4a).2] at h4
    cases hs with
    | HART_WAITING w =>
      rcases run_hart_waiting_spec step_no w.1 w.2 exit_wait s3 s4 step_val h4 with ⟨⟨_, rfl⟩, hs4⟩ | ⟨hres, hs4⟩
      · exact ⟨hs4 ▸ hi3, trivial⟩
      · rw [hs4]
        refine ⟨(fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.hart_state
          (by decide) (by decide) (by decide) (by decide) (.HART_ACTIVE ()) trivial trivial s3 () _ hi3 rfl).1, ?_⟩
        rcases hres with rfl | rfl <;> trivial
    | HART_ACTIVE u => exact run_hart_active_fullCap Auth htag hplat hUnsealClosed step_no s3 step_val s4 hi3 h4
  sail_step hrun => _, s5, h5
  have hi5 : FullCapStateInv Auth s5 := by
    cases step_val with
    | Step_Pending_Interrupt p => exact (handle_interrupt_fullCap Auth htag hplat p.1 p.2 s4 () s5 hi4 h5).1
    | Step_Ext_Fetch_Failure e =>
      unfold ext_handle_fetch_check_error at h5
      exact (handle_cheri_exception_fullCap Auth htag hplat _ _ s4 () s5 hi4 h5).1
    | Step_Fetch_Failure p => exact (handle_mem_exception_fullCap Auth htag hplat p.1 p.2 s4 () s5 hi4 h5).1
    | Step_Waiting _ => dsimp only at h5; exact ((by noncap_auto : NonCapRel _).toPreservesFullCapState Auth s4 () s5 hi4 h5).1
    | Step_Execute p =>
      rcases p with ⟨ex, instbits⟩
      cases ex with
      | Retire_Success u => cases u; dsimp only at h5; exact ((by noncap_auto : NonCapRel _).toPreservesFullCapState Auth s4 () s5 hi4 h5).1
      | Trap t =>
        dsimp only at h5
        sail_step h5 => npc, s5a, h5a
        have hi5a := exception_handler_fullCap Auth htag hplat hUnsealClosed t.1 t.2.1 t.2.2 s4 npc s5a hi4
          (fun pcc hpcc => hi4.pcPccCoupled t.2.2 pcc htc4 hpcc) h5a
        exact ((NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth s5a () s5 hi5a h5).1
      | Memory_Exception m => exact (handle_mem_exception_fullCap Auth htag hplat m.1 m.2 s4 () s5 hi4 h5).1
      | Illegal_Instruction u => cases u; exact (handle_illegal_fullCap Auth htag hplat instbits s4 () s5 hi4 h5).1
      | Translate_Exception t => exact (handle_translate_exception_fullCap Auth htag hplat t.1 t.2.1 s4 () s5 hi4 h5).1
      | CHERI_Exception c => exact (handle_cheri_exception_fullCap Auth htag hplat c.1 c.2 s4 () s5 hi4 h5).1
      | Enter_Wait wr =>
        dsimp only at h5
        split at h5
        · exact ((by noncap_auto : NonCapRel _).toPreservesFullCapState Auth s4 () s5 hi4 h5).1
        · exact (writeReg_hart_state_fullCap Auth htag _ s4 () s5 hi4 h5).1
      | Ext_DataAddr_Check_Failure e =>
        unfold ext_handle_data_check_error at h5
        exact (handle_cheri_exception_fullCap Auth htag hplat e.cause e.addr s4 () s5 hi4 h5).1
  sail_step hrun => hs', s6, h6; rw [(readReg_ok_elim h6).2] at hrun
  cases hs' with
  | HART_WAITING _ => obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; exact ⟨hs' ▸ hi5, trivial⟩
  | HART_ACTIVE _ =>
    sail_step hrun => _, s7, h7
    have hi7 := (tick_pc_fullCap Auth htag s5 () s7 hi5 h7).1
    exact ((by noncap_auto : NonCapRel _).toPreservesFullCapState Auth s7 b s' hi7 hrun)

/-- **Unconstrained Multi-Step `try_step` Trace Capability Monotonicity**:
    Across ANY finite sequence of `try_step` transitions, `FullCapStateInv Auth`
    is preserved unconditionally (all 386 instructions, all 12-bit CSRs, all
    privilege modes, with or without `ASR`, interrupts, traps, and `xRET`). -/
theorem try_step_trace_monotonicity (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    {s s' : State} (htr : TryStepTrace s s') (hinv : FullCapStateInv Auth s) :
    FullCapStateInv Auth s' := by
  induction htr with
  | refl _ => exact hinv
  | step step_no exit_wait b hstep _ ih =>
    exact ih (try_step_monotonicity Auth htag hplat hUnsealClosed step_no exit_wait _ _ _ hinv hstep).1

end CheriProofs
