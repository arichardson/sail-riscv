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
     - `run_hart_active_full_wf`: `PreservesInv FullWellFormed (run_hart_active step_no)`.
     - `try_step_full_wf`: `PreservesInv FullWellFormed (try_step step_no exit_wait)` across
       active/waiting hart states, interrupts, fetch, decode, all 386 execute opcodes, all
       trap/exception handlers, and `tick_pc`.
     - `try_step_trace_full_wf`: arbitrary multi-step trace preservation of `FullWellFormed`.
  3. Whole-step unprivileged monotonicity without a manual `PccTagged` hypothesis:
     - `run_hart_active_unpriv_monotonicity`: derives `PccTagged` directly from
       `fetch_rvc_or_base_requires_pcc_bounds` (outside debug mode) and proves that every
       retiring `run_hart_active` step preserves `FullUnprivInv Auth s0`.
-/

import CheriProofs.CapMonotonicity
import CheriProofs.NoMalformedTag
import CheriProofs.MemAndFetchSafety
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

private theorem set_mepc_full_wf (htag : TagRamContract) (val : BitVec 64) :
    PreservesInv FullWellFormed (set_mepc val) := by
  unfold set_mepc
  let A := AllCapInv.fullWF htag
  refine PreservesInv.bind (A.readY .mepc_y) fun c _ => ?_
  refine PreservesInv.bind (pureSail_setCapCSRAddr c _).toPreservesInvAny fun c' ⟨hwf', _, _⟩ => ?_
  exact A.writeY .mepc_y c' hwf'

private theorem set_sepc_full_wf (htag : TagRamContract) (val : BitVec 64) :
    PreservesInv FullWellFormed (set_sepc val) := by
  unfold set_sepc
  let A := AllCapInv.fullWF htag
  refine PreservesInv.bind (A.readY .sepc_y) fun c _ => ?_
  refine PreservesInv.bind (pureSail_setCapCSRAddr c _).toPreservesInvAny fun c' ⟨hwf', _, _⟩ => ?_
  exact A.writeY .sepc_y c' hwf'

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
      (fun _ h => h) del_priv pc) fun _ _ => ?_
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
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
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
            ((hnc3.trans (hnc4.trans hnc8)).2.1.1.symm)
            ((hnc3.trans (hnc4.trans hnc8)).2.1.2.1.symm)
            ((hinv8.1.2.2.1 Register.mtidc (by decide)).trans (hinv.1.2.2.1 Register.mtidc (by decide)).symm)
            ((hinv8.1.2.2.1 Register.stidc (by decide)).trans (hinv.1.2.2.1 Register.stidc (by decide)).symm)
        sail_step hrun => r, s9, h9
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
        injection hres with hp; injection hp with hr _
        subst hr; subst hs'
        exact execute_all_monotonicity Auth s0 htag hplat hnoasr hsentry inst s8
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
          ((hnc3.trans (hnc4.trans (hnc5.trans hnc7))).2.1.1.symm)
          ((hnc3.trans (hnc4.trans (hnc5.trans hnc7))).2.1.2.1.symm)
          ((hinv7.1.2.2.1 Register.mtidc (by decide)).trans (hinv.1.2.2.1 Register.mtidc (by decide)).symm)
          ((hinv7.1.2.2.1 Register.stidc (by decide)).trans (hinv.1.2.2.1 Register.stidc (by decide)).symm)
      sail_step hrun => r, s8, h8
      obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
      injection hres with hp; injection hp with hr _
      subst hr; subst hs'
      exact execute_all_monotonicity Auth s0 htag hplat hnoasr hsentry inst s7
        (.Retire_Success ()) s8 htidc7 hinv7 hpcc7 h8

end CheriProofs
