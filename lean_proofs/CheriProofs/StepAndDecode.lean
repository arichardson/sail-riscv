/-
  CheriProofs.StepAndDecode
  =========================
  CHERI decode gating (`ext_decode`, `ext_decode_compressed`, `NOT_CAPMODE`,
  `NOT_C_CAPMODE`) and step-level composition (`execute`, `trap_handler`, `tick_pc`):

  1. Decode gating (`cheri_decode_ext.sail`):
     - `ext_decode_int_ptr_mode` / `ext_decode_compressed_int_ptr_mode`: in `IntPtrMode`,
       `ext_decode` and `ext_decode_compressed` dispatch directly to the standard decoders
       and never invoke `encdec_capmode_backwards` / `encdec_compressed_capmode_backwards`.
     - `ext_decode_cap_ptr_mode` / `ext_decode_compressed_cap_ptr_mode`: in `CapPtrMode`,
       `NOT_CAPMODE` / `NOT_C_CAPMODE` sentinels fall back to standard decode.
     - `execute_NOT_CAPMODE_unreachable` / `execute_NOT_C_CAPMODE_unreachable`: executing
       the sentinels directly always fails (`internal_error`).
  2. Well-formedness and monotonicity for `fetch`, `ext_decode*`, `trap_handler`, `tick_pc`,
     and `execute` + `tick_pc` (generic `try_step` / WFI / interrupt-polling loops omitted).
-/

import CheriProofs.CapMonotonicity
import CheriProofs.NoMalformedTag
import CheriProofs.MemAndFetchSafety
import LeanRV64D.CheriDecodeExt

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege PointerMode ExecutionResult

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
             | exact fullWellFormed_writeReg htag Register.true_cur_privilege _ trivial))
    | Supervisor =>
      repeat (first
        | exact hptv _ _
        | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
        | (refine PreservesInv.bind (set_sepc_full_wf htag _) fun _ _ => ?_)
        | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
           · first
             | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
             | exact fullWellFormed_writeReg htag Register.true_cur_privilege _ trivial))
    | User =>
      exact fun _ _ _ _ h => False.elim (internal_error_not_ok h)
  · refine PreservesInv.bind (handle_trap_extension_wf_inv (AllCapInv.fullWF htag)
      (fun _ h => h) (fun _ _ h hget => h.1 _ _ hget) del_priv pc) fun _ _ => ?_
    exact PreservesInv.pure trivial

/-! ### 3. `tick_pc`, `trap_handler`, & `execute + tick_pc` Monotonicity -/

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

/-- Executing any instruction followed by `tick_pc ()` preserves `FullWellFormed`. -/
theorem execute_and_tick_pc_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (s s1 s2 : State) (res : ExecutionResult)
    (hwf : FullWellFormed s)
    (hex : (execute instr).run s = .ok res s1)
    (htick : (tick_pc ()).run s1 = .ok () s2) :
    FullWellFormed s2 :=
  (tick_pc_full_wf htag s1 () s2 (execute_all_well_formed htag hplat instr s res s1 hwf hex).1 htick).1

/-- Executing any instruction followed by `tick_pc ()` preserves `FullCapStateInv Auth`. -/
theorem execute_and_tick_pc_monotonicity (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (instr : instruction) (s s1 s2 : State) (res : ExecutionResult)
    (hinv : FullCapStateInv Auth s)
    (hex : (execute instr).run s = .ok res s1)
    (htick : (tick_pc ()).run s1 = .ok () s2) :
    FullCapStateInv Auth s2 :=
  (tick_pc_fullCap Auth htag s1 () s2
    (execute_all_monotonicity Auth htag hplat hUnsealClosed instr s res s1 hinv hex).1 htick).1

end CheriProofs
