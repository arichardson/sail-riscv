/-
  CheriProofs.NoMalformedTag
  ==========================
  Closed-loop full-system proof of the RISC-V CHERI (RVY64D) architectural invariant:

    "It is impossible to observe a tagged capability with malformed permissions,
     malformed bounds, or non-zero reserved bits (`reserved_0 ≠ 0#15` or
     `reserved_1 ≠ 0#7`) in ANY capability register or ANY 16-byte RAM slot,
     unless there was a fault in the memory/platform hardware (`TagRamContract`
     or `PlatformExterns`)."

  Covers ALL 386 instructions in Sail's top-level `execute (instr : instruction)`
  (RV64GCBVK + Zicond + Zicbo + Zicsr + Zfh + Zfa + Zb* + CHERI RVY64D, including
  `MRET`, `SRET`, `CSRReg`, `CSRImm`), `tick_pc`, integer writes (`wX_bits`),
  `force_pc`, all 10 YLEN CSR writes, trap/NMI/xRET transitions, and raw RAM writes.
-/

import CheriProofs.Auto.AllInstructions
import CheriProofs.TrapAndXret

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open NonCapAuto
open physaddr

/-! ### 1. Privileged Instruction Well-Formedness (`MRET`, `SRET`, `doCSR`) -/

def AllCapInv.fullWF (htag : TagRamContract) : AllCapInv where
  inv := FullWellFormed
  cap := capWellFormed
  readY r := by
    cases r <;> exact fun s c s' hfull hrun => by
      obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
      exact ⟨hfull, hfull.state _ _ hget⟩
  writeY r v hv := by
    cases r <;> exact (by apply fullWellFormed_writeReg htag; exact hv)
  downward _ _ _ hw _ _ := hw
  downwardOf _ _ hc2 hw _ _ := hw hc2

private theorem exception_handler_xret_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (cur_priv : Privilege) (ctl : ctl_result)
    (hctl : ctl = .CTL_MRET () ∨ ctl = .CTL_SRET ()) (pc : BitVec 64) :
    PreservesInv FullWellFormed (exception_handler cur_priv ctl pc) := by
  rcases hctl with rfl | rfl <;> (
    unfold exception_handler get_config_print_platform; dsimp only
    repeat (first
      | exact prepare_xret_target_wf_inv (AllCapInv.fullWF htag) (fun _ => capWellFormed_unsealCap) _
      | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
         · first
           | exact (by noncap_auto : NonCapRel _).toPreservesFullWF
           | exact fullWellFormed_writeReg htag Register.true_cur_privilege _ trivial)))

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
      (refine PreservesInv.bind (P := capWellFormed) ?_ fun wv hwf_wv => ?_;
       · first
         | exact PreservesInv.pure (capWellFormed_of_tag_false rfl)
         | (cases yw
            · exact PreservesInv.bind (stateEq_rX_bits rs1).toPreservesInv fun _ _ =>
                PreservesInv.pure (capWellFormed_of_tag_false rfl)
            · exact U.rY_bits rs1)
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
                    simp only [Bool.and_eq_true] at ht
                    exact hwf_wv ht.1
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

/-! ### 2. Full-ISA Well-Formedness Over All 386 Instructions (`execute_all_well_formed`) -/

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
     UnprivCapInv.fullWF_clearG htag,
     fun c newCap len exact _ _ extra hwf _ _ hset ht' => by
       obtain ⟨ht_new, hcond⟩ := clearTagIf_tag_eq_true ht'
       simp only [Bool.or_eq_false_iff] at hcond
       have hfields : newCap.tag = c.tag ∧ newCap.ap_p = c.ap_p ∧ newCap.g = c.g ∧
           newCap.reserved_0 = c.reserved_0 ∧ newCap.reserved_1 = c.reserved_1 := by
         have heq : newCap = (setCapBounds c c.address ((zero_extend (m := 65) c.address) + len)).2 := by rw [hset]
         rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
       have hm_c : capIsMalformed c = false := hwf (hfields.1 ▸ ht_new)
       have hbm := boundsMalformed_eq_false_of_capBoundsCheckMalformed_false hcond.2.1
       have hbm_eq : boundsMalformed { newCap with tag := newCap.tag && !(extra || (capBoundsCheckMalformed newCap || capIsSealed newCap)) } =
           boundsMalformed newCap := by unfold boundsMalformed; cases newCap; rfl
       unfold capIsMalformed permsMalformed capReservedValid at hm_c ⊢
       simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hm_c
       simp only [clearTagIf, Functions.not]
       rw [hbm_eq, hbm]
       simp only [hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2,
                  hm_c.1, hm_c.2.1, Bool.not_true, Bool.or_false],
     fun _ => capWellFormed_unsealCap⟩
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_execute_o1 (UnprivCapInv.fullWF htag), ctx
  all_goals first
    | exact execute_MRET_full_wf htag hplat _
    | exact execute_SRET_full_wf htag hplat _
    | exact execute_CSRReg_full_wf htag hplat _ _ _ _
    | exact execute_CSRImm_full_wf htag hplat _ _ _ _

/-! ### 3. Full-System Operation Set & Closed-Loop Trace Preservation -/

/-- Architectural capability-touching and RAM-touching operations covered by
    the closed-loop `FullWellFormed` theorem:
    - Any instruction `instr : LeanRV64D.instruction` executed via Sail's top-level
      `execute` (all 386 RV64GCBVK + CHERI opcodes, including `MRET`/`SRET`/`CSR*`),
    - `tick_pc`, `wX_bits` (all integer ALU/load writes), and `force_pc`,
    - All 10 YLEN CSR writes (`write_ylen_csr`, `write_ylen_csr_with_xlen`),
    - Trap, NMI, and xRET transitions (`prepare_trap_vector`, `handle_trap_extension`,
      `handle_nmi_extension`, `prepare_xret_target`),
    - Arbitrary non-capability RAM data writes (`write_ram ... false`, clearing
      overlapping tags) and well-formed capability RAM writes (`write_ram ... true`). -/
inductive CheriSystemOp where
  | exec_instr (instr : instruction)
  | tick_pc
  | write_x_bits (rd : regidx) (v : BitVec 64)
  | force_pc (addr : BitVec 64)
  | write_ylen_csr (csr : BitVec 12) (value : Capability) (hcap : capWellFormed value)
  | write_ylen_csr_xlen (csr : BitVec 12) (value : BitVec 64)
  | prepare_trap_vector (p : Privilege) (c : BitVec 64)
  | handle_trap_extension (p : Privilege) (pc : BitVec 64)
  | handle_nmi_extension (pc handler_pc : BitVec 64)
  | prepare_xret_target (p : Privilege)
  | ram_data_write (wk : write_kind) (addr : physaddr) (width : Nat)
      (hwidth : 0 < width ∧ width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width))
  | ram_cap_write (wk : write_kind) (addr : physaddr) (data : BitVec 128)
      (hcap : capWellFormed (bitsToCap true data))

noncomputable def execCheriSystemOp : CheriSystemOp → SailM Unit
  | .exec_instr instr => do let _ ← execute instr; pure ()
  | .tick_pc => tick_pc ()
  | .write_x_bits rd v => wX_bits rd v
  | .force_pc addr => force_pc addr
  | .write_ylen_csr csr value _ => do let _ ← write_ylen_csr csr value; pure ()
  | .write_ylen_csr_xlen csr value => do let _ ← write_ylen_csr_with_xlen csr value; pure ()
  | .prepare_trap_vector p c => do let _ ← prepare_trap_vector p c; pure ()
  | .handle_trap_extension p pc => handle_trap_extension p pc
  | .handle_nmi_extension pc handler_pc => handle_nmi_extension pc handler_pc
  | .prepare_xret_target p => do let _ ← prepare_xret_target p; pure ()
  | .ram_data_write wk addr width _ data => do let _ ← write_ram wk addr width data false; pure ()
  | .ram_cap_write wk addr data _ => do let _ ← write_ram wk addr 16 data true; pure ()

noncomputable def execSystemTrace : List CheriSystemOp → SailM Unit
  | [] => pure ()
  | op :: rest => do execCheriSystemOp op; execSystemTrace rest

/-- **Single-Step Closed-Loop Preservation**: Every operation in `CheriSystemOp`
    preserves `FullWellFormed` (both all 43 capability registers and all tagged
    16-byte RAM slots), assuming only `TagRamContract` and `PlatformExterns`. -/
theorem cheri_system_step_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (op : CheriSystemOp) :
    PreservesInv FullWellFormed (execCheriSystemOp op) := by
  have disc : ∀ {α : Type} {m : SailM α},
      PreservesInv FullWellFormed m → PreservesInv FullWellFormed (do let _ ← m; pure ()) :=
    fun h => PreservesInv.bind h fun _ _ => PreservesInv.pure trivial
  cases op with
  | exec_instr instr =>
    exact disc (execute_all_well_formed htag hplat instr)
  | tick_pc =>
    exact (UnprivCapInv.fullWF htag).tick_pc
      (fun v => fullWellFormed_writeReg htag Register.PC v trivial)
      (fun hv _ => fullWellFormed_writeReg htag Register.PCC _ hv)
  | write_x_bits rd v =>
    exact (UnprivCapInv.fullWF htag).wX_bits rd v
  | force_pc addr =>
    exact (UnprivCapInv.fullWF htag).force_pc
      (fun v => fullWellFormed_writeReg htag Register.PC v trivial)
      (fun hv _ => fullWellFormed_writeReg htag Register.PCC _ hv) addr
  | write_ylen_csr csr value hcap =>
    refine disc (write_ylen_csr_inv (AllCapInv.fullWF htag) csr value fun ht => ?_)
    simp only [Bool.and_eq_true] at ht
    exact hcap ht.1
  | write_ylen_csr_xlen csr value =>
    exact disc (write_ylen_csr_with_xlen_inv (AllCapInv.fullWF htag) csr value)
  | prepare_trap_vector p c =>
    exact disc (prepare_trap_vector_inv (AllCapInv.fullWF htag) p c fun _ addr _ hwf =>
      capWellFormed_with_address hwf addr)
  | handle_trap_extension p pc =>
    exact handle_trap_extension_wf_inv (AllCapInv.fullWF htag) (fun _ h => h) (fun _ _ h hget => h.1 _ _ hget) p pc
  | handle_nmi_extension pc handler_pc =>
    exact handle_nmi_extension_wf_inv (AllCapInv.fullWF htag) (fun _ h => h) (fun _ _ h hget => h.1 _ _ hget) pc handler_pc
  | prepare_xret_target p =>
    exact disc (prepare_xret_target_wf_inv (AllCapInv.fullWF htag) (fun _ => capWellFormed_unsealCap) p)
  | ram_data_write wk addr width hwidth data =>
    exact disc (write_ram_tag_false_preserves_fullWF htag wk addr width hwidth.1 hwidth.2 data)
  | ram_cap_write wk addr data hcap =>
    exact disc (write_ram_cap_preserves_fullWF htag wk addr data hcap)

/-- **Trace Closed-Loop Preservation**: Any finite execution trace of `CheriSystemOp`s
    starting from a well-formed machine state preserves `FullWellFormed`. -/
theorem cheri_system_trace_full_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (trace : List CheriSystemOp) :
    PreservesInv FullWellFormed (execSystemTrace trace) := by
  induction trace with
  | nil => exact PreservesInv.pure trivial
  | cons op rest ih =>
    exact PreservesInv.bind (cheri_system_step_full_wf htag hplat op) fun _ _ => ih

/-! ### 4. Headline Theorems — Forward & Contrapositive -/

/-- Explicit field-level validity predicate: whenever `c.tag = true`, all reserved
    fields are zero (`reserved_0 = 0#15`, `reserved_1 = 0#7`), neither permissions
    nor bounds are malformed, and `c.g = 0#1` when `sys_cheri_zylg = false`. -/
def CapFieldsValid (c : Capability) : Prop :=
  c.tag = true →
    c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 ∧
    permsMalformed c = false ∧ boundsMalformed c = false ∧
    (sys_cheri_zylg = false → c.g = 0#1)

/-- Predicate stating that a capability is tagged AND violates well-formedness
    (non-zero `reserved_0`, non-zero `reserved_1`, malformed permissions,
    malformed bounds, or non-zero `g` when `sys_cheri_zylg = false`). -/
def isTaggedMalformedOrReserved (c : Capability) : Prop :=
  c.tag = true ∧
    (c.reserved_0 ≠ 0#15 ∨ c.reserved_1 ≠ 0#7 ∨
     permsMalformed c = true ∨ boundsMalformed c = true ∨
     (sys_cheri_zylg = false ∧ c.g ≠ 0#1))

private theorem capWellFormed_imp_CapFieldsValid {c : Capability} (hwf : capWellFormed c) :
    CapFieldsValid c :=
  fun ht => (capWellFormed_iff c).mp hwf ht

private theorem regCapProp_wf_imp_fields {r : Register} {v : RegisterType r}
    (h : RegCapProp capWellFormed capWellFormed r v) :
    RegCapProp CapFieldsValid CapFieldsValid r v := by
  cases r <;> try exact trivial
  all_goals exact capWellFormed_imp_CapFieldsValid h

private theorem not_isTaggedMalformedOrReserved_of_fields {c : Capability}
    (hf : CapFieldsValid c) : ¬ isTaggedMalformedOrReserved c := by
  intro ⟨ht, hbad⟩
  obtain ⟨hr0, hr1, hp, hb, hg⟩ := hf ht
  rcases hbad with h | h | h | h | ⟨hz, hng⟩
  · exact h hr0
  · exact h hr1
  · rw [hp] at h; cases h
  · rw [hb] at h; cases h
  · exact hng (hg hz)

/-- **Main Closed-Loop Theorem — No Tagged Malformed or Reserved-Bit Capability
    Without a Hardware Fault**:
    Assuming a fault-free tag RAM and platform externs (`TagRamContract ∧ PlatformExterns`),
    after ANY finite trace of `CheriSystemOp`s starting from a well-formed state
    (`FullWellFormed s0`):
    1. Every capability stored in ANY of the 43 capability registers (`x1`–`x31`,
       `PCC`, `nextPCC`, `ddc`, `utidc`, `mtvec_y`, `stvec_y`, `mepc_y`, `sepc_y`,
       `mscratch_y`, `sscratch_y`, `mtidc`, `stidc`) satisfies `CapFieldsValid`.
    2. Every 16-byte aligned RAM slot whose tag bit is `true` decodes via
       `bitsToCap true` to a capability with `reserved_0 = 0#15`,
       `reserved_1 = 0#7`, `permsMalformed = false`, `boundsMalformed = false`,
       and `g = 0#1` when `sys_cheri_zylg = false`. -/
theorem cheri_no_tagged_malformed_or_reserved_without_mem_fault
    (htag : TagRamContract) (hplat : PlatformExterns)
    (trace : List CheriSystemOp) (s0 s' : State)
    (hinit : FullWellFormed s0)
    (hrun : (execSystemTrace trace).run s0 = .ok () s') :
    RegPredInv (RegCapProp CapFieldsValid CapFieldsValid) s' ∧
    (∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
      Sail.BitVec.extractLsb addr 3 0 = 0#4 →
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' →
      (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' →
      let c := bitsToCap true v
      c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 ∧
      permsMalformed c = false ∧ boundsMalformed c = false ∧
      (sys_cheri_zylg = false → c.g = 0#1)) := by
  have ⟨hwf_regs, hwf_ram⟩ := (cheri_system_trace_full_wf htag hplat trace s0 () s' hinit hrun).1
  refine ⟨fun r v hget => regCapProp_wf_imp_fields (hwf_regs r v hget),
    fun addr v o halign hrt hrb => capWellFormed_imp_CapFieldsValid (hwf_ram addr v o trivial halign hrt hrb) rfl⟩

/-- **Contrapositive — Observing a Tagged Malformed or Reserved-Bit Capability
    Implies a Memory/Platform Hardware Fault**:
    Starting from a well-formed initial state (`FullWellFormed s0`), if ANY finite
    execution trace reaches a state `s'` in which ANY architectural capability
    register OR ANY tagged 16-byte RAM slot holds a tagged capability with non-zero
    reserved bits, malformed permissions, or malformed bounds, then the fault-free
    hardware contract (`TagRamContract ∧ PlatformExterns`) MUST have been violated. -/
theorem cheri_malformed_or_reserved_tag_implies_mem_fault
    (trace : List CheriSystemOp) (s0 s' : State)
    (hinit : FullWellFormed s0)
    (hrun : (execSystemTrace trace).run s0 = .ok () s')
    (hobs :
      (¬ RegPredInv (RegCapProp CapFieldsValid CapFieldsValid) s') ∨
      (∃ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
        Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' ∧
        (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' ∧
        isTaggedMalformedOrReserved (bitsToCap true v))) :
    ¬ (TagRamContract ∧ PlatformExterns) := by
  intro ⟨htag, hplat⟩
  have ⟨hreg_ok, hram_ok⟩ :=
    cheri_no_tagged_malformed_or_reserved_without_mem_fault htag hplat trace s0 s' hinit hrun
  rcases hobs with hreg_bad | ⟨addr, v, o, halign, hrt, hrb, hbad⟩
  · exact hreg_bad hreg_ok
  · exact not_isTaggedMalformedOrReserved_of_fields (fun _ => hram_ok addr v o halign hrt hrb) hbad

/-! ### Input-Agnostic Destination Well-Formedness (`DestCapWF`) -/

def DestCapWF {α : Type} (rd : regidx) (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' →
    ∀ v s'', (rY_bits rd).run s' = EStateM.Result.ok v s'' → capWellFormed v

private theorem destCapWF_bind_preserves {α β : Type} {rd : regidx} {P : α → Prop}
    {m : SailM α} {f : α → SailM β} (hm : PreservesRegs m P) (hf : ∀ a, P a → DestCapWF rd (f a)) :
    DestCapWF rd (m >>= f) := by
  intro s b s' hrun v s'' hr
  sail_step hrun => a, s1, h
  exact hf a (hm s a s1 h).2 s1 b s' hrun v s'' hr

private theorem destCapWF_bind_pure {α : Type} {rd : regidx} {m : SailM α} {b : ExecutionResult}
    (hm : DestCapWF rd m) : DestCapWF rd (m >>= fun _ => Pure.pure b) := by
  intro s res s' hrun v s'' hr
  sail_step hrun => a, s1, h; obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
  exact hm s a s1 h v s'' hr

theorem wY_bits_destCapWF (rd : regidx) {c : Capability} (hwf : capWellFormed c) :
    DestCapWF rd (wY_bits rd c) := fun _ _ _ hw _ _ hr => by
  rcases wY_bits_read_eq rd c hw hr with rfl | rfl
  · exact capWellFormed_null_cap
  · exact hwf

theorem execute_YSEALE_dest_wf (hfull : sys_cheri_minimal_integrity_checks = false)
    (rd rs2 : regidx) : DestCapWF rd (execute_YSEALE rd rs2) :=
  destCapWF_bind_preserves (preservesRegs_rY_bits rs2) fun c2 _ =>
    destCapWF_bind_pure (wY_bits_destCapWF rd (capWellFormed_sealCap (by
      simpa [hfull, Functions.not] using capWellFormed_clearTagIf_malformed c2 (capIsSealed c2))))

theorem execute_YMODEW_dest_wf (hfull : sys_cheri_minimal_integrity_checks = false)
    (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YMODEW rd rs1 rs2) := by
  unfold execute_YMODEW
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ =>
    destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun _ _ => ?_
  simp only [pure_bind, hfull, Functions.not, Bool.not_false, Bool.true_and]
  refine destCapWF_bind_preserves (pureSail_canX _).toPreservesRegs fun _ _ => ?_
  have hwf1 := capWellFormed_clearTagIf_malformed c1 (capIsSealed c1)
  split
  · exact destCapWF_bind_preserves (pureSail_setCapMode _ _).toPreservesRegs fun _ hm =>
      destCapWF_bind_pure (wY_bits_destCapWF rd (hm.1 hwf1))
  · exact destCapWF_bind_pure (wY_bits_destCapWF rd hwf1)

theorem execute_YPERMC_dest_wf (hfull : sys_cheri_minimal_integrity_checks = false)
    (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YPERMC rd rs1 rs2) := by
  unfold execute_YPERMC
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ =>
    destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun mask _ =>
    destCapWF_bind_preserves (pureSail_getCapPermsLegalized c1).toPreservesRegs fun oldPerms _ =>
    destCapWF_bind_preserves (pureSail_setArchPerms c1 _).toPreservesRegs fun c' ⟨heq, hwf_imp, _⟩ => ?_
  simp only [pure_bind, hfull, Functions.not, Bool.not_false, Bool.true_and]
  refine destCapWF_bind_pure (wY_bits_destCapWF rd fun ht' => ?_)
  obtain ⟨ht_c, hcond⟩ := clearTagIf_tag_eq_true ht'
  have hcond_f : (capIsSealed c1 && (c'.ap_p != c1.ap_p || _get_BitPerms_SDP (oldPerms &&& ~~~mask) != c1.sd_perms) || capIsMalformed c1) = false := hcond
  simp only [Bool.or_eq_false_iff] at hcond
  have hm_c' := hwf_imp (fun _ => hcond.2) ht_c
  unfold clearTagIf
  rw [hcond_f]
  simp only [Functions.not, Bool.not_false]
  unfold capIsMalformed permsMalformed capReservedValid boundsMalformed at hm_c' ⊢
  cases hz : sys_cheri_zylg
  · have hcg0 : c'.g = 0#1 := by
      have ht1 : c1.tag = true := by rw [heq] at ht_c; exact ht_c
      rw [heq]; exact ((capWellFormed_iff c1).mp (fun _ => hcond.2) ht1).2.2.2.2 hz
    simp only [hz, Bool.false_or, zeros, BitVec.zero_eq, hcg0] at hm_c' ⊢
    exact hm_c'
  · simp only [hz, Bool.true_or] at hm_c' ⊢
    exact hm_c'

theorem execute_YADDRW_dest_wf (hfull : sys_cheri_minimal_integrity_checks = false)
    (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YADDRW rd rs1 rs2) :=
  destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ =>
  destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun a _ =>
  destCapWF_bind_preserves (pureSail_setCapAddrChecked_dest_wf hfull c1 a false).toPreservesRegs fun _ hwf' =>
  destCapWF_bind_pure (wY_bits_destCapWF rd hwf')

theorem execute_YHIW_dest_wf (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YHIW rd rs1 rs2) :=
  destCapWF_bind_preserves (preservesRegs_rX_bits rs1) fun _ _ =>
  destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun _ _ =>
  destCapWF_bind_pure (wY_bits_destCapWF rd (capWellFormed_bitsToCap_false _))

end CheriProofs
