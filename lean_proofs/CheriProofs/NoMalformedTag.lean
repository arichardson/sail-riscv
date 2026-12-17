/-
  CheriProofs.NoMalformedTag
  ==========================
  Closed-loop full-system proof of the RISC-V CHERI (RVY64D) architectural invariant:

    "It is impossible to observe a tagged capability with malformed permissions,
     malformed bounds, or non-zero reserved bits (`reserved_0 ≠ 0#15` or
     `reserved_1 ≠ 0#7`) in ANY capability register or ANY 16-byte RAM slot,
     unless there was a fault in the memory/platform hardware (`TagRamContract`
     or `PlatformExterns`)."

  All byte-RAM, tag-RAM, PMP, PMA, MMIO, VMEM (`translateAddr`), and
  `mem_read_cap`/`mem_write_cap` proofs live in `CheriProofs.MemorySubsystem`
  and `CheriProofs.MemorySafety`, while full-ISA `execute (instr : instruction)`
  preservation over all 386 opcodes lives in `CheriProofs.AllInstructions`. This
  module lifts `FullWellFormed` across the full-system operation set
  `CheriSystemOp` (every instruction in `LeanRV64D.instruction`, unprivileged
  CHERI ops, integer register writes, `force_pc`, all 10 YLEN CSR writes,
  trap/NMI/xRET transitions, and raw RAM writes) and states both the forward
  theorem and its contrapositive.
-/

import CheriProofs.AllInstructions

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open physaddr

/-! ### 1. Full-System Operation Set & Closed-Loop Preservation -/

/-- Architectural capability-touching and RAM-touching operations covered by
    the closed-loop `FullWellFormed` theorem:
    - Any instruction `instr : LeanRV64D.instruction` executed via Sail's top-level
      `execute` (all 386 RV64GCBVK + CHERI opcodes, including `MRET`/`SRET`/`CSR*`),
    - All 46 unprivileged CHERI instructions (including `AUIPC_capmode`, all 9
      capability memory ops, and `tick_pc`),
    - `wX_bits` (all integer ALU/load writes) and `force_pc`,
    - All 10 YLEN CSR writes (`write_ylen_csr`, `write_ylen_csr_with_xlen`),
    - Trap, NMI, and xRET transitions (`prepare_trap_vector`, `handle_trap_extension`,
      `handle_nmi_extension`, `prepare_xret_target`),
    - Arbitrary non-capability RAM data writes (`write_ram ... false`, any width
      `0 < width ≤ 2^64 - 16`, clearing overlapping tags), and
    - Well-formed capability RAM writes (`write_ram ... 16 data true`). -/
inductive CheriSystemOp where
  | exec_instr (instr : instruction)
  | unpriv (op : CheriUnprivOp)
  | write_x_bits (rd : regidx) (v : BitVec 64)
  | force_pc (addr : BitVec 64)
  | write_ylen_csr (csr : BitVec 12) (value : Capability)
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
  | .unpriv op => execCheriUnprivOp op
  | .write_x_bits rd v => wX_bits rd v
  | .force_pc addr => force_pc addr
  | .write_ylen_csr csr value => do let _ ← write_ylen_csr csr value; pure ()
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
  | unpriv uop =>
    exact cheri_unpriv_step_well_formed htag hplat uop
  | write_x_bits rd v =>
    exact (UnprivCapInv.fullWF htag).wX_bits rd v
  | force_pc addr =>
    exact (UnprivCapInv.fullWF htag).force_pc addr
  | write_ylen_csr csr value =>
    refine disc (write_ylen_csr_inv (AllCapInv.fullWF htag) csr value fun ht => ?_)
    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
    change capIsMalformed value = false
    unfold capIsMalformed; simp [Functions.not, ht.2.1, ht.2.2.1, ht.2.2.2]
  | write_ylen_csr_xlen csr value =>
    exact disc (write_ylen_csr_with_xlen_inv (AllCapInv.fullWF htag) csr value)
  | prepare_trap_vector p c =>
    exact disc (prepare_trap_vector_inv (AllCapInv.fullWF htag) p c fun _ addr _ hwf =>
      capWellFormed_with_address hwf addr)
  | handle_trap_extension p pc =>
    exact handle_trap_extension_wf_inv (AllCapInv.fullWF htag) (fun _ h => h) p pc
  | handle_nmi_extension pc handler_pc =>
    exact handle_nmi_extension_wf_inv (AllCapInv.fullWF htag) (fun _ h => h) pc handler_pc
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

/-! ### 3. Main Closed-Loop Theorems (Forward & Contrapositive) -/

/-- Explicit field-level validity predicate: whenever `c.tag = true`, all reserved
    fields are zero (`reserved_0 = 0#15`, `reserved_1 = 0#7`) and neither permissions
    nor bounds are malformed. -/
def CapFieldsValid (c : Capability) : Prop :=
  c.tag = true →
    c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 ∧
    permsMalformed c = false ∧ boundsMalformed c = false

/-- Predicate stating that a capability is tagged AND violates well-formedness
    (either non-zero `reserved_0`, non-zero `reserved_1`, malformed permissions,
    or malformed bounds). -/
def isTaggedMalformedOrReserved (c : Capability) : Prop :=
  c.tag = true ∧
    (c.reserved_0 ≠ 0#15 ∨ c.reserved_1 ≠ 0#7 ∨
     permsMalformed c = true ∨ boundsMalformed c = true)

private theorem capWellFormed_eq_CapFieldsValid : capWellFormed = CapFieldsValid :=
  funext fun c => propext (capWellFormed_iff c)

private theorem not_isTaggedMalformedOrReserved_of_wf {c : Capability} (hwf : capWellFormed c) :
    ¬ isTaggedMalformedOrReserved c := by
  intro ⟨ht, hbad⟩
  obtain ⟨hr0, hr1, hp, hb⟩ := (capWellFormed_iff c).mp hwf ht
  rcases hbad with h | h | h | h
  · exact h hr0
  · exact h hr1
  · rw [hp] at h; cases h
  · rw [hb] at h; cases h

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
       `reserved_1 = 0#7`, `permsMalformed = false`, and `boundsMalformed = false`. -/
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
      permsMalformed c = false ∧ boundsMalformed c = false) := by
  have ⟨hwf_regs, hwf_ram⟩ := (cheri_system_trace_full_wf htag hplat trace s0 () s' hinit hrun).1
  refine ⟨capWellFormed_eq_CapFieldsValid ▸ hwf_regs, fun addr v o halign hrt hrb => ?_⟩
  exact (capWellFormed_iff (bitsToCap true v)).mp (hwf_ram addr v o halign hrt hrb) rfl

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
  · exact not_isTaggedMalformedOrReserved_of_wf
      ((capWellFormed_iff (bitsToCap true v)).mpr fun _ => hram_ok addr v o halign hrt hrb) hbad

end CheriProofs
