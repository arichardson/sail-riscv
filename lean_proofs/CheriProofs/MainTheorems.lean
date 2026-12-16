import CheriProofs.Monotonicity

/-!
# Top-Level CHERI Security Theorems (CHERI-MIPS S&P'20 & Arm Morello ESOP'22)

This file assembles the modular proofs from `Basic`, `Authority`, `CapOps`,
`StateTransitions`, `MemorySafety`, and `Monotonicity` into four headline
single-step and multi-step trace theorems for the **CHERI-Alliance Sail RISC-V
(RV64D)** model (`LeanRV64D`):

1. **Capability Well-Formedness (`cheri_trace_well_formed`)**:
   Starting from a well-formed machine state, no finite sequence of CHERI
   instructions can ever produce a tagged capability with malformed bounds,
   malformed permissions, or non-zero reserved bits (assuming no memory-subsystem
   fault).
2. **Memory Access Authorization (`cheri_mem_access_authorised`)**:
   Every capability load, store, or atomic checks `cap_mem_access_authorised`
   before translating or touching memory, guaranteeing a tagged, well-formed,
   unsealed, permitted, and in-bounds authorizing capability.
3. **Reachable Capability Monotonicity (`cheri_unpriv_trace_monotonicity`)**:
   Starting from any state bounded by a downward-closed authority set `Auth`
   (e.g., `derivableFrom S`), no finite sequence of unprivileged CHERI
   instructions can ever forge tags, widen bounds, escalate permissions, or
   tamper with sealed capabilities.
4. **System Register Isolation (`cheri_unpriv_trace_monotonicity`)**:
   Every finite sequence of unprivileged CHERI instructions leaves all 9
   privileged capability CSRs (`mtvec_y`, `stvec_y`, `mepc_y`, `sepc_y`,
   `mscratch_y`, `sscratch_y`, `mtidc`, `stidc`, `utidc`) strictly unchanged.
-/

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Unified Unprivileged CHERI Operation Enumeration (45 operations) -/

/-- Every unprivileged CHERI instruction in RV64D (plus `tick_pc`), dispatching
    directly to the Sail-generated `execute_*` functions in `LeanRV64D.RiscvInstsEnd`. -/
inductive CheriUnprivOp where
  -- Capability memory instructions (9)
  | LoadCapImm (rd rs1 : regidx) (imm : BitVec 12)
  | LoadResCap (rd rs1 : regidx) (aq rl : Bool)
  | StoreCapImm (rs2 rs1 : regidx) (imm : BitVec 12)
  | StoreCondCap (rd rs2 rs1 : regidx) (aq rl : Bool)
  | AMOSwapCap (rd rs2 rs1 : regidx) (aq rl : Bool)
  | C_LYSP (rd : regidx) (uimm : BitVec 10)
  | C_LY (rdc rsc1 : cregidx) (uimm : BitVec 9)
  | C_SYSP (rs2 : regidx) (uimm : BitVec 10)
  | C_SY (rsc2 rsc1 : cregidx) (uimm : BitVec 9)
  -- Inspection & untagged construction (12)
  | YTYPER (rd rs1 : regidx)
  | YTOPR (rd rs1 : regidx)
  | YTAGR (rd rs1 : regidx)
  | YSS (rd rs1 rs2 : regidx)
  | YPERMR (rd rs1 : regidx)
  | YMODER (rd rs1 : regidx)
  | YLENR (rd rs1 : regidx)
  | YHIR (rd rs1 : regidx)
  | YEQ (rd rs1 rs2 : regidx)
  | YBASER (rd rs1 : regidx)
  | YAMASK (rd rs1 : regidx)
  | YHIW (rd rs1 rs2 : regidx)
  -- Copy & address manipulation (9)
  | YMV (rd rs1 : regidx)
  | C_YMV (rd rs2 : regidx)
  | YADDRW (rd rs1 rs2 : regidx)
  | YADDI (rd rs1 : regidx) (imm : BitVec 12)
  | C_ADDI4SPN_capmode (rdc : cregidx) (nzuimm : BitVec 10)
  | C_ADDI16SP_capmode (nzimm : BitVec 10)
  | YADD (rd rs1 rs2 : regidx)
  | ZBA_Y_RTYPE (rs2 rs1 rd : regidx) (op : brop_zba_y)
  | ZBA_Y_RTYPEUW (rs2 rs1 rd : regidx) (op : bropw_zba_y)
  -- Sealing, building, unsealing (3)
  | YSEALE (rd rs2 : regidx)
  | YBLD (rd rs1 rs2 : regidx)
  | YUNSEALS (rd rs1 rs2 : regidx)
  -- Mode & permission narrowing (3)
  | YMODEW (rd rs1 rs2 : regidx)
  | YMODESW (mode : PointerMode)
  | YPERMC (rd rs1 rs2 : regidx)
  -- Bounds narrowing (3)
  | YBNDSWI (rd rs1 : regidx) (uimm9 : BitVec 9)
  | YBNDSW (rd rs1 rs2 : regidx)
  | YBNDSRW (rd rs1 rs2 : regidx)
  -- Capmode control flow & PC tick (6)
  | JAL_capmode (imm : BitVec 21) (rd : regidx)
  | C_JAL_capmode (imm : BitVec 12)
  | JALR_capmode (imm : BitVec 12) (rs1 rd : regidx)
  | C_JR_capmode (rs1 : regidx)
  | C_JALR_capmode (rs1 : regidx)
  | TickPC

/-- Execute one unprivileged CHERI operation in the real Sail-generated `SailM` monad. -/
noncomputable def execCheriUnprivOp : CheriUnprivOp → SailM Unit
  | .LoadCapImm rd rs1 imm => do let _ ← execute_LoadCapImm rd rs1 imm; pure ()
  | .LoadResCap rd rs1 aq rl => do let _ ← execute_LoadResCap rd rs1 aq rl; pure ()
  | .StoreCapImm rs2 rs1 imm => do let _ ← execute_StoreCapImm rs2 rs1 imm; pure ()
  | .StoreCondCap rd rs2 rs1 aq rl => do let _ ← execute_StoreCondCap rd rs2 rs1 aq rl; pure ()
  | .AMOSwapCap rd rs2 rs1 aq rl => do let _ ← execute_AMOSwapCap rd rs2 rs1 aq rl; pure ()
  | .C_LYSP rd uimm => do let _ ← execute_C_LYSP rd uimm; pure ()
  | .C_LY rdc rsc1 uimm => do let _ ← execute_C_LY rdc rsc1 uimm; pure ()
  | .C_SYSP rs2 uimm => do let _ ← execute_C_SYSP rs2 uimm; pure ()
  | .C_SY rsc2 rsc1 uimm => do let _ ← execute_C_SY rsc2 rsc1 uimm; pure ()
  | .YTYPER rd rs1 => do let _ ← execute_YTYPER rd rs1; pure ()
  | .YTOPR rd rs1 => do let _ ← execute_YTOPR rd rs1; pure ()
  | .YTAGR rd rs1 => do let _ ← execute_YTAGR rd rs1; pure ()
  | .YSS rd rs1 rs2 => do let _ ← execute_YSS rd rs1 rs2; pure ()
  | .YPERMR rd rs1 => do let _ ← execute_YPERMR rd rs1; pure ()
  | .YMODER rd rs1 => do let _ ← execute_YMODER rd rs1; pure ()
  | .YLENR rd rs1 => do let _ ← execute_YLENR rd rs1; pure ()
  | .YHIR rd rs1 => do let _ ← execute_YHIR rd rs1; pure ()
  | .YEQ rd rs1 rs2 => do let _ ← execute_YEQ rd rs1 rs2; pure ()
  | .YBASER rd rs1 => do let _ ← execute_YBASER rd rs1; pure ()
  | .YAMASK rd rs1 => do let _ ← execute_YAMASK rd rs1; pure ()
  | .YHIW rd rs1 rs2 => do let _ ← execute_YHIW rd rs1 rs2; pure ()
  | .YMV rd rs1 => do let _ ← execute_YMV rd rs1; pure ()
  | .C_YMV rd rs2 => do let _ ← execute_C_YMV rd rs2; pure ()
  | .YADDRW rd rs1 rs2 => do let _ ← execute_YADDRW rd rs1 rs2; pure ()
  | .YADDI rd rs1 imm => do let _ ← execute_YADDI rd rs1 imm; pure ()
  | .C_ADDI4SPN_capmode rdc nzuimm => do let _ ← execute_C_ADDI4SPN_capmode rdc nzuimm; pure ()
  | .C_ADDI16SP_capmode nzimm => do let _ ← execute_C_ADDI16SP_capmode nzimm; pure ()
  | .YADD rd rs1 rs2 => do let _ ← execute_YADD rd rs1 rs2; pure ()
  | .ZBA_Y_RTYPE rs2 rs1 rd op => do let _ ← execute_ZBA_Y_RTYPE rs2 rs1 rd op; pure ()
  | .ZBA_Y_RTYPEUW rs2 rs1 rd op => do let _ ← execute_ZBA_Y_RTYPEUW rs2 rs1 rd op; pure ()
  | .YSEALE rd rs2 => do let _ ← execute_YSEALE rd rs2; pure ()
  | .YBLD rd rs1 rs2 => do let _ ← execute_YBLD rd rs1 rs2; pure ()
  | .YUNSEALS rd rs1 rs2 => do let _ ← execute_YUNSEALS rd rs1 rs2; pure ()
  | .YMODEW rd rs1 rs2 => do let _ ← execute_YMODEW rd rs1 rs2; pure ()
  | .YMODESW mode => do let _ ← execute_YMODESW mode; pure ()
  | .YPERMC rd rs1 rs2 => do let _ ← execute_YPERMC rd rs1 rs2; pure ()
  | .YBNDSWI rd rs1 uimm9 => do let _ ← execute_YBNDSWI rd rs1 uimm9; pure ()
  | .YBNDSW rd rs1 rs2 => do let _ ← execute_YBNDSW rd rs1 rs2; pure ()
  | .YBNDSRW rd rs1 rs2 => do let _ ← execute_YBNDSRW rd rs1 rs2; pure ()
  | .JAL_capmode imm rd => do let _ ← execute_JAL_capmode imm rd; pure ()
  | .C_JAL_capmode imm => do let _ ← execute_C_JAL_capmode imm; pure ()
  | .JALR_capmode imm rs1 rd => do let _ ← execute_JALR_capmode imm rs1 rd; pure ()
  | .C_JR_capmode rs1 => do let _ ← execute_C_JR_capmode rs1; pure ()
  | .C_JALR_capmode rs1 => do let _ ← execute_C_JALR_capmode rs1; pure ()
  | .TickPC => tick_pc ()

/-- Execute any finite trace (list) of unprivileged CHERI operations sequentially. -/
noncomputable def execTrace : List CheriUnprivOp → SailM Unit
  | [] => pure ()
  | op :: rest => do
      execCheriUnprivOp op
      execTrace rest

/-! ### 2. Headline Theorem 1: Capability Well-Formedness (Single-Step & Trace) -/

/-- Every unprivileged CHERI operation preserves `StateWellFormed` (assuming no
    memory-subsystem fault and register-preserving platform externs). -/
theorem cheri_unpriv_step_well_formed
    (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (op : CheriUnprivOp) :
    PreservesWF (execCheriUnprivOp op) (fun _ => True) := by
  cases op with
  | LoadCapImm rd rs1 imm => exact PreservesInv.bind (execute_LoadCapImm_wf hmem rd rs1 imm) fun _ _ => PreservesInv.pure trivial
  | LoadResCap rd rs1 aq rl => exact PreservesInv.bind (execute_LoadResCap_wf hmem hplat rd rs1 aq rl) fun _ _ => PreservesInv.pure trivial
  | StoreCapImm rs2 rs1 imm => exact PreservesInv.bind (execute_StoreCapImm_wf hmem rs2 rs1 imm) fun _ _ => PreservesInv.pure trivial
  | StoreCondCap rd rs2 rs1 aq rl => exact PreservesInv.bind (execute_StoreCondCap_wf hmem hplat rd rs2 rs1 aq rl) fun _ _ => PreservesInv.pure trivial
  | AMOSwapCap rd rs2 rs1 aq rl => exact PreservesInv.bind (execute_AMOSwapCap_wf hmem rd rs2 rs1 aq rl) fun _ _ => PreservesInv.pure trivial
  | C_LYSP rd uimm => exact PreservesInv.bind (execute_C_LYSP_wf hmem rd uimm) fun _ _ => PreservesInv.pure trivial
  | C_LY rdc rsc1 uimm => exact PreservesInv.bind (execute_C_LY_wf hmem rdc rsc1 uimm) fun _ _ => PreservesInv.pure trivial
  | C_SYSP rs2 uimm => exact PreservesInv.bind (execute_C_SYSP_wf hmem rs2 uimm) fun _ _ => PreservesInv.pure trivial
  | C_SY rsc2 rsc1 uimm => exact PreservesInv.bind (execute_C_SY_wf hmem rsc2 rsc1 uimm) fun _ _ => PreservesInv.pure trivial
  | YTYPER rd rs1 => exact PreservesInv.bind (execute_YTYPER_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YTOPR rd rs1 => exact PreservesInv.bind (execute_YTOPR_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YTAGR rd rs1 => exact PreservesInv.bind (execute_YTAGR_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YSS rd rs1 rs2 => exact PreservesInv.bind (execute_YSS_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YPERMR rd rs1 => exact PreservesInv.bind (execute_YPERMR_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YMODER rd rs1 => exact PreservesInv.bind (execute_YMODER_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YLENR rd rs1 => exact PreservesInv.bind (execute_YLENR_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YHIR rd rs1 => exact PreservesInv.bind (execute_YHIR_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YEQ rd rs1 rs2 => exact PreservesInv.bind (execute_YEQ_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YBASER rd rs1 => exact PreservesInv.bind (execute_YBASER_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YAMASK rd rs1 => exact PreservesInv.bind (execute_YAMASK_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | YHIW rd rs1 rs2 => exact PreservesInv.bind (execute_YHIW_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YMV rd rs1 => exact PreservesInv.bind (execute_YMV_wf rd rs1) fun _ _ => PreservesInv.pure trivial
  | C_YMV rd rs2 => exact PreservesInv.bind (execute_C_YMV_wf rd rs2) fun _ _ => PreservesInv.pure trivial
  | YADDRW rd rs1 rs2 => exact PreservesInv.bind (execute_YADDRW_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YADDI rd rs1 imm => exact PreservesInv.bind (execute_YADDI_wf rd rs1 imm) fun _ _ => PreservesInv.pure trivial
  | C_ADDI4SPN_capmode rdc nzuimm => exact PreservesInv.bind (execute_C_ADDI4SPN_capmode_wf rdc nzuimm) fun _ _ => PreservesInv.pure trivial
  | C_ADDI16SP_capmode nzimm => exact PreservesInv.bind (execute_C_ADDI16SP_capmode_wf nzimm) fun _ _ => PreservesInv.pure trivial
  | YADD rd rs1 rs2 => exact PreservesInv.bind (execute_YADD_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | ZBA_Y_RTYPE rs2 rs1 rd op => exact PreservesInv.bind (execute_ZBA_Y_RTYPE_wf rs2 rs1 rd op) fun _ _ => PreservesInv.pure trivial
  | ZBA_Y_RTYPEUW rs2 rs1 rd op => exact PreservesInv.bind (execute_ZBA_Y_RTYPEUW_wf rs2 rs1 rd op) fun _ _ => PreservesInv.pure trivial
  | YSEALE rd rs2 => exact PreservesInv.bind (execute_YSEALE_wf rd rs2) fun _ _ => PreservesInv.pure trivial
  | YBLD rd rs1 rs2 => exact PreservesInv.bind (execute_YBLD_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YUNSEALS rd rs1 rs2 => exact PreservesInv.bind (execute_YUNSEALS_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YMODEW rd rs1 rs2 => exact PreservesInv.bind (execute_YMODEW_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YMODESW mode => exact PreservesInv.bind (execute_YMODESW_wf mode) fun _ _ => PreservesInv.pure trivial
  | YPERMC rd rs1 rs2 => exact PreservesInv.bind (execute_YPERMC_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YBNDSWI rd rs1 uimm9 => exact PreservesInv.bind (execute_YBNDSWI_wf rd rs1 uimm9) fun _ _ => PreservesInv.pure trivial
  | YBNDSW rd rs1 rs2 => exact PreservesInv.bind (execute_YBNDSW_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YBNDSRW rd rs1 rs2 => exact PreservesInv.bind (execute_YBNDSRW_wf rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | JAL_capmode imm rd => exact PreservesInv.bind (execute_JAL_capmode_wf imm rd) fun _ _ => PreservesInv.pure trivial
  | C_JAL_capmode imm => exact PreservesInv.bind (execute_C_JAL_capmode_wf imm) fun _ _ => PreservesInv.pure trivial
  | JALR_capmode imm rs1 rd => exact PreservesInv.bind (execute_JALR_capmode_wf imm rs1 rd) fun _ _ => PreservesInv.pure trivial
  | C_JR_capmode rs1 => exact PreservesInv.bind (execute_C_JR_capmode_wf rs1) fun _ _ => PreservesInv.pure trivial
  | C_JALR_capmode rs1 => exact PreservesInv.bind (execute_C_JALR_capmode_wf rs1) fun _ _ => PreservesInv.pure trivial
  | TickPC => exact tick_pc_wf

/-- **Multi-Step Trace Theorem (Capability Well-Formedness)**:
    After executing any finite trace of CHERI operations starting from a well-formed
    state `s0`, the resulting state `s'` is still well-formed: no register can ever
    hold a tagged capability with malformed bounds, malformed permissions, or
    non-zero reserved bits. -/
theorem cheri_trace_well_formed
    (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (trace : List CheriUnprivOp) :
    PreservesWF (execTrace trace) (fun _ => True) := by
  induction trace with
  | nil => exact PreservesInv.pure trivial
  | cons op rest ih =>
    unfold execTrace
    exact PreservesInv.bind (cheri_unpriv_step_well_formed hmem hplat op) fun _ _ => ih

/-! ### 3. Headline Theorem 2: Memory Access Authorization (CHERI-MIPS Prop. 1 / Morello) -/

/-- **Theorem (Memory Access Authorization)**:
    Whenever `cap_mem_standard_errors` allows a capability memory instruction to
    proceed (`none`), the authorizing capability is guaranteed to be tagged,
    well-formed, unsealed, permitted for `acc_type`, in-bounds, and aligned. -/
theorem cheri_mem_access_authorised (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PreservesRegs (cap_mem_standard_errors auth_val vaddr acc_type)
      (fun res => res = none →
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true) :=
  cap_mem_standard_errors_spec auth_val vaddr acc_type

/-! ### 4. Headline Theorems 3 & 4: Reachable Capability Monotonicity & CSR Isolation -/

/-- Every unprivileged CHERI operation preserves `UnprivInv Auth s0` — i.e., BOTH
    `StateBoundedBy Auth` (monotonicity) AND `PrivCsrsEq s0` (system register isolation). -/
theorem cheri_unpriv_step_monotonicity
    (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth)
    (hplat : PlatformExternsPreserveRegs)
    (hcomp : CheriCompressionProps)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (op : CheriUnprivOp) :
    PreservesInv (UnprivInv Auth s0) (execCheriUnprivOp op) (fun _ => True) := by
  cases op with
  | LoadCapImm rd rs1 imm => exact PreservesInv.bind (execute_LoadCapImm_unpriv Auth s0 hmem rd rs1 imm) fun _ _ => PreservesInv.pure trivial
  | LoadResCap rd rs1 aq rl => exact PreservesInv.bind (execute_LoadResCap_unpriv Auth s0 hmem hplat rd rs1 aq rl) fun _ _ => PreservesInv.pure trivial
  | StoreCapImm rs2 rs1 imm => exact PreservesInv.bind (execute_StoreCapImm_unpriv Auth s0 hmem.toMemorySubsystemNoFault rs2 rs1 imm) fun _ _ => PreservesInv.pure trivial
  | StoreCondCap rd rs2 rs1 aq rl => exact PreservesInv.bind (execute_StoreCondCap_unpriv Auth s0 hmem.toMemorySubsystemNoFault hplat rd rs2 rs1 aq rl) fun _ _ => PreservesInv.pure trivial
  | AMOSwapCap rd rs2 rs1 aq rl => exact PreservesInv.bind (execute_AMOSwapCap_unpriv Auth s0 hmem rd rs2 rs1 aq rl) fun _ _ => PreservesInv.pure trivial
  | C_LYSP rd uimm => exact PreservesInv.bind (execute_C_LYSP_unpriv Auth s0 hmem rd uimm) fun _ _ => PreservesInv.pure trivial
  | C_LY rdc rsc1 uimm => exact PreservesInv.bind (execute_C_LY_unpriv Auth s0 hmem rdc rsc1 uimm) fun _ _ => PreservesInv.pure trivial
  | C_SYSP rs2 uimm => exact PreservesInv.bind (execute_C_SYSP_unpriv Auth s0 hmem.toMemorySubsystemNoFault rs2 uimm) fun _ _ => PreservesInv.pure trivial
  | C_SY rsc2 rsc1 uimm => exact PreservesInv.bind (execute_C_SY_unpriv Auth s0 hmem.toMemorySubsystemNoFault rsc2 rsc1 uimm) fun _ _ => PreservesInv.pure trivial
  | YTYPER rd rs1 => exact PreservesInv.bind (execute_YTYPER_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YTOPR rd rs1 => exact PreservesInv.bind (execute_YTOPR_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YTAGR rd rs1 => exact PreservesInv.bind (execute_YTAGR_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YSS rd rs1 rs2 => exact PreservesInv.bind (execute_YSS_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YPERMR rd rs1 => exact PreservesInv.bind (execute_YPERMR_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YMODER rd rs1 => exact PreservesInv.bind (execute_YMODER_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YLENR rd rs1 => exact PreservesInv.bind (execute_YLENR_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YHIR rd rs1 => exact PreservesInv.bind (execute_YHIR_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YEQ rd rs1 rs2 => exact PreservesInv.bind (execute_YEQ_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YBASER rd rs1 => exact PreservesInv.bind (execute_YBASER_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YAMASK rd rs1 => exact PreservesInv.bind (execute_YAMASK_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | YHIW rd rs1 rs2 => exact PreservesInv.bind (execute_YHIW_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YMV rd rs1 => exact PreservesInv.bind (execute_YMV_unpriv Auth s0 rd rs1) fun _ _ => PreservesInv.pure trivial
  | C_YMV rd rs2 => exact PreservesInv.bind (execute_C_YMV_unpriv Auth s0 rd rs2) fun _ _ => PreservesInv.pure trivial
  | YADDRW rd rs1 rs2 => exact PreservesInv.bind (execute_YADDRW_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YADDI rd rs1 imm => exact PreservesInv.bind (execute_YADDI_unpriv Auth s0 rd rs1 imm) fun _ _ => PreservesInv.pure trivial
  | C_ADDI4SPN_capmode rdc nzuimm => exact PreservesInv.bind (execute_C_ADDI4SPN_capmode_unpriv Auth s0 rdc nzuimm) fun _ _ => PreservesInv.pure trivial
  | C_ADDI16SP_capmode nzimm => exact PreservesInv.bind (execute_C_ADDI16SP_capmode_unpriv Auth s0 nzimm) fun _ _ => PreservesInv.pure trivial
  | YADD rd rs1 rs2 => exact PreservesInv.bind (execute_YADD_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | ZBA_Y_RTYPE rs2 rs1 rd op => exact PreservesInv.bind (execute_ZBA_Y_RTYPE_unpriv Auth s0 rs2 rs1 rd op) fun _ _ => PreservesInv.pure trivial
  | ZBA_Y_RTYPEUW rs2 rs1 rd op => exact PreservesInv.bind (execute_ZBA_Y_RTYPEUW_unpriv Auth s0 rs2 rs1 rd op) fun _ _ => PreservesInv.pure trivial
  | YSEALE rd rs2 => exact PreservesInv.bind (execute_YSEALE_unpriv Auth s0 rd rs2) fun _ _ => PreservesInv.pure trivial
  | YBLD rd rs1 rs2 => exact PreservesInv.bind (execute_YBLD_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YUNSEALS rd rs1 rs2 => exact PreservesInv.bind (execute_YUNSEALS_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YMODEW rd rs1 rs2 => exact PreservesInv.bind (execute_YMODEW_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YMODESW mode => exact PreservesInv.bind (execute_YMODESW_unpriv Auth s0 mode) fun _ _ => PreservesInv.pure trivial
  | YPERMC rd rs1 rs2 => exact PreservesInv.bind (execute_YPERMC_unpriv Auth s0 rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YBNDSWI rd rs1 uimm9 => exact PreservesInv.bind (execute_YBNDSWI_unpriv Auth s0 hcomp rd rs1 uimm9) fun _ _ => PreservesInv.pure trivial
  | YBNDSW rd rs1 rs2 => exact PreservesInv.bind (execute_YBNDSW_unpriv Auth s0 hcomp rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | YBNDSRW rd rs1 rs2 => exact PreservesInv.bind (execute_YBNDSRW_unpriv Auth s0 hcomp rd rs1 rs2) fun _ _ => PreservesInv.pure trivial
  | JAL_capmode imm rd => exact PreservesInv.bind (execute_JAL_capmode_unpriv Auth s0 imm rd) fun _ _ => PreservesInv.pure trivial
  | C_JAL_capmode imm => exact PreservesInv.bind (execute_C_JAL_capmode_unpriv Auth s0 imm) fun _ _ => PreservesInv.pure trivial
  | JALR_capmode imm rs1 rd => exact PreservesInv.bind (execute_JALR_capmode_unpriv Auth s0 hsentry imm rs1 rd) fun _ _ => PreservesInv.pure trivial
  | C_JR_capmode rs1 => exact PreservesInv.bind (execute_C_JR_capmode_unpriv Auth s0 hsentry rs1) fun _ _ => PreservesInv.pure trivial
  | C_JALR_capmode rs1 => exact PreservesInv.bind (execute_C_JALR_capmode_unpriv Auth s0 hsentry rs1) fun _ _ => PreservesInv.pure trivial
  | TickPC => exact tick_pc_unpriv Auth s0

/-- **Multi-Step Trace Theorem (Reachable Capability Monotonicity + System Register Isolation)**:
    Starting from any state `s0` whose unprivileged capability registers are bounded
    by `Auth`, after ANY finite trace of unprivileged CHERI operations:
    1. Every unprivileged capability register (`x1`–`x31`, `PCC`, `nextPCC`, `ddc`)
       still holds a capability bounded by `Auth` (no tag forgery, no bounds widening,
       no permission escalation, no sealed capability tampering).
    2. Every privileged capability CSR (`mtvec_y`, `stvec_y`, `mepc_y`, `sepc_y`,
       `mscratch_y`, `sscratch_y`, `mtidc`, `stidc`, `utidc`) is strictly unchanged
       from `s0`. -/
theorem cheri_unpriv_trace_monotonicity
    (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth)
    (hplat : PlatformExternsPreserveRegs)
    (hcomp : CheriCompressionProps)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (trace : List CheriUnprivOp)
    (hinit : StateBoundedBy Auth s0)
    (s' : State)
    (hrun : (execTrace trace).run s0 = EStateM.Result.ok () s') :
    StateBoundedBy Auth s' ∧ PrivCsrsEq s0 s' := by
  have htrace : PreservesInv (UnprivInv Auth s0) (execTrace trace) (fun _ => True) := by
    clear hrun
    induction trace with
    | nil => exact PreservesInv.pure trivial
    | cons op rest ih =>
      unfold execTrace
      exact PreservesInv.bind
        (cheri_unpriv_step_monotonicity Auth s0 hmem hplat hcomp hsentry op)
        fun _ _ => ih
  have hinit_inv : UnprivInv Auth s0 s0 := ⟨hinit, fun _ _ => rfl⟩
  exact (htrace s0 () s' hinit_inv hrun).1

/-- **Headline Theorem 5 (Sentry Invocation Discipline — NO `hsentry` assumption!)**:
    For ANY authority set `Auth` (not required to be closed under `unsealCap`),
    `JALR_capmode imm rs1 rd` NEVER leaks an unsealed sentry into a GPR or `ddc`,
    NEVER modifies any privileged CSR, and EITHER keeps `nextPCC` strictly inside
    `Auth` OR performs a valid zero-offset (`imm = 0#12`) even-aligned
    (`BitVec.access c1.address 0 = 0#1`) sentry domain transition at the exact
    unchanged sentry entry address `c1.address`. -/
theorem cheri_jalr_sentry_discipline
    (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (rs1 rd : regidx) :
    ∀ s res s',
      UnprivInv Auth s0 s →
      (execute_JALR_capmode imm rs1 rd).run s = EStateM.Result.ok res s' →
      UnprivInvOrSentry Auth s0 imm s' :=
  execute_JALR_capmode_sentry_discipline Auth s0 imm rs1 rd

end CheriProofs
