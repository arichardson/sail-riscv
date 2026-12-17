/-
  CheriProofs.MainTheorems
  ========================
  Top-level CHERI security theorems for the CHERI-Alliance Sail RISC-V (RV64D) model:
  1. Capability Well-Formedness (`cheri_unpriv_step_well_formed`, `cheri_trace_well_formed`)
  2. Memory Access Authorization (`cheri_mem_access_authorised`)
  3. Reachable Capability Monotonicity & Privileged CSR Isolation
     (`cheri_unpriv_step_monotonicity`, `cheri_unpriv_trace_monotonicity`)
  4. Sentry Invocation Discipline (`cheri_jalr_sentry_discipline`, no `hsentry` assumption)
-/

import CheriProofs.Monotonicity

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Unified Unprivileged CHERI Operation Enumeration (45 operations) -/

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

noncomputable def execTrace : List CheriUnprivOp → SailM Unit
  | [] => pure ()
  | op :: rest => do execCheriUnprivOp op; execTrace rest

/-! ### 2. Unified Single-Step & Trace Dispatcher (`UnprivStepCtx`) -/

/-- Hypotheses needed to dispatch all 45 unprivileged CHERI operations against a
    register invariant `U : UnprivCapInv` (instantiated for both well-formedness
    and authority monotonicity). -/
structure UnprivStepCtx (U : UnprivCapInv) : Prop where
  mem : MemorySubsystemNoFault
  plat : PlatformExternsPreserveRegs
  readCap : ∀ typ addr pbmt aq rl res,
    PreservesRegs (mem_read_cap typ addr pbmt aq rl res)
      (fun r => match r with | .Ok c => U.cap c | .Err _ => True)
  bounds : BoundsNarrowingClosed U
  unsealOk : ∀ c, U.cap c → U.cap (unsealCap c)

private theorem cheri_unpriv_step_inv (U : UnprivCapInv) (ctx : UnprivStepCtx U)
    (op : CheriUnprivOp) : PreservesInv U.inv (execCheriUnprivOp op) := by
  have disc : ∀ {m : SailM ExecutionResult}, PreservesInv U.inv m → PreservesInv U.inv (do let _ ← m; pure ()) :=
    fun h => PreservesInv.bind h fun _ _ => PreservesInv.pure trivial
  cases op with
  | LoadCapImm rd rs1 imm => exact disc (execute_LoadCapImm_inv U ctx.mem ctx.readCap rd rs1 imm)
  | LoadResCap rd rs1 aq rl => exact disc (execute_LoadResCap_inv U ctx.mem ctx.readCap ctx.plat rd rs1 aq rl)
  | StoreCapImm rs2 rs1 imm => exact disc (execute_StoreCapImm_inv U ctx.mem rs2 rs1 imm)
  | StoreCondCap rd rs2 rs1 aq rl => exact disc (execute_StoreCondCap_inv U ctx.mem ctx.plat rd rs2 rs1 aq rl)
  | AMOSwapCap rd rs2 rs1 aq rl => exact disc (execute_AMOSwapCap_inv U ctx.mem ctx.readCap rd rs2 rs1 aq rl)
  | C_LYSP rd _ => exact disc (execute_LoadCapImm_inv U ctx.mem ctx.readCap rd sp _)
  | C_LY _ _ _ => exact disc (execute_LoadCapImm_inv U ctx.mem ctx.readCap _ _ _)
  | C_SYSP rs2 _ => exact disc (execute_StoreCapImm_inv U ctx.mem rs2 sp _)
  | C_SY _ _ _ => exact disc (execute_StoreCapImm_inv U ctx.mem _ _ _)
  | YTYPER rd rs1 => exact disc (execute_YTYPER_inv U rd rs1)
  | YTOPR rd rs1 => exact disc (execute_YTOPR_inv U rd rs1)
  | YTAGR rd rs1 => exact disc (execute_YTAGR_inv U rd rs1)
  | YSS rd rs1 rs2 => exact disc (execute_YSS_inv U rd rs1 rs2)
  | YPERMR rd rs1 => exact disc (execute_YPERMR_inv U rd rs1)
  | YMODER rd rs1 => exact disc (execute_YMODER_inv U rd rs1)
  | YLENR rd rs1 => exact disc (execute_YLENR_inv U rd rs1)
  | YHIR rd rs1 => exact disc (execute_YHIR_inv U rd rs1)
  | YEQ rd rs1 rs2 => exact disc (execute_YEQ_inv U rd rs1 rs2)
  | YBASER rd rs1 => exact disc (execute_YBASER_inv U rd rs1)
  | YAMASK rd rs1 => exact disc (execute_YAMASK_inv U rd rs1)
  | YHIW rd rs1 rs2 => exact disc (execute_YHIW_inv U rd rs1 rs2)
  | YMV rd rs1 => exact disc (execute_YMV_inv U rd rs1)
  | C_YMV rd rs2 => exact disc (execute_YMV_inv U rd rs2)
  | YADDRW rd rs1 rs2 => exact disc (execute_YADDRW_inv U rd rs1 rs2)
  | YADDI rd rs1 imm => exact disc (execute_YADDI_inv U rd rs1 imm)
  | C_ADDI4SPN_capmode _ _ => exact disc (execute_YADDI_inv U _ sp _)
  | C_ADDI16SP_capmode _ => exact disc (execute_YADDI_inv U sp sp _)
  | YADD rd rs1 rs2 => exact disc (execute_YADD_inv U rd rs1 rs2)
  | ZBA_Y_RTYPE rs2 rs1 rd op => exact disc (execute_ZBA_Y_RTYPE_inv U rs2 rs1 rd op)
  | ZBA_Y_RTYPEUW rs2 rs1 rd op => exact disc (execute_ZBA_Y_RTYPEUW_inv U rs2 rs1 rd op)
  | YSEALE rd rs2 => exact disc (execute_YSEALE_inv U rd rs2)
  | YBLD rd rs1 rs2 => exact disc (execute_YBLD_inv U rd rs1 rs2)
  | YUNSEALS rd rs1 rs2 => exact disc (execute_YUNSEALS_inv U rd rs1 rs2)
  | YMODEW rd rs1 rs2 => exact disc (execute_YMODEW_inv U rd rs1 rs2)
  | YMODESW mode => exact disc (execute_YMODESW_inv U mode)
  | YPERMC rd rs1 rs2 => exact disc (execute_YPERMC_inv U rd rs1 rs2)
  | YBNDSWI rd rs1 uimm9 => exact disc (execute_YBNDSWI_inv U ctx.bounds rd rs1 uimm9)
  | YBNDSW rd rs1 rs2 => exact disc (execute_YBNDSW_inv U ctx.bounds rd rs1 rs2)
  | YBNDSRW rd rs1 rs2 => exact disc (execute_YBNDSRW_inv U ctx.bounds rd rs1 rs2)
  | JAL_capmode imm rd => exact disc (execute_JAL_capmode_inv U imm rd)
  | C_JAL_capmode _ => exact disc (execute_JAL_capmode_inv U _ ra)
  | JALR_capmode imm rs1 rd => exact disc (execute_JALR_capmode_inv U ctx.unsealOk imm rs1 rd)
  | C_JR_capmode rs1 => exact disc (execute_JALR_capmode_inv U ctx.unsealOk _ rs1 zreg)
  | C_JALR_capmode rs1 => exact disc (execute_JALR_capmode_inv U ctx.unsealOk _ rs1 ra)
  | TickPC => exact U.tick_pc

private theorem execTrace_inv {I : State → Prop}
    (hstep : ∀ op, PreservesInv I (execCheriUnprivOp op)) (trace : List CheriUnprivOp) :
    PreservesInv I (execTrace trace) := by
  induction trace with
  | nil => exact PreservesInv.pure trivial
  | cons op rest ih => exact PreservesInv.bind (hstep op) fun _ _ => ih

/-! ### 3. Headline Security Theorems -/

/-- **Theorem 1a (Single-Step Well-Formedness)**: Every unprivileged CHERI operation
    preserves `StateWellFormed` (no tagged register can hold malformed or non-zero reserved bits),
    assuming no memory-subsystem fault (`hmem`) and register-preserving platform externs (`hplat`). -/
theorem cheri_unpriv_step_well_formed (hmem : MemorySubsystemNoFault)
    (hplat : PlatformExternsPreserveRegs) (op : CheriUnprivOp) :
    PreservesWF (execCheriUnprivOp op) (fun _ => True) :=
  cheri_unpriv_step_inv .wf
    ⟨hmem, hplat, hmem.mem_read_cap_wf, boundsNarrowingClosed_wf, fun _ => capWellFormed_unsealCap⟩ op

/-- **Theorem 1b (Trace Well-Formedness)**: Any finite trace of unprivileged CHERI operations
    preserves `StateWellFormed`. -/
theorem cheri_trace_well_formed (hmem : MemorySubsystemNoFault)
    (hplat : PlatformExternsPreserveRegs) (trace : List CheriUnprivOp) :
    PreservesWF (execTrace trace) (fun _ => True) :=
  execTrace_inv (cheri_unpriv_step_well_formed hmem hplat) trace

/-- **Theorem 2 (Memory Access Authorization)**: Whenever `cap_mem_standard_errors` returns `none`,
    the authorizing capability is tagged, non-malformed, unsealed, has the required R/W permissions,
    covers `[vaddr, vaddr + cap_size)` in bounds, and `vaddr` is capability-aligned. -/
theorem cheri_mem_access_authorised (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PreservesRegs (cap_mem_standard_errors auth_val vaddr acc_type)
      (fun res => res = none →
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true) :=
  cap_mem_standard_errors_spec auth_val vaddr acc_type

/-- **Theorem 3a (Single-Step Authority Monotonicity & Privileged CSR Isolation)**:
    Every unprivileged CHERI operation preserves `StateBoundedBy Auth` (no new authority can be
    forged beyond `Auth`) and leaves all privileged CSRs (`mtvec_y`, `stvec_y`, `mepc_y`, ...) equal to `s0`.
    CHERI Concentrate bounds compression monotonicity is proved directly in `CheriProofs.Compression`
    for all 129-bit hardware-representable (`CapCanonical`) capabilities — zero compression assumptions! -/
theorem cheri_unpriv_step_monotonicity (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (hplat : PlatformExternsPreserveRegs)
    (hcan : ∀ c, Auth.holds c → c.tag = true → CapCanonical c)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (op : CheriUnprivOp) : PreservesInv (UnprivInv Auth s0) (execCheriUnprivOp op) (fun _ => True) :=
  cheri_unpriv_step_inv (.unpriv Auth s0)
    ⟨hmem.toMemorySubsystemNoFault, hplat, hmem.mem_read_cap_auth,
     boundsNarrowingClosed_unpriv Auth s0 hcan, hsentry⟩ op

/-- **Theorem 3b (Trace Authority Monotonicity & Privileged CSR Isolation)**:
    Any finite trace of unprivileged CHERI operations starting in a state bounded by `Auth`
    ends in a state bounded by `Auth` with all privileged CSRs unchanged. -/
theorem cheri_unpriv_trace_monotonicity (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (hplat : PlatformExternsPreserveRegs)
    (hcan : ∀ c, Auth.holds c → c.tag = true → CapCanonical c)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (trace : List CheriUnprivOp) (hinit : StateBoundedBy Auth s0) (s' : State)
    (hrun : (execTrace trace).run s0 = EStateM.Result.ok () s') :
    StateBoundedBy Auth s' ∧ PrivCsrsEq s0 s' :=
  (execTrace_inv (cheri_unpriv_step_monotonicity Auth s0 hmem hplat hcan hsentry) trace
    s0 () s' ⟨hinit, fun _ _ => rfl⟩ hrun).1

/-- **Theorem 4 (JALR Sentry Invocation Discipline, no `hsentry` assumption)**:
    `JALR_capmode` never unseals a sentry into any GPR, and can only install an unsealed
    sentry into `nextPCC` when `imm = 0`, `rs1.address[0] = 0`, and `nextPCC` equals that
    exact unsealed sentry (same address, bounds, and permissions). -/
theorem cheri_jalr_sentry_discipline (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (rs1 rd : regidx) :
    ∀ s res s', UnprivInv Auth s0 s →
      (execute_JALR_capmode imm rs1 rd).run s = EStateM.Result.ok res s' →
      UnprivInvOrSentry Auth s0 imm s' :=
  execute_JALR_capmode_sentry_discipline Auth s0 imm rs1 rd

end CheriProofs
