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

import CheriProofs.MemorySafety
import CheriProofs.Monotonicity

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Unified Unprivileged CHERI Operation Enumeration (46 operations) -/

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
  -- Capmode control flow, PC-relative & PC tick (7)
  | AUIPC_capmode (imm : BitVec 20) (rd : regidx)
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
  | .AUIPC_capmode imm rd => do let _ ← execute_AUIPC_capmode imm rd; pure ()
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

/-- Hypotheses needed to dispatch all 46 unprivileged CHERI operations against a
    register invariant `U : UnprivCapInv` (instantiated for both well-formedness
    and authority monotonicity). -/
structure UnprivStepCtx (U : UnprivCapInv) : Prop where
  memInv : UnprivMemInv U
  bounds : BoundsNarrowingClosed U
  unsealOk : ∀ c, U.cap c → U.cap (unsealCap c)

theorem cheri_unpriv_step_inv (U : UnprivCapInv) (ctx : UnprivStepCtx U)
    (op : CheriUnprivOp) : PreservesInv U.inv (execCheriUnprivOp op) := by
  have disc : ∀ {m : SailM ExecutionResult}, PreservesInv U.inv m → PreservesInv U.inv (do let _ ← m; pure ()) :=
    fun h => PreservesInv.bind h fun _ _ => PreservesInv.pure trivial
  cases op with
  | LoadCapImm rd rs1 imm => exact disc (execute_LoadCapImm_inv U ctx.memInv rd rs1 imm)
  | LoadResCap rd rs1 aq rl => exact disc (execute_LoadResCap_inv U ctx.memInv rd rs1 aq rl)
  | StoreCapImm rs2 rs1 imm => exact disc (execute_StoreCapImm_inv U ctx.memInv rs2 rs1 imm)
  | StoreCondCap rd rs2 rs1 aq rl => exact disc (execute_StoreCondCap_inv U ctx.memInv rd rs2 rs1 aq rl)
  | AMOSwapCap rd rs2 rs1 aq rl => exact disc (execute_AMOSwapCap_inv U ctx.memInv rd rs2 rs1 aq rl)
  | C_LYSP rd _ => exact disc (execute_LoadCapImm_inv U ctx.memInv rd sp _)
  | C_LY _ _ _ => exact disc (execute_LoadCapImm_inv U ctx.memInv _ _ _)
  | C_SYSP rs2 _ => exact disc (execute_StoreCapImm_inv U ctx.memInv rs2 sp _)
  | C_SY _ _ _ => exact disc (execute_StoreCapImm_inv U ctx.memInv _ _ _)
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
  | AUIPC_capmode imm rd => exact disc (execute_AUIPC_capmode_inv U imm rd)
  | JAL_capmode imm rd => exact disc (execute_JAL_capmode_inv U imm rd)
  | C_JAL_capmode _ => exact disc (execute_JAL_capmode_inv U _ ra)
  | JALR_capmode imm rs1 rd => exact disc (execute_JALR_capmode_inv U ctx.unsealOk imm rs1 rd)
  | C_JR_capmode rs1 => exact disc (execute_JALR_capmode_inv U ctx.unsealOk _ rs1 zreg)
  | C_JALR_capmode rs1 => exact disc (execute_JALR_capmode_inv U ctx.unsealOk _ rs1 ra)
  | TickPC => exact U.tick_pc

theorem execTrace_inv {I : State → Prop}
    (hstep : ∀ op, PreservesInv I (execCheriUnprivOp op)) (trace : List CheriUnprivOp) :
    PreservesInv I (execTrace trace) := by
  induction trace with
  | nil => exact PreservesInv.pure trivial
  | cons op rest ih => exact PreservesInv.bind (hstep op) fun _ _ => ih

/-! ### 3. Closed-Loop `FullUnprivInv` Instances & Headline Security Theorems -/

/-- Closed-loop `UnprivCapInv` instance for `FullUnprivInv Auth s0` (registers + RAM). -/
def UnprivCapInv.fullUnpriv (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract) : UnprivCapInv where
  inv := FullUnprivInv Auth s0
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
    all_goals exact (by apply fullUnprivInv_writeReg Auth s0 htag _ (by decide); exact hv.1; exact hv.2)
  readPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.1.1 Register.PCC c hget, hfull.1.2.1 Register.PCC c hget⟩⟩
  readNextPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.1.1 Register.nextPCC c hget, hfull.1.2.1 Register.nextPCC c hget⟩⟩
  readDDC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, ⟨hfull.1.1 Register.ddc c hget, hfull.1.2.1 Register.ddc c hget⟩⟩
  writePC v := fullUnprivInv_writeReg Auth s0 htag Register.PC (by decide) v trivial trivial
  writeNextPC v := fullUnprivInv_writeReg Auth s0 htag Register.nextPC (by decide) v trivial trivial
  writePCC {_} hv hns := fullUnprivInv_writeReg Auth s0 htag Register.PCC (by decide) _ ⟨hv.1, hns⟩ hv.2
  writeNextPCC {_} hv := fullUnprivInv_writeReg Auth s0 htag Register.nextPCC (by decide) _ hv.1 hv.2

/-- Closed-loop `UnprivMemInv` instance for `FullUnprivInv Auth s0`, assuming ONLY
    `TagRamContract` and `PlatformExterns`. Every loaded capability is `bitsToCap t b`,
    which is automatically `CapCanonical` by `capCanonical_bitsToCap`. -/
theorem UnprivMemInv.fullUnpriv (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns) :
    UnprivMemInv (UnprivCapInv.fullUnpriv Auth s0 htag) where
  translateAddr_inv vaddr typ :=
    (preservesCapRegsAndRam_translateAddr htag hplat vaddr typ).toPreservesInv (capRegOnly_unprivInv Auth s0)
  mem_write_cap_inv addr pbmt cap aq rl con hc :=
    mem_write_cap_pred (capRegOnly_unprivInv Auth s0) htag hplat addr pbmt cap aq rl con hc.1
  mem_read_cap_inv typ addr pbmt aq rl res :=
    (mem_read_cap_pred (R := UnprivInv Auth s0) Auth.untagged htag typ addr pbmt aq rl res).weaken
      fun r hr => by
        cases r with
        | Err _ => exact trivial
        | Ok c =>
          obtain ⟨hauth, t, b, rfl⟩ := hr
          exact ⟨hauth, capCanonical_bitsToCap t b⟩
  load_reservation_inv addr :=
    (hplat.load_reservation_capState addr).toPreservesInv (capRegOnly_unprivInv Auth s0)
  cancel_reservation_inv :=
    hplat.cancel_reservation_capState.toPreservesInv (capRegOnly_unprivInv Auth s0)

/-- **Theorem 1a (Single-Step Closed-Loop Well-Formedness)**: Every operation in
    `CheriUnprivOp` preserves `FullWellFormed` (both all 43 capability registers
    and all tagged 16-byte RAM slots), assuming only `TagRamContract` and
    `PlatformExterns`. -/
theorem cheri_unpriv_step_well_formed (htag : TagRamContract) (hplat : PlatformExterns)
    (op : CheriUnprivOp) :
    PreservesInv FullWellFormed (execCheriUnprivOp op) (fun _ => True) :=
  cheri_unpriv_step_inv (UnprivCapInv.fullWF htag)
    ⟨UnprivMemInv.fullWF htag hplat,
     fun _ _ _ _ _ _ _ _ _ _ _ => capWellFormed_clearTagIf_malformed_mid _ _ _,
     fun _ => capWellFormed_unsealCap⟩ op

/-- **Theorem 1b (Trace Closed-Loop Well-Formedness)**: Any finite trace of
    `CheriUnprivOp`s preserves `FullWellFormed`. -/
theorem cheri_trace_well_formed (htag : TagRamContract) (hplat : PlatformExterns)
    (trace : List CheriUnprivOp) :
    PreservesInv FullWellFormed (execTrace trace) (fun _ => True) :=
  execTrace_inv (cheri_unpriv_step_well_formed htag hplat) trace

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

/-- **Theorem 3a (Single-Step Closed-Loop Authority Monotonicity & Privileged CSR Isolation)**:
    Every operation in `CheriUnprivOp` preserves `FullUnprivInv Auth s0` (`StateBoundedBy Auth`,
    `StateCanonical`, all 8 M/S-mode privileged capability CSRs equal to `s0`, AND
    `RamCapsBounded Auth` across every tagged 16-byte RAM slot), assuming only `TagRamContract`,
    `PlatformExterns`, and sentry unsealing closure (`hsentry`, for `JALR_capmode`; see Theorem 4
    for exact single-step sentry discipline without `hsentry`). -/
theorem cheri_unpriv_step_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (op : CheriUnprivOp) :
    PreservesInv (FullUnprivInv Auth s0) (execCheriUnprivOp op) (fun _ => True) :=
  cheri_unpriv_step_inv (UnprivCapInv.fullUnpriv Auth s0 htag)
    ⟨UnprivMemInv.fullUnpriv Auth s0 htag hplat,
     boundsNarrowingClosed_unpriv Auth s0, fun _ ⟨ha, hc⟩ => ⟨hsentry _ ha, hc⟩⟩ op

/-- **Theorem 3b (Trace Closed-Loop Authority Monotonicity & Privileged CSR Isolation)**:
    Any finite trace of `CheriUnprivOp`s starting in a canonical state whose registers and
    tagged RAM slots are bounded by `Auth` ends in a canonical state bounded by `Auth`
    (both registers and RAM) with all 8 M/S-mode privileged CSRs unchanged. -/
theorem cheri_unpriv_trace_monotonicity (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (trace : List CheriUnprivOp)
    (hinit : StateBoundedBy Auth s0) (hcan0 : StateCanonical s0) (hram0 : RamCapsBounded Auth s0)
    (s' : State) (hrun : (execTrace trace).run s0 = EStateM.Result.ok () s') :
    StateBoundedBy Auth s' ∧ StateCanonical s' ∧ PrivCsrsEq s0 s' ∧ RamCapsBounded Auth s' := by
  have ⟨⟨hb, hc, hp⟩, hr⟩ :=
    (execTrace_inv (cheri_unpriv_step_monotonicity Auth s0 htag hplat hsentry) trace
      s0 () s' ⟨⟨hinit, hcan0, fun _ _ => rfl⟩, hram0⟩ hrun).1
  exact ⟨hb, hc, hp, hr⟩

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
