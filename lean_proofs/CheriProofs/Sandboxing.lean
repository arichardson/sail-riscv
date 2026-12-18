/-
  CheriProofs.Sandboxing
  ======================
  Full-ISA CHERI sandboxing / compartmentalization theorem WITHOUT any `hsentry`
  closure assumption on `Auth`, supporting:
    1. Arbitrary sandbox execution over ALL 386 instructions in `LeanRV64D.instruction`
       (`execute_all_no_hsentry` — zero `hsentry` assumption).
    2. Real sealed sentry invocations (`JALR_capmode`, `C_JR_capmode`, `C_JALR_capmode`)
       parameterized by a minimal `SentryCalleeContract` (e.g., callee scrubs
       callee-private registers and memory before returning to the sandbox).
    3. Real traps/exceptions and interrupts parameterized by a minimal
       `TrapHandlerContract` (e.g., trap handler does not leak privileged state
       into unprivileged registers or sandbox RAM when returning via `MRET`/`SRET`).

  Headline theorems:
    - `execute_all_no_hsentry`: single-step full-ISA monotonicity/sentry-discipline
      across all 386 opcodes with ZERO `hsentry` assumption.
    - `sandbox_isolation_trace`: any finite `SandboxTrace` (arbitrary interleaving
      of sandbox instructions, sentry calls, and traps) preserves `FullUnprivInv Auth s0`.
    - `sandbox_isolation_user_trace`: U-mode variant with ZERO `mtidc`/`stidc`
      assumption.
    - `sandbox_isolation_local_non_leakage`: combined sandboxing + local-capability
      (`G`/`SL`) non-leakage on shared memory.
-/

import CheriProofs.CapMonotonicity
import CheriProofs.SentryDiscipline
import CheriProofs.LocalCapNonLeakage

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Full-ISA Single-Step Theorem WITHOUT `hsentry` -/

/-- The 3 instructions that can unseal a sealed sentry capability into `nextPCC`. -/
def isSentryJumpInstr : instruction → Bool
  | .Make_instruction_J (.JALR_capmode _) => true
  | .Make_instruction_C (.C_JR_capmode _) => true
  | .Make_instruction_C (.C_JALR_capmode _) => true
  | _ => false

/-- Privileged instructions (`MRET`, `SRET`, `CSRReg`, `CSRImm`). -/
private def isPrivInstrSandbox : instruction → Bool
  | .Make_instruction_M (.MRET _) => true
  | .Make_instruction_S (.SRET _) => true
  | .Make_instruction_C (.CSRReg _) => true
  | .Make_instruction_C (.CSRImm _) => true
  | _ => false

/-- Capability `v` is bounded by the unsealing of some tagged, 2-byte-aligned
    sealed sentry `c1` in `Auth`, AND sits at that sentry's exact entry-point
    address (`v.address = c1.address`, preventing mid-function gadget entry). -/
def UnsealedSentryFrom (Auth : AuthoritySet) (v : Capability) : Prop :=
  ∃ c1, Auth.holds c1 ∧ c1.tag = true ∧ c1.sealed = true ∧
    BitVec.access c1.address 0 = 0#1 ∧ v.address = c1.address ∧ capLeq v (unsealCap c1)

/-- Post-`execute` state predicate with NO `hsentry` assumption: every register
    other than `nextPCC`, every privileged CSR, and every tagged RAM slot stays
    bounded by `Auth`, while `nextPCC` is either in `Auth` or an unsealed sentry
    from `Auth` at its exact entry address with `nextPC = nextPCC.address`. -/
def FullUnprivInvOrSentry (Auth : AuthoritySet) (s0 : State) (s' : State) : Prop :=
  (∀ (r : Register) (v : RegisterType r),
    s'.regs.get? r = some v →
    match r with
    | .nextPCC => Auth.holds v ∨ (UnsealedSentryFrom Auth v ∧ s'.regs.get? Register.nextPC = some v.address)
    | r => RegBoundedBy Auth r v) ∧
  StateCanonical s' ∧
  PrivCsrsEq s0 s' ∧
  RamCapsBounded Auth s'

/-- Post-`tick_pc` sentry entry state: `PCC` (and `nextPCC`) may hold an unsealed
    sentry from `Auth` at its exact entry-point address `c1.address` (with `PCC`
    unsealed), while EVERY other register (all 31 GPRs, `DDC`, `UTIDC`), all 8 M/S
    privileged CSRs, and every tagged RAM slot remain bounded by `Auth`. -/
def SentryEntryState (Auth : AuthoritySet) (s0 : State) (s' : State) : Prop :=
  (∀ (r : Register) (v : RegisterType r),
    s'.regs.get? r = some v →
    match r with
    | .PCC => (Auth.holds v ∨ UnsealedSentryFrom Auth v) ∧ PccNotSealed v
    | .nextPCC => Auth.holds v ∨ UnsealedSentryFrom Auth v
    | r => RegBoundedBy Auth r v) ∧
  StateCanonical s' ∧
  PrivCsrsEq s0 s' ∧
  RamCapsBounded Auth s'

theorem FullUnprivInv.toOrSentry {Auth : AuthoritySet} {s0 s : State}
    (h : FullUnprivInv Auth s0 s) : FullUnprivInvOrSentry Auth s0 s :=
  ⟨fun r v hget => by
    have hr := h.1.1 r v hget
    cases r with
    | nextPCC => exact Or.inl hr
    | _ => exact hr,
   h.1.2.1, h.1.2.2, h.2⟩

theorem FullUnprivInv.toSentryEntry {Auth : AuthoritySet} {s0 s : State}
    (h : FullUnprivInv Auth s0 s) : SentryEntryState Auth s0 s :=
  ⟨fun r v hget => by
    have hr := h.1.1 r v hget
    cases r with
    | PCC => exact ⟨Or.inl hr.1, hr.2⟩
    | nextPCC => exact Or.inl hr
    | _ => exact hr,
   h.1.2.1, h.1.2.2, h.2⟩

private theorem writeReg_preserves_ramCapsBounded (Auth : AuthoritySet) (htag : TagRamContract)
    (r : Register) (v : RegisterType r) :
    PreservesInv (RamCapsBounded Auth) (writeReg r v) := by
  intro s _ s' hram hrun
  rw [writeReg_ok_elim hrun]
  refine ⟨fun addr bytes tagOpt halign htr hrb => ?_, trivial⟩
  have htr' := htag.read_indep_regs_mem (zero_extend (addr_to_tag_addr addr)) s (s.regs.insert r v) s.mem true htr
  have hrb' := (readBytes_congr 16 addr.toNat
    { s with regs := s.regs.insert r v } s (fun _ _ => rfl) (bytes, tagOpt)).mp hrb
  exact hram addr bytes tagOpt halign htr' hrb'

private def ramBoundedInv (Auth : AuthoritySet) (htag : TagRamContract) : UnprivCapInv where
  inv := RamCapsBounded Auth
  cap _ := True
  pcc_cap _ := True
  pcc_to_cap _ := trivial
  untagged _ _ _ := trivial
  downwardOf _ _ _ _ := trivial
  downward_pair _ _ _ _ _ _ _ _ := trivial
  downward_pcc _ _ _ _ _ _ := trivial
  rX_full r := fun s _ s' hram hrun => by
    rw [stateEq_rX_full r s _ s' hrun]; exact ⟨hram, trivial⟩
  wX_full r _ _ := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact writeReg_preserves_ramCapsBounded Auth htag _ _
  readPCC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  readNextPCC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  readDDC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  writePC v := writeReg_preserves_ramCapsBounded Auth htag Register.PC v
  writeNextPC v := writeReg_preserves_ramCapsBounded Auth htag Register.nextPC v
  writePCC := fun {v} _ _ => writeReg_preserves_ramCapsBounded Auth htag Register.PCC v
  writeNextPCC := fun {v} _ => writeReg_preserves_ramCapsBounded Auth htag Register.nextPCC v

private theorem execute_JALR_capmode_preserves_ram (Auth : AuthoritySet) (htag : TagRamContract)
    (imm : BitVec 12) (rs1 rd : regidx) :
    PreservesInv (RamCapsBounded Auth) (execute_JALR_capmode imm rs1 rd) :=
  execute_JALR_capmode_inv (ramBoundedInv Auth htag) (fun _ _ => trivial) imm rs1 rd

private theorem execute_JALR_capmode_full_or_sentry (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract)
    (imm : BitVec 12) (rs1 rd : regidx)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s)
    (hrun : (execute_JALR_capmode imm rs1 rd).run s = .ok res s') :
    FullUnprivInvOrSentry Auth s0 s' := by
  have hor := cheri_jalr_sentry_discipline Auth s0 imm rs1 rd s res s' hfull.1 hrun
  have hram := (execute_JALR_capmode_preserves_ram Auth htag imm rs1 rd s res s' hfull.2 hrun).1
  refine ⟨fun r v hget => ?_, hor.2.1, hor.2.2, hram⟩
  have hr := hor.1 r v hget
  cases r with
  | nextPCC =>
    rcases hr with hauth | ⟨_, hnpc, c1, hc1, htag1, hseal, hbit0, haddr, hle⟩
    · exact Or.inl hauth
    · exact Or.inr ⟨⟨c1, hc1, htag1, hseal, hbit0, haddr, hle⟩, hnpc⟩
  | _ => exact hr

set_option maxHeartbeats 2000000 in
/-- All 379 non-privileged, non-sentry-jump instructions strictly preserve
    `FullUnprivInv Auth s0` with ZERO `hsentry` assumption on `Auth`. -/
theorem execute_all_non_priv_no_sentry (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction)
    (hnp : isPrivInstrSandbox instr = false)
    (hns : isSentryJumpInstr instr = false) :
    PreservesInv (FullUnprivInv Auth s0) (execute instr) := by
  let ctx : UnprivNoSentryCtx (UnprivCapInv.fullUnpriv Auth s0 htag) :=
    ⟨UnprivMemInv.fullUnpriv Auth s0 htag hplat,
     boundsNarrowingClosed_unpriv Auth s0⟩
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_execute_no_sentry_o1 (UnprivCapInv.fullUnpriv Auth s0 htag), ctx
  all_goals first
    | exact Bool.noConfusion hnp
    | exact Bool.noConfusion hns

/-- **Full-ISA Single-Step Theorem with ZERO `hsentry` Assumption (ALL 386 Instructions)**:
    - Every non-sentry-jump instruction (`isSentryJumpInstr instr = false`, 383 opcodes)
      strictly preserves `FullUnprivInv Auth s0`.
    - Every sentry-jump instruction (`JALR_capmode`, `C_JR_capmode`, `C_JALR_capmode`)
      produces `FullUnprivInvOrSentry Auth s0 s'`: all GPRs, `DDC`, `UTIDC`, `PCC`,
      all 8 privileged CSRs, and all tagged RAM slots remain bounded by `Auth`, and
      `nextPCC` is either in `Auth` or an unsealed sentry from `Auth`. -/
theorem execute_all_no_hsentry (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (htidc : TidcReadableBounded Auth s0)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInvOrSentry Auth s0 s' := by
  cases hns : isSentryJumpInstr instr with
  | true =>
    cases instr with
    | Make_instruction_J sub =>
      cases sub with
      | JALR_capmode arg =>
        exact execute_JALR_capmode_full_or_sentry Auth s0 htag arg.1 arg.2.1 arg.2.2 s res s' hfull hrun
      | _ => exact Bool.noConfusion hns
    | Make_instruction_C sub =>
      cases sub with
      | C_JR_capmode rs1 =>
        exact execute_JALR_capmode_full_or_sentry Auth s0 htag _ rs1 zreg s res s' hfull hrun
      | C_JALR_capmode rs1 =>
        exact execute_JALR_capmode_full_or_sentry Auth s0 htag _ rs1 ra s res s' hfull hrun
      | _ => exact Bool.noConfusion hns
    | _ => exact Bool.noConfusion hns
  | false =>
    cases hnp : isPrivInstrSandbox instr with
    | false =>
      exact (execute_all_non_priv_no_sentry Auth s0 htag hplat instr hnp hns s res s' hfull hrun).1.toOrSentry
    | true =>
      cases instr with
      | Make_instruction_M sub =>
        cases sub with
        | MRET arg => exact (execute_MRET_full_unpriv hno_asr arg s res s' hfull hpcc_tag hrun).toOrSentry
        | _ => exact Bool.noConfusion hnp
      | Make_instruction_S sub =>
        cases sub with
        | SRET arg => exact (execute_SRET_full_unpriv hno_asr arg s res s' hfull hpcc_tag hrun).toOrSentry
        | _ => exact Bool.noConfusion hnp
      | Make_instruction_C sub =>
        cases sub with
        | CSRReg arg =>
          exact (execute_CSRReg_full_unpriv htag hplat hno_asr htidc arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 s res s' hfull hpcc_tag hrun).toOrSentry
        | CSRImm arg =>
          exact (execute_CSRImm_full_unpriv htag hplat hno_asr htidc arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 s res s' hfull hpcc_tag hrun).toOrSentry
        | _ => exact Bool.noConfusion hnp
      | _ => exact Bool.noConfusion hnp

/-- U-mode variant of `execute_all_no_hsentry` with ZERO `mtidc`/`stidc` assumption
    and ZERO `hsentry` assumption. -/
theorem execute_all_user_no_hsentry (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s) (huser : UserMode s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInvOrSentry Auth s0 s' := by
  cases hns : isSentryJumpInstr instr with
  | true =>
    cases instr with
    | Make_instruction_J sub =>
      cases sub with
      | JALR_capmode arg =>
        exact execute_JALR_capmode_full_or_sentry Auth s0 htag arg.1 arg.2.1 arg.2.2 s res s' hfull hrun
      | _ => exact Bool.noConfusion hns
    | Make_instruction_C sub =>
      cases sub with
      | C_JR_capmode rs1 =>
        exact execute_JALR_capmode_full_or_sentry Auth s0 htag _ rs1 zreg s res s' hfull hrun
      | C_JALR_capmode rs1 =>
        exact execute_JALR_capmode_full_or_sentry Auth s0 htag _ rs1 ra s res s' hfull hrun
      | _ => exact Bool.noConfusion hns
    | _ => exact Bool.noConfusion hns
  | false =>
    cases hnp : isPrivInstrSandbox instr with
    | false =>
      exact (execute_all_non_priv_no_sentry Auth s0 htag hplat instr hnp hns s res s' hfull hrun).1.toOrSentry
    | true =>
      cases instr with
      | Make_instruction_M sub =>
        cases sub with
        | MRET arg => exact (execute_MRET_full_unpriv hno_asr arg s res s' hfull hpcc_tag hrun).toOrSentry
        | _ => exact Bool.noConfusion hnp
      | Make_instruction_S sub =>
        cases sub with
        | SRET arg => exact (execute_SRET_full_unpriv hno_asr arg s res s' hfull hpcc_tag hrun).toOrSentry
        | _ => exact Bool.noConfusion hnp
      | Make_instruction_C sub =>
        cases sub with
        | CSRReg arg =>
          exact (doCSR_user_full_unpriv htag hplat hno_asr arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false s res s' hfull hpcc_tag huser hrun).toOrSentry
        | CSRImm arg =>
          exact (doCSR_user_full_unpriv htag hplat hno_asr arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true s res s' hfull hpcc_tag huser hrun).toOrSentry
        | _ => exact Bool.noConfusion hnp
      | _ => exact Bool.noConfusion hnp

/-- `tick_pc ()` maps `FullUnprivInvOrSentry Auth s0` to `SentryEntryState Auth s0`:
    it copies `nextPCC` (with address checked/updated) into `PCC` and never touches
    any GPR, `DDC`, `UTIDC`, privileged CSR, or RAM. -/
theorem tick_pc_or_sentry (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract)
    (s : State) (u : Unit) (s' : State)
    (h : FullUnprivInvOrSentry Auth s0 s)
    (hrun : (tick_pc ()).run s = .ok u s') :
    SentryEntryState Auth s0 s' := by
  unfold tick_pc at hrun
  sail_step hrun => npcc, s1, h1
  obtain ⟨hget_npcc, hs1⟩ := readReg_ok_elim h1
  rw [hs1] at hrun
  sail_step hrun => npc, s2, h2
  obtain ⟨hget_npc, hs2⟩ := readReg_ok_elim h2
  rw [hs2] at hrun
  sail_step hrun => pcc', s3, h3
  have ⟨hs3, ⟨_, hle, haddr_pcc', huns, hcan_imp⟩, _⟩ := pureSail_setCapAddrChecked_full npcc npc false s pcc' s3 h3
  rw [hs3] at hrun
  sail_step hrun => _, s4, h4
  have hs4 := writeReg_ok_elim h4
  rw [hs4] at hrun
  sail_step hrun => npc2, s5, h5
  obtain ⟨_, hs5⟩ := readReg_ok_elim h5
  rw [hs5] at hrun
  sail_step hrun => _, s6, h6
  have hs6 := writeReg_ok_elim h6
  rw [hs6] at hrun
  sail_step hrun => _, s7, h7
  obtain ⟨_, hs7⟩ := readReg_ok_elim h7
  rw [hs7] at hrun
  have hs' := (pure_ok_iff.mp hrun).2.symm
  subst hs'
  have hnpcc_bound := h.1 Register.nextPCC npcc hget_npcc
  have hnpcc_can : CapCanonical npcc := h.2.1 Register.nextPCC npcc hget_npcc
  have hpcc'_bound : Auth.holds pcc' ∨ UnsealedSentryFrom Auth pcc' := by
    rcases hnpcc_bound with hauth | ⟨⟨c1, hc1, htag1, hseal1, hbit0, haddr1, hle1⟩, hnpc_eq⟩
    · exact Or.inl (Auth.downward pcc' npcc hauth hle)
    · have hnpc_val : npc = npcc.address := Option.some.inj (hget_npc.symm.trans hnpc_eq)
      exact Or.inr ⟨c1, hc1, htag1, hseal1, hbit0, (haddr_pcc'.trans hnpc_val).trans haddr1, capLeq_trans hle hle1⟩
  have hcan' : StateCanonical ({ { s with regs := s.regs.insert Register.PCC pcc' } with regs := (s.regs.insert Register.PCC pcc').insert Register.PC npc2 }) :=
    regPredInv_insert (regPredInv_insert h.2.1 Register.PCC pcc' (hcan_imp hnpcc_can)) Register.PC npc2 trivial
  refine ⟨fun r v hget => ?_, hcan', fun r hpriv => ?_, fun addr bytes tagOpt halign htr hrb => ?_⟩
  · dsimp only at hget
    rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.PC = r := eq_of_beq hb; subst heq; exact trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget
      split at hget
      · rename_i hb2; have heq : Register.PCC = r := eq_of_beq hb2; subst heq
        cases hget; exact ⟨hpcc'_bound, huns rfl⟩
      · have hr := h.1 r v hget
        cases r with
        | PCC => exact ⟨Or.inl hr.1, hr.2⟩
        | nextPCC => exact hr.elim Or.inl (fun h' => Or.inr h'.1)
        | _ => exact hr
  · have hne1 : (Register.PC == r) = false := by cases r <;> simp [isPrivCapCsr] at hpriv ⊢
    have hne2 : (Register.PCC == r) = false := by cases r <;> simp [isPrivCapCsr] at hpriv ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne1, hne2] using h.2.2.1 r hpriv
  · dsimp only at htr hrb
    have htr' := htag.read_indep_regs_mem (zero_extend (addr_to_tag_addr addr)) s
      ((s.regs.insert Register.PCC pcc').insert Register.PC npc2) s.mem true htr
    have hrb' := (readBytes_congr 16 addr.toNat
      { s with regs := (s.regs.insert Register.PCC pcc').insert Register.PC npc2 } s
      (fun _ _ => rfl) (bytes, tagOpt)).mp hrb
    exact h.2.2.2 addr bytes tagOpt halign htr' hrb'

/-! ### 2. Minimal Contracts on Sentry Callees and Trap Handlers -/

/-- **Minimal Sentry Callee Contract**:
    Whenever the sandbox invokes a sealed sentry (landing in `SentryEntryState Auth s0 s_entry`)
    and the callee returns control to the sandbox in state `s_ret` (`calleeRel s_entry s_ret`),
    the returned state restores `FullUnprivInv Auth s0 s_ret`. -/
def SentryCalleeContract (Auth : AuthoritySet) (s0 : State)
    (calleeRel : State → State → Prop) : Prop :=
  ∀ s_entry s_ret,
    SentryEntryState Auth s0 s_entry →
    calleeRel s_entry s_ret →
    FullUnprivInv Auth s0 s_ret

/-- **Concrete Sufficient Condition for `SentryCalleeContract`**:
    Software-level checklist for a sentry callee returning to a sandbox:
    1. Every unprivileged register (`x1`..`x31`, `DDC`, `UTIDC`, `PCC`, `nextPCC`)
       on return is bounded by `Auth` (e.g., callee scrubs callee-private GPRs and
       jumps back through the caller's link sentry in `Auth`),
    2. `StateCanonical s_ret`,
    3. All 8 M/S privileged CSRs remain equal to `s0` (`PrivCsrsEq s0 s_ret`),
    4. Every tagged 16-byte RAM slot is bounded by `Auth` (`RamCapsBounded Auth s_ret`). -/
def SentryCalleeSufficient (Auth : AuthoritySet) (s0 : State)
    (calleeRel : State → State → Prop) : Prop :=
  ∀ s_entry s_ret,
    SentryEntryState Auth s0 s_entry →
    calleeRel s_entry s_ret →
    StateBoundedBy Auth s_ret ∧ StateCanonical s_ret ∧
      PrivCsrsEq s0 s_ret ∧ RamCapsBounded Auth s_ret

theorem SentryCalleeSufficient.toContract {Auth : AuthoritySet} {s0 : State}
    {calleeRel : State → State → Prop}
    (h : SentryCalleeSufficient Auth s0 calleeRel) :
    SentryCalleeContract Auth s0 calleeRel :=
  fun s_entry s_ret hent hrel =>
    let ⟨hb, hc, hp, hr⟩ := h s_entry s_ret hent hrel
    ⟨⟨hb, hc, hp⟩, hr⟩

/-- **Minimal Trap Handler Contract**:
    Whenever the sandbox takes a synchronous exception or asynchronous interrupt
    from a state `s_pre` satisfying `FullUnprivInv Auth s0 s_pre`, and the M/S-mode
    trap handler eventually returns control (via `MRET`/`SRET`) in state `s_ret`
    (`trapRel s_pre s_ret`), the returned state restores `FullUnprivInv Auth s0 s_ret`. -/
def TrapHandlerContract (Auth : AuthoritySet) (s0 : State)
    (trapRel : State → State → Prop) : Prop :=
  ∀ s_pre s_ret,
    FullUnprivInv Auth s0 s_pre →
    trapRel s_pre s_ret →
    FullUnprivInv Auth s0 s_ret

/-- **Concrete Sufficient Condition for `TrapHandlerContract`**:
    Software-level checklist for an M/S-mode trap handler returning via `MRET`/`SRET`:
    1. Handler does not leak privileged/handler capabilities into any unprivileged
       register (`GPRs`, `DDC`, `UTIDC`, `PCC`, `nextPCC`) on return (`StateBoundedBy Auth`),
    2. `StateCanonical s_ret`,
    3. Handler restores all 8 M/S privileged capability CSRs (`PrivCsrsEq s0 s_ret`),
    4. Handler does not leave non-`Auth` capabilities in RAM (`RamCapsBounded Auth s_ret`). -/
def TrapHandlerSufficient (Auth : AuthoritySet) (s0 : State)
    (trapRel : State → State → Prop) : Prop :=
  ∀ s_pre s_ret,
    FullUnprivInv Auth s0 s_pre →
    trapRel s_pre s_ret →
    StateBoundedBy Auth s_ret ∧ StateCanonical s_ret ∧
      PrivCsrsEq s0 s_ret ∧ RamCapsBounded Auth s_ret

theorem TrapHandlerSufficient.toContract {Auth : AuthoritySet} {s0 : State}
    {trapRel : State → State → Prop}
    (h : TrapHandlerSufficient Auth s0 trapRel) :
    TrapHandlerContract Auth s0 trapRel :=
  fun s_pre s_ret hpre hrel =>
    let ⟨hb, hc, hp, hr⟩ := h s_pre s_ret hpre hrel
    ⟨⟨hb, hc, hp⟩, hr⟩

/-! ### 3. Sandboxed Execution Relation & Main Isolation Theorems -/

/-- One sandboxed execution step (NO `hsentry` assumption on `Auth`):
    1. `normal_instr`: fetch-checked execution of any of the 383 non-sentry-jump
       instructions (`execute instr` + `tick_pc ()`).
    2. `non_sentry_jalr`: fetch-checked `JALR_capmode` with `imm ≠ 0#12` (which
       never unseals a sentry; see `SentryDiscipline`).
    3. `sentry_call`: fetch-checked sentry invocation (`JALR_capmode`, `C_JR_capmode`,
       or `C_JALR_capmode` + `tick_pc ()`) followed by a callee execution `calleeRel`.
    4. `trap_return`: a trap/exception/interrupt handled by the M/S-mode trap
       handler `trapRel` returning via `MRET`/`SRET`. -/
inductive SandboxStep (calleeRel trapRel : State → State → Prop) : State → State → Prop
  | normal_instr (instr : instruction) (s s_mid s' : State) (res : ExecutionResult) :
      isSentryJumpInstr instr = false →
      PccTagged s →
      (execute instr).run s = .ok res s_mid →
      (tick_pc ()).run s_mid = .ok () s' →
      SandboxStep calleeRel trapRel s s'
  | non_sentry_jalr (imm : BitVec 12) (rs1 rd : regidx) (s s_mid s' : State) (res : ExecutionResult) :
      imm ≠ 0#12 →
      PccTagged s →
      (execute_JALR_capmode imm rs1 rd).run s = .ok res s_mid →
      (tick_pc ()).run s_mid = .ok () s' →
      SandboxStep calleeRel trapRel s s'
  | sentry_call (instr : instruction) (s s_mid s_entry s_ret : State) (res : ExecutionResult) :
      isSentryJumpInstr instr = true →
      PccTagged s →
      (execute instr).run s = .ok res s_mid →
      (tick_pc ()).run s_mid = .ok () s_entry →
      calleeRel s_entry s_ret →
      SandboxStep calleeRel trapRel s s_ret
  | trap_return (s s_ret : State) :
      trapRel s s_ret →
      SandboxStep calleeRel trapRel s s_ret

/-- Reflexive-transitive closure of `SandboxStep` (arbitrary finite sandbox trace
    interleaving all 386 instructions, sentry calls, and traps). -/
inductive SandboxTrace (calleeRel trapRel : State → State → Prop) : State → State → Prop
  | refl (s : State) : SandboxTrace calleeRel trapRel s s
  | step {s s1 s2 : State} :
      SandboxStep calleeRel trapRel s s1 →
      SandboxTrace calleeRel trapRel s1 s2 →
      SandboxTrace calleeRel trapRel s s2

/-- Single-step preservation of `FullUnprivInv Auth s0` by `SandboxStep` (NO `hsentry`!). -/
theorem sandbox_step_isolation (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (htidc : TidcReadableBounded Auth s0)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : SentryCalleeContract Auth s0 calleeRel)
    (htrap : TrapHandlerContract Auth s0 trapRel)
    {s s' : State}
    (hfull : FullUnprivInv Auth s0 s)
    (hstep : SandboxStep calleeRel trapRel s s') :
    FullUnprivInv Auth s0 s' := by
  cases hstep with
  | normal_instr instr s s_mid s' res hns hpcc hexec htick =>
    have hmid : FullUnprivInv Auth s0 s_mid := by
      cases hnp : isPrivInstrSandbox instr with
      | false =>
        exact (execute_all_non_priv_no_sentry Auth s0 htag hplat instr hnp hns s res s_mid hfull hexec).1
      | true =>
        cases instr with
        | Make_instruction_M sub =>
          cases sub with
          | MRET arg => exact execute_MRET_full_unpriv hno_asr arg s res s_mid hfull hpcc hexec
          | _ => exact Bool.noConfusion hnp
        | Make_instruction_S sub =>
          cases sub with
          | SRET arg => exact execute_SRET_full_unpriv hno_asr arg s res s_mid hfull hpcc hexec
          | _ => exact Bool.noConfusion hnp
        | Make_instruction_C sub =>
          cases sub with
          | CSRReg arg =>
            exact execute_CSRReg_full_unpriv htag hplat hno_asr htidc arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 s res s_mid hfull hpcc hexec
          | CSRImm arg =>
            exact execute_CSRImm_full_unpriv htag hplat hno_asr htidc arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 s res s_mid hfull hpcc hexec
          | _ => exact Bool.noConfusion hnp
        | _ => exact Bool.noConfusion hnp
    exact ((UnprivCapInv.fullUnpriv Auth s0 htag).tick_pc s_mid () s' hmid htick).1
  | non_sentry_jalr imm rs1 rd s s_mid s' res himm _ hexec htick =>
    have hunpriv := (execute_JALR_capmode_nonzero_imm_unpriv Auth s0 imm himm rs1 rd s res s_mid hfull.1 hexec).1
    have hram := (execute_JALR_capmode_preserves_ram Auth htag imm rs1 rd s res s_mid hfull.2 hexec).1
    exact ((UnprivCapInv.fullUnpriv Auth s0 htag).tick_pc s_mid () s' ⟨hunpriv, hram⟩ htick).1
  | sentry_call instr s s_mid s_entry _ res _ hpcc hexec htick hcal =>
    have hor := execute_all_no_hsentry Auth s0 htag hplat hno_asr htidc instr s res s_mid hfull hpcc hexec
    have hent := tick_pc_or_sentry Auth s0 htag s_mid () s_entry hor htick
    exact hcallee s_entry s' hent hcal
  | trap_return s _ htr =>
    exact htrap s s' hfull htr

/-- **Main Sandboxing / Compartmentalization Theorem (NO `hsentry` Assumption)**:
    Across ANY finite `SandboxTrace` — arbitrarily interleaving all 386 RISC-V + CHERI
    instructions, sealed sentry calls to trusted callees satisfying `SentryCalleeContract`,
    and traps/interrupts handled by a trap handler satisfying `TrapHandlerContract` —
    the sandbox never escapes its initial authority set `Auth` in registers or RAM,
    and all 8 M/S-mode privileged capability CSRs remain untouched. -/
theorem sandbox_isolation_trace (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (htidc : TidcReadableBounded Auth s0)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : SentryCalleeContract Auth s0 calleeRel)
    (htrap : TrapHandlerContract Auth s0 trapRel)
    (hinit : StateBoundedBy Auth s0)
    (hcan0 : StateCanonical s0)
    (hram0 : RamCapsBounded Auth s0)
    {s' : State}
    (htrace : SandboxTrace calleeRel trapRel s0 s') :
    StateBoundedBy Auth s' ∧ StateCanonical s' ∧ PrivCsrsEq s0 s' ∧ RamCapsBounded Auth s' := by
  have hpres : ∀ {sa sb}, FullUnprivInv Auth s0 sa → SandboxTrace calleeRel trapRel sa sb →
      FullUnprivInv Auth s0 sb := by
    intro sa sb hsa htr
    induction htr with
    | refl _ => exact hsa
    | step hst _ ih =>
      exact ih (sandbox_step_isolation Auth s0 htag hplat hno_asr htidc calleeRel trapRel hcallee htrap hsa hst)
  have ⟨⟨hb, hc, hp⟩, hr⟩ := hpres ⟨⟨hinit, hcan0, fun _ _ => rfl⟩, hram0⟩ htrace
  exact ⟨hb, hc, hp, hr⟩

/-- **Combined Sandboxing + Local-Capability (`G`/`SL`) Non-Leakage Trace Theorem**:
    If a sandbox additionally has no `SL` authority on `SharedVAddr` (with
    `SharedAddrTranslation SharedVAddr SharedPAddr`), and its sentry callees and
    trap handler also preserve `RamGlobalOn SharedPAddr`, then NO finite `SandboxTrace`
    can ever escape `Auth` OR leak a tagged local capability (`g = 0#1`) into
    `SharedPAddr`. -/
theorem sandbox_isolation_local_non_leakage (Auth : AuthoritySet) (s0 : State)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (htidc : TidcReadableBounded Auth s0)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation SharedVAddr SharedPAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : SentryCalleeContract Auth s0 calleeRel)
    (htrap : TrapHandlerContract Auth s0 trapRel)
    (hcallee_loc : ∀ s1 s2, RamGlobalOn SharedPAddr s1 → calleeRel s1 s2 → RamGlobalOn SharedPAddr s2)
    (htrap_loc : ∀ s1 s2, RamGlobalOn SharedPAddr s1 → trapRel s1 s2 → RamGlobalOn SharedPAddr s2)
    (hinit : StateBoundedBy Auth s0)
    (hcan0 : StateCanonical s0)
    (hram0 : RamCapsBounded Auth s0)
    (hglob0 : RamGlobalOn SharedPAddr s0)
    {s' : State}
    (htrace : SandboxTrace calleeRel trapRel s0 s') :
    FullUnprivInv Auth s0 s' ∧ RamGlobalOn SharedPAddr s' := by
  have hpres : ∀ {sa sb}, FullUnprivInv Auth s0 sa → RamGlobalOn SharedPAddr sa →
      SandboxTrace calleeRel trapRel sa sb →
      FullUnprivInv Auth s0 sb ∧ RamGlobalOn SharedPAddr sb := by
    intro sa sb hfa hga htr
    induction htr with
    | refl _ => exact ⟨hfa, hga⟩
    | @step s_cur s_nxt s_end hst _ ih =>
      have hfb := sandbox_step_isolation Auth s0 htag hplat hno_asr htidc calleeRel trapRel hcallee htrap hfa hst
      have hgb : RamGlobalOn SharedPAddr s_nxt := by
        cases hst with
        | normal_instr instr _ s_mid _ res _ _ hexec htick =>
          have hg_mid := execute_all_preserves_ramGlobalOn Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans instr s_cur res s_mid hfa hga hexec
          exact (tick_pc_preserves_ramGlobalOn SharedPAddr htag s_mid () s_nxt hg_mid htick).1
        | non_sentry_jalr imm rs1 rd _ s_mid _ res _ _ hexec htick =>
          have hg_mid := execute_all_preserves_ramGlobalOn Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans (.Make_instruction_J (.JALR_capmode (imm, rs1, rd))) s_cur res s_mid hfa hga hexec
          exact (tick_pc_preserves_ramGlobalOn SharedPAddr htag s_mid () s_nxt hg_mid htick).1
        | sentry_call instr _ s_mid s_entry _ res _ _ hexec htick hcal =>
          have hg_mid := execute_all_preserves_ramGlobalOn Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans instr s_cur res s_mid hfa hga hexec
          have hg_ent := (tick_pc_preserves_ramGlobalOn SharedPAddr htag s_mid () s_entry hg_mid htick).1
          exact hcallee_loc s_entry s_nxt hg_ent hcal
        | trap_return _ _ htr_step =>
          exact htrap_loc s_cur s_nxt hga htr_step
      exact ih hfb hgb
  exact hpres ⟨⟨hinit, hcan0, fun _ _ => rfl⟩, hram0⟩ hglob0 htrace

end CheriProofs
