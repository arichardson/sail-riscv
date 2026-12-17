/-
  Tests.TestCapMonotonicity
  =========================
  Regression tests for capability monotonicity, well-formedness on malformed
  inputs, permission legalization, and full-ISA 386-instruction monotonicity.

  Main theorems under test:
    - `CheriProofs.execute_all_monotonicity` (`CheriProofs/CapMonotonicity.lean`)
    - `CheriProofs.execute_all_user_step_monotonicity` (`CheriProofs/CapMonotonicity.lean`)
    - `CheriProofs.execute_all_trace_monotonicity` (`CheriProofs/CapMonotonicity.lean`)
    - `CheriProofs.execute_YSEALE_dest_wf`, `execute_YMODEW_dest_wf`,
      `legalizePermsAndMode_64_sl_implies_c_w`, `getCapPermsLegalized_malformed_zeros_g`
      (`CheriProofs/IntegrityAndMemChecks.lean`)

  See also `tests/negative/TestCapMonotonicityBugRejected.lean` for a negative
  compile-failure test where `noncap_auto` rejects an injected capability write
  inside a base RV64I instruction.
-/

import TestCommon
import CheriProofs.IntegrityAndMemChecks

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.CapMonotonicity

/-! ### 1. Bug Injections Caught by Capability Monotonicity & Legalization -/

/-- **Injected Bug (`YADDRW`)**: calls `setCapAddr` directly instead of
    `setCapAddrChecked`, allowing address mutation of a sealed sentry capability. -/
def execute_YADDRW_buggy (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let (_, escaped) ← setCapAddr (← rY_bits rs1) (← rX_bits rs2)
  wY_bits rd escaped; pure RETIRE_SUCCESS

theorem buggy_yaddrw_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx),
        PreservesInv (UnprivInv Auth s0) (execute_YADDRW_buggy rd rs1 rs2) (fun _ => True)) := by
  intro hspec
  let s0 := testState 0x1000#64
  let escaped := { sentryAt 0x1000#64 with address := 0x2000#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.x3 escaped }
  have hrun : (execute_YADDRW_buggy (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s0 =
      .ok RETIRE_SUCCESS s1 := by
    unfold execute_YADDRW_buggy; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_eval (testState_get_x1 0x1000#64)]; dsimp only
    rw [rX_bits_x2_eval (testState_get_x2 0x1000#64)]; dsimp only
    rw [show (setCapAddr (sentryAt 0x1000#64) 0x2000#64) s0 = .ok (true, escaped) s0 from rfl]; rfl
  have hpost := (hspec (testAuth 0x1000#64) s0 (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)
    s0 _ s1 (testState_unprivInv 0x1000#64 rfl) hrun).1
  exact absurd (testAuth_global_must_keep_sentry (hpost.1 Register.x3 escaped (regs_get_insert_self _ _ _)) rfl rfl).2 (by decide)

/-- **Historical Bug (PR #58, `YSEALE`)**: clears tag only on sealed input,
    forgetting to clear tag when `capIsMalformed rs2_cap`. -/
def execute_YSEALE_buggy_pr58 (rd rs2 : regidx) : SailM ExecutionResult := do
  let rs2_cap ← rY_bits rs2
  wY_bits rd (sealCap (clearTagIf rs2_cap (capIsSealed rs2_cap))); pure RETIRE_SUCCESS

theorem buggy_yseale_malformed_caught :
    ¬ (∀ (rd rs2 : regidx), DestCapWF rd (execute_YSEALE_buggy_pr58 rd rs2)) := by
  intro hspec
  let s0 := singleRegState Register.x1 malformedTaggedCap
  let resCap := sealCap malformedTaggedCap
  let s1 := { s0 with regs := s0.regs.insert Register.x2 resCap }
  have hrun : (execute_YSEALE_buggy_pr58 (regidx.Regidx 2#5) (regidx.Regidx 1#5)).run s0 = .ok RETIRE_SUCCESS s1 := by
    unfold execute_YSEALE_buggy_pr58; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_eval (singleRegState_get _ _)]; rfl
  exact absurd (hspec (regidx.Regidx 2#5) (regidx.Regidx 1#5) s0 RETIRE_SUCCESS s1 hrun resCap s1
    (rY_bits_x2_eval (regs_get_insert_self _ _ _)) rfl) (by decide)

/-- **Historical Bug (`30c6654`, `YMODEW`)**: forgets `capIsMalformed` tag clear
    when `¬canX rs1_cap`. -/
def execute_YMODEW_buggy_30c6654 (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let rs1_cap ← rY_bits rs1
  let mode := pointer_mode_encdec_backwards (BitVec.access (← rX_bits rs2) 0)
  let newCap ← if (← canX rs1_cap) then setCapMode (clearTagIf rs1_cap (capIsSealed rs1_cap)) mode
               else pure (clearTagIf rs1_cap (capIsSealed rs1_cap))
  wY_bits rd newCap; pure RETIRE_SUCCESS

theorem buggy_ymodew_malformed_caught :
    ¬ (∀ (rd rs1 rs2 : regidx), DestCapWF rd (execute_YMODEW_buggy_30c6654 rd rs1 rs2)) := by
  intro hspec
  let s0 := singleRegState Register.x1 malformedTaggedCap
  let s1 := { s0 with regs := s0.regs.insert Register.x2 malformedTaggedCap }
  have hrun : (execute_YMODEW_buggy_30c6654 (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      .ok RETIRE_SUCCESS s1 := by
    unfold execute_YMODEW_buggy_30c6654; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_eval (singleRegState_get _ _)]; dsimp only
    rw [show (rX_bits (regidx.Regidx 0#5)) s0 = .ok 0#64 s0 from rfl]; dsimp only
    rw [show (canX malformedTaggedCap) s0 = .ok false s0 from
      (pureSail_canX malformedTaggedCap).transfer (s := default) rfl s0]; rfl
  exact absurd (hspec (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 RETIRE_SUCCESS s1 hrun
    malformedTaggedCap s1 (rY_bits_x2_eval (regs_get_insert_self _ _ _)) rfl) (by decide)

/-- **Historical Bug (PR #34, `getCapPermsLegalized`)**: preserves the `G` bit
    when returning permissions for a malformed capability. -/
def getCapPermsLegalized_buggy_pr34 (c : Capability) : SailM BitPerms := do
  if capIsMalformed c then pure (packPerms null_perms c.g c.sd_perms) else getCapPermsLegalized c

theorem buggy_getCapPermsLegalized_malformed_g_caught :
    ¬ (∀ (c : Capability), capIsMalformed c = true →
        ∀ s res s', (getCapPermsLegalized_buggy_pr34 c).run s = .ok res s' → _get_BitPerms_G res = 0#1) := by
  intro hspec
  exact absurd (hspec malformedTaggedCap (by decide) default
    (packPerms null_perms malformedTaggedCap.g malformedTaggedCap.sd_perms) default rfl) (by decide)

/-- **Historical Bug (PR #43, `legalizePermsAndMode_64`)**: retains `SL = true`
    when `C = true` even if `W = false`. -/
def legalizePermsAndMode_64_buggy_pr43 (p : ArchPerms) (m : PointerMode) : ArchPerms × PointerMode :=
  let (p', m') := legalizePermsAndMode_64 p m; ({ p' with SL := p.SL && p'.C }, m')

theorem buggy_legalizePermsAndMode_sl_caught :
    ¬ (∀ (p : ArchPerms) (m : PointerMode),
        let r := legalizePermsAndMode_64_buggy_pr43 p m; r.1.SL = true → r.1.C = true ∧ r.1.W = true) := by
  intro hspec
  exact absurd (hspec { R := true, W := false, C := true, X := false, LM := false, SL := true, LG := false, ASR := false }
    .IntPtrMode (by decide)).2 (by decide)

/-! ### 2. Non-Vacuity Witnesses (Unprivileged & Full-ISA 386-Instruction Monotonicity) -/

private def rootCapBits : BitVec 128 :=
  capToMetadataBits root_cap +++ root_cap.address

private def mkWitnessMem : Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => ∅
  | k + 1 => (mkWitnessMem k).insert (0x80000000 + k) (rootCapBits.extractLsb' (8 * k) 8)

private def witnessRamMem : Std.ExtHashMap Nat (BitVec 8) := mkWitnessMem 16

private theorem mkWitnessMem_byte (k i : Nat) (hi : i < k) :
    (mkWitnessMem k)[0x80000000 + i]? = some (rootCapBits.extractLsb' (8 * i) 8) := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold mkWitnessMem
    by_cases h : i = k
    · subst h; exact Std.ExtHashMap.getElem?_insert_self
    · rw [Std.ExtHashMap.getElem?_insert]
      have hne : (0x80000000 + k == 0x80000000 + i) = false := beq_false_of_ne (by omega)
      simp [hne, ih (by omega)]

private theorem mkWitnessMem_none_outside (k a : Nat)
    (hout : a < 0x80000000 ∨ 0x80000000 + k ≤ a) :
    (mkWitnessMem k)[a]? = none := by
  induction k with
  | zero => simp [mkWitnessMem]
  | succ k ih =>
    unfold mkWitnessMem
    rw [Std.ExtHashMap.getElem?_insert]
    have hne : (0x80000000 + k == a) = false := beq_false_of_ne (by omega)
    simp [hne, ih (by omega)]

private def witnessInitState : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    (((∅ : Std.ExtDHashMap Register RegisterType).insert Register.PCC root_cap).insert
      Register.x1 root_cap).insert Register.x2 (sentryAt 0x1000#64)
  { (default : State) with regs := regs, mem := witnessRamMem }

/-- **Non-Vacuity Witness (`NoMalformedTag` / `CapMonotonicity` with RAM)**:
    Exhibits a concrete authority set `Auth`, a concrete initial state with tagged
    registers + populated 16-byte capability RAM at `0x80000000`, `hsentry`, and a
    succeeding `execSystemTrace` `YADDI` trace through Sail's top-level `execute`. -/
theorem headline_theorems_non_vacuous :
    let Auth : AuthoritySet := derivableFrom (fun c => c = root_cap)
    let s0 : State := witnessInitState
    FullWellFormed s0 ∧
    FullUnprivInv Auth s0 s0 ∧
    (∀ c, Auth.holds c → Auth.holds (unsealCap c)) ∧
    ((PreSail.readBytes 16 (0x80000000#64).toNat : SailM (BitVec 128 × Option Bool)).run s0 =
      .ok (rootCapBits, none) s0 ∧ bitsToCap true rootCapBits = root_cap) ∧
    (∃ s', (execSystemTrace [.exec_instr (.Make_instruction_Y (.YADDI (regidx.Regidx 3#5, regidx.Regidx 1#5, 16#12)))]).run s0 = .ok () s' ∧
      s'.regs.get? Register.x3 = some { root_cap with address := 16#64 }) := by
  intro Auth s0
  have hwf_root : capWellFormed root_cap := fun _ => by decide
  have hcb_root : capBounds root_cap = some (0, 2 ^ 64) := rfl
  have hroot_in_auth : Auth.holds root_cap :=
    Or.inr ⟨root_cap, rfl, capLeq_refl_of_bounds hwf_root (fun _ => ⟨0, 2 ^ 64, hcb_root⟩)⟩
  obtain ⟨p_root, hp_root, _⟩ := capPackedPerms_some_of_wf hwf_root rfl
  have hsentry_in_auth : Auth.holds (sentryAt 0x1000#64) := by
    refine Or.inr ⟨root_cap, rfl, fun _ => ?_⟩
    refine ⟨rfl, capWellFormed_sentryAt 0x1000#64, hwf_root,
            ⟨0, 2 ^ 64, 0, 2 ^ 64, rfl, hcb_root, Nat.le_refl _, Nat.le_refl _⟩,
            ⟨packPerms p_root root_cap.g root_cap.sd_perms,
             packPerms p_root root_cap.g root_cap.sd_perms,
             by rw [← hp_root]; rfl, hp_root, permsLeq_refl _⟩,
            Nat.le_refl _, fun hs => by cases hs⟩
  have hrb_root : (PreSail.readBytes 16 (0x80000000#64).toNat : SailM (BitVec 128 × Option Bool)).run s0 =
      .ok (rootCapBits, none) s0 :=
    readBytes_of_mem_bytes (by omega) 0x80000000 rootCapBits s0 (fun i => mkWitnessMem_byte 16 i.val i.isLt)
  have hdec_root : bitsToCap true rootCapBits = root_cap := rfl
  have hram_root : ∀ (P : Capability → Prop), P root_cap → RamCapsPred P s0 := by
    intro P hP addr v o halign _ hrb
    by_cases haddr : addr = 0x80000000#64
    · subst haddr
      rw [hrb_root] at hrb
      cases hrb
      rw [hdec_root]; exact hP
    · have hmod : addr.toNat % 16 = 0 := by
        have h1 := congrArg BitVec.toNat halign
        simpa [Sail.BitVec.extractLsb, BitVec.extractLsb'] using h1
      have hne_nat : addr.toNat ≠ 0x80000000 := fun heq => haddr (BitVec.eq_of_toNat_eq heq)
      have hout : addr.toNat < 0x80000000 ∨ 0x80000000 + 16 ≤ addr.toNat := by omega
      have hnone : s0.mem[addr.toNat]? = none := mkWitnessMem_none_outside 16 addr.toNat hout
      change (do
        let b ← PreSail.readByte addr.toNat
        let (bytes, bool) ← PreSail.readBytes 15 (addr.toNat + 1)
        have h : 8 * 15 + 8 = 8 * 16 := by omega
        pure (h ▸ bytes.append b, bool)).run s0 = _ at hrb
      sail_step hrb => b, s1, hb
      unfold PreSail.readByte at hb
      have hget : (get : SailM State).run s0 = .ok s0 s0 := rfl
      rw [esm_bind_ok hget, Std.ExtHashMap.get?_eq_getElem?, hnone] at hb
      simp [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hb
  have hbdd : StateBoundedBy Auth s0 := fun r v hget => by
    unfold s0 witnessInitState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.x2 = r := eq_of_beq h; subst hr; cases hget; exact hsentry_in_auth
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.x1 = r := eq_of_beq h; subst hr; cases hget; exact hroot_in_auth
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget
          exact ⟨hroot_in_auth, fun _ => rfl⟩
        · simp at hget
  have hcan : StateCanonical s0 := fun r v hget => by
    unfold s0 witnessInitState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.x2 = r := eq_of_beq h; subst hr; cases hget; exact capCanonical_root_cap
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.x1 = r := eq_of_beq h; subst hr; cases hget; exact capCanonical_root_cap
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget; exact capCanonical_root_cap
        · simp at hget
  have hsentry_closed : ∀ c, Auth.holds c → Auth.holds (unsealCap c) := by
    intro c hc
    rcases hc with h0 | ⟨src, rfl, hle⟩
    · exact Or.inl h0
    · by_cases ht : c.tag = true
      · obtain ⟨_, hwf_c, _, hb, hp, hg, _⟩ := hle ht
        refine Or.inr ⟨root_cap, rfl, fun _ =>
          ⟨rfl, capWellFormed_unsealCap hwf_c, hwf_root, hb, hp, hg, fun hs => by cases hs⟩⟩
      · exact Or.inl (Bool.eq_false_iff.mpr ht)
  refine ⟨⟨hbdd.toWellFormed, hram_root capWellFormed hwf_root⟩,
          ⟨⟨hbdd, hcan, fun _ _ => rfl⟩, hram_root Auth.holds hroot_in_auth⟩,
          hsentry_closed,
          ⟨hrb_root, hdec_root⟩, ?_⟩
  let s1 : State := { s0 with regs := s0.regs.insert Register.x3 { root_cap with address := 16#64 } }
  refine ⟨s1, ?_, regs_get_insert_self _ _ _⟩
  have hx1 : s0.regs.get? Register.x1 = some root_cap := by
    unfold s0 witnessInitState; simp [Std.ExtDHashMap.get?_insert]
  unfold execSystemTrace execCheriSystemOp
  dsimp only [execute]
  unfold execute_YADDI
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
  rw [rY_bits_x1_eval hx1]; dsimp only
  have hinc : (incCapAddrChecked root_cap (sign_extend (m := 64) 16#12)) s0 =
      .ok { root_cap with address := 16#64 } s0 :=
    (pureSail_incCapAddrChecked root_cap (sign_extend (m := 64) 16#12)).transfer (s := default) rfl s0
  rw [hinc]; dsimp only
  rfl

private def fullIsaWitnessState : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    (((((∅ : Std.ExtDHashMap Register RegisterType).insert Register.PCC nonAsrCap).insert
      Register.nextPCC nonAsrCap).insert
      Register.x1 nonAsrCap).insert
      Register.debug_mode_active false).insert
      Register.true_cur_privilege Privilege.User
  { (default : State) with regs := regs, mem := ∅ }

private theorem packPerms_bit16_eq_asr (p : ArchPerms) (g : BitVec 1) (sd : BitVec 4) :
    (packPerms p g sd).getLsbD 16 = p.ASR := by
  cases p with
  | mk r w c x lm sl lg asr =>
    cases asr <;> (
      unfold packPerms
      simp only [_update_BitPerms_G, _update_BitPerms_LG, _update_BitPerms_SL,
        _update_BitPerms_LM, _update_BitPerms_C, _update_BitPerms_W, _update_BitPerms_R,
        _update_BitPerms_X, _update_BitPerms_ASR, _update_BitPerms_SDP,
        _update_BitPerms_reserved_1_0, _update_BitPerms_reserved_1_1, Mk_BitPerms,
        Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', bool_bits_forwards,
        zeros, ones]
      bv_decide)

/-- **Non-Vacuity Witness (Full-ISA 386-Instruction Monotonicity)**:
    Exhibits a concrete non-ASR authority set `Auth` and U-mode initial state
    satisfying ALL preconditions of `execute_all_monotonicity`,
    `execute_all_user_step_monotonicity`, and `execute_all_trace_monotonicity`,
    together with succeeding top-level `execute` runs of both RV64I `ADDI` and
    CHERI `YADDI`. -/
theorem full_isa_monotonicity_non_vacuous :
    let Auth : AuthoritySet := derivableFrom (fun c => c = nonAsrCap)
    let s0 : State := fullIsaWitnessState
    let addiInstr : instruction := .Make_instruction_I (.ITYPE (42#12, zreg, regidx.Regidx 4#5, .ADDI))
    let yaddiInstr : instruction := .Make_instruction_Y (.YADDI (regidx.Regidx 3#5, regidx.Regidx 1#5, 16#12))
    FullWellFormed s0 ∧
    FullUnprivInv Auth s0 s0 ∧
    AuthHasNoASR Auth ∧
    PccTagged s0 ∧
    UserMode s0 ∧
    TidcReadableBounded Auth s0 ∧
    (∀ c, Auth.holds c → Auth.holds (unsealCap c)) ∧
    (∃ s1, (execute addiInstr).run s0 = .ok RETIRE_SUCCESS s1 ∧
      s1.regs.get? Register.x4 = some { null_cap with address := 42#64 }) ∧
    (∃ s2, (execute yaddiInstr).run s0 = .ok RETIRE_SUCCESS s2 ∧
      s2.regs.get? Register.x3 = some { nonAsrCap with address := 16#64 }) := by
  intro Auth s0 addiInstr yaddiInstr
  have hwf_na : capWellFormed nonAsrCap := fun _ => by decide
  have hcan_na : CapCanonical nonAsrCap := capCanonical_root_cap
  have hcb_na : capBounds nonAsrCap = some (0, 2 ^ 64) := rfl
  have hna_in_auth : Auth.holds nonAsrCap :=
    Or.inr ⟨nonAsrCap, rfl, capLeq_refl_of_bounds hwf_na (fun _ => ⟨0, 2 ^ 64, hcb_na⟩)⟩
  have hram_empty : ∀ (P : Capability → Prop), RamCapsPred P s0 := by
    intro P addr v o _ _ hrb
    change (do
      let b ← PreSail.readByte addr.toNat
      let (bytes, bool) ← PreSail.readBytes 15 (addr.toNat + 1)
      have h : 8 * 15 + 8 = 8 * 16 := by omega
      pure (h ▸ bytes.append b, bool)).run s0 = _ at hrb
    sail_step hrb => b, s1, hb
    unfold PreSail.readByte at hb
    have hget : (get : SailM State).run s0 = .ok s0 s0 := rfl
    rw [esm_bind_ok hget, Std.ExtHashMap.get?_eq_getElem?] at hb
    simp [s0, fullIsaWitnessState, throw, throwThe, MonadExceptOf.throw, EStateM.run] at hb
    cases hb
  have hbdd : StateBoundedBy Auth s0 := fun r v hget => by
    unfold s0 fullIsaWitnessState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.true_cur_privilege = r := eq_of_beq h; subst hr; cases hget; trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.debug_mode_active = r := eq_of_beq h; subst hr; cases hget; trivial
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr : Register.x1 = r := eq_of_beq h; subst hr; cases hget; exact hna_in_auth
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have hr : Register.nextPCC = r := eq_of_beq h; subst hr; cases hget; exact hna_in_auth
          · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
            · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget
              exact ⟨hna_in_auth, fun _ => rfl⟩
            · simp at hget
  have hcan : StateCanonical s0 := fun r v hget => by
    unfold s0 fullIsaWitnessState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.true_cur_privilege = r := eq_of_beq h; subst hr; cases hget; trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.debug_mode_active = r := eq_of_beq h; subst hr; cases hget; trivial
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr : Register.x1 = r := eq_of_beq h; subst hr; cases hget; exact hcan_na
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have hr : Register.nextPCC = r := eq_of_beq h; subst hr; cases hget; exact hcan_na
          · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
            · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget; exact hcan_na
            · simp at hget
  have hno_asr : AuthHasNoASR Auth := by
    intro c hc htag s b s' hrun
    rcases hc with h0 | ⟨src, rfl, hle⟩
    · rw [h0] at htag; cases htag
    · obtain ⟨_, hwf_c, _, _, ⟨p1, p2, hp1, hp2, hple⟩, _, _⟩ := hle htag
      obtain ⟨p, hpp, hget_p⟩ := capPackedPerms_some_of_wf hwf_c htag
      rw [hpp] at hp1; cases hp1
      have hleg_def : (getArchPermsLegalized c).run default = .ok p default := by
        unfold getArchPermsLegalized
        rw [esm_bind_ok hget_p]; rfl
      have hcan_def : (canASR c).run default = .ok p.ASR default := by
        unfold canASR
        rw [esm_bind_ok hleg_def]; rfl
      have htr := (pureSail_canASR c).transfer hcan_def s
      rw [htr] at hrun; cases hrun
      have hp2_val : p2 = match capPackedPerms nonAsrCap with | some x => x | none => 0#64 := by
        rw [hp2]
      have hbit2 : p2.getLsbD 16 = false := by rw [hp2_val]; decide
      have hbit1 := congrArg (fun x => x.getLsbD 16) hple
      simp only [BitVec.getLsbD_and, hbit2, Bool.and_false] at hbit1
      rw [packPerms_bit16_eq_asr] at hbit1
      exact hbit1.symm
  have hpcc_tag : PccTagged s0 := by
    intro c hc
    have hget : s0.regs.get? Register.PCC = some nonAsrCap := by
      unfold s0 fullIsaWitnessState; simp [Std.ExtDHashMap.get?_insert]
    rw [hget] at hc; cases hc; rfl
  have huser : UserMode s0 := by
    refine ⟨?_, ?_⟩ <;> (unfold s0 fullIsaWitnessState; simp [Std.ExtDHashMap.get?_insert])
  have htidc : TidcReadableBounded Auth s0 := by
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;> (
      unfold s0 fullIsaWitnessState at hc; simp [Std.ExtDHashMap.get?_insert] at hc)
  have hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c) := by
    intro c hc
    rcases hc with h0 | ⟨src, rfl, hle⟩
    · exact Or.inl h0
    · by_cases ht : c.tag = true
      · obtain ⟨_, hwf_c, _, hb, hp, hg, _⟩ := hle ht
        refine Or.inr ⟨nonAsrCap, rfl, fun _ =>
          ⟨rfl, capWellFormed_unsealCap hwf_c, hwf_na, hb, hp, hg, fun hs => by cases hs⟩⟩
      · exact Or.inl (Bool.eq_false_iff.mpr ht)
  refine ⟨⟨hbdd.toWellFormed, hram_empty capWellFormed⟩,
          ⟨⟨hbdd, hcan, fun _ _ => rfl⟩, hram_empty Auth.holds⟩,
          hno_asr, hpcc_tag, huser, htidc, hsentry, ?_, ?_⟩
  · let s1 : State := { s0 with regs := s0.regs.insert Register.x4 { null_cap with address := 42#64 } }
    refine ⟨s1, ?_, regs_get_insert_self _ _ _⟩
    dsimp only [addiInstr, execute, execute_ITYPE, zreg, rX_bits, wX_bits, wX]
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rfl
  · let s2 : State := { s0 with regs := s0.regs.insert Register.x3 { nonAsrCap with address := 16#64 } }
    refine ⟨s2, ?_, regs_get_insert_self _ _ _⟩
    have hx1 : s0.regs.get? Register.x1 = some nonAsrCap := by
      unfold s0 fullIsaWitnessState; simp [Std.ExtDHashMap.get?_insert]
    dsimp only [yaddiInstr, execute]
    unfold execute_YADDI
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rw [rY_bits_x1_eval hx1]; dsimp only
    have hinc : (incCapAddrChecked nonAsrCap (sign_extend (m := 64) 16#12)) s0 =
        .ok { nonAsrCap with address := 16#64 } s0 :=
      (pureSail_incCapAddrChecked nonAsrCap (sign_extend (m := 64) 16#12)).transfer (s := default) rfl s0
    rw [hinc]; dsimp only
    rfl

end CheriProofs.Tests.CapMonotonicity
