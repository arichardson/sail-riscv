/-
  CheriProofs.SealedCaps
  ======================
  Formal verification of CHERI sealed-capability immutability and unsealing
  discipline directly over Sail's top-level `execute` (all 386 instructions) and
  `try_step` (interrupts, fetch, decode, execute, traps, and `tick_pc`), with
  ZERO `hUnsealClosed` unseal-closure assumption:

    1. Modification or unsealing of a tagged sealed capability is impossible
       EXCEPT:
       - `JALR` (`JALR_capmode`, `C_JALR_capmode`, `C_JR_capmode`) and `xRET`
         (`MRET`, `SRET`) can install an unsealed version into `nextPCC` (and
         `PCC` via `tick_pc`), never into any GPR, CSR, or RAM slot.
       - When `Zylg` is enabled (`sys_cheri_zylg = true`), the `G` bit can be
         cleared (`1#1 → 0#1`) ONLY by `YPERMC` and capability loads/AMOs
         (`LoadCapImm`, `C_LY`, `C_LYSP`, `LoadResCap`, `AMOSwapCap`), leaving
         all other fields bit-for-bit identical.
    2. When `Zylg` is disabled (`sys_cheri_zylg = false`), tagged sealed
       capabilities are completely bit-for-bit immutable across all 381
       non-jump instructions (including `YPERMC` and all loads/AMOs), and only
       jumping (`JALR`/`xRET`) can unseal into `nextPCC`/`PCC`.
    3. Re-derivation via `YUNSEALS`, `YBLD`, or any unsealed superset capability
       is permitted via downward-closed authority sets (`AuthoritySet` /
       `StrictAuthoritySet`), and explicit no-superset corollaries state the
       direct immutability guarantee when no unsealed superset is reachable.

  Because `FullCapStateInv (strictAuth.toAuthoritySet hz)` is definitionally equal to
  `FullStrictCapInv strictAuth` whenever `hz : sys_cheri_zylg = false`, all no-Zylg
  theorems are direct instantiations of the general theorems with zero proof
  duplication.
-/

import CheriProofs.StepAndDecode

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open NonCapAuto

/-! ### 1. Instruction Classification & Sealed-Capability Invariants -/

/-- The 5 instructions allowed to unseal a tagged sealed capability (and only
    into `nextPCC`, propagated to `PCC` by `tick_pc`). -/
def isSentryUnsealInstr : instruction → Bool
  | .Make_instruction_J (.JALR_capmode _) => true
  | .Make_instruction_C (.C_JALR_capmode _) => true
  | .Make_instruction_C (.C_JR_capmode _) => true
  | .Make_instruction_M (.MRET _) => true
  | .Make_instruction_S (.SRET _) => true
  | _ => false

/-- The 6 instructions allowed to clear `G` (`1#1 → 0#1`) on a tagged sealed
    capability when `sys_cheri_zylg = true`. -/
def isZylgSealedGModifyInstr : instruction → Bool
  | .Make_instruction_Y (.YPERMC _) => true
  | .Make_instruction_L (.LoadCapImm _) => true
  | .Make_instruction_C (.C_LY _) => true
  | .Make_instruction_C (.C_LYSP _) => true
  | .Make_instruction_L (.LoadResCap _) => true
  | .Make_instruction_A (.AMOSwapCap _) => true
  | _ => false

/-- A capability produced by unsealing a tagged sealed capability `c_s ∈ P`
    and applying `convertInvalidAddrBits` (as performed by `set_next_pcc`).
    When `c_s.address` is valid, `convertInvalidAddrBits c_s.address = c_s.address`,
    so this reduces to `c = unsealCap c_s`. -/
def UnsealedSentryTarget (P : Capability → Prop) (c : Capability) : Prop :=
  ∃ c_s, P c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧
    c = { unsealCap c_s with address := convertInvalidAddrBits c_s.address }

/-- Full-machine capability state invariant under a `StrictAuthoritySet`
    (sealed capabilities are completely bit-for-bit immutable). -/
abbrev FullStrictCapInv (strictAuth : StrictAuthoritySet) (s : State) : Prop :=
  MachineCapStateInv strictAuth.holds s

theorem fullStrictCapInv_eq_fullCapStateInv_of_no_zylg (hz : sys_cheri_zylg = false)
    (strictAuth : StrictAuthoritySet) :
    FullStrictCapInv strictAuth = FullCapStateInv (strictAuth.toAuthoritySet hz) := rfl

/-- Every register except `nextPCC` (all 31 GPRs, all 10 YLEN CSRs, `PCC`) and
    every tagged 16-byte RAM slot satisfies `P`, all registers are canonical,
    and `nextPCC` satisfies `P c ∨ UnsealedSentryTarget P c`. -/
structure FullCapStateInvOrNextPccSentry (P : Capability → Prop) (s : State) : Prop where
  regsBounded : ∀ r v, r ≠ Register.nextPCC → s.regs.get? r = some v → RegCapProp P P r v
  nextPccBounded : ∀ c, s.regs.get? Register.nextPCC = some c → P c ∨ UnsealedSentryTarget P c
  canonical : StateCanonical s
  ramBounded : RamCapsPredOn (fun _ => True) P s
  validTvec : ValidTvec s
  pcPccCoupled : PcPccCoupled s
  pccUnsealed : PccUnsealed s

/-- Every register except `PCC` and `nextPCC` (all 31 GPRs, all 10 YLEN CSRs)
    and every tagged 16-byte RAM slot satisfies `P`, all registers are canonical,
    and both `nextPCC` and `PCC` satisfy `P c ∨ UnsealedSentryTarget P c`
    (both `set_next_pcc` and `set_next_pc` apply `convertInvalidAddrBits`). -/
structure FullCapStateInvOrPccSentry (P : Capability → Prop) (s : State) : Prop where
  regsBounded : ∀ r v, r ≠ Register.PCC → r ≠ Register.nextPCC → s.regs.get? r = some v → RegCapProp P P r v
  nextPccBounded : ∀ c, s.regs.get? Register.nextPCC = some c → P c ∨ UnsealedSentryTarget P c
  pccBounded : ∀ c, s.regs.get? Register.PCC = some c → P c ∨ UnsealedSentryTarget P c
  canonical : StateCanonical s
  ramBounded : RamCapsPredOn (fun _ => True) P s
  validTvec : ValidTvec s
  pcPccCoupled : PcPccCoupled s
  pccUnsealed : PccUnsealed s

theorem MachineCapStateInv.toOrNextPccSentry {P : Capability → Prop} {s : State}
    (h : MachineCapStateInv P s) : FullCapStateInvOrNextPccSentry P s :=
  ⟨fun r v _ hg => h.regsBounded r v hg, fun c hg => Or.inl (h.regsBounded Register.nextPCC c hg),
   h.canonical, h.ramBounded, h.validTvec, h.pcPccCoupled, h.pccUnsealed⟩

theorem FullStrictCapInv.toOrNextPccSentry {strictAuth : StrictAuthoritySet} {s : State}
    (h : FullStrictCapInv strictAuth s) : FullCapStateInvOrNextPccSentry strictAuth.holds s :=
  MachineCapStateInv.toOrNextPccSentry h

theorem FullCapStateInv.toOrNextPccSentry {Auth : AuthoritySet} {s : State}
    (h : FullCapStateInv Auth s) : FullCapStateInvOrNextPccSentry Auth.holds s :=
  MachineCapStateInv.toOrNextPccSentry h

theorem FullCapStateInvOrNextPccSentry.toOrPccSentry {P : Capability → Prop} {s : State}
    (h : FullCapStateInvOrNextPccSentry P s) : FullCapStateInvOrPccSentry P s :=
  ⟨fun r v _ hNeNextPcc hg => h.regsBounded r v hNeNextPcc hg, h.nextPccBounded,
   fun c hg => Or.inl (h.regsBounded Register.PCC c (by decide) hg),
   h.canonical, h.ramBounded, h.validTvec, h.pcPccCoupled, h.pccUnsealed⟩

theorem FullStrictCapInv.toAllCapsStrictBoundedCanon {strictAuth : StrictAuthoritySet} {s : State}
    (h : FullStrictCapInv strictAuth s) : AllCapsStrictBoundedCanon strictAuth s :=
  h.toRegCanon

/-- Internal coupling predicate: tracks `nextPC = convertInvalidAddrBits c_s.address`
    when `nextPCC` holds an unsealed sentry target, so `tick_pc` preserves the
    `UnsealedSentryTarget` shape in `PCC`. -/
private structure NextPccSentryCoupled (P : Capability → Prop) (s : State) : Prop where
  inv : FullCapStateInvOrNextPccSentry P s
  coupled : ∀ npcc npc,
    s.regs.get? Register.nextPCC = some npcc →
    s.regs.get? Register.nextPC = some npc →
    P npcc ∨ ∃ c_s, P c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧
      npcc = { unsealCap c_s with address := convertInvalidAddrBits c_s.address } ∧
      npc = convertInvalidAddrBits c_s.address

private theorem fullCapStateInv_to_coupled {Auth : AuthoritySet} {s : State}
    (h : FullCapStateInv Auth s) : NextPccSentryCoupled Auth.holds s :=
  ⟨h.toOrNextPccSentry, fun npcc _ hnpcc _ => Or.inl (h.regsBounded Register.nextPCC npcc hnpcc)⟩

private theorem fullStrictCapInv_to_coupled {strictAuth : StrictAuthoritySet} {s : State}
    (h : FullStrictCapInv strictAuth s) : NextPccSentryCoupled strictAuth.holds s :=
  ⟨h.toOrNextPccSentry, fun npcc _ hnpcc _ => Or.inl (h.regsBounded Register.nextPCC npcc hnpcc)⟩

/-- Helper: `convertInvalidAddrCap (unsealCap c_s)` either clears the tag
    (yielding a capability in `P`) or returns
    `{ unsealCap c_s with address := convertInvalidAddrBits c_s.address }`. -/
private theorem convertInvalidAddrCap_unseal_spec {P : Capability → Prop}
    (huntag : ∀ c, c.tag = false → P c)
    {c_s c' : Capability} (hs : P c_s) (hcan : CapCanonical c_s)
    (ht : c_s.tag = true) (hseal : c_s.sealed = true)
    {s s' : State}
    (hconv : (convertInvalidAddrCap (unsealCap c_s)).run s = .ok c' s') :
    s' = s ∧ CapCanonical c' ∧
    (P c' ∨ c' = { unsealCap c_s with address := convertInvalidAddrBits c_s.address }) := by
  obtain ⟨hss, ⟨_, _, _, _, _, hcan_imp, _⟩, _⟩ :=
    pureSail_convertInvalidAddrCap (unsealCap c_s) s c' s' hconv
  refine ⟨hss, hcan_imp hcan, ?_⟩
  by_cases ht' : c'.tag = true
  · right
    unfold convertInvalidAddrCap at hconv
    dsimp only at hconv
    simp only [sys_cheri_accurate_tag_clearing, Bool.false_and, Bool.or_false,
               _root_.andM, pure_bind, toBool] at hconv
    sail_step hconv => inf, si, hinf
    obtain ⟨hc', _⟩ := pure_ok_iff.mp hconv
    rw [← hc'] at ht' ⊢
    obtain ⟨_, hret⟩ := clearTagIf_tag_eq_true ht'
    cases c_s
    simp only [unsealCap, clearTagIf, Functions.not] at hret ⊢
    have hinf_t : inf = true := by cases inf <;> simp at hret ⊢
    simp [hinf_t]
  · exact Or.inl (huntag c' (Bool.eq_false_iff.mpr ht'))

/-! ### 2. Strict `FullStrictCapInv` Infrastructure (Delegated to `MachineCapStateInv`) -/

theorem NonCapStep.preserves_fullStrictCapInv {strictAuth : StrictAuthoritySet} {s s' : State}
    (hstep : NonCapStep s s') (hinv : FullStrictCapInv strictAuth s) :
    FullStrictCapInv strictAuth s' :=
  hstep.preserves_machineCapStateInv strictAuth.untagged hinv

theorem NonCapRel.toPreservesFullStrictCapState {α : Type} {m : SailM α}
    (h : NonCapRel m) (strictAuth : StrictAuthoritySet) : PreservesInv (FullStrictCapInv strictAuth) m :=
  h.toPreservesMachineCapState strictAuth.untagged

theorem fullStrictCapInv_writeReg_nonTvec_nonPcPcc (strictAuth : StrictAuthoritySet) (htag : TagRamContract)
    (r : Register)
    (hnt_m : r ≠ Register.mtvec_y) (hnt_s : r ≠ Register.stvec_y)
    (hnpc : r ≠ Register.PC) (hnpcc : r ≠ Register.PCC)
    (v : RegisterType r)
    (hb : AllCapRegStrictBounded strictAuth r v)
    (hc : RegCapProp CapCanonical CapCanonical r v) :
    PreservesInv (FullStrictCapInv strictAuth) (writeReg r v) :=
  machineCapStateInv_writeReg_nonTvec_nonPcPcc htag r hnt_m hnt_s hnpc hnpcc v hb hc

/-- Unconstrained closed-loop `UnprivCapInv` instance for `FullStrictCapInv strictAuth`. -/
def UnprivCapInv.fullStrictCap (strictAuth : StrictAuthoritySet) (htag : TagRamContract) : UnprivCapInv :=
  UnprivCapInv.machineCap strictAuth.toCapPredicateSpec htag

/-- Closed-loop `UnprivMemInv` instance for `FullStrictCapInv strictAuth`. -/
theorem UnprivMemInv.fullStrictCap (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns) :
    UnprivMemInv (UnprivCapInv.fullStrictCap strictAuth htag) :=
  UnprivMemInv.machineCap strictAuth.toCapPredicateSpec htag hplat

theorem doCSR_fullStrictCap (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool) :
    PreservesInv (FullStrictCapInv strictAuth) (doCSR csr rs1 rd op isW isImm) :=
  doCSR_machineCap strictAuth.toCapPredicateSpec htag hplat csr rs1 rd op isW isImm

theorem execute_CSRReg_fullStrictCap (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) :
    PreservesInv (FullStrictCapInv strictAuth) (execute_CSRReg csr rs1 rd op) :=
  doCSR_fullStrictCap strictAuth htag hplat csr rs1 rd op _ false

theorem execute_CSRImm_fullStrictCap (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (imm : BitVec 5) (rd : regidx) (op : csrop) :
    PreservesInv (FullStrictCapInv strictAuth) (execute_CSRImm csr imm rd op) :=
  doCSR_fullStrictCap strictAuth htag hplat csr (.Regidx imm) rd op _ true

/-! ### 3. The 5 Sentry-Unsealing Instructions (`JALR*`, `MRET`, `SRET`) -/

private theorem bitvec_update_bit0_of_false (x : BitVec 64) (hx : x[0] = false) :
    BitVec.update x 0 0#1 = x := by
  simp only [BitVec.update, Sail.BitVec.updateSubrange']; bv_decide

private theorem execute_JALR_capmode_coupled {P : Capability → Prop}
    (htag : TagRamContract)
    (huntag : ∀ c, c.tag = false → P c)
    (hwf_of : ∀ c, P c → capWellFormed c)
    (hb_of : ∀ c, P c → c.tag = true → ∃ b t, capBounds c = some (b, t))
    (hdown_strict : ∀ c1 c2, P c2 → capLeqStrict c1 c2 → P c1)
    (imm : BitVec 12) (rs1 rd : regidx) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : MachineCapStateInv P s)
    (hrun : (execute_JALR_capmode imm rs1 rd).run s = .ok res s') :
    (res ≠ RETIRE_SUCCESS → MachineCapStateInv P s') ∧
    NextPccSentryCoupled P s' := by
  have hfull_of : ∀ sa : State,
      MachineCapStateInv P sa →
      NextPccSentryCoupled P sa :=
    fun sa hsa => ⟨⟨fun r v _ hg => hsa.regsBounded r v hg, fun c hg => Or.inl (hsa.regsBounded Register.nextPCC c hg),
      hsa.canonical, hsa.ramBounded, hsa.validTvec, hsa.pcPccCoupled, hsa.pccUnsealed⟩,
      fun npcc _ hnpcc _ => Or.inl (hsa.regsBounded Register.nextPCC npcc hnpcc)⟩
  have hwr_nonTvec : ∀ (sa : State) (r : Register) (v : RegisterType r)
      (_ : r ≠ Register.mtvec_y) (_ : r ≠ Register.stvec_y)
      (_ : r ≠ Register.PC) (_ : r ≠ Register.PCC)
      (_ : RegCapProp P P r v) (_ : RegCapProp CapCanonical CapCanonical r v),
      MachineCapStateInv P sa →
      MachineCapStateInv P { sa with regs := sa.regs.insert r v } := by
    intro sa r v hnm hns hnpc hnpcc hvp hvc hs
    refine ⟨(writeReg_regPred (RegCapProp P P) r v hvp sa () _ hs.regsBounded rfl).1,
            (writeReg_regPred (RegCapProp CapCanonical CapCanonical) r v hvc sa () _ hs.canonical rfl).1,
            ramCapsPredOn_of_regs_update htag sa _ hs.ramBounded,
            ⟨fun c hg => hs.validTvec.mtvec c (by simpa [Std.ExtDHashMap.get?_insert, beq_false_of_ne hnm] using hg),
             fun c hg => hs.validTvec.stvec c (by simpa [Std.ExtDHashMap.get?_insert, beq_false_of_ne hns] using hg)⟩,
            fun pc pcc h1 h2 => hs.pcPccCoupled pc pcc
              (by simpa [Std.ExtDHashMap.get?_insert, beq_false_of_ne hnpc] using h1)
              (by simpa [Std.ExtDHashMap.get?_insert, beq_false_of_ne hnpcc] using h2),
            fun pcc hg => hs.pccUnsealed pcc (by simpa [Std.ExtDHashMap.get?_insert, beq_false_of_ne hnpcc] using hg)⟩
  unfold execute_JALR_capmode at hrun
  sail_step hrun => rs1_cap, s1, hrs1
  have ⟨hs1, hrs1_p, hrs1_can⟩ : s1 = s ∧ P rs1_cap ∧ CapCanonical rs1_cap := by
    cases rs1; unfold rY_bits rY rX_full at hrs1; dsimp only at hrs1; split at hrs1
    · obtain ⟨rfl, hs1⟩ := pure_ok_iff.mp hrs1
      exact ⟨hs1.symm, huntag zero_reg rfl, capCanonical_null_cap⟩
    all_goals
      obtain ⟨hg, hs1⟩ := readReg_ok_elim hrs1
      exact ⟨hs1, hinv.regsBounded _ _ hg, hinv.canonical _ _ hg⟩
  rw [hs1] at hrun
  dsimp only at hrun
  sail_step hrun => misalign, s2, hmis
  have hs2 : s2 = s :=
    (StateEq.andM (StateEq.pure _) (StateEq.bind (stateEq_currentlyEnabled .Ext_Zca) fun _ => StateEq.pure _))
      s misalign s2 hmis
  rw [hs2] at hrun
  cases misalign with
  | true =>
    obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
    rw [← hs']; exact ⟨fun _ => hinv, hfull_of s hinv⟩
  | false =>
    sail_step hrun => pcc, s3, hpcc
    obtain ⟨hg_pcc, hs3⟩ := readReg_ok_elim hpcc; rw [hs3] at hrun
    have hpcc_p : P pcc := hinv.regsBounded Register.PCC pcc hg_pcc
    have hpcc_can : CapCanonical pcc := hinv.canonical Register.PCC pcc hg_pcc
    have hpcc_uns : PccNotSealed pcc := hinv.pccUnsealed pcc hg_pcc
    sail_step hrun => npc, s4, hnpc
    rw [(readReg_ok_elim hnpc).2] at hrun
    sail_step hrun => pair, s5, hpair
    obtain ⟨hs5, ⟨hlink_eq, hrep⟩, _⟩ := pureSail_setCapAddr pcc npc s pair s5 hpair
    rw [hs5] at hrun
    rcases pair with ⟨success, linkCap⟩; dsimp only at hlink_eq hrep hrun
    sail_step hrun => _, s6, h6; rw [(sail_assert_ok_elim h6).2] at hrun
    have hsucc := (sail_assert_ok_elim h6).1
    sail_step hrun => _, s7, h7; rw [(sail_assert_ok_elim h7).2] at hrun
    have hlink_p : P (sealCap linkCap) := by
      refine hdown_strict _ pcc hpcc_p ?_
      have hwf_pcc := hwf_of pcc hpcc_p
      refine ⟨fun ht' => ?_, fun ht' hs => by
        have ht_pcc : pcc.tag = true := by
          have ht_l : linkCap.tag = true := by simpa [sealCap] using ht'
          rw [hlink_eq] at ht_l; exact ht_l
        rw [hpcc_uns ht_pcc] at hs; cases hs⟩
      have ht_l : linkCap.tag = true := by simpa [sealCap] using ht'
      obtain ⟨b, t, hb1, hb2, hm1, hm2⟩ := hrep hsucc
      have ht_pcc : pcc.tag = true := by rw [hlink_eq] at ht_l; exact ht_l
      obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf_pcc ht_pcc
      exact ⟨ht_pcc, fun _ => by unfold sealCap; rw [hlink_eq]; exact hwf_pcc ht_pcc,
             hwf_pcc,
             ⟨b, t, b, t, by rw [← hb2]; rfl, hb1, Nat.le_refl _, Nat.le_refl _⟩,
             ⟨_, _, by rw [← hp, hlink_eq]; rfl, hp, permsLeq_refl _⟩,
             by simp [sealCap, hlink_eq],
             fun hs => by rw [hpcc_uns ht_pcc] at hs; cases hs⟩
    have hlink_can : CapCanonical (sealCap linkCap) := by
      unfold sealCap; rw [hlink_eq]; exact hpcc_can
    sail_step hrun => _, s8, h8
    have hinv8 : MachineCapStateInv P s8 := by
      cases rd with | Regidx idx =>
      unfold wY_bits wY wX_full at h8; dsimp only at h8
      sail_step h8 => _, s8a, h8a
      have hi8a : MachineCapStateInv P s8a := by
        split at h8a
        · rw [← (pure_ok_iff.mp h8a).2]; exact hinv
        all_goals first
          | (rw [writeReg_ok_elim h8a]
             apply hwr_nonTvec
             all_goals first | rintro ⟨⟩ | exact hlink_p | exact hlink_can | exact hinv)
          | cases h8a
      split at h8
      · rw [stateEq_xreg_write_callback _ _ _ _ _ h8]; exact hi8a
      · rw [← (pure_ok_iff.mp h8).2]; exact hi8a
    sail_step hrun => _, s9, h9
    unfold set_next_pc at h9; dsimp only at h9
    let npcVal := convertInvalidAddrBits (BitVec.update (rs1_cap.address + sign_extend (m := 64) imm) 0 0#1)
    have hs9_eq := writeReg_ok_elim h9
    have hinv9 := hwr_nonTvec s8 Register.nextPC npcVal
      (by decide) (by decide) (by decide) (by decide) trivial trivial hinv8
    rw [hs9_eq] at hrun
    let s9' := { s8 with regs := s8.regs.insert Register.nextPC npcVal }
    have hnpc9 : s9'.regs.get? Register.nextPC = some npcVal := by
      simp [s9', Std.ExtDHashMap.get?_insert_self]
    sail_step hrun => checked, s10, h10
    let off : BitVec 64 := sign_extend (m := 64) imm
    let newPC : BitVec 64 := BitVec.update (rs1_cap.address + off) 0 0#1
    by_cases hcond : ((off == zeros (n := 64)) && (BitVec.access rs1_cap.address 0 == 0#1)) = true
    · simp only [show ((sign_extend (m := 64) imm == zeros (n := 64)) && (BitVec.access rs1_cap.address 0 == 0#1)) = true from hcond, ↓reduceIte] at h10
      have hoff0 : off = 0#64 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1
      have hbit0 : BitVec.access rs1_cap.address 0 = 0#1 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
      have hnewPC_eq : newPC = rs1_cap.address := by
        change BitVec.update (rs1_cap.address + off) 0 0#1 = rs1_cap.address
        rw [hoff0, BitVec.add_zero]
        have hb0 : rs1_cap.address[0] = false := by
          have : BitVec.ofBool rs1_cap.address[0] = 0#1 := by simpa [BitVec.access] using hbit0
          cases h : rs1_cap.address[0] <;> simp [h] at this ⊢
        exact bitvec_update_bit0_of_false rs1_cap.address hb0
      by_cases hts : rs1_cap.tag = true ∧ rs1_cap.sealed = true
      · obtain ⟨ht_rs1, hseal_rs1⟩ := hts
        have hwf_rs1 := hwf_of rs1_cap hrs1_p
        obtain ⟨b, t, hbt⟩ := hb_of rs1_cap hrs1_p ht_rs1
        have hchk_eq : checked = unsealCap rs1_cap ∧ s10 = s9' := by
          have hgb_d : (getCapBounds (unsealCap rs1_cap)).run default = .ok (some (b, t)) default := by
            have hgb_orig : (getCapBounds rs1_cap).run default = .ok (some (b, t)) default := by
              unfold capBounds at hbt
              cases h : (getCapBounds rs1_cap).run default with
              | error _ _ => rw [h] at hbt; cases hbt
              | ok res sd => rw [h] at hbt; cases hbt; rw [(pureSail_getCapBounds rs1_cap).stateEq h]
            have hbd : getCapBounds (unsealCap rs1_cap) = getCapBounds rs1_cap := by
              unfold getCapBounds getCapBoundsBits unsealCap
              simp [capBoundsCheckMalformed, capIsMalformed, permsMalformed, capReservedValid, boundsMalformed]
            rw [hbd]; exact hgb_orig
          have hgb_s := (pureSail_getCapBounds (unsealCap rs1_cap)).transfer hgb_d
            { regs := s8.regs.insert Register.nextPC (convertInvalidAddrBits rs1_cap.address), choiceState := s8.choiceState,
              mem := s8.mem, tags := s8.tags, cycleCount := s8.cycleCount, sailOutput := s8.sailOutput }
          unfold setCapAddrChecked setCapAddr capBoundsEqual at h10
          have hnewPC_u : BitVec.update (rs1_cap.address + sign_extend (m := 64) imm) 0 0#1 = rs1_cap.address := hnewPC_eq
          rw [hnewPC_u] at h10
          sail_step h10 => pr, sp, hpr
          sail_step hpr => rep, sr, hrep
          rw [show ({ unsealCap rs1_cap with address := rs1_cap.address } : Capability) = unsealCap rs1_cap by cases rs1_cap; rfl] at hrep
          rw [esm_bind_ok hgb_s, esm_bind_ok hgb_s] at hrep
          have hrep_t : rep = true := by simpa using (pure_ok_iff.mp hrep).1.symm
          obtain ⟨hpr_eq, hsp_eq⟩ := pure_ok_iff.mp hpr
          obtain ⟨hchk, hs10⟩ := pure_ok_iff.mp h10
          have hm_u : capIsMalformed (unsealCap rs1_cap) = false :=
            (by unfold unsealCap capIsMalformed permsMalformed capReservedValid boundsMalformed; rfl :
              capIsMalformed (unsealCap rs1_cap) = capIsMalformed rs1_cap).trans (hwf_rs1 ht_rs1)
          rw [← hchk, ← hpr_eq, hrep_t]
          exact ⟨by rw [show ({ unsealCap rs1_cap with address := rs1_cap.address } : Capability) = unsealCap rs1_cap by cases rs1_cap; rfl,
                        capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm_u, show capIsSealed (unsealCap rs1_cap) = false from rfl]
                    simp [clearTagIf, Functions.not],
                 by dsimp [s9', npcVal]; rw [hnewPC_u]
                    exact hs10.symm.trans (hsp_eq.symm.trans (pure_ok_iff.mp hrep).2.symm)⟩
        rw [hchk_eq.1, hchk_eq.2] at hrun
        sail_step hrun => _, s11, h11
        obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
        rw [← hs']
        unfold set_next_pcc at h11
        sail_step h11 => c', sc, hc'
        obtain ⟨hsc, hcan_c', hor⟩ := convertInvalidAddrCap_unseal_spec huntag hrs1_p hrs1_can ht_rs1 hseal_rs1 hc'
        rw [hsc] at h11
        rw [writeReg_ok_elim h11]
        refine ⟨fun h => absurd rfl h, ?_, ?_⟩
        · refine ⟨fun r v hne hg => ?_, fun c hg => ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Std.ExtDHashMap.get?_insert] at hg
            simp only [beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceDIte] at hg
            exact hinv9.1 r v hg
          · rw [Std.ExtDHashMap.get?_insert] at hg
            simp only [beq_self_eq_true, ↓reduceDIte] at hg
            cases hg
            rcases hor with hp | heq
            · exact Or.inl hp
            · exact Or.inr ⟨rs1_cap, hrs1_p, ht_rs1, hseal_rs1, heq⟩
          · exact (writeReg_regPred (RegCapProp CapCanonical CapCanonical) Register.nextPCC c' hcan_c' s9' () _ hinv9.canonical rfl).1
          · exact ramCapsPredOn_of_regs_update htag s9' _ hinv9.ramBounded
          · exact ⟨fun c hg => by
                     rw [Std.ExtDHashMap.get?_insert] at hg
                     simp only [show (Register.nextPCC == Register.mtvec_y) = false from rfl, Bool.false_eq_true, ↓reduceDIte] at hg
                     exact hinv9.validTvec.mtvec c hg,
                   fun c hg => by
                     rw [Std.ExtDHashMap.get?_insert] at hg
                     simp only [show (Register.nextPCC == Register.stvec_y) = false from rfl, Bool.false_eq_true, ↓reduceDIte] at hg
                     exact hinv9.validTvec.stvec c hg⟩
          · exact fun pc pcc h1 h2 => by
              rw [Std.ExtDHashMap.get?_insert] at h1 h2
              simp only [show (Register.nextPCC == Register.PC) = false from rfl,
                         show (Register.nextPCC == Register.PCC) = false from rfl,
                         Bool.false_eq_true, ↓reduceDIte] at h1 h2
              exact hinv9.pcPccCoupled pc pcc h1 h2
          · exact fun pcc hg => by
              rw [Std.ExtDHashMap.get?_insert] at hg
              simp only [show (Register.nextPCC == Register.PCC) = false from rfl, Bool.false_eq_true, ↓reduceDIte] at hg
              exact hinv9.pccUnsealed pcc hg
        · intro npcc npc hnpcc hnc
          rw [Std.ExtDHashMap.get?_insert] at hnpcc hnc
          simp only [beq_self_eq_true, ↓reduceDIte, show (Register.nextPCC == Register.nextPC) = false from rfl, Bool.false_eq_true] at hnpcc hnc
          cases hnpcc
          rw [hnpc9] at hnc; cases hnc
          rcases hor with hp | heq
          · exact Or.inl hp
          · exact Or.inr ⟨rs1_cap, hrs1_p, ht_rs1, hseal_rs1, heq, congrArg convertInvalidAddrBits hnewPC_eq⟩
      · -- Either untagged or unsealed: `unsealCap rs1_cap` is already in `P`.
        have huns_p : P (unsealCap rs1_cap) := by
          by_cases ht : rs1_cap.tag = true
          · have hns : rs1_cap.sealed = false := by
              cases hs : rs1_cap.sealed
              · rfl
              · exact absurd ⟨ht, hs⟩ hts
            have heq : unsealCap rs1_cap = rs1_cap := by cases rs1_cap; simp [unsealCap] at hns ⊢; exact hns
            rwa [heq]
          · exact huntag _ (by simp [unsealCap, Bool.eq_false_iff.mpr ht])
        obtain ⟨hs10, ⟨_, hle_chk, _, _, hcan_chk⟩, _⟩ :=
          pureSail_setCapAddrChecked (unsealCap rs1_cap) newPC false s9' checked s10 h10
        rw [hs10] at hrun
        have hchk_p : P checked := hdown_strict _ _ huns_p (hle_chk (hwf_of _ huns_p))
        have hchk_can : CapCanonical checked := hcan_chk hrs1_can
        sail_step hrun => _, s11, h11
        obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
        rw [← hs']
        unfold set_next_pcc at h11
        sail_step h11 => c', sc, hc'
        obtain ⟨hsc, ⟨_, _, _, _, _, hcan_c', hle_c'⟩, _⟩ := pureSail_convertInvalidAddrCap checked s9' c' sc hc'
        rw [hsc] at h11
        have hc'_p : P c' := hdown_strict c' checked hchk_p
          (hle_c' (hwf_of checked hchk_p) hchk_can (hb_of checked hchk_p))
        rw [writeReg_ok_elim h11]
        have hf := hwr_nonTvec s9' Register.nextPCC c' (by decide) (by decide) (by decide) (by decide)
          hc'_p (hcan_c' hchk_can) hinv9
        exact ⟨fun h => absurd rfl h, hfull_of _ hf⟩
    · simp only [show ((sign_extend (m := 64) imm == zeros (n := 64)) && (BitVec.access rs1_cap.address 0 == 0#1)) = false from Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at h10
      obtain ⟨hs10, ⟨_, hle_chk, _, _, hcan_chk⟩, _⟩ :=
        pureSail_setCapAddrChecked rs1_cap newPC false s9' checked s10 h10
      rw [hs10] at hrun
      have hchk_p : P checked := hdown_strict _ _ hrs1_p (hle_chk (hwf_of _ hrs1_p))
      have hchk_can : CapCanonical checked := hcan_chk hrs1_can
      sail_step hrun => _, s11, h11
      obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
      rw [← hs']
      unfold set_next_pcc at h11
      sail_step h11 => c', sc, hc'
      obtain ⟨hsc, ⟨_, _, _, _, _, hcan_c', hle_c'⟩, _⟩ := pureSail_convertInvalidAddrCap checked s9' c' sc hc'
      rw [hsc] at h11
      have hc'_p : P c' := hdown_strict c' checked hchk_p
        (hle_c' (hwf_of checked hchk_p) hchk_can (hb_of checked hchk_p))
      rw [writeReg_ok_elim h11]
      have hf := hwr_nonTvec s9' Register.nextPCC c' (by decide) (by decide) (by decide) (by decide)
        hc'_p (hcan_c' hchk_can) hinv9
      exact ⟨fun h => absurd rfl h, hfull_of _ hf⟩

private theorem execute_xret_coupled {P : Capability → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (huntag : ∀ c, c.tag = false → P c)
    (hwf_of : ∀ c, P c → capWellFormed c)
    (hb_of : ∀ c, P c → c.tag = true → ∃ b t, capBounds c = some (b, t))
    (hdown_strict : ∀ c1 c2, P c2 → capLeqStrict c1 c2 → P c1)
    (cur_priv : Privilege) (ctl : ctl_result)
    (hctl : ctl = .CTL_MRET () ∨ ctl = .CTL_SRET ()) (pc : BitVec 64)
    (s s1 s' : State) (npc' : BitVec 64)
    (hinv : MachineCapStateInv P s)
    (h1 : (exception_handler cur_priv ctl pc).run s = .ok npc' s1)
    (h2 : (set_next_pc npc').run s1 = .ok () s') :
    NextPccSentryCoupled P s' := by
  have hnc_pres : ∀ {α} {m : SailM α}, NonCapRel m → ∀ sa a sb,
      (MachineCapStateInv P sa) →
      m.run sa = .ok a sb →
      (MachineCapStateInv P sb) := by
    intro α m hm sa a sb ha hr
    have hs := hm sa a sb hr
    have hmt : sb.regs.get? Register.mtvec_y = sa.regs.get? Register.mtvec_y := by
      rcases hs.1 Register.mtvec_y rfl with h | ⟨_, _, hf⟩; exact h; exact False.elim hf
    have hst : sb.regs.get? Register.stvec_y = sa.regs.get? Register.stvec_y := by
      rcases hs.1 Register.stvec_y rfl with h | ⟨_, _, hf⟩; exact h; exact False.elim hf
    have hpcc : sb.regs.get? Register.PCC = sa.regs.get? Register.PCC := by
      rcases hs.1 Register.PCC rfl with h | ⟨_, _, hf⟩; exact h; exact False.elim hf
    refine ⟨fun r v hg => ?_, fun r v hg => ?_, hs.preserves_ramCapsPredOn ha.ramBounded,
            ⟨fun v hv => ha.validTvec.mtvec v (hmt ▸ hv), fun v hv => ha.validTvec.stvec v (hst ▸ hv)⟩,
            hs.preserves_pcPccCoupled ha.pcPccCoupled, fun pcc hp => ha.pccUnsealed pcc (hpcc ▸ hp)⟩
    · cases hc : isCapReg r with
      | false => cases r <;> first | trivial | (simp [isCapReg] at hc)
      | true =>
        rcases hs.1 r hc with h | ⟨v0, hg0, huc⟩
        · exact ha.regsBounded r v (h ▸ hg)
        · rw [hg] at hg0; cases hg0; cases r <;> first | exact False.elim huc | exact huntag _ huc.1
    · cases hc : isCapReg r with
      | false => cases r <;> first | trivial | (simp [isCapReg] at hc)
      | true =>
        rcases hs.1 r hc with h | ⟨v0, hg0, huc⟩
        · exact ha.canonical r v (h ▸ hg)
        · rw [hg] at hg0; cases hg0; cases r <;> first | exact False.elim huc | exact huc.2
  have hprep : ∀ (p : Privilege) sa addr sb,
      (MachineCapStateInv P sa) →
      (prepare_xret_target p).run sa = .ok addr sb →
      FullCapStateInvOrNextPccSentry P sb ∧
      ∀ npcc, sb.regs.get? Register.nextPCC = some npcc →
        P npcc ∨ ∃ c_s, P c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧
          npcc = { unsealCap c_s with address := convertInvalidAddrBits c_s.address } ∧
          addr = c_s.address := by
    intro p sa addr sb hsa hp
    unfold prepare_xret_target at hp
    sail_step hp => epc_y, s1, h1
    have ⟨hs1, hepc_p, hepc_can⟩ : s1 = sa ∧ P epc_y ∧ CapCanonical epc_y := by
      cases p with
      | Machine =>
        sail_step h1 => c1, sa1, ha1; obtain ⟨hg1, hsa1⟩ := readReg_ok_elim ha1; rw [hsa1] at h1
        sail_step h1 => c2, sa2, ha2; rw [(readReg_ok_elim ha2).2] at h1
        sail_step h1 => al, sa3, ha3; rw [stateEq_align_pc _ _ _ _ ha3] at h1
        obtain ⟨hs1, ⟨_, hle, _, _, hcan⟩, _⟩ := pureSail_setCapAddrChecked c1 al true sa epc_y s1 h1
        exact ⟨hs1, hdown_strict _ _ (hsa.regsBounded Register.mepc_y c1 hg1) (hle (hwf_of _ (hsa.regsBounded Register.mepc_y c1 hg1))), hcan (hsa.canonical Register.mepc_y c1 hg1)⟩
      | Supervisor =>
        sail_step h1 => c1, sa1, ha1; obtain ⟨hg1, hsa1⟩ := readReg_ok_elim ha1; rw [hsa1] at h1
        sail_step h1 => c2, sa2, ha2; rw [(readReg_ok_elim ha2).2] at h1
        sail_step h1 => al, sa3, ha3; rw [stateEq_align_pc _ _ _ _ ha3] at h1
        obtain ⟨hs1, ⟨_, hle, _, _, hcan⟩, _⟩ := pureSail_setCapAddrChecked c1 al true sa epc_y s1 h1
        exact ⟨hs1, hdown_strict _ _ (hsa.regsBounded Register.sepc_y c1 hg1) (hle (hwf_of _ (hsa.regsBounded Register.sepc_y c1 hg1))), hcan (hsa.canonical Register.sepc_y c1 hg1)⟩
      | User => exact absurd h1 internal_error_not_ok
    rw [hs1] at hp
    sail_step hp => _, s2, h2
    obtain ⟨haddr, hs2⟩ := pure_ok_iff.mp hp
    subst haddr; subst hs2
    unfold set_next_pcc at h2
    sail_step h2 => c', sc, hc'
    have hfin : (∀ r v, r ≠ Register.nextPCC →
        ({ sa with regs := sa.regs.insert Register.nextPCC c' }).regs.get? r = some v → RegCapProp P P r v) ∧
        StateCanonical { sa with regs := sa.regs.insert Register.nextPCC c' } ∧
        RamCapsPredOn (fun _ => True) P { sa with regs := sa.regs.insert Register.nextPCC c' } ∧
        ValidTvec { sa with regs := sa.regs.insert Register.nextPCC c' } ∧
        PcPccCoupled { sa with regs := sa.regs.insert Register.nextPCC c' } ∧
        PccUnsealed { sa with regs := sa.regs.insert Register.nextPCC c' } := by
      have hcc := (pureSail_convertInvalidAddrCap (unsealCap epc_y) sa c' sc hc').2.1.preservesCanonical hepc_can
      refine ⟨fun r v hne hg => ?_,
              (writeReg_regPred (RegCapProp CapCanonical CapCanonical) Register.nextPCC c' hcc sa () _ hsa.canonical rfl).1,
              ramCapsPredOn_of_regs_update htag sa _ hsa.ramBounded,
              ⟨fun c hg => hsa.validTvec.mtvec c (by simpa [Std.ExtDHashMap.get?_insert] using hg),
               fun c hg => hsa.validTvec.stvec c (by simpa [Std.ExtDHashMap.get?_insert] using hg)⟩,
              fun pc pcc h1 h2 => hsa.pcPccCoupled pc pcc
                (by simpa [Std.ExtDHashMap.get?_insert] using h1)
                (by simpa [Std.ExtDHashMap.get?_insert] using h2),
              fun pcc hg => hsa.pccUnsealed pcc (by simpa [Std.ExtDHashMap.get?_insert] using hg)⟩
      rw [Std.ExtDHashMap.get?_insert] at hg
      simp only [beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceDIte] at hg
      exact hsa.regsBounded r v hg
    obtain ⟨hfin_regs, hfin_can, hfin_ram, hfin_vt, hfin_coup, hfin_uns⟩ := hfin
    by_cases hts : epc_y.tag = true ∧ epc_y.sealed = true
    · obtain ⟨hss, _, hor⟩ := convertInvalidAddrCap_unseal_spec huntag hepc_p hepc_can hts.1 hts.2 hc'
      rw [hss] at h2; rw [writeReg_ok_elim h2]
      refine ⟨⟨hfin_regs, fun c hg => ?_, hfin_can, hfin_ram, hfin_vt, hfin_coup, hfin_uns⟩,
              fun npcc hnpcc => ?_⟩
      · rw [Std.ExtDHashMap.get?_insert] at hg; simp only [beq_self_eq_true, ↓reduceDIte] at hg; cases hg
        rcases hor with hp | heq; exact Or.inl hp; exact Or.inr ⟨epc_y, hepc_p, hts.1, hts.2, heq⟩
      · rw [Std.ExtDHashMap.get?_insert] at hnpcc; simp only [beq_self_eq_true, ↓reduceDIte] at hnpcc; cases hnpcc
        rcases hor with hp | heq; exact Or.inl hp; exact Or.inr ⟨epc_y, hepc_p, hts.1, hts.2, heq, rfl⟩
    · have huns_p : P (unsealCap epc_y) := by
        by_cases ht : epc_y.tag = true
        · have hns : epc_y.sealed = false := by cases hs : epc_y.sealed; rfl; exact absurd ⟨ht, hs⟩ hts
          have heq : unsealCap epc_y = epc_y := by cases epc_y; simp [unsealCap] at hns ⊢; exact hns
          rwa [heq]
        · exact huntag _ (by simp [unsealCap, Bool.eq_false_iff.mpr ht])
      obtain ⟨hss, ⟨_, _, _, _, _, _, hle_c'⟩, _⟩ := pureSail_convertInvalidAddrCap (unsealCap epc_y) sa c' sc hc'
      rw [hss] at h2; rw [writeReg_ok_elim h2]
      have hc'_p : P c' := hdown_strict c' (unsealCap epc_y) huns_p
        (hle_c' (hwf_of _ huns_p) hepc_can (hb_of _ huns_p))
      refine ⟨⟨hfin_regs, fun c hg => ?_, hfin_can, hfin_ram, hfin_vt, hfin_coup, hfin_uns⟩,
              fun npcc hnpcc => ?_⟩
      · rw [Std.ExtDHashMap.get?_insert] at hg; simp only [beq_self_eq_true, ↓reduceDIte] at hg; cases hg
        exact Or.inl hc'_p
      · rw [Std.ExtDHashMap.get?_insert] at hnpcc; simp only [beq_self_eq_true, ↓reduceDIte] at hnpcc; cases hnpcc
        exact Or.inl hc'_p
  -- Walk through `exception_handler cur_priv (.CTL_MRET () | .CTL_SRET ()) pc`
  rw [(by unfold set_next_pc at h2; dsimp only at h2; exact writeReg_ok_elim h2 :
        s' = { s1 with regs := s1.regs.insert Register.nextPC (convertInvalidAddrBits npc') })]
  have htail_post : ∀ (sa : State) (a : BitVec 64),
      (FullCapStateInvOrNextPccSentry P sa ∧
       ∀ npcc, sa.regs.get? Register.nextPCC = some npcc →
         P npcc ∨ ∃ c_s, P c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧
           npcc = { unsealCap c_s with address := convertInvalidAddrBits c_s.address } ∧
           a = c_s.address) →
      NextPccSentryCoupled P { sa with regs := sa.regs.insert Register.nextPC (convertInvalidAddrBits a) } := by
    intro sa a ⟨hsa, hcoup⟩
    refine ⟨⟨fun r v hne hg => ?_, fun c hg => ?_,
             (writeReg_regPred (RegCapProp CapCanonical CapCanonical) Register.nextPC (convertInvalidAddrBits a) trivial sa () _ hsa.canonical rfl).1,
             ramCapsPredOn_of_regs_update htag sa _ hsa.ramBounded,
             ⟨fun c hg => hsa.validTvec.mtvec c (by simpa [Std.ExtDHashMap.get?_insert] using hg),
              fun c hg => hsa.validTvec.stvec c (by simpa [Std.ExtDHashMap.get?_insert] using hg)⟩,
             fun pc pcc h1 h2 => hsa.pcPccCoupled pc pcc
               (by simpa [Std.ExtDHashMap.get?_insert] using h1)
               (by simpa [Std.ExtDHashMap.get?_insert] using h2),
             fun pcc hg => hsa.pccUnsealed pcc (by simpa [Std.ExtDHashMap.get?_insert] using hg)⟩,
            fun npcc npc hnpcc hnc => ?_⟩
    · rw [Std.ExtDHashMap.get?_insert] at hg
      cases heq : (Register.nextPC == r) with
      | true =>
        simp only [heq, ↓reduceDIte] at hg
        have hr : r = Register.nextPC := (beq_iff_eq.mp heq).symm
        subst hr; trivial
      | false =>
        simp only [heq, Bool.false_eq_true, ↓reduceDIte] at hg
        exact hsa.regsBounded r v hne hg
    · rw [Std.ExtDHashMap.get?_insert] at hg
      simp only [show (Register.nextPC == Register.nextPCC) = false from rfl, Bool.false_eq_true, ↓reduceDIte] at hg
      exact hsa.nextPccBounded c hg
    · rw [Std.ExtDHashMap.get?_insert] at hnpcc hnc
      simp only [show (Register.nextPC == Register.nextPCC) = false from rfl, Bool.false_eq_true, ↓reduceDIte,
                 beq_self_eq_true] at hnpcc hnc
      cases hnc
      rcases hcoup npcc hnpcc with hp | ⟨c_s, hs, ht, hsl, heq, ha⟩
      · exact Or.inl hp
      · exact Or.inr ⟨c_s, hs, ht, hsl, heq, congrArg convertInvalidAddrBits ha⟩
  have hstep_priv : ∀ (p : Privilege) sa sb,
      (MachineCapStateInv P sa) →
      (writeReg Register.true_cur_privilege p).run sa = .ok () sb →
      (MachineCapStateInv P sb) := by
    intro p sa sb ha hr
    rw [writeReg_ok_elim hr]
    refine ⟨(writeReg_regPred (RegCapProp P P) Register.true_cur_privilege p trivial sa () _ ha.regsBounded rfl).1,
            (writeReg_regPred (RegCapProp CapCanonical CapCanonical) Register.true_cur_privilege p trivial sa () _ ha.canonical rfl).1,
            ramCapsPredOn_of_regs_update htag sa _ ha.ramBounded,
            ⟨fun c hg => ha.validTvec.mtvec c (by simpa [Std.ExtDHashMap.get?_insert] using hg),
             fun c hg => ha.validTvec.stvec c (by simpa [Std.ExtDHashMap.get?_insert] using hg)⟩,
            fun pc pcc h1 h2 => ha.pcPccCoupled pc pcc
              (by simpa [Std.ExtDHashMap.get?_insert] using h1)
              (by simpa [Std.ExtDHashMap.get?_insert] using h2),
            fun pcc hg => ha.pccUnsealed pcc (by simpa [Std.ExtDHashMap.get?_insert] using hg)⟩
  rcases hctl with rfl | rfl <;> (
    unfold exception_handler get_config_print_platform at h1; dsimp only at h1
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h1
    repeat (
      first
      | exact htail_post s1 npc' (hprep _ _ _ _ (by assumption) h1)
      | (sail_step h1 => _, _, _hstep
         first
         | (have := hnc_pres (by noncap_auto) _ _ _ (by assumption) _hstep)
         | (have := hstep_priv _ _ _ (by assumption) _hstep))))

/-- **Sentry-Unsealing Discipline for `JALR_capmode` (NO `hUnsealClosed`)**. -/
theorem execute_JALR_capmode_sealed_discipline (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (imm : BitVec 12) (rs1 rd : regidx)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hrun : (execute_JALR_capmode imm rs1 rd).run s = .ok res s') :
    (res ≠ RETIRE_SUCCESS → FullStrictCapInv strictAuth s') ∧
    FullCapStateInvOrNextPccSentry strictAuth.holds s' :=
  let h := execute_JALR_capmode_coupled htag strictAuth.untagged strictAuth.wellFormed strictAuth.hasBounds
    strictAuth.downward imm rs1 rd s res s' hinv hrun
  ⟨h.1, h.2.1⟩

/-- **Sentry-Unsealing Discipline for `C_JALR_capmode` (NO `hUnsealClosed`)**. -/
theorem execute_C_JALR_capmode_sealed_discipline (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (rs1 : regidx)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hrun : (execute_C_JALR_capmode rs1).run s = .ok res s') :
    (res ≠ RETIRE_SUCCESS → FullStrictCapInv strictAuth s') ∧
    FullCapStateInvOrNextPccSentry strictAuth.holds s' :=
  execute_JALR_capmode_sealed_discipline strictAuth htag _ rs1 ra s res s' hinv hrun

/-- **Sentry-Unsealing Discipline for `C_JR_capmode` (NO `hUnsealClosed`)**. -/
theorem execute_C_JR_capmode_sealed_discipline (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (rs1 : regidx)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hrun : (execute_C_JR_capmode rs1).run s = .ok res s') :
    (res ≠ RETIRE_SUCCESS → FullStrictCapInv strictAuth s') ∧
    FullCapStateInvOrNextPccSentry strictAuth.holds s' :=
  execute_JALR_capmode_sealed_discipline strictAuth htag _ rs1 zreg s res s' hinv hrun

/-- **Sentry-Unsealing Discipline for `MRET` (NO `hUnsealClosed`)**. -/
theorem execute_MRET_sealed_discipline (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns) (u : Unit)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hrun : (execute_MRET u).run s = .ok res s') :
    (res ≠ RETIRE_SUCCESS → FullStrictCapInv strictAuth s') ∧
    FullCapStateInvOrNextPccSentry strictAuth.holds s' := by
  unfold execute_MRET at hrun
  sail_step hrun => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hrun
  have hcond : NonCapRel (pure (p != Privilege.Machine) <||>
      (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
    unfold ext_check_system_priv pcc_access_system_regs; noncap_auto
  sail_step hrun => c, s2, h2
  have hi2 := (hcond.toPreservesFullStrictCapState strictAuth s c s2 hinv h2).1
  cases c with
  | true =>
    obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
    rw [← hs']; exact ⟨fun _ => hi2, hi2.toOrNextPccSentry⟩
  | false =>
    sail_step hrun => p2, s3, h3; rw [stateEq_cur_privilege s2 p2 s3 h3] at hrun
    sail_step hrun => pc, s4, h4; rw [(readReg_ok_elim h4).2] at hrun
    sail_step hrun => npc, s5, h5; sail_step hrun => _, s6, h6
    obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
    rw [← hs']
    exact ⟨fun hne => absurd rfl hne,
      (execute_xret_coupled htag hplat strictAuth.untagged strictAuth.wellFormed strictAuth.hasBounds
        strictAuth.downward p2 (.CTL_MRET ()) (.inl rfl) pc s2 s5 s6 npc hi2 h5 h6).1⟩

/-- **Sentry-Unsealing Discipline for `SRET` (NO `hUnsealClosed`)**. -/
theorem execute_SRET_sealed_discipline (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns) (u : Unit)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hrun : (execute_SRET u).run s = .ok res s') :
    (res ≠ RETIRE_SUCCESS → FullStrictCapInv strictAuth s') ∧
    FullCapStateInvOrNextPccSentry strictAuth.holds s' := by
  unfold execute_SRET at hrun
  have hcond : NonCapRel ((do
      match ← cur_privilege () with
      | Privilege.User => pure true
      | Privilege.Supervisor =>
        pure (Functions.not (← currentlyEnabled extension.Ext_S)) <||>
        (do pure (_get_Mstatus_TSR (← readReg Register.mstatus) == 1#1))
      | Privilege.Machine => pure (Functions.not (← currentlyEnabled extension.Ext_S))) <||>
      (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
    unfold ext_check_system_priv pcc_access_system_regs; noncap_auto
  sail_step hrun => c, s1, h1
  have hi1 := (hcond.toPreservesFullStrictCapState strictAuth s c s1 hinv h1).1
  cases c with
  | true =>
    obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
    rw [← hs']; exact ⟨fun _ => hi1, hi1.toOrNextPccSentry⟩
  | false =>
    sail_step hrun => p2, s2, h2; rw [stateEq_cur_privilege s1 p2 s2 h2] at hrun
    sail_step hrun => pc, s3, h3; rw [(readReg_ok_elim h3).2] at hrun
    sail_step hrun => npc, s4, h4; sail_step hrun => _, s5, h5
    obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
    rw [← hs']
    exact ⟨fun hne => absurd rfl hne,
      (execute_xret_coupled htag hplat strictAuth.untagged strictAuth.wellFormed strictAuth.hasBounds
        strictAuth.downward p2 (.CTL_SRET ()) (.inr rfl) pc s1 s4 s5 npc hi1 h4 h5).1⟩

/-! ### 4. Flagship Sealed-Capability Immutability & Unsealing Theorems -/

/-- **Strict Sealed-Capability Immutability (375 Instructions, NO `hUnsealClosed`)**:
    Every instruction that is neither a sentry-unsealing jump (`JALR*`/`xRET`)
    nor a Zylg `G`-clearing instruction (`YPERMC`/cap loads/AMOs) preserves
    `FullStrictCapInv strictAuth` — tagged sealed capabilities are completely
    bit-for-bit immutable in all 31 GPRs, all 10 YLEN CSRs, `PCC`, `nextPCC`,
    and all tagged RAM slots. -/
theorem execute_strict_sealed_immutability (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction)
    (hns : isSentryUnsealInstr instr = false)
    (hng : isZylgSealedGModifyInstr instr = false) :
    PreservesInv (FullStrictCapInv strictAuth) (execute instr) := by
  let ctx : UnprivStrictCtx (UnprivCapInv.fullStrictCap strictAuth htag) :=
    ⟨UnprivMemInv.fullStrictCap strictAuth htag hplat,
     boundsNarrowingClosed_capInv (fun _ h => strictAuth.wellFormed _ h.1) (fun _ h => h.2)⟩
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_execute_strict_o1 (UnprivCapInv.fullStrictCap strictAuth htag), ctx, CheriProofs.NonCapRel.toPreservesFullStrictCapState
  all_goals first
    | exact execute_CSRReg_fullStrictCap strictAuth htag hplat _ _ _ _
    | exact execute_CSRImm_fullStrictCap strictAuth htag hplat _ _ _ _
    | exact Bool.noConfusion hns
    | exact Bool.noConfusion hng

/-- **Zylg Sealed-Capability Immutability (381 Non-Jump Instructions, NO `hUnsealClosed`)**:
    Across ALL 381 non-jump instructions (including `YPERMC`, all capability
    loads/AMOs, and all 12-bit CSRs in M/S/U mode), `FullCapStateInv Auth` is
    preserved with ZERO `hUnsealClosed` assumption. By definition of `capLeq`, a
    tagged sealed capability can either remain bit-for-bit identical OR (only
    when `sys_cheri_zylg = true`) clear `G` from `1#1` to `0#1`. -/
theorem execute_zylg_sealed_immutability (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction)
    (hns : isSentryUnsealInstr instr = false) :
    PreservesInv (FullCapStateInv Auth) (execute instr) := by
  let ctx : UnprivNoSentryCtx (UnprivCapInv.fullCap Auth htag) :=
    ⟨UnprivMemInv.fullCap Auth htag hplat,
     fun c1 c2 hc2 hm =>
       ⟨Auth.downward c1 c2 hc2.1 (hm.authorityLe (Auth.wellFormed c2 hc2.1) (Auth.hasBounds c2 hc2.1)), hm.preservesCanonical hc2.2⟩,
     fun c newCap len exact s s' extra => boundsNarrowingClosed_unpriv Auth s c newCap len exact s s' extra⟩
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_execute_no_sentry_o1_with (UnprivCapInv.fullCap Auth htag), ctx, CheriProofs.NonCapRel.toPreservesFullCapState
  all_goals first
    | exact execute_CSRReg_fullCap Auth htag hplat _ _ _ _
    | exact execute_CSRImm_fullCap Auth htag hplat _ _ _ _
    | exact Bool.noConfusion hns

/-- **No-Zylg Complete Sealed-Capability Immutability (381 Non-Jump Instructions)**:
    When `sys_cheri_zylg = false`, ALL 381 non-jump instructions (including
    `YPERMC` and all capability loads/AMOs) preserve `FullStrictCapInv strictAuth`. -/
theorem execute_no_zylg_strict_sealed_immutability (hz : sys_cheri_zylg = false)
    (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction)
    (hns : isSentryUnsealInstr instr = false) :
    PreservesInv (FullStrictCapInv strictAuth) (execute instr) :=
  execute_zylg_sealed_immutability (strictAuth.toAuthoritySet hz) htag hplat instr hns

/-- **Full-ISA Sealed-Capability & Unsealing Discipline (ALL 386 Instructions, NO `hUnsealClosed`)**. -/
theorem execute_all_sealed_unseal_discipline (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullCapStateInv Auth s)
    (hrun : (execute instr).run s = .ok res s') :
    (isSentryUnsealInstr instr = false → FullCapStateInv Auth s') ∧
    (isSentryUnsealInstr instr = true → FullCapStateInvOrNextPccSentry Auth.holds s') := by
  refine ⟨fun hns => (execute_zylg_sealed_immutability Auth htag hplat instr hns s res s' hinv hrun).1, fun hs => ?_⟩
  cases instr <;> (rename_i sub; cases sub)
  all_goals try (dsimp only [isSentryUnsealInstr] at hs; cases hs)
  all_goals dsimp only [LeanRV64D.Functions.execute] at hrun
  all_goals first
    | exact (execute_JALR_capmode_sealed_discipline Auth.toStrict htag _ _ _ s res s' hinv hrun).2
    | exact (execute_C_JALR_capmode_sealed_discipline Auth.toStrict htag _ s res s' hinv hrun).2
    | exact (execute_C_JR_capmode_sealed_discipline Auth.toStrict htag _ s res s' hinv hrun).2
    | exact (execute_MRET_sealed_discipline Auth.toStrict htag hplat _ s res s' hinv hrun).2
    | exact (execute_SRET_sealed_discipline Auth.toStrict htag hplat _ s res s' hinv hrun).2

/-- **No-Zylg Full-ISA Sealed-Capability & Unsealing Discipline (ALL 386 Instructions, NO `hUnsealClosed`)**. -/
theorem execute_no_zylg_all_sealed_unseal_discipline (hz : sys_cheri_zylg = false)
    (strictAuth : StrictAuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hrun : (execute instr).run s = .ok res s') :
    (isSentryUnsealInstr instr = false → FullStrictCapInv strictAuth s') ∧
    (isSentryUnsealInstr instr = true → FullCapStateInvOrNextPccSentry strictAuth.holds s') :=
  execute_all_sealed_unseal_discipline (strictAuth.toAuthoritySet hz) htag hplat instr s res s' hinv hrun

/-- **Traps Never Unseal or Modify Sealed Capabilities** (NO `hUnsealClosed`,
    independent of `sys_cheri_zylg`). -/
theorem trap_handler_strict_sealed_immutability
    (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64) (info : Option (BitVec 64))
    (hc : intr = false ∨ (zero_extend (m := 63) c).toNat ≤ 13)
    (s : State) (newPc : BitVec 64) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (trap_handler del_priv intr c pc info).run s = .ok newPc s') :
    FullStrictCapInv strictAuth s' :=
  trap_handler_strict strictAuth htag hplat del_priv intr c pc info hc s newPc s' hinv hcoupled hrun

/-! ### 5. Whole-Machine `try_step` Sealed-Capability & Unsealing Discipline -/

private theorem execute_all_coupled (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullCapStateInv Auth s)
    (hrun : (execute instr).run s = .ok res s') :
    (res ≠ RETIRE_SUCCESS → FullCapStateInv Auth s') ∧
    NextPccSentryCoupled Auth.holds s' := by
  by_cases hs : isSentryUnsealInstr instr = true
  · cases instr <;> (rename_i sub; cases sub)
    all_goals try (dsimp only [isSentryUnsealInstr] at hs; cases hs)
    all_goals dsimp only [LeanRV64D.Functions.execute] at hrun
    all_goals first
      | exact execute_JALR_capmode_coupled htag Auth.untagged Auth.wellFormed Auth.hasBounds
          (fun c1 c2 hc2 h12 => Auth.downward c1 c2 hc2 h12.1) _ _ _ s res s' hinv hrun
      | (have h := execute_MRET_sealed_discipline Auth.toStrict htag hplat _ s res s' hinv hrun
         refine ⟨h.1, ?_⟩
         unfold execute_MRET at hrun
         sail_step hrun => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hrun
         sail_step hrun => c, s2, h2
         have hi2 := (by
           have hcond : NonCapRel (pure (p != Privilege.Machine) <||>
               (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
             unfold ext_check_system_priv pcc_access_system_regs; noncap_auto
           exact (hcond.toPreservesFullCapState Auth s c s2 hinv h2).1)
         cases c
         · sail_step hrun => p2, s3, h3; rw [stateEq_cur_privilege s2 p2 s3 h3] at hrun
           sail_step hrun => pc, s4, h4; rw [(readReg_ok_elim h4).2] at hrun
           sail_step hrun => npc, s5, h5; sail_step hrun => _, s6, h6
           obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; rw [← hs']
           exact execute_xret_coupled htag hplat Auth.untagged Auth.wellFormed Auth.hasBounds
             (fun c1 c2 hc2 h12 => Auth.downward c1 c2 hc2 h12.1) p2 (.CTL_MRET ()) (.inl rfl) pc s2 s5 s6 npc hi2 h5 h6
         · obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; rw [← hs']; exact fullCapStateInv_to_coupled hi2)
      | (have h := execute_SRET_sealed_discipline Auth.toStrict htag hplat _ s res s' hinv hrun
         refine ⟨h.1, ?_⟩
         unfold execute_SRET at hrun
         have hcond : NonCapRel ((do
             match ← cur_privilege () with
             | Privilege.User => pure true
             | Privilege.Supervisor =>
               pure (Functions.not (← currentlyEnabled extension.Ext_S)) <||>
               (do pure (_get_Mstatus_TSR (← readReg Register.mstatus) == 1#1))
             | Privilege.Machine => pure (Functions.not (← currentlyEnabled extension.Ext_S))) <||>
             (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
           unfold ext_check_system_priv pcc_access_system_regs; noncap_auto
         sail_step hrun => c, s1, h1
         have hi1 := (hcond.toPreservesFullCapState Auth s c s1 hinv h1).1
         cases c
         · sail_step hrun => p2, s2, h2; rw [stateEq_cur_privilege s1 p2 s2 h2] at hrun
           sail_step hrun => pc, s3, h3; rw [(readReg_ok_elim h3).2] at hrun
           sail_step hrun => npc, s4, h4; sail_step hrun => _, s5, h5
           obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; rw [← hs']
           exact execute_xret_coupled htag hplat Auth.untagged Auth.wellFormed Auth.hasBounds
             (fun c1 c2 hc2 h12 => Auth.downward c1 c2 hc2 h12.1) p2 (.CTL_SRET ()) (.inr rfl) pc s1 s4 s5 npc hi1 h4 h5
         · obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; rw [← hs']; exact fullCapStateInv_to_coupled hi1)
  · have hinv' := (execute_zylg_sealed_immutability Auth htag hplat instr (Bool.eq_false_iff.mpr hs) s res s' hinv hrun).1
    exact ⟨fun _ => hinv', fullCapStateInv_to_coupled hinv'⟩

private theorem tick_pc_coupled {Auth : AuthoritySet} (htag : TagRamContract)
    (s s' : State)
    (hc : NextPccSentryCoupled Auth.holds s)
    (hrun : (tick_pc ()).run s = .ok () s') :
    FullCapStateInvOrPccSentry Auth.holds s' := by
  obtain ⟨hinv, hcoup⟩ := hc
  unfold tick_pc at hrun
  sail_step hrun => npcc, s1, h1; obtain ⟨hget_npcc, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => npc, s2, h2; obtain ⟨hget_npc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => newPcc, s3, h3
  obtain ⟨hs3, ⟨_, hle_new, haddr_new, huns_new, hcan_new⟩, _⟩ :=
    pureSail_setCapAddrChecked npcc npc false s newPcc s3 h3
  rw [hs3] at hrun
  sail_step hrun => _, s4, h4
  have hs4 := writeReg_ok_elim h4
  rw [hs4] at hrun
  sail_step hrun => npc2, s5, h5
  obtain ⟨hget_npc2, hs5⟩ := readReg_ok_elim h5
  have hnpc2_eq : npc2 = npc := by
    simp only [Std.ExtDHashMap.get?_insert, show (Register.PCC == Register.nextPC) = false from rfl,
               Bool.false_eq_true, ↓reduceDIte, hget_npc] at hget_npc2
    exact Option.some.inj hget_npc2.symm
  rw [hs5, hnpc2_eq] at hrun
  sail_step hrun => _, s6, h6
  have hs6 := writeReg_ok_elim h6
  rw [hs6] at hrun
  sail_step hrun => _, s7, h7; rw [(readReg_ok_elim h7).2] at hrun
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']
  have hpcc_post : Auth.holds newPcc ∨ UnsealedSentryTarget Auth.holds newPcc := by
    rcases hcoup npcc npc hget_npcc hget_npc with hp | ⟨c_s, hs_p, ht_s, hseal_s, hnpcc_eq, hnpc_eq⟩
    · exact Or.inl (Auth.downward newPcc npcc hp (hle_new (Auth.wellFormed npcc hp)).toCapLeq)
    · by_cases ht' : newPcc.tag = true
      · right
        unfold setCapAddrChecked setCapAddr at h3
        sail_step h3 => pr, sp, hpr
        sail_step hpr => rep, sr, hrep
        obtain ⟨hpr_eq, _⟩ := pure_ok_iff.mp hpr
        obtain ⟨hnew_eq, _⟩ := pure_ok_iff.mp h3
        rw [← hnew_eq] at ht' ⊢
        obtain ⟨_, hcond⟩ := clearTagIf_tag_eq_true ht'
        rw [hcond, ← hpr_eq, hnpcc_eq, hnpc_eq]
        refine ⟨c_s, hs_p, ht_s, hseal_s, ?_⟩
        cases c_s
        simp [clearTagIf, Functions.not, unsealCap]
      · exact Or.inl (Auth.untagged newPcc (Bool.eq_false_iff.mpr ht'))
  have hcan_npcc : CapCanonical npcc := hinv.canonical Register.nextPCC npcc hget_npcc
  refine ⟨fun r v hnpc_ne hnpp_ne hg => ?_,
          fun c hg => hinv.nextPccBounded c (by simpa [Std.ExtDHashMap.get?_insert] using hg),
          fun c hg => by
            simp only [Std.ExtDHashMap.get?_insert, show (Register.PC == Register.PCC) = false from rfl,
                       Bool.false_eq_true, ↓reduceDIte, beq_self_eq_true] at hg
            rw [Option.some.inj hg.symm]; exact hpcc_post,
          (writeReg_regPred (RegCapProp CapCanonical CapCanonical) Register.PC npc trivial _ () _
            (writeReg_regPred (RegCapProp CapCanonical CapCanonical) Register.PCC newPcc (hcan_new hcan_npcc) s () _ hinv.canonical rfl).1 rfl).1,
          ramCapsPredOn_of_regs_update htag _ _ (ramCapsPredOn_of_regs_update htag s _ hinv.ramBounded),
          ⟨fun c hg => hinv.validTvec.mtvec c (by simpa [Std.ExtDHashMap.get?_insert] using hg),
           fun c hg => hinv.validTvec.stvec c (by simpa [Std.ExtDHashMap.get?_insert] using hg)⟩,
          fun pc pcc h1 h2 => by
            simp only [Std.ExtDHashMap.get?_insert, show (Register.PC == Register.PCC) = false from rfl,
                       Bool.false_eq_true, ↓reduceDIte, beq_self_eq_true] at h1 h2
            rw [Option.some.inj h1.symm, Option.some.inj h2.symm]; exact haddr_new,
          fun pcc hg => by
            simp only [Std.ExtDHashMap.get?_insert, show (Register.PC == Register.PCC) = false from rfl,
                       Bool.false_eq_true, ↓reduceDIte, beq_self_eq_true] at hg
            rw [Option.some.inj hg.symm]; exact huns_new rfl⟩
  rw [Std.ExtDHashMap.get?_insert] at hg
  cases hpc : (Register.PC == r) with
  | true =>
    have : r = Register.PC := (beq_iff_eq.mp hpc).symm; subst this; trivial
  | false =>
    simp only [hpc, Bool.false_eq_true, ↓reduceDIte] at hg
    rw [Std.ExtDHashMap.get?_insert] at hg
    simp only [beq_false_of_ne hnpc_ne.symm, Bool.false_eq_true, ↓reduceDIte] at hg
    exact hinv.regsBounded r v hnpp_ne hg

/-- **Whole-Machine `try_step` Sealed-Capability & Unsealing Discipline (NO `hUnsealClosed`)**:
    Directly on Sail's top-level `try_step` (interrupts, fetch, decode, all 386
    execute opcodes, all traps/exceptions, and `tick_pc`), every GPR (x1–x31),
    every YLEN CSR (all 10), and every tagged 16-byte RAM slot stays inside
    `Auth.holds`; only `nextPCC` (and `PCC` via `tick_pc`) can receive an
    unsealed sentry target. -/
theorem try_step_sealed_discipline (Auth : AuthoritySet)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (step_no : Nat) (exit_wait : Bool)
    (s : State) (b : Bool) (s' : State)
    (hinv : FullCapStateInv Auth s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    FullCapStateInvOrPccSentry Auth.holds s' := by
  unfold try_step get_config_print_instr get_config_rvfi at hrun
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hrun
  sail_step hrun => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hrun
  sail_step hrun => inc, s2, h2; rw [stateEq_should_inc_minstret p s inc s2 h2] at hrun
  sail_step hrun => _, s3, h3
  have hi3 := (fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.minstret_increment
    (by decide) (by decide) (by decide) (by decide) inc trivial trivial s () s3 hinv h3).1
  sail_step hrun => step_val, s4, h4
  have hact :
      ((∀ u instbits, step_val ≠ .Step_Execute (.Retire_Success u, instbits)) → FullCapStateInv Auth s4) ∧
      (∀ priv ctl pc instbits, step_val = .Step_Execute (.Trap (priv, ctl, pc), instbits) →
        s4.regs.get? Register.PC = some pc) ∧
      NextPccSentryCoupled Auth.holds s4 := by
    sail_step h4 => hs, s4a, h4a; rw [(readReg_ok_elim h4a).2] at h4
    cases hs with
    | HART_WAITING w =>
      rcases run_hart_waiting_spec step_no w.1 w.2 exit_wait s3 s4 step_val h4 with ⟨⟨_, rfl⟩, hs4⟩ | ⟨hres, hs4⟩
      · exact ⟨fun _ => hs4 ▸ hi3, fun _ _ _ _ h => (by cases h), fullCapStateInv_to_coupled (hs4 ▸ hi3)⟩
      · have hi4 := (fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.hart_state
          (by decide) (by decide) (by decide) (by decide) (.HART_ACTIVE ()) trivial trivial s3 () _ hi3 rfl).1
        exact ⟨fun _ => hs4 ▸ hi4, fun _ _ _ _ h => (by rcases hres with rfl | rfl <;> cases h),
               fullCapStateInv_to_coupled (hs4 ▸ hi4)⟩
    | HART_ACTIVE u =>
      unfold run_hart_active get_config_print_instr ext_fetch_hook at h4
      simp only [Bool.false_eq_true, ↓reduceIte] at h4
      sail_step h4 => priv, sa1, ha1; rw [stateEq_cur_privilege s3 priv sa1 ha1] at h4
      sail_step h4 => intr, sa2, ha2; rw [stateEq_dispatchInterrupt priv s3 intr sa2 ha2] at h4
      cases intr with
      | some ip =>
        obtain ⟨rfl, hs4⟩ := pure_ok_iff.mp h4
        exact ⟨fun _ => hs4 ▸ hi3, fun _ _ _ _ h => (by cases h), fullCapStateInv_to_coupled (hs4 ▸ hi3)⟩
      | none =>
        sail_step h4 => f, sa3, hf
        have hia3 := (noncap_fetch htag hplat s3 f sa3 hf).preserves_fullCapStateInv hi3
        cases f with
        | F_Ext_Error _ =>
          obtain ⟨rfl, hs4⟩ := pure_ok_iff.mp h4
          exact ⟨fun _ => hs4 ▸ hia3, fun _ _ _ _ h => (by cases h), fullCapStateInv_to_coupled (hs4 ▸ hia3)⟩
        | F_Error _ =>
          obtain ⟨rfl, hs4⟩ := pure_ok_iff.mp h4
          exact ⟨fun _ => hs4 ▸ hia3, fun _ _ _ _ h => (by cases h), fullCapStateInv_to_coupled (hs4 ▸ hia3)⟩
        | F_RVC h =>
          sail_step h4 => inst, sa4, ha4
          have hia4 := (noncap_ext_decode_compressed htag hplat h sa3 inst sa4 ha4).preserves_fullCapStateInv hia3
          sail_step h4 => _, sa5, ha5; rw [← (pure_ok_iff.mp ha5).2] at h4
          sail_step h4 => en, sa6, ha6; rw [stateEq_currentlyEnabled .Ext_Zca sa4 en sa6 ha6] at h4
          cases en with
          | false =>
            obtain ⟨rfl, hs4⟩ := pure_ok_iff.mp h4
            exact ⟨fun _ => hs4 ▸ hia4, fun _ _ _ _ h => (by cases h), fullCapStateInv_to_coupled (hs4 ▸ hia4)⟩
          | true =>
            sail_step h4 => _, sa7, ha7; rw [(readReg_ok_elim ha7).2] at h4
            sail_step h4 => _, sa8, ha8
            have hia8 := (fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.nextPC
              (by decide) (by decide) (by decide) (by decide) _ trivial trivial sa4 () sa8 hia4 ha8).1
            sail_step h4 => r, sa9, ha9
            obtain ⟨rfl, hs4⟩ := pure_ok_iff.mp h4
            have ⟨hnonret, hcoup⟩ := execute_all_coupled Auth htag hplat inst sa8 r sa9 hia8 ha9
            exact ⟨fun hne => hs4 ▸ hnonret (by intro hr; exact hne () _ (by rw [hr]; rfl)),
              fun priv ctl pc instbits heq => by
                cases heq; rw [← hs4]; exact (execute_trap_pc_eq_PC inst sa8 priv ctl pc sa9 ha9).1,
              hs4 ▸ hcoup⟩
        | F_Base w =>
          sail_step h4 => inst, sa4, ha4
          have hia4 := (noncap_ext_decode htag hplat w sa3 inst sa4 ha4).preserves_fullCapStateInv hia3
          sail_step h4 => _, sa5, ha5
          have hia5 := (noncap_ext_print_instr step_no inst w sa4 () sa5 ha5).preserves_fullCapStateInv hia4
          sail_step h4 => _, sa6, ha6; rw [(readReg_ok_elim ha6).2] at h4
          sail_step h4 => _, sa7, ha7
          have hia7 := (fullCapStateInv_writeReg_nonTvec_nonPcPcc Auth htag Register.nextPC
            (by decide) (by decide) (by decide) (by decide) _ trivial trivial sa5 () sa7 hia5 ha7).1
          sail_step h4 => r, sa8, ha8
          obtain ⟨rfl, hs4⟩ := pure_ok_iff.mp h4
          have ⟨hnonret, hcoup⟩ := execute_all_coupled Auth htag hplat inst sa7 r sa8 hia7 ha8
          exact ⟨fun hne => hs4 ▸ hnonret (by intro hr; exact hne () _ (by rw [hr]; rfl)),
            fun priv ctl pc instbits heq => by
              cases heq; rw [← hs4]; exact (execute_trap_pc_eq_PC inst sa7 priv ctl pc sa8 ha8).1,
            hs4 ▸ hcoup⟩
  sail_step hrun => _, s5, h5
  have hc5 : NextPccSentryCoupled Auth.holds s5 := by
    cases step_val with
    | Step_Pending_Interrupt p =>
      exact fullCapStateInv_to_coupled (handle_interrupt_fullCap Auth htag hplat p.1 p.2 s4 () s5
        (hact.1 (by intro u ib h; cases h)) h5).1
    | Step_Ext_Fetch_Failure e =>
      unfold ext_handle_fetch_check_error at h5
      exact fullCapStateInv_to_coupled (handle_cheri_exception_fullCap Auth htag hplat _ _ s4 () s5
        (hact.1 (by intro u ib h; cases h)) h5).1
    | Step_Fetch_Failure p =>
      exact fullCapStateInv_to_coupled (handle_mem_exception_fullCap Auth htag hplat p.1 p.2 s4 () s5
        (hact.1 (by intro u ib h; cases h)) h5).1
    | Step_Waiting _ =>
      dsimp only at h5
      exact fullCapStateInv_to_coupled ((by noncap_auto : NonCapRel _).toPreservesFullCapState Auth s4 () s5
        (hact.1 (by intro u ib h; cases h)) h5).1
    | Step_Execute p =>
      rcases p with ⟨ex, instbits⟩
      cases ex with
      | Retire_Success u =>
        cases u; dsimp only at h5
        sail_step h5 => _, s4a, h4a; rw [(readReg_ok_elim h4a).2] at h5
        rw [(sail_assert_ok_elim h5).2]; exact hact.2.2
      | Trap t =>
        rcases t with ⟨priv, ctl, pc⟩
        dsimp only at h5
        have hi4 := hact.1 (by intro u ib h; cases h)
        have hpc4 := hact.2.1 priv ctl pc instbits rfl
        cases ctl with
        | CTL_TRAP e =>
          sail_step h5 => npc, s5a, h5a
          have hi5a := exception_handler_trap_fullCap Auth htag hplat priv e pc s4 npc s5a hi4
            (fun pcc hpcc => hi4.pcPccCoupled pc pcc hpc4 hpcc) h5a
          exact fullCapStateInv_to_coupled ((NonCapRel.set_next_pc htag npc).toPreservesFullCapState Auth s5a () s5 hi5a h5).1
        | CTL_MRET u =>
          cases u
          sail_step h5 => npc, s5a, h5a
          exact execute_xret_coupled htag hplat Auth.untagged Auth.wellFormed Auth.hasBounds
            (fun c1 c2 hc2 h12 => Auth.downward c1 c2 hc2 h12.1) priv (.CTL_MRET ()) (.inl rfl) pc s4 s5a s5 npc hi4 h5a h5
        | CTL_SRET u =>
          cases u
          sail_step h5 => npc, s5a, h5a
          exact execute_xret_coupled htag hplat Auth.untagged Auth.wellFormed Auth.hasBounds
            (fun c1 c2 hc2 h12 => Auth.downward c1 c2 hc2 h12.1) priv (.CTL_SRET ()) (.inr rfl) pc s4 s5a s5 npc hi4 h5a h5
      | Memory_Exception m =>
        exact fullCapStateInv_to_coupled (handle_mem_exception_fullCap Auth htag hplat m.1 m.2 s4 () s5
          (hact.1 (by intro u ib h; cases h)) h5).1
      | Illegal_Instruction u =>
        cases u
        exact fullCapStateInv_to_coupled (handle_illegal_fullCap Auth htag hplat instbits s4 () s5
          (hact.1 (by intro u ib h; cases h)) h5).1
      | Translate_Exception t =>
        exact fullCapStateInv_to_coupled (handle_translate_exception_fullCap Auth htag hplat t.1 t.2.1 s4 () s5
          (hact.1 (by intro u ib h; cases h)) h5).1
      | CHERI_Exception c =>
        exact fullCapStateInv_to_coupled (handle_cheri_exception_fullCap Auth htag hplat c.1 c.2 s4 () s5
          (hact.1 (by intro u ib h; cases h)) h5).1
      | Enter_Wait wr =>
        dsimp only at h5
        have hi4 := hact.1 (by intro u ib h; cases h)
        split at h5
        · exact fullCapStateInv_to_coupled ((by noncap_auto : NonCapRel _).toPreservesFullCapState Auth s4 () s5 hi4 h5).1
        · exact fullCapStateInv_to_coupled (writeReg_hart_state_fullCap Auth htag _ s4 () s5 hi4 h5).1
      | Ext_DataAddr_Check_Failure e =>
        unfold ext_handle_data_check_error at h5
        exact fullCapStateInv_to_coupled (handle_cheri_exception_fullCap Auth htag hplat e.cause e.addr s4 () s5
          (hact.1 (by intro u ib h; cases h)) h5).1
  sail_step hrun => hs', s6, h6; rw [(readReg_ok_elim h6).2] at hrun
  cases hs' with
  | HART_WAITING _ =>
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
    exact (hs' ▸ hc5).1.toOrPccSentry
  | HART_ACTIVE _ =>
    sail_step hrun => _, s7, h7
    have ho7 := tick_pc_coupled htag s5 s7 hc5 h7
    have hnc := (by noncap_auto : NonCapRel _) s7 b s' hrun
    exact ⟨fun r v h1 h2 hg => by
        cases hr : isCapReg r with
        | false => cases r <;> first | trivial | (simp [isCapReg] at hr)
        | true =>
          rcases hnc.1 r hr with h | ⟨v0, hg0, huc⟩
          · exact ho7.1 r v h1 h2 (h ▸ hg)
          · rw [hg] at hg0; cases hg0; cases r <;> first | exact False.elim huc | exact Auth.untagged _ huc.1,
      fun c hg => by
        rcases hnc.1 Register.nextPCC rfl with h | ⟨v0, hg0, huc⟩
        · exact ho7.nextPccBounded c (h ▸ hg)
        · rw [hg] at hg0; cases hg0; exact Or.inl (Auth.untagged _ huc.1),
      fun c hg => ho7.pccBounded c (by rcases hnc.1 Register.PCC rfl with h | ⟨_, _, hf⟩; exact h ▸ hg; exact False.elim hf),
      fun r v hg => by
        cases hr : isCapReg r with
        | false => cases r <;> first | trivial | (simp [isCapReg] at hr)
        | true =>
          rcases hnc.1 r hr with h | ⟨v0, hg0, huc⟩
          · exact ho7.canonical r v (h ▸ hg)
          · rw [hg] at hg0; cases hg0; cases r <;> first | exact False.elim huc | exact huc.2,
      hnc.preserves_ramCapsPredOn ho7.ramBounded,
      ⟨fun v hv => ho7.validTvec.mtvec v (by rcases hnc.1 Register.mtvec_y rfl with h | ⟨_, _, hf⟩; exact h ▸ hv; exact False.elim hf),
       fun v hv => ho7.validTvec.stvec v (by rcases hnc.1 Register.stvec_y rfl with h | ⟨_, _, hf⟩; exact h ▸ hv; exact False.elim hf)⟩,
      hnc.preserves_pcPccCoupled ho7.pcPccCoupled,
      fun pcc hp => ho7.pccUnsealed pcc (by rcases hnc.1 Register.PCC rfl with h | ⟨_, _, hf⟩; exact h ▸ hp; exact False.elim hf)⟩

/-- **No-Zylg Whole-Machine `try_step` Sealed-Capability & Unsealing Discipline**. -/
theorem try_step_no_zylg_sealed_discipline (hz : sys_cheri_zylg = false)
    (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
    (step_no : Nat) (exit_wait : Bool)
    (s : State) (b : Bool) (s' : State)
    (hinv : FullStrictCapInv strictAuth s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    FullCapStateInvOrPccSentry strictAuth.holds s' :=
  try_step_sealed_discipline (strictAuth.toAuthoritySet hz) htag hplat step_no exit_wait s b s' hinv hrun

/-! ### 6. No-Superset Corollaries -/

/-- **No-Superset Sealed-Capability Immutability (General `Zylg`)**:
    Given an initial capability set `S` and any tagged capability `c_new`
    present in a non-`nextPCC` register (any GPR, any YLEN CSR, or `PCC`) or
    RAM after `execute instr`, if no unsealed capability in `S` dominates
    `c_new`, then `c_new` must come from a tagged sealed `c_s ∈ S`: either
    `c_new = c_s` bit-for-bit, or (only when `sys_cheri_zylg = true`)
    `c_s.g = 1#1` and `c_new = { c_s with g := 0#1 }`. -/
theorem sealed_cap_no_unseal_or_modify_without_superset
    (S : Capability → Prop) (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullCapStateInv (derivableFrom S) s)
    (hrun : (execute instr).run s = .ok res s')
    (c_new : Capability) (ht : c_new.tag = true)
    (hpresent : (∃ (r : Register) (v : RegisterType r), r ≠ Register.nextPCC ∧ s'.regs.get? r = some v ∧
        isCapReg r = true ∧ RegCapProp (· = c_new) (· = c_new) r v) ∨
      ∃ addr v o, Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' ∧
        (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' ∧
        c_new = bitsToCap true v)
    (hno_sup : ∀ u, S u → u.sealed = false → ¬ capLeq c_new u) :
    ∃ c_s, S c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧
      (c_new = c_s ∨
       (sys_cheri_zylg = true ∧ c_s.g = 1#1 ∧ c_new = { c_s with g := 0#1 })) := by
  have hd : (derivableFrom S).holds c_new := by
    have hall : FullCapStateInvOrNextPccSentry (derivableFrom S).holds s' := by
      by_cases hs : isSentryUnsealInstr instr = true
      · exact (execute_all_sealed_unseal_discipline (derivableFrom S) htag hplat instr s res s' hinv hrun).2 hs
      · exact ((execute_all_sealed_unseal_discipline (derivableFrom S) htag hplat instr s res s' hinv hrun).1
          (Bool.eq_false_iff.mpr hs)).toOrNextPccSentry
    rcases hpresent with ⟨r, v, hne, hg, hcr, hveq⟩ | ⟨addr, v, o, hal, hrt, hrb, rfl⟩
    · have hp := hall.regsBounded r v hne hg
      cases r <;> first | (simp [isCapReg] at hcr; done) | (exact absurd rfl hne) | (simp only [RegCapProp] at hveq hp; exact hveq ▸ hp)
    · exact hall.ramBounded addr v o trivial hal hrt hrb
  rcases hd with hf | ⟨c_s, hs, hle⟩
  · rw [hf] at ht; cases ht
  · have ht_s := (hle ht).1
    have hseal_s : c_s.sealed = true := by
      cases hs_b : c_s.sealed
      · exact absurd hle (hno_sup c_s hs hs_b)
      · rfl
    exact ⟨c_s, hs, ht_s, hseal_s, (hle ht).2.2.2.2.2.2 hseal_s⟩

/-- **No-Superset Complete Sealed-Capability Immutability (`Zylg` Disabled)**:
    When `sys_cheri_zylg = false`, any tagged capability `c_new` present in any
    GPR, YLEN CSR, `PCC`, or RAM after `execute instr` with no unsealed
    superset in `S` MUST be bit-for-bit identical to some tagged sealed `c_s ∈ S`. -/
theorem sealed_cap_completely_immutable_without_superset (hz : sys_cheri_zylg = false)
    (S : Capability → Prop) (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullStrictCapInv (derivableFromStrict S) s)
    (hrun : (execute instr).run s = .ok res s')
    (c_new : Capability) (ht : c_new.tag = true)
    (hpresent : (∃ (r : Register) (v : RegisterType r), r ≠ Register.nextPCC ∧ s'.regs.get? r = some v ∧
        isCapReg r = true ∧ RegCapProp (· = c_new) (· = c_new) r v) ∨
      ∃ addr v o, Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' ∧
        (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' ∧
        c_new = bitsToCap true v)
    (hno_sup : ∀ u, S u → u.sealed = false → ¬ capLeqStrict c_new u) :
    ∃ c_s, S c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧ c_new = c_s := by
  have hd : (derivableFromStrict S).holds c_new := by
    have hall : FullCapStateInvOrNextPccSentry (derivableFromStrict S).holds s' := by
      by_cases hs : isSentryUnsealInstr instr = true
      · exact (execute_no_zylg_all_sealed_unseal_discipline hz (derivableFromStrict S) htag hplat instr s res s' hinv hrun).2 hs
      · exact ((execute_no_zylg_all_sealed_unseal_discipline hz (derivableFromStrict S) htag hplat instr s res s' hinv hrun).1
          (Bool.eq_false_iff.mpr hs)).toOrNextPccSentry
    rcases hpresent with ⟨r, v, hne, hg, hcr, hveq⟩ | ⟨addr, v, o, hal, hrt, hrb, rfl⟩
    · have hp := hall.regsBounded r v hne hg
      cases r <;> first | (simp [isCapReg] at hcr; done) | (exact absurd rfl hne) | (simp only [RegCapProp] at hveq hp; exact hveq ▸ hp)
    · exact hall.ramBounded addr v o trivial hal hrt hrb
  rcases hd with hf | ⟨c_s, hs, hle⟩
  · rw [hf] at ht; cases ht
  · have ht_s := (hle.1 ht).1
    have hseal_s : c_s.sealed = true := by
      cases hs_b : c_s.sealed
      · exact absurd hle (hno_sup c_s hs hs_b)
      · rfl
    exact ⟨c_s, hs, ht_s, hseal_s, hle.2 ht hseal_s⟩

end CheriProofs
