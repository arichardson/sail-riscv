/-
  CheriProofs.SentryDiscipline
  ============================
  Single-step `JALR_capmode` sentry invocation discipline (with NO `hUnsealClosed`
  closure assumption on `Auth`):

    - `cheri_jalr_sentry_discipline`:
      `JALR_capmode` never unseals a sentry into any GPR, and can only install
      an unsealed sentry into `nextPCC` when `imm = 0`, `rs1.address[0] = 0`,
      and `nextPCC` is bounded by `unsealCap c1` (`capLeq nextPCC (unsealCap c1)`)
      at the sentry's converted entry-point address (`nextPCC.address = convertInvalidAddrBits c1.address`).
    - `execute_JALR_capmode_nonzero_imm_unpriv`: whenever `imm ≠ 0#12`,
      `JALR_capmode` strictly preserves `UnprivInv Auth s0` without `hUnsealClosed`.
-/

import CheriProofs.Auto.Monotonicity

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-- Capability `v` is bounded by the unsealing of some tagged, 2-byte-aligned
    sealed sentry `c1` in `Auth`, AND sits at that sentry's converted entry-point
    address (`v.address = convertInvalidAddrBits c1.address`, preventing mid-function gadget entry). -/
def UnsealedSentryFrom (Auth : AuthoritySet) (v : Capability) : Prop :=
  ∃ c1, Auth.holds c1 ∧ c1.tag = true ∧ c1.sealed = true ∧
    BitVec.access c1.address 0 = 0#1 ∧ v.address = convertInvalidAddrBits c1.address ∧ capLeq v (unsealCap c1)

/-- **Sentry Invocation Discipline** post-state predicate for `JALR_capmode` (NO `hUnsealClosed` on `Auth`). -/
structure UnprivInvOrSentry (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (s' : State) : Prop where
  regsBounded :
    ∀ (r : Register) (v : RegisterType r),
      s'.regs.get? r = some v →
      match r with
      | .nextPCC =>
          Auth.holds v ∨
          (imm = 0#12 ∧
           s'.regs.get? Register.nextPC = some v.address ∧
           UnsealedSentryFrom Auth v)
      | r => RegBoundedBy Auth r v
  canonical : StateCanonical s'
  privCapCsrs : PrivCapCsrsEq s0 s'
  mode : ModeRegsEq s0 s'

theorem UnprivInv.toOrSentry {Auth : AuthoritySet} {s0 s' : State} {imm : BitVec 12}
    (h : UnprivInv Auth s0 s') : UnprivInvOrSentry Auth s0 imm s' :=
  ⟨fun r v hget => by have hr := h.bounded r v hget; cases r with | nextPCC => exact Or.inl hr | _ => exact hr,
   h.canonical, h.privCapCsrs, h.mode⟩

private theorem UnprivInvOrSentry.elim {Auth : AuthoritySet} {s0 s' : State} {imm : BitVec 12}
    (h : UnprivInvOrSentry Auth s0 imm s')
    (hnext : ∀ v, imm = 0#12 → UnsealedSentryFrom Auth v → Auth.holds v) :
    UnprivInv Auth s0 s' :=
  ⟨fun r v hget => by
    have hr := h.regsBounded r v hget
    cases r with
    | nextPCC => rcases hr with h1 | ⟨h0, _, hc⟩; exact h1; exact hnext v h0 hc
    | _ => exact hr, h.canonical, h.privCapCsrs, h.mode⟩

private theorem set_next_pcc_orSentry (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12)
    {pcc : Capability} (hwf : capWellFormed pcc) (hcan : CapCanonical pcc)
    (hb : pcc.tag = true → ∃ b t, capBounds pcc = some (b, t))
    (hpcc : Auth.holds pcc ∨
      (imm = 0#12 ∧ ∃ c1, Auth.holds c1 ∧ c1.tag = true ∧ c1.sealed = true ∧
        BitVec.access c1.address 0 = 0#1 ∧ pcc.address = c1.address ∧ capLeq pcc (unsealCap c1))) :
    Hoare (fun s => UnprivInv Auth s0 s ∧ s.regs.get? Register.nextPC = some (convertInvalidAddrBits pcc.address))
      (set_next_pcc pcc) (fun _ => UnprivInvOrSentry Auth s0 imm) := by
  intro s res s' ⟨hinv, hnpc⟩ hrun
  unfold set_next_pcc at hrun
  obtain ⟨c', s1, hconv, hwr⟩ := bind_ok_elim hrun
  obtain ⟨rfl, ⟨haddr', _, _, _, _, hcan', hle'⟩, _⟩ := pureSail_convertInvalidAddrCap pcc s c' s1 hconv
  have hc'_can : CapCanonical c' := hcan' hcan
  have hc'_le : capLeq c' pcc := (hle' hwf hcan hb).1
  rw [writeReg_ok_elim hwr]
  refine ⟨fun r v hget => ?_, regPredInv_insert hinv.canonical Register.nextPCC c' hc'_can, fun r hpriv => ?_, ?_⟩
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i hb'; have heq : Register.nextPCC = r := eq_of_beq hb'; subst heq; cases hget
      rcases hpcc with h1 | ⟨h0, c1, hc1_auth, hc1_tag, hc1_seal, hc1_b0, haddr1, hle1⟩
      · exact Or.inl (Auth.downward c' pcc h1 hc'_le)
      · refine Or.inr ⟨h0, ?_, c1, hc1_auth, hc1_tag, hc1_seal, hc1_b0, ?_, ?_⟩
        · dsimp only; rw [Std.ExtDHashMap.get?_insert]; exact haddr' ▸ hnpc
        · dsimp only [cast]; rw [haddr', haddr1]
        · exact capLeq_trans hc'_le hle1
    · have hr := hinv.bounded r v hget; cases r with | nextPCC => exact Or.inl hr | _ => exact hr
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]
    have hne : (Register.nextPCC == r) = false := by cases r <;> simp [isPrivCapCsr] at hpriv ⊢
    simpa [hne] using hinv.privCapCsrs r hpriv
  · refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> rw [Std.ExtDHashMap.get?_insert]
    · simpa using hinv.mode.debugModeEq
    · simpa using hinv.mode.privilegeEq
    · simpa using hinv.mode.hartStateEq

private theorem hoare_bind_inv {P : State → Prop} {α β : Type} {Q : α → Prop} {R : β → State → Prop}
    {m : SailM α} {f : α → SailM β} (hm : PreservesInv P m Q) (hf : ∀ a, Q a → Hoare P (f a) R) :
    Hoare P (m >>= f) R :=
  Hoare.bind (Hoare.ofPreservesInv hm) fun a s b s' ⟨hp, hq⟩ hrun => hf a hq s b s' hp hrun

private theorem bitvec_update_bit0_eq (x : BitVec 64) (h0 : BitVec.access x 0 = 0#1) :
    BitVec.update x 0 0#1 = x := by
  have hx0 : x[0] = false := by simp only [BitVec.access] at h0; cases hx : x[0] <;> simp [hx] at h0 ⊢
  simp only [BitVec.update, Sail.BitVec.updateSubrange']; bv_decide

private theorem set_next_pc_sets_nextPC (Auth : AuthoritySet) (s0 : State) (pc : BitVec 64) :
    Hoare (UnprivInv Auth s0) (set_next_pc pc)
      (fun _ s' => UnprivInv Auth s0 s' ∧ s'.regs.get? Register.nextPC = some (convertInvalidAddrBits pc)) := by
  intro s _ s' hinv hrun
  have h1 := ((UnprivCapInv.unpriv Auth s0).set_next_pc pc s _ s' hinv hrun).1
  unfold set_next_pc at hrun
  have hs' := writeReg_ok_elim hrun
  exact ⟨h1, by rw [hs']; simp⟩

/-- **Sentry Invocation Discipline for `JALR_capmode` (NO `hUnsealClosed` assumption on `Auth`)**:
    `JALR_capmode` never unseals a sentry into any GPR, and can only install an unsealed
    sentry into `nextPCC` when `imm = 0`, `rs1.address[0] = 0`, `nextPC = nextPCC.address`,
    and `nextPCC` is bounded by `unsealCap c1` (`capLeq nextPCC (unsealCap c1)`)
    at the sentry's converted entry-point address (`nextPCC.address = convertInvalidAddrBits c1.address`). -/
theorem cheri_jalr_sentry_discipline (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (rs1 rd : regidx) :
    ∀ s res s', UnprivInv Auth s0 s →
      (execute_JALR_capmode imm rs1 rd).run s = EStateM.Result.ok res s' →
      UnprivInvOrSentry Auth s0 imm s' := by
  change Hoare (UnprivInv Auth s0) (execute_JALR_capmode imm rs1 rd) (fun _ => UnprivInvOrSentry Auth s0 imm)
  let U := UnprivCapInv.unpriv Auth s0
  unfold execute_JALR_capmode
  -- 1. Read rs1 capability and check target alignment
  refine hoare_bind_inv (U.rY_bits rs1) fun c1 ⟨hc1_auth, hc1_can⟩ =>
    hoare_bind_inv (U.liftStateEq (StateEq.andM (StateEq.pure _)
      (StateEq.bind (stateEq_currentlyEnabled .Ext_Zca) fun _ => StateEq.pure _))) fun misalign _ => ?_
  cases misalign
  · -- 2. Read PCC/nextPC, build sealed link cap, write rd, update nextPC
    refine hoare_bind_inv U.readPCC fun pcc hpcc =>
      hoare_bind_inv (U.liftStateEq (StateEq.readReg Register.nextPC)) fun npc _ =>
      hoare_bind_inv (U.liftPure (pureSail_setCapAddr pcc npc)) fun ⟨success, _⟩ ⟨hnew, hrep⟩ =>
      hoare_bind_inv (PreservesInv.assertAny success _) fun _ hsucc =>
      hoare_bind_inv (PreservesInv.assertAny _ _) fun _ huns =>
      hoare_bind_inv (U.wY_bits rd (cap_sealCap_linkCap U (U.pccToCap hpcc) hnew (hrep hsucc) huns)) fun _ _ =>
      Hoare.bind (set_next_pc_sets_nextPC Auth s0 _) fun _ => ?_
    -- 3. Update target PCC address and write nextPCC
    intro s res s' ⟨hinv, hnpc⟩ hrun
    obtain ⟨finalPcc, s1, hset, hrest⟩ := bind_ok_elim hrun
    obtain ⟨rfl, ⟨hwf_pcc, hle_pcc, haddr_pcc, _, hcan_pcc⟩, _⟩ :=
      pureSail_setCapAddrChecked _ _ false s finalPcc s1 hset
    have hsrc_wf : capWellFormed (if ((sign_extend (m := 64) imm == zeros (n := 64)) &&
        (BitVec.access c1.address 0 == 0#1)) = true then unsealCap c1 else c1) := by
      have hc1_wf := Auth.wellFormed c1 hc1_auth
      by_cases hcs : ((sign_extend (m := 64) imm == zeros (n := 64)) && (BitVec.access c1.address 0 == 0#1)) = true
      · simp only [hcs, ↓reduceIte]; exact capWellFormed_unsealCap hc1_wf
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte]; exact hc1_wf
    specialize hwf_pcc hsrc_wf
    specialize hle_pcc hsrc_wf
    have hle_pcc := hle_pcc.toCapLeq
    obtain ⟨u, s2, hsetpcc, hret⟩ := bind_ok_elim hrest
    cases hret
    have hb_pcc : finalPcc.tag = true → ∃ b t, capBounds finalPcc = some (b, t) := fun ht => by
      by_cases hcond : ((sign_extend (m := 64) imm == zeros (n := 64)) && (BitVec.access c1.address 0 == 0#1)) = true
      · simp only [hcond, ↓reduceIte] at hle_pcc
        obtain ⟨b, t, _, _, hb, _⟩ := (hle_pcc ht).2.2.2.1; exact ⟨b, t, hb⟩
      · simp only [hcond] at hle_pcc
        obtain ⟨b, t, _, _, hb, _⟩ := (hle_pcc ht).2.2.2.1; exact ⟨b, t, hb⟩
    refine set_next_pcc_orSentry Auth s0 imm hwf_pcc ?_ hb_pcc ?_ s1 u s' ⟨hinv, haddr_pcc ▸ hnpc⟩ hsetpcc
    · exact hcan_pcc (by split <;> exact hc1_can)
    · let sentryUnsealCond :=
        (sign_extend (m := 64) imm == zeros (n := 64)) && (BitVec.access c1.address 0 == 0#1)
      by_cases hcond : sentryUnsealCond = true
      · simp only [sentryUnsealCond] at hcond
        simp only [hcond, ↓reduceIte] at hle_pcc
        have ⟨hse_z, hbit0⟩ : sign_extend (m := 64) imm = zeros (n := 64) ∧ BitVec.access c1.address 0 = 0#1 := by
          simpa [Bool.and_eq_true, beq_iff_eq] using hcond
        have himm0 : imm = 0#12 := by have hse : BitVec.signExtend 64 imm = 0#64 := hse_z; bv_decide
        have hpc_eq : BitVec.update (c1.address + sign_extend (m := 64) imm) 0 0#1 = c1.address := by
          rw [hse_z, show zeros (n := 64) = 0#64 from rfl, BitVec.add_zero]
          exact bitvec_update_bit0_eq c1.address hbit0
        cases hseal : c1.sealed with
        | false =>
          have huns_eq : unsealCap c1 = c1 := by
            cases c1; simp [unsealCap] at hseal ⊢; exact hseal
          rw [huns_eq] at hle_pcc
          exact Or.inl (Auth.downward finalPcc c1 hc1_auth hle_pcc)
        | true =>
          cases htag : c1.tag with
          | false =>
            have hft_false : finalPcc.tag = false := by
              cases hft : finalPcc.tag with
              | false => rfl
              | true =>
                have hsrc_tag := (hle_pcc hft).1
                simp [unsealCap, htag] at hsrc_tag
            exact Or.inl (Auth.untagged finalPcc hft_false)
          | true =>
            exact Or.inr ⟨himm0, c1, hc1_auth, htag, hseal, hbit0, haddr_pcc.trans hpc_eq, hle_pcc⟩
      · simp only [sentryUnsealCond] at hcond
        simp only [hcond] at hle_pcc
        exact Or.inl (Auth.downward finalPcc c1 hc1_auth hle_pcc)
  · exact Hoare.pure fun _ h => h.toOrSentry

/-- Corollary: whenever `imm ≠ 0#12`, `JALR_capmode` strictly preserves `UnprivInv Auth s0`
    with ZERO `hUnsealClosed` assumption. -/
theorem execute_JALR_capmode_nonzero_imm_unpriv (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (himm : imm ≠ 0#12) (rs1 rd : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_JALR_capmode imm rs1 rd) :=
  fun s res s' hinv hrun =>
    ⟨(cheri_jalr_sentry_discipline Auth s0 imm rs1 rd s res s' hinv hrun).elim
      fun _ h0 _ => absurd h0 himm, trivial⟩

end CheriProofs
