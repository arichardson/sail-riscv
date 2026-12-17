/-
  CheriProofs.Monotonicity
  ========================
  Properties 2 & 3 (CHERI-MIPS S&P 2020 / Morello ESOP 2022):
  Reachable Capability Monotonicity, System Register Isolation, and Sentry
  Invocation Discipline for all unprivileged CHERI instructions in RV64D,
  proved generically over `UnprivCapInv`.
-/

import CheriProofs.StateTransitions
import CheriProofs.Compression
import LeanRV64D.RiscvInstsEnd

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Pure Helpers -/

private theorem pureSail_getCapPermsLegalized_eq (c : Capability) :
    PureSail (getCapPermsLegalized c) (fun res => capIsMalformed c = false → capPackedPerms c = some res) := by
  unfold getCapPermsLegalized
  cases hm : capIsMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold getArchPermsLegalized; simp only [bind_assoc]
    refine PureSail.bind (pureSail_getArchPerms c) fun optP hoptP => ?_
    cases optP with
    | none => simp only [pure_bind]; exact PureSail.pure fun _ => by rw [hoptP] at hm; cases hm
    | some _ => simp only [pure_bind]; exact PureSail.pure fun _ => hoptP.2
  · simp only [↓reduceIte]; exact PureSail.pure fun h => by cases h

private theorem pureSail_getCapLength (c : Capability) : PureSail (getCapLength c) :=
  PureSail.bind (pureSail_getCapBounds c) fun b _ => by
    cases b; exact PureSail.pure trivial
    exact PureSail.bind (PureSail.assert _ _) fun _ _ => PureSail.pure trivial

private theorem pureSail_getRepresentableAlignmentMask (len : BitVec 64) :
    PureSail (getRepresentableAlignmentMask len) := by
  unfold getRepresentableAlignmentMask; dsimp only; split
  · exact PureSail.bind (PureSail.assert _ _) fun _ _ => PureSail.pure trivial
  · exact PureSail.pure trivial

private theorem pureSail_encdec_ybndsw_imm_forwards (uimm9 : BitVec 9) :
    PureSail (encdec_ybndsw_imm_forwards uimm9) := by
  unfold encdec_ybndsw_imm_forwards; dsimp only
  repeat (split; · exact PureSail.pure trivial)
  intro s a s' hrun
  simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
        MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

theorem unpackPerms_and_sub (p : ArchPerms) (g : BitVec 1) (sd : BitVec 4) (mask : BitVec 64) :
    let (p', g', sd') := unpackPerms (packPerms p g sd &&& mask)
    archPermsLeq p' p = true ∧ (g' &&& g) = g' ∧ (sd' &&& sd) = sd' ∧ g'.toNat ≤ g.toNat := by
  have hsdp : ∀ v : BitVec 64, _get_BitPerms_SDP v = BitVec.extractLsb' 6 4 v := fun _ => rfl
  rw [packPerms_eq_bv]; rcases p with ⟨_, _, _, _, _, _, _, _⟩
  dsimp only [unpackPerms, archPermsLeq]; rw [hsdp]
  dsimp only [_get_BitPerms_ASR, _get_BitPerms_X, _get_BitPerms_R, _get_BitPerms_W, _get_BitPerms_C,
              _get_BitPerms_LM, _get_BitPerms_SL, _get_BitPerms_LG, _get_BitPerms_G,
              Sail.BitVec.extractLsb, BitVec.extractLsb]
  have h1 : ∀ (a b : BitVec 1), (a &&& b) = a → a.toNat ≤ b.toNat := by decide
  have hbb : ∀ (x : BitVec 1), bool_bits_backwards x = (x == 1#1) := by decide
  exact ⟨by simp only [hbb]; bv_decide, by bv_decide, by bv_decide, h1 _ _ (by bv_decide)⟩

theorem capLeq_sealCap {c : Capability} (hwf : capWellFormed c)
    (hb : c.tag = true → ∃ b t, capBounds c = some (b, t)) : capLeq (sealCap c) c := by
  intro ht; obtain ⟨b, t, hbt⟩ := hb ht; obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  exact ⟨ht, fun ht' => hwf ht', hwf, ⟨b, t, b, t, hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
         ⟨_, _, hp, hp, permsLeq_refl _⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem capLeq_of_capIsSubset {c0 c1 : Capability} (ht1 : c1.tag = true) (huns1 : c1.sealed = false)
    (hsub : capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
      (∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧ b1 ≤ b0 ∧ t0 ≤ t1) ∧
      (∃ p0 p1, capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧ permsLeq p0 p1) ∧
      c0.g.toNat ≤ c1.g.toNat) : capLeq { c0 with tag := true } c1 := by
  obtain ⟨hm0, hm1, hb, hp, hgle⟩ := hsub
  exact fun _ => ⟨ht1, fun _ => hm0, fun _ => hm1, hb, hp, hgle, fun hs1 => by rw [huns1] at hs1; cases hs1⟩

private theorem cap_sealCap_linkCap (U : UnprivCapInv) {pcc linkCap : Capability} {addr : BitVec 64}
    (hpcc : U.cap pcc) (hnew : linkCap = { pcc with address := addr })
    (hrep : ∃ base top, capBounds pcc = some (base, top) ∧ capBounds linkCap = some (base, top) ∧
      capIsMalformed pcc = false ∧ capIsMalformed linkCap = false)
    (huns : Functions.not (capIsSealed linkCap) = true) : U.cap (sealCap linkCap) := by
  obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep
  refine U.downward hpcc (fun _ => hm2) (fun hcan => by unfold sealCap; rw [hnew]; exact hcan) fun ht' => ?_
  have ht_pcc : pcc.tag = true := by rw [hnew] at ht'; exact ht'
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf (fun _ => hm1) ht_pcc
  refine ⟨ht_pcc, fun _ => hm2, fun _ => hm1, ⟨base, top, base, top, hb2, hb1, Nat.le_refl _, Nat.le_refl _⟩,
          ⟨_, _, by rw [← hp, hnew]; rfl, hp, permsLeq_refl _⟩,
          by unfold sealCap; rw [hnew]; exact Nat.le_refl _, fun hs => ?_⟩
  unfold capIsSealed at huns; rw [hnew, hs] at huns; simp [Functions.not] at huns

/-! ### 2. Groups A & B: Inspection, Untagged Construction, Copy & Address Manipulation -/

theorem execute_YTYPER_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YTYPER rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YTAGR_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YTAGR rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YHIR_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YHIR rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YEQ_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YEQ rd rs1 rs2) :=
  PreservesInv.bind (U.rY_bits rs1) fun _ _ =>
    PreservesInv.bind (U.rY_bits rs2) fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YTOPR_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YTOPR rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun c _ =>
    PreservesInv.bind (U.liftPure (PureSail.bind (pureSail_getCapBounds c) fun b _ => by cases b <;> exact PureSail.pure (Q := fun _ => True) trivial))
      fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YSS_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YSS rd rs1 rs2) :=
  PreservesInv.bind (U.rY_bits rs1) fun c1 _ => PreservesInv.bind (U.rY_bits rs2) fun c2 _ =>
    PreservesInv.bind (U.liftPure (PureSail.andM (PureSail.pure trivial) ((pureSail_capIsSubset c2 c1).weaken fun _ _ => trivial)))
      fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YPERMR_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YPERMR rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun c _ => PreservesInv.bind (U.liftPure (pureSail_getCapPermsLegalized c))
    fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YMODER_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YMODER rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun c _ => PreservesInv.bind (U.liftPure (pureSail_getCapMode c))
    fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YLENR_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YLENR rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun c _ => PreservesInv.bind (U.liftPure (pureSail_getCapLength c))
    fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YBASER_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YBASER rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun c _ =>
    PreservesInv.bind (U.liftPure (PureSail.bind (pureSail_getCapBoundsBits c) fun b _ => by cases b <;> exact PureSail.pure (Q := fun _ => True) trivial))
      fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YAMASK_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YAMASK rd rs1) :=
  PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs1)) fun len _ =>
    PreservesInv.bind (U.liftPure (pureSail_getRepresentableAlignmentMask len))
      fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial
theorem execute_YHIW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YHIW rd rs1 rs2) :=
  PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs1)) fun _ _ =>
    PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun _ _ =>
      PreservesInv.bind (U.wY_bits rd (U.untagged _ rfl (capCanonical_bitsToCap false _))) fun _ _ => PreservesInv.pure trivial

theorem execute_YMV_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YMV rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun _ hc => PreservesInv.bind (U.wY_bits rd hc) fun _ _ => PreservesInv.pure trivial
theorem execute_YADDRW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YADDRW rd rs1 rs2) :=
  PreservesInv.bind (U.rY_bits rs1) fun c hc => PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun addr _ =>
    PreservesInv.bind (U.liftPure (pureSail_setCapAddrChecked_full c addr false)) fun _ ⟨hwf, hle, _, _, hcan⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hcan hle)) fun _ _ => PreservesInv.pure trivial
theorem execute_YADDI_inv (U : UnprivCapInv) (rd rs1 : regidx) (imm : BitVec 12) : PreservesInv U.inv (execute_YADDI rd rs1 imm) :=
  PreservesInv.bind (U.rY_bits rs1) fun c hc => PreservesInv.bind (U.liftPure (pureSail_incCapAddrChecked c _))
    fun _ ⟨hwf, hle, hcan⟩ => PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hcan hle)) fun _ _ => PreservesInv.pure trivial
theorem execute_YADD_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YADD rd rs1 rs2) :=
  PreservesInv.bind (U.rY_bits rs1) fun c hc => PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun delta _ =>
    PreservesInv.bind (U.liftPure (pureSail_incCapAddrChecked c delta)) fun _ ⟨hwf, hle, hcan⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hcan hle)) fun _ _ => PreservesInv.pure trivial
theorem execute_ZBA_Y_RTYPE_inv (U : UnprivCapInv) (rs2 rs1 rd : regidx) (op : brop_zba_y) :
    PreservesInv U.inv (execute_ZBA_Y_RTYPE rs2 rs1 rd op) :=
  PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs1)) fun _ _ => PreservesInv.bind (U.rY_bits rs2) fun c hc =>
    PreservesInv.bind (U.liftPure (pureSail_incCapAddrChecked c _)) fun _ ⟨hwf, hle, hcan⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hcan hle)) fun _ _ => PreservesInv.pure trivial
theorem execute_ZBA_Y_RTYPEUW_inv (U : UnprivCapInv) (rs2 rs1 rd : regidx) (op : bropw_zba_y) :
    PreservesInv U.inv (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op) :=
  PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs1)) fun _ _ => PreservesInv.bind (U.rY_bits rs2) fun c hc =>
    PreservesInv.bind (U.liftPure (pureSail_incCapAddrChecked c _)) fun _ ⟨hwf, hle, hcan⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hcan hle)) fun _ _ => PreservesInv.pure trivial

/-! ### 3. Groups C & D: Sealing, Building, Unsealing, Mode & Permissions -/

theorem execute_YSEALE_inv (U : UnprivCapInv) (rd rs2 : regidx) : PreservesInv U.inv (execute_YSEALE rd rs2) := by
  unfold execute_YSEALE
  refine PreservesInv.bind (U.rY_bits rs2) fun c hc =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  cases (capIsSealed c || capIsMalformed c)
  · rw [show clearTagIf c false = c by simp [clearTagIf, Functions.not]]
    exact U.downwardOf _ c hc ⟨id, id, fun hwf hb => capLeq_sealCap hwf hb⟩
  · exact U.downward hc (capWellFormed_of_tag_false (by simp [sealCap, clearTagIf, Functions.not])) id
      (capLeq_of_untagged (by simp [sealCap, clearTagIf, Functions.not]) c)

theorem execute_YBLD_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YBLD rd rs1 rs2) := by
  unfold execute_YBLD
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 => PreservesInv.bind (U.rY_bits rs2) fun c2 hc2 =>
    PreservesInv.bind (U.liftPure (PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.andM_both (PureSail.pure id) fun _ => pureSail_capIsSubset c2 c1)) fun tag htag =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  cases tag
  · exact U.downward hc2 (capWellFormed_of_tag_false rfl) id (capLeq_of_untagged rfl c2)
  · obtain ⟨ht1, huns1, hsub⟩ := htag rfl
    exact U.downward_pair { c2 with tag := true } c1 c2 hc1 hc2 (fun _ => hsub.1) id
      (capLeq_of_capIsSubset ht1 (by unfold capIsSealed at huns1; simpa [Functions.not] using huns1) hsub)

theorem execute_YUNSEALS_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YUNSEALS rd rs1 rs2) := by
  unfold execute_YUNSEALS
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 => PreservesInv.bind (U.rY_bits rs2) fun c2 hc2 =>
    PreservesInv.bind (U.liftPure (PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.andM_both (PureSail.pure id) fun _ => PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.andM_both (PureSail.pure id) fun _ => pureSail_capIsSubset { c2 with sealed := false } c1)) fun tag htag =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  cases tag
  · exact U.downward hc2 (capWellFormed_of_tag_false rfl) id (capLeq_of_untagged rfl c2)
  · obtain ⟨ht1, _, huns1, _, hsub⟩ := htag rfl
    exact U.downward_pair { c2 with sealed := false, tag := true } c1 c2 hc1 hc2 (fun _ => hsub.1) id
      (capLeq_of_capIsSubset ht1 (by unfold capIsSealed at huns1; simpa [Functions.not] using huns1) hsub)

theorem execute_YMODEW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YMODEW rd rs1 rs2) := by
  unfold execute_YMODEW
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 =>
    PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun _ _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (U.liftPure (pureSail_canX _)) fun _ _ => ?_
  have hc1' := U.clearTagIf_cap hc1 (capIsSealed c1 || capIsMalformed c1)
  have huns' : (clearTagIf c1 (capIsSealed c1 || capIsMalformed c1)).tag = true →
      (clearTagIf c1 (capIsSealed c1 || capIsMalformed c1)).sealed = false := fun ht => by
    have h := (clearTagIf_tag_eq_true ht).2
    simp only [Bool.or_eq_false_iff, capIsSealed] at h; exact h.1
  split
  · exact PreservesInv.bind (U.liftPure (pureSail_setCapMode _ _)) fun _ ⟨hwf, hcan, hle⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downwardOf _ _ hc1' ⟨hwf, hcan, fun hw hb => hle hw hb huns'⟩))
        fun _ _ => PreservesInv.pure trivial
  · exact PreservesInv.bind (U.wY_bits rd hc1') fun _ _ => PreservesInv.pure trivial

theorem execute_YMODESW_inv (U : UnprivCapInv) (mode : PointerMode) : PreservesInv U.inv (execute_YMODESW mode) := by
  unfold execute_YMODESW; simp only [bind_assoc]
  refine PreservesInv.bind U.readPCC fun pcc _ => PreservesInv.bind (U.liftPure (pureSail_getCapMode pcc)) fun _ _ => ?_
  split
  · simp only [bind_assoc]
    exact PreservesInv.bind U.readPCC fun pcc2 hpcc2 =>
      PreservesInv.bind (U.liftPure (pureSail_setCapMode pcc2 mode)) fun _ ⟨hwf, hcan, hle⟩ =>
        PreservesInv.bind (U.set_next_pcc (U.downward_pcc _ pcc2 hpcc2 hwf hcan hle))
          fun _ _ => PreservesInv.pure trivial
  · simp only [pure_bind]; exact PreservesInv.pure trivial

theorem execute_YPERMC_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YPERMC rd rs1 rs2) := by
  unfold execute_YPERMC
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 =>
    PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun mask _ =>
    PreservesInv.bind (U.liftPure (pureSail_getCapPermsLegalized_eq c1)) fun oldPerms holdPerms => ?_
  unfold setArchPerms; simp only [bind_assoc]
  refine PreservesInv.bind (U.liftPure (pureSail_getCapMode c1)) fun mode _ =>
    PreservesInv.bind (U.liftPure (pureSail_setCapPermsAndMode c1 _ mode)) fun c' ⟨heq, _, hwf_imp, hpack'⟩ => ?_
  simp only [pure_bind]
  let new_ap := (unpackPerms (oldPerms &&& Complement.complement mask)).1
  let new_g := (unpackPerms (oldPerms &&& Complement.complement mask)).2.1
  let new_sd := (unpackPerms (oldPerms &&& Complement.complement mask)).2.2
  let finalCap := clearTagIf { c' with g := new_g, sd_perms := new_sd }
    ((capIsSealed c1 && ((c'.ap_p != c1.ap_p) || (new_sd != c1.sd_perms))) || capIsMalformed c1)
  have hcan_final : CapCanonical c1 → CapCanonical finalCap := fun hcan => by
    unfold finalCap clearTagIf; dsimp only; rw [heq]; exact hcan
  refine PreservesInv.bind (U.wY_bits rd (U.downwardOf finalCap c1 hc1 ⟨fun _ ht' => ?_, hcan_final, fun _ hb ht' => ?_⟩))
    fun _ _ => PreservesInv.pure trivial
  · obtain ⟨ht_c', hcond⟩ := clearTagIf_tag_eq_true ht'
    simp only [Bool.or_eq_false_iff] at hcond
    exact hwf_imp (fun _ => hcond.2) ht_c'
  · obtain ⟨ht_c', hcond⟩ := clearTagIf_tag_eq_true ht'
    simp only [Bool.or_eq_false_iff] at hcond
    have hm1 : capIsMalformed c1 = false := hcond.2
    have ht1 : c1.tag = true := by rw [heq] at ht_c'; exact ht_c'
    have hm_c' : capIsMalformed c' = false := hwf_imp (fun _ => hm1) ht_c'
    obtain ⟨b, t, hbt⟩ := hb ht1
    obtain ⟨p1, hp1, _⟩ := capPackedPerms_some_of_wf (fun _ => hm1) ht1
    have hold_eq : oldPerms = packPerms p1 c1.g c1.sd_perms := by
      have h1 := holdPerms hm1; rw [hp1] at h1; exact (Option.some.inj h1).symm
    have ⟨hp_sub, hg_sub, hsd_sub, hgle⟩ := hold_eq ▸ unpackPerms_and_sub p1 c1.g c1.sd_perms (Complement.complement mask)
    have hbt' : capBounds c' = some (b, t) := by rw [heq, capBounds_with_ap_p c1 c'.ap_p hm1 (by rw [← heq]; exact hm_c'), hbt]
    have hp_final : capPackedPerms finalCap = some (packPerms (legalizePermsAndMode new_ap mode).1 new_g new_sd) := by
      have hpc' := hpack' hm_c'; unfold capPackedPerms at hpc' ⊢
      cases hget : (getArchPerms c').run default with
      | error _ _ => rw [hget] at hpc'; cases hpc'
      | ok opt _ =>
        rw [hget] at hpc'
        cases opt with
        | none => cases hpc'
        | some p_dec =>
          have hp_eq : p_dec = (legalizePermsAndMode new_ap mode).1 := by
            dsimp only at hpc'; rw [show c'.g = c1.g by rw [heq], show c'.sd_perms = c1.sd_perms by rw [heq]] at hpc'
            exact packPerms_inj (Option.some.inj hpc')
          change (match (getArchPerms c').run default with | .ok (some p) _ => some (packPerms p new_g new_sd) | _ => none) = _
          rw [hget, hp_eq]
    have hcb_final : capBounds finalCap = some (b, t) := hbt'
    exact ⟨ht1, fun _ => hm_c', fun _ => hm1, ⟨b, t, b, t, hcb_final, hbt, Nat.le_refl _, Nat.le_refl _⟩,
           ⟨_, _, hp_final, hp1, permsLeq_packPerms (archPermsLeq_trans (legalizePermsAndMode_sub new_ap mode) hp_sub) hg_sub hsd_sub⟩, hgle,
           fun hs1 => by
             have hmod : c'.ap_p = c1.ap_p ∧ new_sd = c1.sd_perms := by
               have h1 := hcond.1
               simp only [capIsSealed, hs1, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1
               exact h1
             refine ⟨?_, ?_, hmod.1, hmod.2, hcb_final.trans hbt.symm⟩
             · unfold finalCap clearTagIf; dsimp only; rw [heq]; exact hs1
             · unfold finalCap clearTagIf; dsimp only; rw [heq]⟩

/-! ### 4. Group E: Bounds Narrowing (`YBNDSWI`, `YBNDSW`, `YBNDSRW`) -/

/-- Bounds-narrowing closure property needed by `YBNDS*` for any `UnprivCapInv`:
    trivially holds for `.wf`/`.fullWF`, and follows directly from `setCapBounds_monotonic_canonical`
    and `capCanonical_setCapBounds` for `.unpriv Auth s0` — using `StateCanonical` with ZERO `hcan`! -/
def BoundsNarrowingClosed (U : UnprivCapInv) : Prop :=
  ∀ (c newCap : Capability) (len : CapLenBits) (exact : Bool) (s s' : State) (extra : Bool),
    U.cap c →
    len.toNat < 2 ^ 64 →
    (inCapBoundsNoWrap c c.address (BitVec.toNatInt len)).run s = EStateM.Result.ok true s' →
    setCapBounds c c.address ((zero_extend (m := 65) c.address) + len) = (exact, newCap) →
    U.cap (clearTagIf newCap (extra || (capIsMalformed newCap || capIsSealed newCap)))

theorem boundsNarrowingClosed_wf : BoundsNarrowingClosed UnprivCapInv.wf :=
  fun _ _ _ _ _ _ _ _ _ _ _ => capWellFormed_clearTagIf_malformed_mid _ _ _

private theorem zero_extend_65_add_ge (addr : BitVec 64) (len : CapLenBits) (hlen : len.toNat < 2 ^ 64) :
    addr.toNat ≤ ((zero_extend (m := 65) addr) + len).toNat := by
  have ha : addr.toNat < 2 ^ 64 := addr.isLt
  have hze : (zero_extend (m := 65) addr).toNat = addr.toNat := by
    unfold zero_extend Sail.BitVec.zeroExtend
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hze, Nat.mod_eq_of_lt (by omega)]; omega

theorem boundsNarrowingClosed_unpriv (Auth : AuthoritySet) (s0 : State) :
    BoundsNarrowingClosed (UnprivCapInv.unpriv Auth s0) := by
  intro c newCap len exact s s' extra ⟨hc_auth, hc_can⟩ hlen_lt hin hset
  have hcan_new : CapCanonical newCap := by
    have hle := zero_extend_65_add_ge c.address len hlen_lt
    have := capCanonical_setCapBounds c c.address ((zero_extend (m := 65) c.address) + len) hle
    rw [hset] at this; exact this
  refine ⟨Auth.downward _ c hc_auth fun ht' => ?_, hcan_new⟩
  obtain ⟨ht_new, hcond⟩ := clearTagIf_tag_eq_true ht'
  simp only [Bool.or_eq_false_iff] at hcond
  obtain ⟨_, hm_new, huns_new⟩ := hcond
  have hfields : newCap.tag = c.tag ∧ newCap.ap_p = c.ap_p ∧ newCap.g = c.g ∧
      newCap.sd_perms = c.sd_perms ∧ newCap.sealed = c.sealed := by
    have heq : newCap = (setCapBounds c c.address ((zero_extend (m := 65) c.address) + len)).2 := by rw [hset]
    rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ht_c : c.tag = true := hfields.1 ▸ ht_new
  have hwf_c := Auth.wellFormed c hc_auth
  obtain ⟨b1, t1, b2, t2, hb1, hb2, hbl, htu⟩ :=
    setCapBounds_monotonic_canonical c newCap c.address len exact s s' hc_can hwf_c ht_c hin hset hm_new
  obtain ⟨p, hp, hget⟩ := capPackedPerms_some_of_wf hwf_c ht_c
  have hp_new : capPackedPerms (clearTagIf newCap (extra || (capIsMalformed newCap || capIsSealed newCap))) =
      some (packPerms p c.g c.sd_perms) := by
    unfold capPackedPerms; unfold getArchPerms getCapPermsAndMode at hget ⊢
    simp only [hwf_c ht_c, show capIsMalformed (clearTagIf newCap _) = false from hm_new,
               Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hget ⊢
    rw [show (clearTagIf newCap _).ap_p = c.ap_p from hfields.2.1,
        show (clearTagIf newCap _).g = c.g from hfields.2.2.1,
        show (clearTagIf newCap _).sd_perms = c.sd_perms from hfields.2.2.2.1]
    cases hdec : (ap_p_decode c.ap_p) default with
    | error _ _ => rw [hdec] at hget; cases hget
    | ok _ _ => rw [hdec] at hget; cases hget; rfl
  exact ⟨ht_c, fun _ => hm_new, hwf_c, ⟨b1, t1, b2, t2, hb1, hb2, hbl, htu⟩,
         ⟨_, _, hp_new, hp, permsLeq_refl _⟩, by unfold clearTagIf; rw [hfields.2.2.1]; exact Nat.le_refl _,
         fun hs_c => by unfold capIsSealed at huns_new; rw [hfields.2.2.2.2, hs_c] at huns_new; cases huns_new⟩

private theorem inCapBoundsNoWrap_inv (U : UnprivCapInv) (c1 : Capability) (len : Nat) :
    PreservesInv U.inv (inCapBoundsNoWrap c1 c1.address len)
      (fun inB => inB = true → ∃ s s', (inCapBoundsNoWrap c1 c1.address len).run s = EStateM.Result.ok true s') :=
  fun s a s' hinv hrun =>
    ⟨(pureSail_inCapBoundsNoWrap c1 _ _).toStateEq s a s' hrun ▸ hinv,
     fun ha => ⟨s, s', ha ▸ hrun⟩⟩

private theorem finish_ybnds_inv {U : UnprivCapInv} (hb : BoundsNarrowingClosed U)
    {c1 : Capability} (hc1 : U.cap c1) (len : CapLenBits) (hlen_lt : len.toNat < 2 ^ 64) (inB : Bool)
    (hinB : inB = true → ∃ s s', (inCapBoundsNoWrap c1 c1.address (BitVec.toNatInt len)).run s = EStateM.Result.ok true s')
    (cond : Bool) (hfalse : inB = false → cond = true) :
    U.cap (clearTagIf (setCapBounds c1 c1.address ((zero_extend (m := 65) c1.address) + len)).2
      (cond || (capIsMalformed (setCapBounds c1 c1.address ((zero_extend (m := 65) c1.address) + len)).2 ||
                capIsSealed (setCapBounds c1 c1.address ((zero_extend (m := 65) c1.address) + len)).2))) := by
  cases inB
  · exact U.untagged _ (by simp [clearTagIf, Functions.not, hfalse rfl])
      (capCanonical_setCapBounds c1 c1.address _ (zero_extend_65_add_ge c1.address len hlen_lt))
  · obtain ⟨s1, s2, hrun⟩ := hinB rfl
    exact hb c1 _ len _ s1 s2 _ hc1 hlen_lt hrun rfl

private theorem toNatInt_zero_extend_65 (len : BitVec 64) :
    BitVec.toNatInt (zero_extend (m := 65) len) = BitVec.toNatInt len := by
  unfold zero_extend BitVec.toNatInt Sail.BitVec.zeroExtend
  simp only [BitVec.toNat_setWidth]
  exact congrArg Int.ofNat (Nat.mod_eq_of_lt (Nat.lt_trans len.isLt (by decide)))

private theorem zero_extend_65_lt {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    (zero_extend (m := 65) x).toNat < 2 ^ 64 := by
  unfold zero_extend Sail.BitVec.zeroExtend
  rw [BitVec.toNat_setWidth]
  have h1 : x.toNat < 2 ^ n := x.isLt
  have h2 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hn
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem execute_YBNDSRW_inv (U : UnprivCapInv) (hb : BoundsNarrowingClosed U) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YBNDSRW rd rs1 rs2) := by
  unfold execute_YBNDSRW
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 =>
    PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun len _ =>
    PreservesInv.bind (PreservesInv.assertAny _ _) fun _ _ =>
    PreservesInv.bind (inCapBoundsNoWrap_inv U c1 _) fun inB hinB =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  exact finish_ybnds_inv hb hc1 (zero_extend (m := 65) len) (zero_extend_65_lt (by omega) len)
    inB (by simpa [toNatInt_zero_extend_65] using hinB) _ fun h => by simp [h, Functions.not]

theorem execute_YBNDSW_inv (U : UnprivCapInv) (hb : BoundsNarrowingClosed U) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YBNDSW rd rs1 rs2) := by
  unfold execute_YBNDSW
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 =>
    PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun len _ =>
    PreservesInv.bind (PreservesInv.assertAny _ _) fun _ _ =>
    PreservesInv.bind (inCapBoundsNoWrap_inv U c1 _) fun inB hinB =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  exact finish_ybnds_inv hb hc1 (zero_extend (m := 65) len) (zero_extend_65_lt (by omega) len)
    inB (by simpa [toNatInt_zero_extend_65] using hinB) _ fun h => by simp [h, Functions.not]

theorem execute_YBNDSWI_inv (U : UnprivCapInv) (hb : BoundsNarrowingClosed U) (rd rs1 : regidx) (uimm9 : BitVec 9) :
    PreservesInv U.inv (execute_YBNDSWI rd rs1 uimm9) := by
  unfold execute_YBNDSWI
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 =>
    PreservesInv.bind (U.liftPure (PureSail.bind (pureSail_encdec_ybndsw_imm_forwards uimm9) fun imm13 _ =>
      PureSail.pure (Q := fun len : CapLenBits => len.toNat < 2 ^ 64) (zero_extend_65_lt (by omega) imm13))) fun len hlen_lt =>
    PreservesInv.bind (inCapBoundsNoWrap_inv U c1 _) fun inB hinB =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  have heq : ∀ a b c : Bool, (a || (b || c)) = ((a || b) || c) := by decide
  rw [heq]
  exact finish_ybnds_inv hb hc1 len hlen_lt inB hinB _ fun h => by simp [h, Functions.not]

/-! ### 5. Group F: Control-Flow, PC-Relative & Sentry Invocation Discipline -/

theorem execute_AUIPC_capmode_inv (U : UnprivCapInv) (imm : BitVec 20) (rd : regidx) :
    PreservesInv U.inv (execute_AUIPC_capmode imm rd) := by
  unfold execute_AUIPC_capmode
  refine PreservesInv.bind U.readPCC fun pcc hpcc =>
    PreservesInv.bind (U.liftStateEq (StateEq.readReg Register.PC)) fun _ _ =>
    PreservesInv.bind (U.liftPure (pureSail_setCapAddr pcc _)) fun pair ⟨hnew, hrep⟩ =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  refine U.downward_pcc (clearTagIf pair.2 (Functions.not pair.1)) pcc hpcc
    (fun _ ht => by
      have h := (clearTagIf_tag_eq_true ht).2
      simp only [Functions.not, Bool.not_eq_false'] at h
      obtain ⟨_, _, _, _, _, hm2⟩ := hrep h
      exact hm2)
    (fun hcan => by unfold clearTagIf; rw [hnew]; exact hcan)
    (fun _ _ hns ht => ?_)
  obtain ⟨ht2, hcond⟩ := clearTagIf_tag_eq_true ht
  simp only [Functions.not, Bool.not_eq_false'] at hcond
  have hclear : clearTagIf pair.2 (Functions.not pair.1) = pair.2 := by
    cases pair.2; simp [clearTagIf, Functions.not, hcond]
  rw [hclear]
  obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep hcond
  have ht_pcc : pcc.tag = true := by rw [hnew] at ht2; exact ht2
  have hwf1 : capWellFormed pcc := fun _ => hm1
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf1 ht_pcc
  refine ⟨ht_pcc, fun _ => hm2, hwf1,
          ⟨base, top, base, top, hb2, hb1, Nat.le_refl _, Nat.le_refl _⟩,
          ⟨_, _, by rw [hnew]; exact hp, hp, permsLeq_refl _⟩,
          by rw [hnew]; exact Nat.le_refl _, fun hs => ?_⟩
  rw [hns ht_pcc] at hs; cases hs

theorem execute_AUIPC_capmode_wf (imm : BitVec 20) (rd : regidx) :
    PreservesWF (execute_AUIPC_capmode imm rd) :=
  execute_AUIPC_capmode_inv UnprivCapInv.wf imm rd

theorem execute_JAL_capmode_inv (U : UnprivCapInv) (imm : BitVec 21) (rd : regidx) :
    PreservesInv U.inv (execute_JAL_capmode imm rd) := by
  unfold execute_JAL_capmode
  refine PreservesInv.bind (U.liftStateEq (StateEq.readReg Register.PC)) fun _ _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (U.liftStateEq (StateEq.andM (StateEq.pure _)
    (StateEq.bind (stateEq_currentlyEnabled .Ext_Zca) fun _ => StateEq.pure _))) fun misalign _ => ?_
  cases misalign
  · exact PreservesInv.bind U.readPCC fun pcc hpcc =>
      PreservesInv.bind (U.liftStateEq (StateEq.readReg Register.nextPC)) fun npc _ =>
      PreservesInv.bind (U.liftPure (pureSail_setCapAddr pcc npc)) fun ⟨success, _⟩ ⟨hnew, hrep⟩ =>
      PreservesInv.bind (PreservesInv.assertAny success _) fun _ hsucc =>
      PreservesInv.bind (PreservesInv.assertAny _ _) fun _ huns =>
      PreservesInv.bind (U.wY_bits rd (cap_sealCap_linkCap U (U.pcc_to_cap hpcc) hnew (hrep hsucc) huns)) fun _ _ =>
      PreservesInv.bind (U.set_next_pc _) fun _ _ => PreservesInv.pure trivial
  · exact PreservesInv.pure trivial

theorem execute_JALR_capmode_inv (U : UnprivCapInv) (hunseal : ∀ c, U.cap c → U.cap (unsealCap c))
    (imm : BitVec 12) (rs1 rd : regidx) : PreservesInv U.inv (execute_JALR_capmode imm rs1 rd) := by
  unfold execute_JALR_capmode
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 =>
    PreservesInv.bind (U.liftStateEq (StateEq.andM (StateEq.pure _)
      (StateEq.bind (stateEq_currentlyEnabled .Ext_Zca) fun _ => StateEq.pure _))) fun misalign _ => ?_
  cases misalign
  · refine PreservesInv.bind U.readPCC fun pcc hpcc =>
      PreservesInv.bind (U.liftStateEq (StateEq.readReg Register.nextPC)) fun npc _ =>
      PreservesInv.bind (U.liftPure (pureSail_setCapAddr pcc npc)) fun ⟨success, _⟩ ⟨hnew, hrep⟩ =>
      PreservesInv.bind (PreservesInv.assertAny success _) fun _ hsucc =>
      PreservesInv.bind (PreservesInv.assertAny _ _) fun _ huns =>
      PreservesInv.bind (U.wY_bits rd (cap_sealCap_linkCap U (U.pcc_to_cap hpcc) hnew (hrep hsucc) huns)) fun _ _ =>
      PreservesInv.bind (U.set_next_pc _) fun _ _ =>
      PreservesInv.bind (U.liftPure (pureSail_setCapAddrChecked_full _ _ false)) fun _ ⟨hwf, hle, _, _, hcan⟩ =>
      PreservesInv.bind (U.set_next_pcc (U.downward ?_ hwf hcan hle)) fun _ _ => PreservesInv.pure trivial
    split
    · exact hunseal c1 hc1
    · exact hc1
  · exact PreservesInv.pure trivial

/-- **Sentry Invocation Discipline** post-state predicate for `JALR_capmode` (NO `hsentry` on `Auth`!). -/
def UnprivInvOrSentry (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (s' : State) : Prop :=
  (∀ (r : Register) (v : RegisterType r),
    s'.regs.get? r = some v →
    match r with
    | .nextPCC =>
        Auth.holds v ∨
        (imm = 0#12 ∧
         ∃ c1, Auth.holds c1 ∧ c1.tag = true ∧ c1.sealed = true ∧
           BitVec.access c1.address 0 = 0#1 ∧ v.address = c1.address ∧ capLeq v (unsealCap c1))
    | r => RegBoundedBy Auth r v) ∧
  StateCanonical s' ∧
  PrivCsrsEq s0 s'

theorem UnprivInv.toOrSentry {Auth : AuthoritySet} {s0 s' : State} {imm : BitVec 12}
    (h : UnprivInv Auth s0 s') : UnprivInvOrSentry Auth s0 imm s' :=
  ⟨fun r v hget => by have hr := h.1 r v hget; cases r with | nextPCC => exact Or.inl hr | _ => exact hr,
   h.2.1, h.2.2⟩

private theorem UnprivInvOrSentry.elim {Auth : AuthoritySet} {s0 s' : State} {imm : BitVec 12}
    (h : UnprivInvOrSentry Auth s0 imm s')
    (hnext : ∀ v, imm = 0#12 → (∃ c1, Auth.holds c1 ∧ c1.tag = true ∧ c1.sealed = true ∧
      BitVec.access c1.address 0 = 0#1 ∧ v.address = c1.address ∧ capLeq v (unsealCap c1)) → Auth.holds v) :
    UnprivInv Auth s0 s' :=
  ⟨fun r v hget => by
    have hr := h.1 r v hget
    cases r with
    | nextPCC => rcases hr with h1 | ⟨h0, hc⟩; exact h1; exact hnext v h0 hc
    | _ => exact hr, h.2.1, h.2.2⟩

private theorem set_next_pcc_orSentry (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12)
    {pcc : Capability} (hcan : CapCanonical pcc)
    (hpcc : Auth.holds pcc ∨
      (imm = 0#12 ∧ ∃ c1, Auth.holds c1 ∧ c1.tag = true ∧ c1.sealed = true ∧
        BitVec.access c1.address 0 = 0#1 ∧ pcc.address = c1.address ∧ capLeq pcc (unsealCap c1))) :
    Hoare (UnprivInv Auth s0) (set_next_pcc pcc) (fun _ => UnprivInvOrSentry Auth s0 imm) := by
  intro s res s' hinv hrun
  unfold set_next_pcc at hrun
  obtain ⟨c', s1, hconv, hwr⟩ := bind_ok_elim hrun
  obtain ⟨rfl, rfl, _⟩ := pureSail_convertInvalidAddrCap pcc s c' s1 hconv
  rw [writeReg_ok_elim hwr]
  refine ⟨fun r v hget => ?_, regPredInv_insert hinv.2.1 Register.nextPCC c' hcan, fun r hpriv => ?_⟩
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i hb; have heq : Register.nextPCC = r := eq_of_beq hb; subst heq; cases hget; exact hpcc
    · have hr := hinv.1 r v hget; cases r with | nextPCC => exact Or.inl hr | _ => exact hr
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]
    have hne : (Register.nextPCC == r) = false := by cases r <;> simp [isPrivCapCsr] at hpriv ⊢
    simpa [hne] using hinv.2.2 r hpriv

private theorem hoare_bind_inv {P : State → Prop} {α β : Type} {Q : α → Prop} {R : β → State → Prop}
    {m : SailM α} {f : α → SailM β} (hm : PreservesInv P m Q) (hf : ∀ a, Q a → Hoare P (f a) R) :
    Hoare P (m >>= f) R :=
  Hoare.bind (Hoare.ofPreservesInv hm) fun a s b s' ⟨hp, hq⟩ hrun => hf a hq s b s' hp hrun

private theorem bitvec_update_bit0_eq (x : BitVec 64) (h0 : BitVec.access x 0 = 0#1) :
    BitVec.update x 0 0#1 = x := by
  have hx0 : x[0] = false := by simp only [BitVec.access] at h0; cases hx : x[0] <;> simp [hx] at h0 ⊢
  simp only [BitVec.update, Sail.BitVec.updateSubrange']; bv_decide

/-- **Theorem (Sentry Invocation Discipline for `JALR_capmode` — NO `hsentry` on `Auth`!)** -/
theorem execute_JALR_capmode_sentry_discipline (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (rs1 rd : regidx) :
    ∀ s res s', UnprivInv Auth s0 s →
      (execute_JALR_capmode imm rs1 rd).run s = EStateM.Result.ok res s' →
      UnprivInvOrSentry Auth s0 imm s' := by
  change Hoare (UnprivInv Auth s0) (execute_JALR_capmode imm rs1 rd) (fun _ => UnprivInvOrSentry Auth s0 imm)
  let U := UnprivCapInv.unpriv Auth s0
  unfold execute_JALR_capmode
  refine hoare_bind_inv (U.rY_bits rs1) fun c1 ⟨hc1_auth, hc1_can⟩ =>
    hoare_bind_inv (U.liftStateEq (StateEq.andM (StateEq.pure _)
      (StateEq.bind (stateEq_currentlyEnabled .Ext_Zca) fun _ => StateEq.pure _))) fun misalign _ => ?_
  cases misalign
  · refine hoare_bind_inv U.readPCC fun pcc hpcc =>
      hoare_bind_inv (U.liftStateEq (StateEq.readReg Register.nextPC)) fun npc _ =>
      hoare_bind_inv (U.liftPure (pureSail_setCapAddr pcc npc)) fun ⟨success, _⟩ ⟨hnew, hrep⟩ =>
      hoare_bind_inv (PreservesInv.assertAny success _) fun _ hsucc =>
      hoare_bind_inv (PreservesInv.assertAny _ _) fun _ huns =>
      hoare_bind_inv (U.wY_bits rd (cap_sealCap_linkCap U (U.pcc_to_cap hpcc) hnew (hrep hsucc) huns)) fun _ _ =>
      hoare_bind_inv (U.set_next_pc _) fun _ _ =>
      hoare_bind_inv (U.liftPure (pureSail_setCapAddrChecked_full _ _ false)) fun finalPcc ⟨_, hle_pcc, haddr_pcc, _, hcan_pcc⟩ =>
      Hoare.bind (set_next_pcc_orSentry Auth s0 imm ?_ ?_) fun _ => Hoare.pure fun _ h => h
    · exact hcan_pcc (by split <;> exact hc1_can)
    · by_cases hcond : ((sign_extend (m := 64) imm == zeros (n := 64)) && (BitVec.access c1.address 0 == 0#1)) = true
      · simp only [hcond, ↓reduceIte] at hle_pcc
        have ⟨hse_z, hbit0⟩ : sign_extend (m := 64) imm = zeros (n := 64) ∧ BitVec.access c1.address 0 = 0#1 := by
          simpa [Bool.and_eq_true, beq_iff_eq] using hcond
        have himm0 : imm = 0#12 := by have hse : BitVec.signExtend 64 imm = 0#64 := hse_z; bv_decide
        have hpc_eq : BitVec.update (c1.address + sign_extend (m := 64) imm) 0 0#1 = c1.address := by
          rw [hse_z, show c1.address + zeros (n := 64) = c1.address by show c1.address + 0#64 = c1.address; bv_decide]
          exact bitvec_update_bit0_eq c1.address hbit0
        cases hseal : c1.sealed with
        | false =>
          rw [show unsealCap c1 = c1 by cases c1; simp [unsealCap] at hseal ⊢; exact hseal] at hle_pcc
          exact Or.inl (Auth.downward finalPcc c1 hc1_auth hle_pcc)
        | true =>
          cases htag : c1.tag with
          | false =>
            exact Or.inl (Auth.untagged finalPcc (by cases hft : finalPcc.tag; rfl; have := (hle_pcc hft).1; simp [unsealCap, htag] at this))
          | true => exact Or.inr ⟨himm0, c1, hc1_auth, htag, hseal, hbit0, haddr_pcc.trans hpc_eq, hle_pcc⟩
      · simp only [hcond] at hle_pcc; exact Or.inl (Auth.downward finalPcc c1 hc1_auth hle_pcc)
  · exact Hoare.pure fun _ h => h.toOrSentry

/-- Corollary: whenever `imm ≠ 0#12`, `JALR_capmode` strictly preserves `UnprivInv Auth s0`
    with ZERO `hsentry` assumption! -/
theorem execute_JALR_capmode_nonzero_imm_unpriv (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (himm : imm ≠ 0#12) (rs1 rd : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_JALR_capmode imm rs1 rd) :=
  fun s res s' hinv hrun =>
    ⟨(execute_JALR_capmode_sentry_discipline Auth s0 imm rs1 rd s res s' hinv hrun).elim
      fun _ h0 _ => absurd h0 himm, trivial⟩

end CheriProofs
