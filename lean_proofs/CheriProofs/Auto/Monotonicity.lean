/-
  CheriProofs.Auto.Monotonicity
  ========================
  Per-instruction capability well-formedness and monotonicity lemmas for the
  unprivileged CHERI instructions in RV64D, proved generically over `UnprivCapInv`.
-/

import CheriProofs.Core.StateTransitions
import CheriProofs.Core.Compression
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
  cases sys_cheri_zylg <;> simp only [zeros, BitVec.zero_eq, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by simp only [hbb]; bv_decide, by bv_decide, by bv_decide, h1 _ _ (by bv_decide)⟩

theorem capLeqStrict_sealCap {c : Capability} (hwf : capWellFormed c)
    (huns : c.sealed = false)
    (hb : c.tag = true → ∃ b t, capBounds c = some (b, t)) : capLeqStrict (sealCap c) c := by
  refine ⟨fun ht => ?_, fun _ hs => by rw [huns] at hs; cases hs⟩
  obtain ⟨b, t, hbt⟩ := hb ht; obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  exact ⟨ht, fun ht' => hwf ht', hwf, ⟨b, t, b, t, hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
         ⟨_, _, hp, hp, permsLeq_refl _⟩, Nat.le_refl _, fun hs => by rw [huns] at hs; cases hs⟩

theorem capLeqStrict_of_capIsSubset {c0 c1 : Capability} (ht1 : c1.tag = true) (huns1 : c1.sealed = false)
    (hsub : capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
      (∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧ b1 ≤ b0 ∧ t0 ≤ t1) ∧
      (∃ p0 p1, capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧ permsLeq p0 p1) ∧
      c0.g.toNat ≤ c1.g.toNat) : capLeqStrict { c0 with tag := true } c1 := by
  obtain ⟨hm0, hm1, hb, hp, hgle⟩ := hsub
  exact ⟨fun _ => ⟨ht1, fun _ => hm0, fun _ => hm1, hb, hp, hgle, fun hs1 => by rw [huns1] at hs1; cases hs1⟩,
         fun _ hs1 => by rw [huns1] at hs1; cases hs1⟩

theorem capLeq_of_capIsSubset {c0 c1 : Capability} (ht1 : c1.tag = true) (huns1 : c1.sealed = false)
    (hsub : capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
      (∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧ b1 ≤ b0 ∧ t0 ≤ t1) ∧
      (∃ p0 p1, capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧ permsLeq p0 p1) ∧
      c0.g.toNat ≤ c1.g.toNat) : capLeq { c0 with tag := true } c1 :=
  (capLeqStrict_of_capIsSubset ht1 huns1 hsub).1

theorem cap_sealCap_linkCap (U : UnprivCapInv) {pcc linkCap : Capability} {addr : BitVec 64}
    (hpcc : U.cap pcc) (hnew : linkCap = { pcc with address := addr })
    (hrep : ∃ base top, capBounds pcc = some (base, top) ∧ capBounds linkCap = some (base, top) ∧
      capBoundsCheckMalformed pcc = false ∧ capBoundsCheckMalformed linkCap = false)
    (huns : Functions.not (capIsSealed linkCap) = true) : U.cap (sealCap linkCap) := by
  obtain ⟨base, top, hb1, hb2, _, _⟩ := hrep
  have hpcc_uns : pcc.sealed = false := by
    unfold capIsSealed at huns; rw [hnew] at huns; simpa [Functions.not] using huns
  refine U.downwardOf _ pcc hpcc
    ⟨fun hwf ht' => by unfold sealCap at ht' ⊢; rw [hnew] at ht' ⊢; exact hwf ht',
     fun hcan => by unfold sealCap; rw [hnew]; exact hcan,
     fun hwf _ => ⟨fun ht' => ?_, fun _ hs => by rw [hpcc_uns] at hs; cases hs⟩⟩
  have ht_pcc : pcc.tag = true := by unfold sealCap at ht'; rw [hnew] at ht'; exact ht'
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht_pcc
  exact ⟨ht_pcc, fun _ => by unfold sealCap; rw [hnew]; exact hwf ht_pcc, hwf, ⟨base, top, base, top, hb2, hb1, Nat.le_refl _, Nat.le_refl _⟩,
         ⟨_, _, by rw [← hp, hnew]; rfl, hp, permsLeq_refl _⟩,
         by unfold sealCap; rw [hnew]; exact Nat.le_refl _, fun hs => by rw [hpcc_uns] at hs; cases hs⟩

/-! ### 2. Untagged Construction, Copy & Address Manipulation -/

theorem execute_YHIW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YHIW rd rs1 rs2) :=
  PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs1)) fun _ _ =>
    PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun _ _ =>
      PreservesInv.bind (U.wY_bits rd (U.untagged _ rfl (capCanonical_bitsToCap false _))) fun _ _ => PreservesInv.pure trivial

theorem execute_YMV_inv (U : UnprivCapInv) (rd rs1 : regidx) : PreservesInv U.inv (execute_YMV rd rs1) :=
  PreservesInv.bind (U.rY_bits rs1) fun _ hc => PreservesInv.bind (U.wY_bits rd hc) fun _ _ => PreservesInv.pure trivial
theorem execute_YADDRW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YADDRW rd rs1 rs2) :=
  PreservesInv.bind (U.rY_bits rs1) fun c hc => PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun addr _ =>
    PreservesInv.bind (U.liftPure (pureSail_setCapAddrChecked c addr false)) fun _ ⟨hwf, hle, _, _, hcan⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downwardOf _ c hc ⟨hwf, hcan, fun hw _ => hle hw⟩)) fun _ _ => PreservesInv.pure trivial
theorem execute_YADDI_inv (U : UnprivCapInv) (rd rs1 : regidx) (imm : BitVec 12) : PreservesInv U.inv (execute_YADDI rd rs1 imm) :=
  PreservesInv.bind (U.rY_bits rs1) fun c hc => PreservesInv.bind (U.liftPure (pureSail_incCapAddrChecked_strict c _))
    fun _ ⟨hwf, hle, hcan⟩ => PreservesInv.bind (U.wY_bits rd (U.downwardOf _ c hc ⟨hwf, hcan, fun hw _ => hle hw⟩)) fun _ _ => PreservesInv.pure trivial
theorem execute_YADD_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YADD rd rs1 rs2) :=
  PreservesInv.bind (U.rY_bits rs1) fun c hc => PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun delta _ =>
    PreservesInv.bind (U.liftPure (pureSail_incCapAddrChecked_strict c delta)) fun _ ⟨hwf, hle, hcan⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downwardOf _ c hc ⟨hwf, hcan, fun hw _ => hle hw⟩)) fun _ _ => PreservesInv.pure trivial
theorem execute_ZBA_Y_RTYPE_inv (U : UnprivCapInv) (rs2 rs1 rd : regidx) (op : brop_zba_y) :
    PreservesInv U.inv (execute_ZBA_Y_RTYPE rs2 rs1 rd op) :=
  PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs1)) fun _ _ => PreservesInv.bind (U.rY_bits rs2) fun c hc =>
    PreservesInv.bind (U.liftPure (pureSail_incCapAddrChecked_strict c _)) fun _ ⟨hwf, hle, hcan⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downwardOf _ c hc ⟨hwf, hcan, fun hw _ => hle hw⟩)) fun _ _ => PreservesInv.pure trivial
theorem execute_ZBA_Y_RTYPEUW_inv (U : UnprivCapInv) (rs2 rs1 rd : regidx) (op : bropw_zba_y) :
    PreservesInv U.inv (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op) :=
  PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs1)) fun _ _ => PreservesInv.bind (U.rY_bits rs2) fun c hc =>
    PreservesInv.bind (U.liftPure (pureSail_incCapAddrChecked_strict c _)) fun _ ⟨hwf, hle, hcan⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downwardOf _ c hc ⟨hwf, hcan, fun hw _ => hle hw⟩)) fun _ _ => PreservesInv.pure trivial

/-! ### 3. Groups C & D: Sealing, Building, Unsealing, Mode & Permissions -/

theorem execute_YSEALE_inv (U : UnprivCapInv) (rd rs2 : regidx) : PreservesInv U.inv (execute_YSEALE rd rs2) := by
  unfold execute_YSEALE
  refine PreservesInv.bind (U.rY_bits rs2) fun c hc =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  cases hcond : (capIsSealed c || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed c))
  · simp only [Bool.or_eq_false_iff, capIsSealed] at hcond
    rw [show clearTagIf c false = c by simp [clearTagIf, Functions.not]]
    exact U.downwardOf _ c hc ⟨id, id, fun hwf hb => capLeqStrict_sealCap hwf hcond.1 hb⟩
  · exact U.downward hc (capWellFormed_of_tag_false (by simp [sealCap, clearTagIf, Functions.not])) id
      (capLeqStrict_of_untagged (by simp [sealCap, clearTagIf, Functions.not]) c)

theorem execute_YBLD_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YBLD rd rs1 rs2) := by
  unfold execute_YBLD
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 => PreservesInv.bind (U.rY_bits rs2) fun c2 hc2 =>
    PreservesInv.bind (U.liftPure (PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.andM_both (PureSail.pure id) fun _ => pureSail_capIsSubset c2 c1)) fun tag htag =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  cases tag
  · exact U.downward hc2 (capWellFormed_of_tag_false rfl) id (capLeqStrict_of_untagged rfl c2)
  · obtain ⟨ht1, huns1, hsub⟩ := htag rfl
    exact U.downwardPair { c2 with tag := true } c1 c2 hc1 hc2 (fun _ => hsub.1) id
      (capLeqStrict_of_capIsSubset ht1 (by unfold capIsSealed at huns1; simpa [Functions.not] using huns1) hsub)

theorem execute_YUNSEALS_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YUNSEALS rd rs1 rs2) := by
  unfold execute_YUNSEALS
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 => PreservesInv.bind (U.rY_bits rs2) fun c2 hc2 =>
    PreservesInv.bind (U.liftPure (PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.andM_both (PureSail.pure id) fun _ => PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.andM_both (PureSail.pure id) fun _ => pureSail_capIsSubset { c2 with sealed := false } c1)) fun tag htag =>
    PreservesInv.bind (U.wY_bits rd ?_) fun _ _ => PreservesInv.pure trivial
  cases tag
  · exact U.downward hc2 (capWellFormed_of_tag_false rfl) id (capLeqStrict_of_untagged rfl c2)
  · obtain ⟨ht1, _, huns1, _, hsub⟩ := htag rfl
    exact U.downwardPair { c2 with sealed := false, tag := true } c1 c2 hc1 hc2 (fun _ => hsub.1) id
      (capLeqStrict_of_capIsSubset ht1 (by unfold capIsSealed at huns1; simpa [Functions.not] using huns1) hsub)

theorem execute_YMODEW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YMODEW rd rs1 rs2) := by
  unfold execute_YMODEW
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 =>
    PreservesInv.bind (U.liftStateEq (stateEq_rX_bits rs2)) fun _ _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (U.liftPure (pureSail_canX _)) fun _ _ => ?_
  let cond := capIsSealed c1 || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed c1)
  have hc1' := U.clearTagIf_cap hc1 cond
  have huns' : (clearTagIf c1 cond).tag = true → (clearTagIf c1 cond).sealed = false := fun ht => by
    have h := (clearTagIf_tag_eq_true ht).2
    simp only [cond, Bool.or_eq_false_iff, capIsSealed] at h; exact h.1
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
        PreservesInv.bind (U.set_next_pcc (U.downwardPcc _ pcc2 hpcc2 hwf hcan hle))
          fun _ _ => PreservesInv.pure trivial
  · simp only [pure_bind]; exact PreservesInv.pure trivial

theorem execute_YPERMC_inv (U : UnprivCapInv) (hclearG : ClosedUnderClearGlobal U)
    (rd rs1 rs2 : regidx) : PreservesInv U.inv (execute_YPERMC rd rs1 rs2) := by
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
  let clear_cond :=
    (capIsSealed c1 && ((c'.ap_p != c1.ap_p) || (new_sd != c1.sd_perms))) ||
    (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed c1)
  let finalCap := clearTagIf { c' with g := new_g, sd_perms := new_sd } clear_cond
  have hcan_final : CapCanonical c1 → CapCanonical finalCap := fun hcan => by
    unfold finalCap clearTagIf; dsimp only; rw [heq]; exact hcan
  have hfinal_rec : clear_cond = false → c'.tag = true →
      finalCap = { c' with g := new_g, sd_perms := new_sd } :=
    fun hb ht' => by unfold finalCap clearTagIf; simp [hb, Functions.not, ht']
  have hmal_eq_of : capIsMalformed c1 = false → c1.tag = true →
      capIsMalformed { c' with g := new_g, sd_perms := new_sd } = capIsMalformed c' := fun hm1 ht1 => by
    unfold capIsMalformed permsMalformed capReservedValid boundsMalformed
    cases hz : sys_cheri_zylg
    · have hng0 : new_g = 0#1 := by
        change (if sys_cheri_zylg then _get_BitPerms_G (oldPerms &&& ~~~mask) else zeros (n := 1)) = 0#1
        simp [hz, zeros, BitVec.zero_eq]
      have hcg0 : c'.g = 0#1 := by
        rw [heq]; exact ((capWellFormed_iff c1).mp (fun _ => hm1) ht1).2.2.2.2 hz
      simp [hng0, hcg0]
    · simp
  refine PreservesInv.bind (U.wY_bits rd (hclearG finalCap c1 hc1 ⟨fun hwf1 ht' => ?_, hcan_final, fun hwf1 hb ht' => ?_⟩))
    fun _ _ => PreservesInv.pure trivial
  · obtain ⟨ht_c', hcond⟩ := clearTagIf_tag_eq_true ht'
    have hcond_f : clear_cond = false := hcond
    have ht1 : c1.tag = true := by rw [heq] at ht_c'; exact ht_c'
    rw [hfinal_rec hcond_f ht_c', hmal_eq_of (hwf1 ht1) ht1]
    exact hwf_imp hwf1 ht_c'
  · obtain ⟨ht_c', hcond⟩ := clearTagIf_tag_eq_true ht'
    have hcond_f : clear_cond = false := hcond
    simp only [clear_cond, Bool.or_eq_false_iff] at hcond
    have ht1 : c1.tag = true := by rw [heq] at ht_c'; exact ht_c'
    have hm1 : capIsMalformed c1 = false := hwf1 ht1
    have hm_c' : capIsMalformed c' = false := hwf_imp hwf1 ht_c'
    have hmal_eq := hmal_eq_of hm1 ht1
    have hmal_final : capIsMalformed finalCap = false := by
      rw [hfinal_rec hcond_f ht_c', hmal_eq]; exact hm_c'
    obtain ⟨b, t, hbt⟩ := hb ht1
    obtain ⟨p1, hp1, _⟩ := capPackedPerms_some_of_wf hwf1 ht1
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
              (by
                cases hz : sys_cheri_zylg
                · right
                  have hs_def : _ = default := (pureSail_getArchPerms c').stateEq hget
                  have h1 := ap_p_decode_sl_lg_false_of_no_zylg hz (hs_def ▸ hget)
                  have h2 := legalizePermsAndMode_sl_lg_false_of_no_zylg hz new_ap mode
                  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
                · exact Or.inl rfl)
          have hga_eq : getArchPerms finalCap = getArchPerms c' := by
            rw [hfinal_rec hcond_f ht_c']
            unfold getArchPerms getCapPermsAndMode; rw [hmal_eq]
          rw [hga_eq, hget, hp_eq, hfinal_rec hcond_f ht_c']
    have hcb_final : capBounds finalCap = some (b, t) := by
      have hgb_eq : capBounds finalCap = capBounds c' := by
        rw [hfinal_rec hcond_f ht_c']
        unfold capBounds getCapBounds getCapBoundsBits
        have hbc_eq : capBoundsCheckMalformed { c' with g := new_g, sd_perms := new_sd } = capBoundsCheckMalformed c' := by
          unfold capBoundsCheckMalformed; rw [hmal_eq]
          have hbm_eq : boundsMalformed { c' with g := new_g, sd_perms := new_sd } = boundsMalformed c' := by
            unfold boundsMalformed; cases c'; rfl
          rw [hbm_eq]
        rw [hbc_eq, capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm_c']
      rw [hgb_eq]; exact hbt'
    exact ⟨ht1, fun _ => hmal_final, fun _ => hm1, ⟨b, t, b, t, hcb_final, hbt, Nat.le_refl _, Nat.le_refl _⟩,
           ⟨_, _, hp_final, hp1, permsLeq_packPerms (archPermsLeq_trans (legalizePermsAndMode_sub new_ap mode) hp_sub) hg_sub hsd_sub⟩, hgle,
           fun hs1 => by
             have hmod : c'.ap_p = c1.ap_p ∧ new_sd = c1.sd_perms := by
               have h1 := hcond.1
               simp only [capIsSealed, hs1, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1
               exact h1
             have hfinal_eq : finalCap = { c1 with g := new_g } := by
               rw [show finalCap = { c' with g := new_g, sd_perms := new_sd } from hfinal_rec hcond_f ht_c', heq, hmod.1, hmod.2]
             have hb1 : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
             cases hz : sys_cheri_zylg
             · left
               have hg_zero : c1.g = 0#1 :=
                 ((capWellFormed_iff c1).mp (fun _ => hm1) ht1).2.2.2.2 hz
               have hng_zero : new_g = 0#1 := by
                 change (if sys_cheri_zylg then _get_BitPerms_G (oldPerms &&& ~~~mask) else zeros (n := 1)) = 0#1
                 simp [hz, zeros, BitVec.zero_eq]
               rw [hfinal_eq, hng_zero]; cases c1; dsimp only at hg_zero ⊢; rw [hg_zero]
             · rcases hb1 c1.g with hg0 | hg1
               · left
                 have hng0 : new_g = 0#1 := by
                   rcases hb1 new_g with h | h
                   · exact h
                   · rw [hg0] at hgle
                     have hle' : new_g.toNat ≤ (0#1).toNat := hgle
                     rw [h] at hle'; simp at hle'
                 rw [hfinal_eq, hng0]; cases c1; dsimp only at hg0 ⊢; rw [hg0]
               · rcases hb1 new_g with hng0 | hng1
                 · exact Or.inr ⟨rfl, hg1, by rw [hfinal_eq, hng0]⟩
                 · exact Or.inl (by rw [hfinal_eq, hng1]; cases c1; dsimp only at hg1 ⊢; rw [hg1])⟩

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
    U.cap (clearTagIf newCap (extra || (capBoundsCheckMalformed newCap || capIsSealed newCap)))

private theorem zero_extend_65_add_ge (addr : BitVec 64) (len : CapLenBits) (hlen : len.toNat < 2 ^ 64) :
    addr.toNat ≤ ((zero_extend (m := 65) addr) + len).toNat := by
  have ha : addr.toNat < 2 ^ 64 := addr.isLt
  have hze : (zero_extend (m := 65) addr).toNat = addr.toNat := by
    unfold zero_extend Sail.BitVec.zeroExtend
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hze, Nat.mod_eq_of_lt (by omega)]; omega

theorem boundsNarrowingClosed_capInv {U : UnprivCapInv}
    (_hwf_of : ∀ c, U.cap c → capWellFormed c)
    (hcan_of : ∀ c, U.cap c → CapCanonical c)
    (c newCap : Capability) (len : CapLenBits) (exact : Bool) (s s' : State) (extra : Bool)
    (hc : U.cap c) (hlen_lt : len.toNat < 2 ^ 64)
    (hin : (inCapBoundsNoWrap c c.address (BitVec.toNatInt len)).run s = EStateM.Result.ok true s')
    (hset : setCapBounds c c.address ((zero_extend (m := 65) c.address) + len) = (exact, newCap)) :
    U.cap (clearTagIf newCap (extra || (capBoundsCheckMalformed newCap || capIsSealed newCap))) := by
  have hcan_new : CapCanonical newCap := by
    have hle := zero_extend_65_add_ge c.address len hlen_lt
    have := capCanonical_setCapBounds c c.address ((zero_extend (m := 65) c.address) + len) hle
    rw [hset] at this; exact this
  have hfields : newCap.tag = c.tag ∧ newCap.ap_p = c.ap_p ∧ newCap.g = c.g ∧
      newCap.sd_perms = c.sd_perms ∧ newCap.sealed = c.sealed ∧
      newCap.reserved_0 = c.reserved_0 ∧ newCap.reserved_1 = c.reserved_1 := by
    have heq : newCap = (setCapBounds c c.address ((zero_extend (m := 65) c.address) + len)).2 := by rw [hset]
    rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwf_new_of : ∀ (hwf_c : capWellFormed c) (ht' : (clearTagIf newCap (extra || (capBoundsCheckMalformed newCap || capIsSealed newCap))).tag = true),
      capIsMalformed newCap = false := fun hwf_c ht' => by
    obtain ⟨ht_new, hcond⟩ := clearTagIf_tag_eq_true ht'
    simp only [Bool.or_eq_false_iff] at hcond
    have hwf_new_fields : capIsMalformed newCap = false := by
      have hm_c : capIsMalformed c = false := hwf_c (hfields.1 ▸ ht_new)
      have hbm := boundsMalformed_eq_false_of_capBoundsCheckMalformed_false hcond.2.1
      unfold capIsMalformed permsMalformed capReservedValid at hm_c ⊢
      simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hm_c
      simp only [hfields.2.1, hfields.2.2.1, hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2,
                 Functions.not, hbm, hm_c.1, hm_c.2.1, Bool.not_true, Bool.or_false]
    exact hwf_new_fields
  refine U.downwardOf _ c hc ⟨fun hwf_c ht' => hwf_new_of hwf_c ht', fun _ => hcan_new, fun hwf_c _ => ⟨fun ht' => ?_, fun ht' hs_c => ?_⟩⟩
  · obtain ⟨ht_new, hcond⟩ := clearTagIf_tag_eq_true ht'
    simp only [Bool.or_eq_false_iff] at hcond
    obtain ⟨_, _, huns_new⟩ := hcond
    have ht_c : c.tag = true := hfields.1 ▸ ht_new
    have hm_new : capIsMalformed newCap = false := hwf_new_of hwf_c ht'
    obtain ⟨b1, t1, b2, t2, hb1, hb2, hbl, htu⟩ :=
      setCapBounds_monotonic_canonical c newCap c.address len exact s s' (hcan_of c hc) hwf_c ht_c hin hset hm_new
    obtain ⟨p, hp, hget⟩ := capPackedPerms_some_of_wf hwf_c ht_c
    have hp_new : capPackedPerms (clearTagIf newCap (extra || (capBoundsCheckMalformed newCap || capIsSealed newCap))) =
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
           fun hs_c => by unfold capIsSealed at huns_new; rw [hfields.2.2.2.2.1, hs_c] at huns_new; cases huns_new⟩
  · have hcond := (clearTagIf_tag_eq_true ht').2
    simp only [Bool.or_eq_false_iff, capIsSealed] at hcond
    rw [hfields.2.2.2.2.1, hs_c] at hcond; cases hcond.2.2

theorem boundsNarrowingClosed_unpriv (Auth : AuthoritySet) (s0 : State) :
    BoundsNarrowingClosed (UnprivCapInv.unpriv Auth s0) :=
  fun c newCap len exact s s' extra hc hlen hin hset =>
    boundsNarrowingClosed_capInv (U := UnprivCapInv.unpriv Auth s0)
      (fun _ h => Auth.wellFormed _ h.1) (fun _ h => h.2)
      c newCap len exact s s' extra hc hlen hin hset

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
      (cond || (capBoundsCheckMalformed (setCapBounds c1 c1.address ((zero_extend (m := 65) c1.address) + len)).2 ||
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
  refine U.downwardPcc (clearTagIf pair.2 (Functions.not pair.1)) pcc hpcc
    (fun hwf ht => by unfold clearTagIf at ht ⊢; rw [hnew] at ht ⊢; exact hwf (clearTagIf_tag_eq_true ht).1)
    (fun hcan => by unfold clearTagIf; rw [hnew]; exact hcan)
    (fun hwf _ hns => ⟨fun ht => ?_, fun ht hs => ?_⟩)
  · obtain ⟨ht2, hcond⟩ := clearTagIf_tag_eq_true ht
    simp only [Functions.not, Bool.not_eq_false'] at hcond
    have hclear : clearTagIf pair.2 (Functions.not pair.1) = pair.2 := by
      cases pair.2; simp [clearTagIf, Functions.not, hcond]
    rw [hclear]
    obtain ⟨base, top, hb1, hb2, _, _⟩ := hrep hcond
    have ht_pcc : pcc.tag = true := by rw [hnew] at ht2; exact ht2
    obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht_pcc
    exact ⟨ht_pcc, fun _ => by rw [hnew]; exact hwf ht_pcc, hwf,
           ⟨base, top, base, top, hb2, hb1, Nat.le_refl _, Nat.le_refl _⟩,
           ⟨_, _, by rw [hnew]; exact hp, hp, permsLeq_refl _⟩,
           by rw [hnew]; exact Nat.le_refl _, fun hs => by rw [hns ht_pcc] at hs; cases hs⟩
  · obtain ⟨ht2, _⟩ := clearTagIf_tag_eq_true ht
    have ht_pcc : pcc.tag = true := by rw [hnew] at ht2; exact ht2
    rw [hns ht_pcc] at hs; cases hs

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
      PreservesInv.bind (U.wY_bits rd (cap_sealCap_linkCap U (U.pccToCap hpcc) hnew (hrep hsucc) huns)) fun _ _ =>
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
      PreservesInv.bind (U.wY_bits rd (cap_sealCap_linkCap U (U.pccToCap hpcc) hnew (hrep hsucc) huns)) fun _ _ =>
      PreservesInv.bind (U.set_next_pc _) fun _ _ =>
      PreservesInv.bind (U.liftPure (pureSail_setCapAddrChecked _ _ false)) fun _ ⟨hwf, hle, _, _, hcan⟩ =>
      PreservesInv.bind (U.set_next_pcc (U.downwardOf _ _ ?_ ⟨hwf, hcan, fun hw _ => hle hw⟩)) fun _ _ => PreservesInv.pure trivial
    split
    · exact hunseal c1 hc1
    · exact hc1
  · exact PreservesInv.pure trivial

end CheriProofs
