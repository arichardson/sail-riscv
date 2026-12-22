/-
  CheriProofs.CapOps
  ==================
  Pure capability operation proofs (`PureSail` = state-independent, register-preserving):
  1. **Well-formedness** (`capWellFormed`): every CHERI capability constructor and modifier
     preserves `capWellFormed`.
  2. **Authority monotonicity** (`capLeq`): every CHERI capability modifier preserves
     `CapCanonical` and never escalates authority (bounds-narrowing compression
     monotonicity is proved directly in `CheriProofs.Compression`).
-/

import CheriProofs.Authority

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Basic Well-Formedness & Monotonicity Helpers -/

/-- Shorthand: `c'` preserves well-formedness, preserves `CapCanonical`, and never exceeds `c`'s authority. -/
abbrev CapMonotone (c c' : Capability) : Prop :=
  (capWellFormed c → capWellFormed c') ∧
  (CapCanonical c → CapCanonical c') ∧
  (capWellFormed c → (c.tag = true → ∃ b t, capBounds c = some (b, t)) → capLeq c' c)

theorem capWellFormed_null_cap : capWellFormed null_cap := fun h => by cases h
theorem capWellFormed_of_tag_false {c : Capability} (h : c.tag = false) : capWellFormed c :=
  fun ht => by rw [h] at ht; cases ht
theorem capWellFormed_bitsToCap_false (v : BitVec 128) : capWellFormed (bitsToCap false v) :=
  capWellFormed_of_tag_false rfl
theorem capWellFormed_with_address {c : Capability} (hwf : capWellFormed c) (a : BitVec 64) :
    capWellFormed { c with address := a } := fun ht => hwf ht
theorem capWellFormed_sealCap {c : Capability} (hwf : capWellFormed c) : capWellFormed (sealCap c) :=
  fun ht => hwf ht
theorem capWellFormed_unsealCap {c : Capability} (hwf : capWellFormed c) : capWellFormed (unsealCap c) :=
  fun ht => hwf ht

theorem capWellFormed_clearTagIf {c : Capability} (hwf : capWellFormed c) (cond : Bool) :
    capWellFormed (clearTagIf c cond) := fun ht => hwf (clearTagIf_tag_eq_true ht).1

theorem capWellFormed_clearTagIf_malformed (c : Capability) (other : Bool) :
    capWellFormed (clearTagIf c (other || capIsMalformed c)) := fun ht => by
  have h := (clearTagIf_tag_eq_true ht).2
  simp only [Bool.or_eq_false_iff] at h; exact h.2

theorem capWellFormed_clearTagIf_malformed_mid (c : Capability) (a b : Bool) :
    capWellFormed (clearTagIf c (a || (capIsMalformed c || b))) := fun ht => by
  have h := (clearTagIf_tag_eq_true ht).2
  simp only [Bool.or_eq_false_iff] at h; exact h.2.1

private theorem capIsMalformed_false_parts {c : Capability} (hm : capIsMalformed c = false) :
    boundsMalformed c = false ∧ permsMalformed c = false ∧ capReservedValid c = true := by
  unfold capIsMalformed at hm
  simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hm
  exact ⟨hm.2.2, hm.2.1, hm.1⟩

/-! ### 2. Exhaustive Finite Proofs for RV64 Architectural Permissions -/

def archPermsLeq (p1 p2 : ArchPerms) : Bool :=
  (!p1.R || p2.R) && (!p1.W || p2.W) && (!p1.C || p2.C) && (!p1.X || p2.X) &&
  (!p1.LM || p2.LM) && (!p1.SL || p2.SL) && (!p1.LG || p2.LG) && (!p1.ASR || p2.ASR)

private def archPermsOfBV (b : BitVec 8) : ArchPerms :=
  { R := b.getLsbD 0, W := b.getLsbD 1, C := b.getLsbD 2, X := b.getLsbD 3,
    LM := b.getLsbD 4, SL := b.getLsbD 5, LG := b.getLsbD 6, ASR := b.getLsbD 7 }

private theorem archPerms_eq_ofBV (p : ArchPerms) :
    p = archPermsOfBV (BitVec.ofBool p.ASR +++ BitVec.ofBool p.LG +++ BitVec.ofBool p.SL +++
                       BitVec.ofBool p.LM +++ BitVec.ofBool p.X +++ BitVec.ofBool p.C +++
                       BitVec.ofBool p.W +++ BitVec.ofBool p.R) := by
  cases p; cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;>
  cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> rfl

private theorem legalizePermsAndMode_64_sub_bv :
    ∀ (b : BitVec 8) (m : BitVec 1),
      archPermsLeq (legalizePermsAndMode_64 (archPermsOfBV b) (pointer_mode_encdec_backwards m)).1
        (archPermsOfBV b) = true := by decide

theorem legalizePermsAndMode_sub (p : ArchPerms) (m : PointerMode) :
    archPermsLeq (legalizePermsAndMode p m).1 p = true := by
  rw [archPerms_eq_ofBV p]
  cases m
  · exact legalizePermsAndMode_64_sub_bv _ 0#1
  · exact legalizePermsAndMode_64_sub_bv _ 1#1

private theorem ap_p_legalize_valid_and_roundtrip_bv :
    ∀ (b : BitVec 8) (m : BitVec 1),
      (let lp := legalizePermsAndMode_64 (archPermsOfBV b) (pointer_mode_encdec_backwards m)
       match (ap_p_encdec_64_backwards lp).run default with
       | EStateM.Result.ok ap _ =>
         ap_p_encdec_64_forwards_matches ap &&
         match (ap_p_encdec_64_forwards ap).run default with
         | EStateM.Result.ok dec _ => dec.1 == lp.1
         | EStateM.Result.error _ _ => false
       | EStateM.Result.error _ _ => false) = true := by decide

private theorem ap_p_valid_decodes_bv :
    ∀ (ap : BitVec 9), ap_p_encdec_64_forwards_matches ap = true →
      (match (ap_p_encdec_64_forwards ap).run default with
       | EStateM.Result.ok _ _ => true | EStateM.Result.error _ _ => false) = true := by decide

private theorem archPermsLeq_refl (p : ArchPerms) : archPermsLeq p p = true := by
  rcases p with ⟨_, _, _, _, _, _, _, _⟩
  unfold archPermsLeq; dsimp only; bv_decide

theorem archPermsLeq_trans {p1 p2 p3 : ArchPerms}
    (h12 : archPermsLeq p1 p2 = true) (h23 : archPermsLeq p2 p3 = true) :
    archPermsLeq p1 p3 = true := by
  rcases p1 with ⟨_, _, _, _, _, _, _, _⟩; rcases p2 with ⟨_, _, _, _, _, _, _, _⟩
  rcases p3 with ⟨_, _, _, _, _, _, _, _⟩
  unfold archPermsLeq at *; dsimp only at *; bv_decide

theorem packPerms_eq_bv (p : ArchPerms) (g : BitVec 1) (sd : BitVec 4) :
    packPerms p g sd =
      (0#40 ++ 0b11111#5 ++ BitVec.ofBool p.R ++ BitVec.ofBool p.X ++
       BitVec.ofBool p.ASR ++ 0b111111#6 ++ sd ++ BitVec.ofBool p.C ++
       g ++ BitVec.ofBool p.SL ++ BitVec.ofBool p.LG ++
       BitVec.ofBool p.LM ++ BitVec.ofBool p.W) := by
  rcases p with ⟨r, w, c, x, lm, sl, lg, asr⟩
  have h1 : packPerms { R := r, W := w, C := c, X := x, LM := lm, SL := sl, LG := lg, ASR := asr } g sd =
      BitVec.updateSubrange' (BitVec.updateSubrange' (BitVec.updateSubrange' (BitVec.updateSubrange'
        (BitVec.updateSubrange' (BitVec.updateSubrange' (BitVec.updateSubrange' (BitVec.updateSubrange'
          (BitVec.updateSubrange' (BitVec.updateSubrange' (BitVec.updateSubrange'
            (BitVec.updateSubrange' 0#64 19 5 0b11111#5) 10 6 0b111111#6) 6 4 sd)
          16 1 (BitVec.ofBool asr)) 17 1 (BitVec.ofBool x)) 18 1 (BitVec.ofBool r))
        0 1 (BitVec.ofBool w)) 5 1 (BitVec.ofBool c)) 1 1 (BitVec.ofBool lm))
      3 1 (BitVec.ofBool sl)) 2 1 (BitVec.ofBool lg)) 4 1 g := by
    cases r <;> cases w <;> cases c <;> cases x <;>
    cases lm <;> cases sl <;> cases lg <;> cases asr <;> rfl
  rw [h1]; dsimp only [BitVec.updateSubrange']; bv_decide

theorem packPerms_inj {p1 p2 : ArchPerms} {g : BitVec 1} {sd : BitVec 4}
    (h : packPerms p1 g sd = packPerms p2 g sd) : p1 = p2 := by
  rw [packPerms_eq_bv, packPerms_eq_bv] at h
  rcases p1 with ⟨r1, w1, c1, x1, lm1, sl1, lg1, asr1⟩
  rcases p2 with ⟨r2, w2, c2, x2, lm2, sl2, lg2, asr2⟩
  dsimp only at h
  have : r1 = r2 ∧ w1 = w2 ∧ c1 = c2 ∧ x1 = x2 ∧ lm1 = lm2 ∧ sl1 = sl2 ∧ lg1 = lg2 ∧ asr1 = asr2 := by
    bv_decide
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this; rfl

theorem permsLeq_packPerms {p1 p2 : ArchPerms} {g1 g2 : BitVec 1} {sd1 sd2 : BitVec 4}
    (hp : archPermsLeq p1 p2 = true) (hg : (g1 &&& g2) = g1) (hsd : (sd1 &&& sd2) = sd1) :
    permsLeq (packPerms p1 g1 sd1) (packPerms p2 g2 sd2) := by
  unfold permsLeq; rw [packPerms_eq_bv, packPerms_eq_bv]
  rcases p1 with ⟨_, _, _, _, _, _, _, _⟩; rcases p2 with ⟨_, _, _, _, _, _, _, _⟩
  unfold archPermsLeq at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
  dsimp only; bv_decide

/-! ### 3. Pure Capability Queries (`PureSail`) -/

private theorem pureSail_ap_p_decode (ap : BitVec 9) :
    PureSail (ap_p_decode ap) (fun res => (ap_p_decode ap).run default = EStateM.Result.ok res default) := by
  intro s a s'
  unfold ap_p_decode ap_p_encdec_64_forwards; dsimp only [EStateM.run]
  split
  · split
    · intro hrun
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun; exact ⟨rfl, rfl, fun _ => rfl⟩
    · intro hrun; simp [Bind.bind, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
        MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
  · intro hrun; simp [Bind.bind, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
      MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

private theorem pureSail_ap_p_encode (pm : ArchPerms × PointerMode) :
    PureSail (ap_p_encode pm) (fun res => (ap_p_encode pm).run default = EStateM.Result.ok res default) := by
  rcases pm with ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩
  unfold ap_p_encode ap_p_encdec_64_backwards; dsimp only
  split
  · exact PureSail.pure (by simp [EStateM.run, Pure.pure, EStateM.pure])
  · intro s a s' hrun; simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert,
      PreSail.sail_assert, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

private theorem pureSail_getCapBoundsBits (c : Capability) :
    PureSail (getCapBoundsBits c)
      (fun res => capBounds c = res.map (fun p => (BitVec.toNatInt p.1, BitVec.toNatInt p.2))) := by
  intro s a s' hrun
  unfold getCapBoundsBits at hrun
  cases hm : capIsMalformed c
  · rw [hm] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
               LeanRV64D.sail_assert, PreSail.sail_assert] at hrun
    cases he : (c.E ≥b 0)
    · rw [he] at hrun; simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
    · rw [he] at hrun; simp only [↓reduceIte, Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hrun
      obtain ⟨ha, rfl⟩ := hrun
      have hall : ∀ s2, (getCapBoundsBits c).run s2 = EStateM.Result.ok a s2 := fun s2 => by
        unfold getCapBoundsBits
        simp only [hm, he, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
                   LeanRV64D.sail_assert, PreSail.sail_assert, Pure.pure, EStateM.pure, ha]
      refine ⟨rfl, ?_, hall⟩
      unfold capBounds getCapBounds; rw [esm_bind_ok (hall default), ← ha]; rfl
  · rw [hm] at hrun; simp only [↓reduceIte, Pure.pure, EStateM.run, EStateM.pure, EStateM.Result.ok.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hall : ∀ s2, (getCapBoundsBits c).run s2 = EStateM.Result.ok none s2 := fun s2 => by
      unfold getCapBoundsBits; simp only [hm, ↓reduceIte, Pure.pure, EStateM.run, EStateM.pure]
    refine ⟨rfl, ?_, hall⟩
    unfold capBounds getCapBounds; rw [esm_bind_ok (hall default)]; rfl

theorem pureSail_getCapBounds (c : Capability) :
    PureSail (getCapBounds c) (fun res => capBounds c = res) :=
  PureSail.bind (pureSail_getCapBoundsBits c) fun res hres => by cases res <;> exact PureSail.pure hres

private theorem pureSail_getCapPermsAndMode (c : Capability) :
    PureSail (getCapPermsAndMode c)
      (fun res => match res with
        | none => capIsMalformed c = true
        | some (p, _) => capIsMalformed c = false ∧ capPackedPerms c = some (packPerms p c.g c.sd_perms)) := by
  unfold getCapPermsAndMode
  cases hm : capIsMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine PureSail.bind (pureSail_ap_p_decode c.ap_p) fun ⟨p, m⟩ hdec => PureSail.pure ⟨trivial, ?_⟩
    unfold capPackedPerms getArchPerms getCapPermsAndMode
    simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind]
    rw [show (ap_p_decode c.ap_p) default = EStateM.Result.ok (p, m) default from hdec]; rfl
  · simp only [↓reduceIte]; exact PureSail.pure trivial

theorem pureSail_getArchPerms (c : Capability) :
    PureSail (getArchPerms c)
      (fun res => match res with
        | none => capIsMalformed c = true
        | some p => capIsMalformed c = false ∧ capPackedPerms c = some (packPerms p c.g c.sd_perms)) :=
  PureSail.bind (pureSail_getCapPermsAndMode c) fun res hres => by cases res <;> exact PureSail.pure hres

theorem pureSail_getArchPermsLegalized (c : Capability) :
    PureSail (getArchPermsLegalized c) (fun _ => True) :=
  PureSail.bind (pureSail_getArchPerms c) fun res _ => by cases res <;> exact PureSail.pure trivial

theorem pureSail_getCapPermsLegalized (c : Capability) :
    PureSail (getCapPermsLegalized c) (fun _ => True) := by
  unfold getCapPermsLegalized; split
  · exact PureSail.pure trivial
  · exact PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial

theorem pureSail_getCapMode (c : Capability) : PureSail (getCapMode c) (fun _ => True) :=
  PureSail.bind (pureSail_getCapPermsAndMode c) fun res _ => by cases res <;> exact PureSail.pure trivial

theorem pureSail_canR (c : Capability) : PureSail (canR c) :=
  PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial
theorem pureSail_canW (c : Capability) : PureSail (canW c) :=
  PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial
theorem pureSail_canC (c : Capability) : PureSail (canC c) :=
  PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial
theorem pureSail_canX (c : Capability) : PureSail (canX c) :=
  PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial
theorem pureSail_canLM (c : Capability) : PureSail (canLM c) :=
  PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial
theorem pureSail_canSL (c : Capability) : PureSail (canSL c) :=
  PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial
theorem pureSail_canLG (c : Capability) : PureSail (canLG c) :=
  PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial
theorem pureSail_canASR (c : Capability) : PureSail (canASR c) :=
  PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ => PureSail.pure trivial

theorem pureSail_capBoundsInfinite (c : Capability) : PureSail (capBoundsInfinite c) :=
  PureSail.bind (pureSail_getCapBounds c) fun res _ => by cases res <;> exact PureSail.pure trivial

theorem pureSail_inCapBounds (c : Capability) (addr : BitVec 64) (size : Nat) :
    PureSail (inCapBounds c addr size) :=
  PureSail.bind (pureSail_getCapBounds c) fun res _ => by cases res <;> exact PureSail.pure trivial

theorem pureSail_inCapBoundsNoWrap (c : Capability) (addr : BitVec 64) (size : Nat) :
    PureSail (inCapBoundsNoWrap c addr size) :=
  PureSail.bind (pureSail_getCapBounds c) fun res _ => by cases res <;> exact PureSail.pure trivial

/-! ### 5. Key `capLeq` Builders & Capability Modifier Theorems -/

/-- Any well-formed tagged capability has decoded architectural permissions (`capPackedPerms`). -/
theorem capPackedPerms_some_of_wf {c : Capability} (hwf : capWellFormed c) (htag : c.tag = true) :
    ∃ p, capPackedPerms c = some (packPerms p c.g c.sd_perms) ∧
         (getArchPerms c).run default = EStateM.Result.ok (some p) default := by
  have hm := hwf htag
  have ⟨_, hp, _⟩ := capIsMalformed_false_parts hm
  unfold permsMalformed ap_p_valid_bits at hp
  have hvalid : ap_p_encdec_64_forwards_matches c.ap_p = true := by
    cases h : ap_p_encdec_64_forwards_matches c.ap_p <;> simp [h, Functions.not] at hp ⊢
  have hdec := ap_p_valid_decodes_bv c.ap_p hvalid
  cases hrun : (ap_p_encdec_64_forwards c.ap_p).run default with
  | error _ _ => rw [hrun] at hdec; cases hdec
  | ok pm s' =>
    have hrun' : (ap_p_decode c.ap_p) default = EStateM.Result.ok pm default :=
      (pureSail_ap_p_decode c.ap_p default pm s' hrun).2.1
    refine ⟨pm.1, ?_, ?_⟩ <;> (
      unfold capPackedPerms getArchPerms getCapPermsAndMode at *
      simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
      rw [hrun']; rfl)

theorem getCapBounds_run_of_capBounds {c : Capability} {b t : Nat}
    (hb : capBounds c = some (b, t)) (s : State) :
    (getCapBounds c).run s = EStateM.Result.ok (some (b, t)) s := by
  unfold capBounds at hb
  cases h : (getCapBounds c).run default with
  | error _ _ => rw [h] at hb; cases hb
  | ok opt0 s0 => rw [h] at hb; subst hb; exact (pureSail_getCapBounds c).transfer h s

theorem capLeq_refl_of_bounds {c : Capability} (hwf : capWellFormed c)
    (hb : c.tag = true → ∃ b t, capBounds c = some (b, t)) : capLeq c c := by
  intro ht
  obtain ⟨b, t, hbt⟩ := hb ht
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  exact ⟨ht, hwf, hwf, ⟨b, t, b, t, hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
         ⟨_, _, hp, hp, permsLeq_refl _⟩, Nat.le_refl _, fun hs => ⟨hs, rfl, rfl, rfl, rfl⟩⟩

theorem CapMonotone.refl (c : Capability) : CapMonotone c c :=
  ⟨id, id, fun hwf hb => capLeq_refl_of_bounds hwf hb⟩

theorem CapMonotone.trans {c c1 c2 : Capability} (h1 : CapMonotone c c1) (h2 : CapMonotone c1 c2) :
    CapMonotone c c2 := by
  refine ⟨fun hwf => h2.1 (h1.1 hwf), fun hcan => h2.2.1 (h1.2.1 hcan), fun hwf hb => ?_⟩
  have hle1 := h1.2.2 hwf hb
  have hb1 : c1.tag = true → ∃ b t, capBounds c1 = some (b, t) := fun ht1 => by
    obtain ⟨_, _, _, ⟨b, t, _, _, hbt, _⟩, _⟩ := hle1 ht1; exact ⟨b, t, hbt⟩
  exact capLeq_trans (h2.2.2 (h1.1 hwf) hb1) hle1

theorem capBounds_with_ap_p (cap : Capability) (ap : BitVec 9)
    (hm1 : capIsMalformed cap = false) (hm2 : capIsMalformed { cap with ap_p := ap } = false) :
    capBounds { cap with ap_p := ap } = capBounds cap := by
  unfold capBounds getCapBounds getCapBoundsBits; simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]

private theorem ap_p_encode_legalize_roundtrip (perms : ArchPerms) (mode : PointerMode) (ap : BitVec 9)
    (hrun : (ap_p_encode (legalizePermsAndMode perms mode)).run default = EStateM.Result.ok ap default) :
    ap_p_encdec_64_forwards_matches ap = true ∧
    ∃ m', (ap_p_decode ap).run default = EStateM.Result.ok ((legalizePermsAndMode perms mode).1, m') default := by
  have h : (let lp := legalizePermsAndMode perms mode
            match (ap_p_encdec_64_backwards lp).run default with
            | EStateM.Result.ok ap _ =>
              ap_p_encdec_64_forwards_matches ap &&
              match (ap_p_encdec_64_forwards ap).run default with
              | EStateM.Result.ok dec _ => dec.1 == lp.1
              | EStateM.Result.error _ _ => false
            | EStateM.Result.error _ _ => false) = true := by
    rw [archPerms_eq_ofBV perms]; unfold legalizePermsAndMode
    cases mode with
    | CapPtrMode => exact ap_p_legalize_valid_and_roundtrip_bv _ 0#1
    | IntPtrMode => exact ap_p_legalize_valid_and_roundtrip_bv _ 1#1
  dsimp only at h
  rw [show (ap_p_encdec_64_backwards (legalizePermsAndMode perms mode)).run default = .ok ap default from hrun] at h
  dsimp only at h
  cases hdec : (ap_p_encdec_64_forwards ap).run default with
  | error _ _ => rw [hdec] at h; simp at h
  | ok dec s' =>
    rw [hdec] at h; simp only [Bool.and_eq_true] at h
    have hpeq : dec.1 = (legalizePermsAndMode perms mode).1 := by
      rcases h1 : dec.1 with ⟨_, _, _, _, _, _, _, _⟩
      rcases h2 : (legalizePermsAndMode perms mode).1 with ⟨_, _, _, _, _, _, _, _⟩
      have hb := h.2; rw [h1, h2] at hb
      simp only [BEq.beq, instBEqArchPerms.beq] at hb; grind
    refine ⟨h.1, dec.2, hpeq ▸ (pureSail_ap_p_decode ap default dec s' hdec).2.1⟩

/-- Shared `capLeq` builder for operations that only update `ap_p` to a subset of an
    unsealed capability's permissions (or leave `ap_p` untouched when sealed). -/
private theorem capLeq_of_ap_p {cap c' : Capability} {p' : ArchPerms}
    (heq : c' = { cap with ap_p := c'.ap_p })
    (hwf : capWellFormed cap) (hwf' : capWellFormed c')
    (hb : cap.tag = true → ∃ b t, capBounds cap = some (b, t))
    (huns : cap.tag = true → cap.sealed = false)
    (hpack : capIsMalformed c' = false → capPackedPerms c' = some (packPerms p' cap.g cap.sd_perms))
    (hsub : ∀ p, cap.tag = true → capPackedPerms cap = some (packPerms p cap.g cap.sd_perms) →
      archPermsLeq p' p = true) : capLeq c' cap := by
  intro ht'
  have ht : cap.tag = true := by rw [heq] at ht'; exact ht'
  obtain ⟨b, t, hbt⟩ := hb ht
  have hbt' : capBounds c' = some (b, t) := by
    rw [heq, capBounds_with_ap_p cap c'.ap_p (hwf ht) (by rw [← heq]; exact hwf' ht'), hbt]
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  refine ⟨ht, hwf', hwf, ⟨b, t, b, t, hbt', hbt, Nat.le_refl _, Nat.le_refl _⟩,
          ⟨_, _, hpack (hwf' ht'), hp, permsLeq_packPerms (hsub p ht hp) BitVec.and_self BitVec.and_self⟩,
          by rw [heq]; exact Nat.le_refl _, fun hs => by rw [huns ht] at hs; cases hs⟩

theorem pureSail_setCapPermsAndMode (cap : Capability) (perms : ArchPerms) (mode : PointerMode) :
    PureSail (setCapPermsAndMode cap (perms, mode))
      (fun c' =>
        c' = { cap with ap_p := c'.ap_p } ∧
        permsMalformed c' = false ∧
        (capWellFormed cap → capWellFormed c') ∧
        (capIsMalformed c' = false →
          capPackedPerms c' = some (packPerms (legalizePermsAndMode perms mode).1 cap.g cap.sd_perms))) := by
  unfold setCapPermsAndMode
  refine PureSail.bind (pureSail_ap_p_encode (legalizePermsAndMode perms mode)) fun ap hap => ?_
  obtain ⟨hvalid, m', hdec⟩ := ap_p_encode_legalize_roundtrip perms mode ap hap
  refine PureSail.pure ⟨rfl, by simp [permsMalformed, ap_p_valid_bits, hvalid, Functions.not], ?_, ?_⟩
  · intro hwf ht
    have ⟨hb, _, hr⟩ := capIsMalformed_false_parts (hwf ht)
    have hb' : boundsMalformed { cap with ap_p := ap } = false := hb
    have hr' : capReservedValid { cap with ap_p := ap } = true := hr
    simp [capIsMalformed, permsMalformed, ap_p_valid_bits, hb', hr', hvalid, Functions.not]
  · intro hm'
    unfold capPackedPerms getArchPerms getCapPermsAndMode
    simp only [hm', Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rw [show (ap_p_decode ap) default = .ok ((legalizePermsAndMode perms mode).1, m') default from hdec]; rfl

theorem pureSail_setArchPerms (cap : Capability) (perms : ArchPerms) :
    PureSail (setArchPerms cap perms)
      (fun c' =>
        c' = { cap with ap_p := c'.ap_p } ∧
        (capWellFormed cap → capWellFormed c') ∧
        (capWellFormed cap →
          (cap.tag = true → ∃ b t, capBounds cap = some (b, t)) →
          (cap.tag = true → cap.sealed = false) →
          (∀ p, cap.tag = true → capPackedPerms cap = some (packPerms p cap.g cap.sd_perms) →
            archPermsLeq perms p = true) →
          capLeq c' cap)) := by
  unfold setArchPerms
  refine PureSail.bind (pureSail_getCapMode cap) fun mode _ =>
    (pureSail_setCapPermsAndMode cap perms mode).weaken fun c' ⟨heq, _, hwf_imp, hpack⟩ =>
      ⟨heq, hwf_imp, fun hwf hb huns hsub => capLeq_of_ap_p heq hwf (hwf_imp hwf) hb huns hpack
        (fun p ht hp => archPermsLeq_trans (legalizePermsAndMode_sub perms mode) (hsub p ht hp))⟩

theorem pureSail_setCapMode (cap : Capability) (mode : PointerMode) :
    PureSail (setCapMode cap mode)
      (fun c' =>
        (capWellFormed cap → capWellFormed c') ∧
        (CapCanonical cap → CapCanonical c') ∧
        (capWellFormed cap →
          (cap.tag = true → ∃ b t, capBounds cap = some (b, t)) →
          (cap.tag = true → cap.sealed = false) →
          capLeq c' cap)) := by
  unfold setCapMode getArchPermsLegalized; simp only [bind_assoc]
  refine PureSail.bind (pureSail_getArchPerms cap) fun optP hoptP => ?_
  cases optP with
  | none =>
    simp only [pure_bind]
    exact (pureSail_setCapPermsAndMode cap null_perms mode).weaken fun c' ⟨heq, _, hwf_imp, _⟩ =>
      ⟨hwf_imp, fun hcan => by rw [heq]; exact hcan, fun hwf _ _ ht' => by
        have hm := hwf (by rw [heq] at ht'; exact ht'); rw [hoptP] at hm; cases hm⟩
  | some p =>
    simp only [pure_bind]
    refine (pureSail_setCapPermsAndMode cap p mode).weaken fun c' ⟨heq, _, hwf_imp, hpack⟩ =>
      ⟨hwf_imp, fun hcan => by rw [heq]; exact hcan,
       fun hwf hb huns => capLeq_of_ap_p heq hwf (hwf_imp hwf) hb huns hpack fun p0 _ hp0 => ?_⟩
    rw [hoptP.2] at hp0; rw [packPerms_inj (Option.some.inj hp0).symm]
    exact legalizePermsAndMode_sub p mode

private theorem pureSail_capBoundsEqual (c1 c2 : Capability) :
    PureSail (capBoundsEqual c1 c2)
      (fun eq => eq = true → ∃ base top, capBounds c1 = some (base, top) ∧ capBounds c2 = some (base, top)) := by
  unfold capBoundsEqual
  refine PureSail.bind (pureSail_getCapBounds c1) fun b1 hb1 =>
    PureSail.bind (pureSail_getCapBounds c2) fun b2 hb2 => ?_
  cases b1 with
  | none => exact PureSail.pure (fun h => by cases h)
  | some p1 =>
    cases b2 with
    | none => exact PureSail.pure (fun h => by cases h)
    | some p2 =>
      rcases p1 with ⟨b1, t1⟩; rcases p2 with ⟨b2, t2⟩
      refine PureSail.pure fun h => ?_
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨b1, t1, hb1, hb2⟩

theorem pureSail_setCapAddr (c : Capability) (addr : BitVec 64) :
    PureSail (setCapAddr c addr)
      (fun res =>
        res.2 = { c with address := addr } ∧
        (res.1 = true →
          ∃ base top, capBounds c = some (base, top) ∧ capBounds res.2 = some (base, top) ∧
          capIsMalformed c = false ∧ capIsMalformed res.2 = false)) := by
  unfold setCapAddr
  refine PureSail.bind (pureSail_capBoundsEqual c { c with address := addr }) fun rep hrep =>
    PureSail.pure ⟨rfl, fun htrue => ?_⟩
  obtain ⟨base, top, hb1, hb2⟩ := hrep htrue
  have hm1 : capIsMalformed c = false := by
    cases hm : capIsMalformed c
    · rfl
    · unfold capBounds getCapBounds getCapBoundsBits at hb1; simp [hm, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hb1
  exact ⟨base, top, hb1, hb2, hm1, hm1⟩

theorem preservesRegs_setCapAddr (c : Capability) (addr : BitVec 64) :
    PreservesRegs (setCapAddr c addr)
      (fun res => res.2 = { c with address := addr } ∧
        (res.1 = true → ∃ base top, capBounds c = some (base, top) ∧ capBounds res.2 = some (base, top) ∧
          capIsMalformed c = false ∧ capIsMalformed res.2 = false)) :=
  (pureSail_setCapAddr c addr).toPreservesRegs

/-- Unified `setCapAddrChecked` spec: well-formed, authority-monotone, exact address,
    unsealed whenever `allowSealedUnchanged = false` and tagged, and preserves `CapCanonical`. -/
theorem pureSail_setCapAddrChecked_full (c : Capability) (addr : BitVec 64) (allowSealedUnchanged : Bool) :
    PureSail (setCapAddrChecked c addr allowSealedUnchanged)
      (fun c' => capWellFormed c' ∧ capLeq c' c ∧ c'.address = addr ∧
        (allowSealedUnchanged = false → c'.tag = true → c'.sealed = false) ∧
        (CapCanonical c → CapCanonical c')) := by
  unfold setCapAddrChecked
  refine PureSail.bind (pureSail_setCapAddr c addr) fun ⟨rep, newCap⟩ ⟨hnew, hrep⟩ => ?_
  dsimp only at hnew hrep
  refine PureSail.pure ⟨?_, ?_, by unfold clearTagIf; rw [hnew], ?_, fun hcan => by unfold clearTagIf; rw [hnew]; exact hcan⟩
  · intro ht'
    have h := (clearTagIf_tag_eq_true ht').2
    simp only [Bool.or_eq_false_iff] at h
    unfold clearTagIf; rw [hnew]; exact h.2.2
  · intro ht'
    obtain ⟨ht, hcond⟩ := clearTagIf_tag_eq_true ht'
    simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hcond
    obtain ⟨hrep_t, hseal, _⟩ := hcond
    obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep hrep_t
    have hwf : capWellFormed c := fun _ => hm1
    have ht_c : c.tag = true := by rw [hnew] at ht; exact ht
    obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht_c
    refine ⟨ht_c, fun _ => hm2, hwf,
            ⟨base, top, base, top, hb2, hb1, Nat.le_refl _, Nat.le_refl _⟩,
            ⟨_, _, by rw [← hp, hnew]; rfl, hp, permsLeq_refl _⟩,
            by unfold clearTagIf; rw [hnew]; exact Nat.le_refl _, fun hs => ?_⟩
    unfold clearTagIf; rw [hnew]
    unfold capIsSealed at hseal
    simp only [hs, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hseal
    exact ⟨hs, hseal.2, rfl, rfl, by rw [← hnew]; exact hb2.trans hb1.symm⟩
  · intro hall ht'
    have hcond := (clearTagIf_tag_eq_true ht').2
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, hall, Functions.not, Bool.not_false,
               Bool.true_or] at hcond
    unfold clearTagIf; rw [hnew]
    rcases hcond.2.1 with h | h
    · exact h
    · cases h

theorem pureSail_incCapAddrChecked (c : Capability) (delta : BitVec 64) :
    PureSail (incCapAddrChecked c delta) (fun c' => capWellFormed c' ∧ capLeq c' c ∧ (CapCanonical c → CapCanonical c')) :=
  (pureSail_setCapAddrChecked_full c (c.address + delta) false).weaken fun _ ⟨h1, h2, _, _, h5⟩ => ⟨h1, h2, h5⟩

theorem pureSail_capIsSubset (c0 c1 : Capability) :
    PureSail (capIsSubset c0 c1)
      (fun b => b = true →
        capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
        (∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧ b1 ≤ b0 ∧ t0 ≤ t1) ∧
        (∃ p0 p1, capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧ permsLeq p0 p1) ∧
        c0.g.toNat ≤ c1.g.toNat) := by
  unfold capIsSubset; simp only [bind_assoc]
  refine PureSail.bind (pureSail_getCapBounds c0) fun b0 hb0 =>
    PureSail.bind (pureSail_getCapBounds c1) fun b1 hb1 =>
    PureSail.bind (P := fun bs => bs = true → ∃ b0' t0' b1' t1',
      capBounds c0 = some (b0', t0') ∧ capBounds c1 = some (b1', t1') ∧ b1' ≤ b0' ∧ t0' ≤ t1') ?_ fun bs hbs =>
    PureSail.bind (pureSail_getArchPerms c0) fun p0 hp0 =>
    PureSail.bind (pureSail_getArchPerms c1) fun p1 hp1 =>
    PureSail.bind (P := fun ps => ps = true → capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
      ∃ p0' p1', capPackedPerms c0 = some p0' ∧ capPackedPerms c1 = some p1' ∧ permsLeq p0' p1') ?_ fun ps hps =>
    PureSail.pure fun hall => ?_
  · cases b0 with
    | none => exact PureSail.pure (fun h => by cases h)
    | some p0 =>
      cases b1 with
      | none => exact PureSail.pure (fun h => by cases h)
      | some p1 =>
        exact PureSail.pure fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨p0.1, p0.2, p1.1, p1.2, hb0, hb1, h.1, h.2⟩
  · cases p0 with
    | none => exact PureSail.pure (fun h => by cases h)
    | some a0 =>
      cases p1 with
      | none => exact PureSail.pure (fun h => by cases h)
      | some a1 =>
        exact PureSail.pure fun h => by
          simp only [beq_iff_eq] at h; exact ⟨hp0.1, hp1.1, _, _, hp0.2, hp1.2, h⟩
  · simp only [Bool.and_eq_true] at hall
    obtain ⟨hm0, hm1, hp⟩ := hps hall.2.1
    exact ⟨hm0, hm1, hbs hall.1, hp,
           by unfold zopz0zIzJ_u at hall; simpa [BitVec.toNatInt, decide_eq_true_eq] using hall.2.2.1⟩

private theorem pureSail_restrictLoadedG (loaded auth : Capability) :
    PureSail (restrictLoadedG loaded auth) (CapMonotone loaded) := by
  unfold restrictLoadedG
  refine PureSail.bind (PureSail.andM (PureSail.pure trivial)
    (PureSail.bind (pureSail_canLG auth) fun _ _ => PureSail.pure trivial)) fun restrictG _ => ?_
  cases restrictG
  · exact PureSail.pure (CapMonotone.refl loaded)
  · refine PureSail.pure ⟨fun hwf ht => hwf ht, id, fun hwf hb ht => ?_⟩
    obtain ⟨b, t, hbt⟩ := hb ht
    obtain ⟨p, hp, hget⟩ := capPackedPerms_some_of_wf hwf ht
    have hp' : capPackedPerms { loaded with g := 0#1 } = some (packPerms p 0#1 loaded.sd_perms) := by
      unfold capPackedPerms; rw [show (getArchPerms { loaded with g := 0#1 }).run default = .ok (some p) default from hget]
    exact ⟨ht, fun ht' => hwf ht', hwf, ⟨b, t, b, t, hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
           ⟨_, _, hp', hp, permsLeq_packPerms (archPermsLeq_refl p) (by bv_decide) BitVec.and_self⟩,
           Nat.zero_le _, fun hs => ⟨hs, rfl, rfl, rfl, rfl⟩⟩

private theorem archPermsLeq_clearWLM_LG (p : ArchPerms) (clearWLM clearLG : Bool) :
    archPermsLeq
      { p with W := p.W && Functions.not clearWLM,
               LM := p.LM && Functions.not clearWLM,
               LG := p.LG && Functions.not clearLG } p = true := by
  rcases p with ⟨_, _, _, _, _, _, _, _⟩; unfold archPermsLeq Functions.not; dsimp only; bv_decide

private theorem pureSail_legalizeLoadedArchPerms (loaded auth : Capability) :
    PureSail (legalizeLoadedArchPerms loaded auth) (CapMonotone loaded) := by
  unfold legalizeLoadedArchPerms
  refine PureSail.bind (PureSail.andM_both (PureSail.pure id) fun _ =>
    PureSail.bind (pureSail_canLM auth) fun _ _ => PureSail.pure fun _ => trivial) fun clearWLM hWLM =>
    PureSail.bind (PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.bind (pureSail_canLG auth) fun _ _ => PureSail.pure fun _ => trivial) fun clearLG hLG => ?_
  dsimp only
  cases hclr : (clearWLM || clearLG)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact PureSail.pure (CapMonotone.refl loaded)
  · have huns : loaded.sealed = false := by
      have htu : (loaded.tag && Functions.not (capIsSealed loaded)) = true := by
        cases clearWLM <;> cases clearLG <;> simp at hclr
        · exact (hLG rfl).1
        · exact (hWLM rfl).1
        · exact (hWLM rfl).1
      simp [capIsSealed, Functions.not] at htu; exact htu.2
    simp only [↓reduceIte]; unfold getArchPermsLegalized; simp only [bind_assoc]
    refine PureSail.bind (pureSail_getArchPerms loaded) fun optP hoptP => ?_
    cases optP with
    | none =>
      simp only [pure_bind]
      exact (pureSail_setArchPerms loaded _).weaken fun c' ⟨heq, hwf_imp, _⟩ =>
        ⟨hwf_imp, fun hcan => by rw [heq]; exact hcan,
         fun hwf _ ht' => by have hm := hwf (by rw [heq] at ht'; exact ht'); rw [hoptP] at hm; cases hm⟩
    | some p =>
      simp only [pure_bind]
      exact (pureSail_setArchPerms loaded _).weaken fun c' ⟨heq, hwf_imp, hleq⟩ =>
        ⟨hwf_imp, fun hcan => by rw [heq]; exact hcan,
         fun hwf hb => hleq hwf hb (fun _ => huns) fun p0 _ hp0 => by
          rw [hoptP.2] at hp0; rw [packPerms_inj (Option.some.inj hp0).symm]
          exact archPermsLeq_clearWLM_LG p clearWLM clearLG⟩

theorem pureSail_legalizeLoadedPermissions (loaded auth : Capability) :
    PureSail (legalizeLoadedPermissions loaded auth) (CapMonotone loaded) := by
  unfold legalizeLoadedPermissions
  refine PureSail.bind (pureSail_restrictLoadedG loaded auth) fun c1 h1 => ?_
  dsimp only; split
  · exact (pureSail_legalizeLoadedArchPerms c1 auth).weaken fun _ h2 => h1.trans h2
  · exact PureSail.pure h1

theorem pureSail_legalizeStoredPermissions (stored auth : Capability) :
    PureSail (legalizeStoredPermissions stored auth) (CapMonotone stored) := by
  unfold legalizeStoredPermissions legalizeSL; simp only [pure_bind]
  refine PureSail.bind (pureSail_canSL auth) fun sl _ =>
    PureSail.pure ⟨fun hwf => capWellFormed_clearTagIf hwf _, id, fun hwf hb => ?_⟩
  cases (Functions.not sl && (stored.g == zeros (n := 1)))
  · simpa [clearTagIf, Functions.not] using capLeq_refl_of_bounds hwf hb
  · exact capLeq_of_untagged (by simp [clearTagIf, Functions.not]) stored

/-- In RV64D (`xlen = 64`), `validAddr` holds identically for all 64-bit addresses,
    so `convertInvalidAddrCap` is a state-independent identity function. -/
theorem pureSail_convertInvalidAddrCap (cap : Capability) :
    PureSail (convertInvalidAddrCap cap) (fun c' => c' = cap) := by
  unfold convertInvalidAddrCap convertInvalidAddrBits validAddr; dsimp only
  simp only [bne_self_eq_false, Bool.false_and, Functions.not, Bool.not_false,
             _root_.andM, pure_bind, toBool, Bool.true_or, Bool.or_true, bind_assoc]
  exact PureSail.bind (pureSail_capBoundsInfinite cap) fun _ _ =>
    PureSail.pure (by simp [clearTagIf, Functions.not])

theorem pureSail_setCapCSRAddr (c : Capability) (addr : BitVec 64) :
    PureSail (setCapCSRAddr c addr) (fun c' => capWellFormed c' ∧ capLeq c' c ∧ (CapCanonical c → CapCanonical c')) := by
  unfold setCapCSRAddr
  refine PureSail.bind (pureSail_setCapAddrChecked_full c addr false) fun c1 ⟨hwf1, hle1, _, _, hcan1⟩ =>
    PureSail.bind (PureSail.orM (PureSail.pure trivial) (pureSail_capBoundsInfinite c1)) fun ok _ =>
      PureSail.pure ⟨capWellFormed_clearTagIf hwf1 (Functions.not ok), ?_, hcan1⟩
  cases ok
  · exact capLeq_of_untagged (by simp [clearTagIf, Functions.not]) c
  · simpa [clearTagIf, Functions.not] using hle1

/-! ### 4. Permission Legalization Rules & Malformed Zeroing -/

theorem legalizePermsAndMode_64_rules (p : ArchPerms) (m : PointerMode) :
    let r := legalizePermsAndMode_64 p m
    (r.1.C = true → r.1.R = true ∨ r.1.W = true) ∧
    (r.1.LG = true → r.1.C = true ∧ r.1.R = true) ∧
    (r.1.LM = true → r.1.C = true ∧ r.1.R = true) ∧
    (r.1.SL = true → r.1.C = true ∧ r.1.W = true) ∧
    (r.1.ASR = true → r.1.X = true) ∧
    (r.2 = PointerMode.IntPtrMode → r.1.X = true) := by
  rcases p with ⟨_, _, _, _, _, _, _, _⟩
  cases m <;> simp only [legalizePermsAndMode_64, pointer_mode_encdec_backwards,
    Bool.or_eq_true, Bool.and_eq_true] <;> grind

theorem getCapPermsLegalized_malformed_zero (c : Capability) (hm : capIsMalformed c = true) :
    ∀ s res s', (getCapPermsLegalized c).run s = EStateM.Result.ok res s' →
      res = packPerms null_perms (zeros (n := 1)) (zeros (n := 4)) ∧
      _get_BitPerms_G res = 0#1 ∧ _get_BitPerms_SDP res = 0#4 := by
  intro s res s' hrun
  unfold getCapPermsLegalized at hrun; simp only [hm, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, by rw [← hrun.1]; decide, by rw [← hrun.1]; decide⟩

end CheriProofs
