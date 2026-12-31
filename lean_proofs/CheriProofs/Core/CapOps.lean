/-
  CheriProofs.Core.CapOps
  ==================
  Pure capability operation proofs (`PureSail` = state-independent, register-preserving):
  1. **Well-formedness** (`capWellFormed`): capability constructors and modifiers
     preserve `capWellFormed`.
  2. **Authority monotonicity** (`capLeq`, `capLeqStrict`): capability modifiers preserve
     `CapCanonical` and never escalate authority (bounds-narrowing compression
     monotonicity is proved in `CheriProofs.Core.Compression`).
  3. **Invalid virtual address conversion and CSR address updates** (`convertInvalidAddrCap`,
     `setCapCSRAddr`) with named specification structures (`SetCapAddrCheckedSpec`,
     `ConvertInvalidAddrCapSpec`).
-/

import CheriProofs.Core.Authority

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Basic Well-Formedness & Monotonicity Helpers -/

/-- `derived` preserves well-formedness and `CapCanonical` from `source`, and conveys no more
    authority than `source` under `capLeq`. -/
structure CapDerivedFrom (derived source : Capability) : Prop where
  preservesWellFormed : capWellFormed source → capWellFormed derived
  preservesCanonical  : CapCanonical source → CapCanonical derived
  authorityLe : capWellFormed source →
    (source.tag = true → ∃ b t, capBounds source = some (b, t)) → capLeq derived source

/-- Strict version of `CapDerivedFrom`: forbids even clearing `G` on sealed capabilities. -/
structure StrictCapDerivedFrom (derived source : Capability) : Prop where
  preservesWellFormed : capWellFormed source → capWellFormed derived
  preservesCanonical  : CapCanonical source → CapCanonical derived
  authorityLeStrict : capWellFormed source →
    (source.tag = true → ∃ b t, capBounds source = some (b, t)) → capLeqStrict derived source

theorem StrictCapDerivedFrom.toDerivedFrom {derived source : Capability}
    (h : StrictCapDerivedFrom derived source) : CapDerivedFrom derived source :=
  ⟨h.preservesWellFormed, h.preservesCanonical, fun hwf hb => (h.authorityLeStrict hwf hb).toCapLeq⟩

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

theorem capBoundsCheckMalformed_eq_false_of_capIsMalformed_false {c : Capability}
    (hm : capIsMalformed c = false) : capBoundsCheckMalformed c = false := by
  unfold capBoundsCheckMalformed
  split
  · exact (capIsMalformed_false_parts hm).1
  · exact hm

theorem boundsMalformed_eq_false_of_capBoundsCheckMalformed_false {c : Capability}
    (hm : capBoundsCheckMalformed c = false) : boundsMalformed c = false := by
  unfold capBoundsCheckMalformed at hm
  split at hm
  · exact hm
  · exact (capIsMalformed_false_parts hm).1

theorem capIsMalformed_eq_false_of_capBoundsCheckMalformed_false_full
    (hfull : sys_cheri_minimal_integrity_checks = false) {c : Capability}
    (hm : capBoundsCheckMalformed c = false) : capIsMalformed c = false := by
  simpa [capBoundsCheckMalformed, hfull] using hm

theorem capIsMalformed_false_of_wf_and_boundsCheck {c : Capability}
    (hwf : capWellFormed c) (ht : c.tag = true) (hbm : capBoundsCheckMalformed c = false) :
    capIsMalformed c = false := by
  have ⟨_, hpm, hrv⟩ := capIsMalformed_false_parts (hwf ht)
  have hbo := boundsMalformed_eq_false_of_capBoundsCheckMalformed_false hbm
  unfold capIsMalformed
  simp [Functions.not, hrv, hpm, hbo]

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
  cases p with
  | mk r w c x lm sl lg asr =>
    cases r <;> cases w <;> cases c <;> cases x <;> cases lm <;> cases sl <;> cases lg <;> cases asr <;> rfl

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
       (if sys_cheri_zylg then g else 1#1) ++
       (if sys_cheri_zylg then BitVec.ofBool p.SL else 1#1) ++
       (if sys_cheri_zylg then BitVec.ofBool p.LG else 1#1) ++
       BitVec.ofBool p.LM ++ BitVec.ofBool p.W) := by
  have hbf : ∀ b : Bool, bool_bits_forwards b = BitVec.ofBool b := by intro b; cases b <;> rfl
  rcases p with ⟨r, w, c, x, lm, sl, lg, asr⟩
  unfold packPerms
  simp only [_update_BitPerms_G, _update_BitPerms_LG, _update_BitPerms_SL, _update_BitPerms_LM,
    _update_BitPerms_C, _update_BitPerms_W, _update_BitPerms_R, _update_BitPerms_X,
    _update_BitPerms_ASR, _update_BitPerms_SDP, _update_BitPerms_reserved_1_0,
    _update_BitPerms_reserved_1_1, Mk_BitPerms, zeros, ones,
    Sail.BitVec.updateSubrange, hbf]
  simp only [BitVec.updateSubrange', BitVec.zeroExtend_eq_setWidth, BitVec.allOnes,
    sail_ones, BitVec.zero_eq]
  simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow]
  cases sys_cheri_zylg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> bv_decide

theorem packPerms_inj {p1 p2 : ArchPerms} {g : BitVec 1} {sd : BitVec 4}
    (h : packPerms p1 g sd = packPerms p2 g sd)
    (hsl : sys_cheri_zylg = true ∨ (p1.SL = p2.SL ∧ p1.LG = p2.LG)) : p1 = p2 := by
  rw [packPerms_eq_bv, packPerms_eq_bv] at h
  rcases p1 with ⟨r1, w1, c1, x1, lm1, sl1, lg1, asr1⟩
  rcases p2 with ⟨r2, w2, c2, x2, lm2, sl2, lg2, asr2⟩
  dsimp only at h hsl
  cases hz : sys_cheri_zylg
  · simp only [hz, Bool.false_eq_true, false_or, ↓reduceIte] at h hsl
    have : r1 = r2 ∧ w1 = w2 ∧ c1 = c2 ∧ x1 = x2 ∧ lm1 = lm2 ∧ asr1 = asr2 := by bv_decide
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
    obtain ⟨rfl, rfl⟩ := hsl; rfl
  · simp only [hz, ↓reduceIte] at h
    have : r1 = r2 ∧ w1 = w2 ∧ c1 = c2 ∧ x1 = x2 ∧ lm1 = lm2 ∧ sl1 = sl2 ∧ lg1 = lg2 ∧ asr1 = asr2 := by
      bv_decide
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this; rfl

theorem archPermsLeq_of_packPerms_eq {p1 p2 : ArchPerms} {g : BitVec 1} {sd : BitVec 4}
    (h : packPerms p1 g sd = packPerms p2 g sd)
    (h1 : sys_cheri_zylg = true ∨ (p1.SL = false ∧ p1.LG = false)) :
    archPermsLeq p1 p2 = true := by
  rw [packPerms_eq_bv, packPerms_eq_bv] at h
  rcases p1 with ⟨r1, w1, c1, x1, lm1, sl1, lg1, asr1⟩
  rcases p2 with ⟨r2, w2, c2, x2, lm2, sl2, lg2, asr2⟩
  dsimp only [archPermsLeq] at h h1 ⊢
  cases hz : sys_cheri_zylg
  · simp only [hz, Bool.false_eq_true, false_or, ↓reduceIte] at h h1
    obtain ⟨rfl, rfl⟩ := h1
    have : r1 = r2 ∧ w1 = w2 ∧ c1 = c2 ∧ x1 = x2 ∧ lm1 = lm2 ∧ asr1 = asr2 := by bv_decide
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this; bv_decide
  · simp only [hz, ↓reduceIte] at h
    have : r1 = r2 ∧ w1 = w2 ∧ c1 = c2 ∧ x1 = x2 ∧ lm1 = lm2 ∧ sl1 = sl2 ∧ lg1 = lg2 ∧ asr1 = asr2 := by
      bv_decide
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this; bv_decide

theorem legalizePermsAndMode_sl_lg_false_of_no_zylg (hz : sys_cheri_zylg = false)
    (p : ArchPerms) (m : PointerMode) :
    (legalizePermsAndMode p m).1.SL = false ∧ (legalizePermsAndMode p m).1.LG = false := by
  unfold legalizePermsAndMode legalizePermsAndMode_64
  simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases p with ⟨r, w, c, x, lm, sl, lg, asr⟩
  cases r <;> cases w <;> cases c <;> cases x <;> cases lm <;> exact ⟨rfl, rfl⟩

theorem ap_p_decode_sl_lg_false_of_no_zylg (hz : sys_cheri_zylg = false)
    {c : Capability} {p : ArchPerms}
    (hget : (getArchPerms c).run default = EStateM.Result.ok (some p) default) :
    p.SL = false ∧ p.LG = false := by
  unfold getArchPerms getCapPermsAndMode at hget
  split at hget
  · cases hget
  · simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hget
    cases hd : (ap_p_decode c.ap_p) default with
    | error _ _ => rw [hd] at hget; cases hget
    | ok pm s' =>
      rw [hd] at hget
      have hpeq : pm.1 = p := by
        injection hget with hopt
        exact Option.some.inj hopt
      unfold ap_p_decode ap_p_encdec_64_forwards at hd
      rw [hz] at hd
      dsimp only [EStateM.run] at hd
      revert hd
      split
      · split
        · next hguard =>
          intro hd
          simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hd
          have hpm := hd.1
          rw [← hpeq, ← hpm]
          simp only [Bool.false_or, Bool.and_eq_true, Functions.not, Bool.not_eq_true'] at hguard
          exact ⟨hguard.1.1, hguard.1.2⟩
        · intro hd
          simp [Bind.bind, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
                MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hd
      · intro hd
        simp [Bind.bind, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
              MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hd

theorem permsLeq_packPerms {p1 p2 : ArchPerms} {g1 g2 : BitVec 1} {sd1 sd2 : BitVec 4}
    (hp : archPermsLeq p1 p2 = true) (hg : (g1 &&& g2) = g1) (hsd : (sd1 &&& sd2) = sd1) :
    permsLeq (packPerms p1 g1 sd1) (packPerms p2 g2 sd2) := by
  unfold permsLeq; rw [packPerms_eq_bv, packPerms_eq_bv]
  rcases p1 with ⟨_, _, _, _, _, _, _, _⟩; rcases p2 with ⟨_, _, _, _, _, _, _, _⟩
  unfold archPermsLeq at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
  cases sys_cheri_zylg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> bv_decide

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
  cases hm : capBoundsCheckMalformed c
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

theorem pureSail_getArchPerms_zylg (c : Capability) :
    PureSail (getArchPerms c)
      (fun res => match res with
        | none => capIsMalformed c = true
        | some p => capIsMalformed c = false ∧ capPackedPerms c = some (packPerms p c.g c.sd_perms) ∧
            (sys_cheri_zylg = false → p.SL = false ∧ p.LG = false)) := by
  unfold getArchPerms getCapPermsAndMode
  cases hm : capIsMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine PureSail.bind
      (PureSail.bind (pureSail_ap_p_decode c.ap_p) fun pm hdec =>
        PureSail.pure
          (Q := fun res => match res with
            | none => False
            | some pm' => (ap_p_decode c.ap_p).run default = EStateM.Result.ok pm' default)
          hdec)
      fun res hres => ?_
    cases res with
    | none => exact False.elim hres
    | some pm =>
      rcases pm with ⟨p, m⟩
      refine PureSail.pure ⟨trivial, ?_, fun hz => ?_⟩
      · unfold capPackedPerms getArchPerms getCapPermsAndMode
        simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind]
        rw [show (ap_p_decode c.ap_p) default = EStateM.Result.ok (p, m) default from hres]; rfl
      · refine ap_p_decode_sl_lg_false_of_no_zylg hz (c := c) ?_
        unfold getArchPerms getCapPermsAndMode
        simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
        rw [show (ap_p_decode c.ap_p) default = EStateM.Result.ok (p, m) default from hres]; rfl
  · simp only [↓reduceIte]; exact PureSail.pure trivial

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

theorem pureSail_capBoundsInfinite (c : Capability) :
    PureSail (capBoundsInfinite c)
      (fun inf => inf = true → ∃ top, capBounds c = some (0, top) ∧ top ≥ 2 ^ 64) := by
  unfold capBoundsInfinite
  refine PureSail.bind (pureSail_getCapBounds c) fun res hres => ?_
  cases res with
  | none => exact PureSail.pure (fun h => by cases h)
  | some p =>
    rcases p with ⟨b, t⟩
    refine PureSail.pure fun h => ?_
    unfold decodedBoundsInfinite at h
    simp only [Bool.and_eq_true, beq_iff_eq, ge_iff_le, decide_eq_true_eq] at h
    obtain ⟨hb0, htop⟩ := h
    subst hb0
    refine ⟨t, hres, ?_⟩
    simp only [Functions.xlen] at htop
    exact_mod_cast htop

theorem pureSail_inCapBounds (c : Capability) (addr : BitVec 64) (size : Nat) :
    PureSail (inCapBounds c addr size) :=
  PureSail.bind (pureSail_getCapBounds c) fun res _ => by cases res <;> exact PureSail.pure trivial

theorem pureSail_inCapBoundsNoWrap (c : Capability) (addr : BitVec 64) (size : Nat) :
    PureSail (inCapBoundsNoWrap c addr size) :=
  PureSail.bind (pureSail_getCapBounds c) fun res _ => by cases res <;> exact PureSail.pure trivial

/-! ### 4. Key `capLeq` Builders & Capability Modifier Theorems -/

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
         ⟨_, _, hp, hp, permsLeq_refl _⟩, Nat.le_refl _, fun _ => Or.inl rfl⟩

theorem capLeqStrict_refl_of_bounds {c : Capability} (hwf : capWellFormed c)
    (hb : c.tag = true → ∃ b t, capBounds c = some (b, t)) : capLeqStrict c c :=
  ⟨capLeq_refl_of_bounds hwf hb, fun _ _ => rfl⟩

theorem CapDerivedFrom.refl (c : Capability) : CapDerivedFrom c c :=
  ⟨id, id, fun hwf hb => capLeq_refl_of_bounds hwf hb⟩

theorem StrictCapDerivedFrom.refl (c : Capability) : StrictCapDerivedFrom c c :=
  ⟨id, id, fun hwf hb => capLeqStrict_refl_of_bounds hwf hb⟩

theorem CapDerivedFrom.trans {c2 c1 c : Capability} (h2 : CapDerivedFrom c2 c1) (h1 : CapDerivedFrom c1 c) :
    CapDerivedFrom c2 c := by
  refine ⟨fun hwf => h2.preservesWellFormed (h1.preservesWellFormed hwf),
          fun hcan => h2.preservesCanonical (h1.preservesCanonical hcan),
          fun hwf hb => ?_⟩
  have hle1 := h1.authorityLe hwf hb
  have hb1 : c1.tag = true → ∃ b t, capBounds c1 = some (b, t) := fun ht1 => by
    obtain ⟨b, t, _, _, hbt, _⟩ := capLeq_bounds hle1 ht1; exact ⟨b, t, hbt⟩
  exact capLeq_trans (h2.authorityLe (h1.preservesWellFormed hwf) hb1) hle1

theorem StrictCapDerivedFrom.trans {c2 c1 c : Capability}
    (h2 : StrictCapDerivedFrom c2 c1) (h1 : StrictCapDerivedFrom c1 c) :
    StrictCapDerivedFrom c2 c := by
  refine ⟨fun hwf => h2.preservesWellFormed (h1.preservesWellFormed hwf),
          fun hcan => h2.preservesCanonical (h1.preservesCanonical hcan),
          fun hwf hb => ?_⟩
  have hle1 := h1.authorityLeStrict hwf hb
  have hb1 : c1.tag = true → ∃ b t, capBounds c1 = some (b, t) := fun ht1 => by
    obtain ⟨b, t, _, _, hbt, _⟩ := capLeq_bounds hle1.toCapLeq ht1; exact ⟨b, t, hbt⟩
  exact capLeqStrict_trans (h2.authorityLeStrict (h1.preservesWellFormed hwf) hb1) hle1

theorem capBounds_with_ap_p (cap : Capability) (ap : BitVec 9)
    (hm1 : capIsMalformed cap = false) (hm2 : capIsMalformed { cap with ap_p := ap } = false) :
    capBounds { cap with ap_p := ap } = capBounds cap := by
  unfold capBounds getCapBounds getCapBoundsBits
  simp only [capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm1,
             capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm2,
             Bool.false_eq_true, ↓reduceIte]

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
private theorem capLeqStrict_of_ap_p {cap c' : Capability} {p' : ArchPerms}
    (heq : c' = { cap with ap_p := c'.ap_p })
    (hwf : capWellFormed cap) (hwf' : capWellFormed c')
    (hb : cap.tag = true → ∃ b t, capBounds cap = some (b, t))
    (huns : cap.tag = true → cap.sealed = false)
    (hpack : capIsMalformed c' = false → capPackedPerms c' = some (packPerms p' cap.g cap.sd_perms))
    (hsub : ∀ p, cap.tag = true → capPackedPerms cap = some (packPerms p cap.g cap.sd_perms) →
      archPermsLeq p' p = true) : capLeqStrict c' cap := by
  refine ⟨fun ht' => ?_, fun ht' hs => by
    have ht : cap.tag = true := by rw [heq] at ht'; exact ht'
    rw [huns ht] at hs; cases hs⟩
  have ht : cap.tag = true := by rw [heq] at ht'; exact ht'
  obtain ⟨b, t, hbt⟩ := hb ht
  have hbt' : capBounds c' = some (b, t) := by
    rw [heq, capBounds_with_ap_p cap c'.ap_p (hwf ht) (by rw [← heq]; exact hwf' ht'), hbt]
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  exact ⟨ht, hwf', hwf, ⟨b, t, b, t, hbt', hbt, Nat.le_refl _, Nat.le_refl _⟩,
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
          capLeqStrict c' cap)) := by
  unfold setArchPerms
  refine PureSail.bind (pureSail_getCapMode cap) fun mode _ =>
    (pureSail_setCapPermsAndMode cap perms mode).weaken fun c' ⟨heq, _, hwf_imp, hpack⟩ =>
      ⟨heq, hwf_imp, fun hwf hb huns hsub => capLeqStrict_of_ap_p heq hwf (hwf_imp hwf) hb huns hpack
        (fun p ht hp => archPermsLeq_trans (legalizePermsAndMode_sub perms mode) (hsub p ht hp))⟩

theorem pureSail_setCapMode (cap : Capability) (mode : PointerMode) :
    PureSail (setCapMode cap mode)
      (fun c' =>
        (capWellFormed cap → capWellFormed c') ∧
        (CapCanonical cap → CapCanonical c') ∧
        (capWellFormed cap →
          (cap.tag = true → ∃ b t, capBounds cap = some (b, t)) →
          (cap.tag = true → cap.sealed = false) →
          capLeqStrict c' cap)) := by
  unfold setCapMode getArchPermsLegalized; simp only [bind_assoc]
  refine PureSail.bind (pureSail_getArchPerms_zylg cap) fun optP hoptP => ?_
  cases optP with
  | none =>
    simp only [pure_bind]
    exact (pureSail_setCapPermsAndMode cap null_perms mode).weaken fun c' ⟨heq, _, hwf_imp, _⟩ =>
      ⟨hwf_imp, fun hcan => by rw [heq]; exact hcan, fun hwf _ _ =>
        capLeqStrict_of_untagged (by
          cases ht' : c'.tag with
          | false => rfl
          | true =>
            have hm := hwf (by rw [heq] at ht'; exact ht')
            rw [hoptP] at hm; cases hm) cap⟩
  | some p =>
    simp only [pure_bind]
    refine (pureSail_setCapPermsAndMode cap p mode).weaken fun c' ⟨heq, _, hwf_imp, hpack⟩ =>
      ⟨hwf_imp, fun hcan => by rw [heq]; exact hcan,
       fun hwf hb huns => capLeqStrict_of_ap_p heq hwf (hwf_imp hwf) hb huns hpack fun p0 _ hp0 => ?_⟩
    rw [hoptP.2.1] at hp0
    have h1 := archPermsLeq_of_packPerms_eq (Option.some.inj hp0)
      (match hz : sys_cheri_zylg with
       | false => Or.inr (hoptP.2.2 hz)
       | true => Or.inl rfl)
    exact archPermsLeq_trans (legalizePermsAndMode_sub p mode) h1

theorem pureSail_capBoundsEqual (c1 c2 : Capability) :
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
          capBoundsCheckMalformed c = false ∧ capBoundsCheckMalformed res.2 = false)) := by
  unfold setCapAddr
  refine PureSail.bind (pureSail_capBoundsEqual c { c with address := addr }) fun rep hrep =>
    PureSail.pure ⟨rfl, fun htrue => ?_⟩
  obtain ⟨base, top, hb1, hb2⟩ := hrep htrue
  have hm1 : capBoundsCheckMalformed c = false := by
    cases hm : capBoundsCheckMalformed c
    · rfl
    · unfold capBounds getCapBounds getCapBoundsBits at hb1
      simp [hm, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hb1
  have hm2 : capBoundsCheckMalformed { c with address := addr } = false := by
    cases hm : capBoundsCheckMalformed { c with address := addr }
    · rfl
    · unfold capBounds getCapBounds getCapBoundsBits at hb2
      simp [hm, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hb2
  exact ⟨base, top, hb1, hb2, hm1, hm2⟩

theorem preservesRegs_setCapAddr (c : Capability) (addr : BitVec 64) :
    PreservesRegs (setCapAddr c addr)
      (fun res => res.2 = { c with address := addr } ∧
        (res.1 = true → ∃ base top, capBounds c = some (base, top) ∧ capBounds res.2 = some (base, top) ∧
          capBoundsCheckMalformed c = false ∧ capBoundsCheckMalformed res.2 = false)) :=
  (pureSail_setCapAddr c addr).toPreservesRegs

/-- Unconditional bounds-integrity postcondition of `setCapAddrChecked`, valid in both
    `minimal_integrity_checks` modes. -/
theorem pureSail_setCapAddrChecked_bounds_ok (c : Capability) (addr : BitVec 64) (allowSealedUnchanged : Bool) :
    PureSail (setCapAddrChecked c addr allowSealedUnchanged)
      (fun c' => c'.tag = true → boundsMalformed c' = false) := by
  unfold setCapAddrChecked
  refine PureSail.bind (pureSail_setCapAddr c addr) fun ⟨rep, newCap⟩ ⟨hnew, _⟩ => ?_
  dsimp only at hnew
  refine PureSail.pure fun ht' => ?_
  have h := (clearTagIf_tag_eq_true ht').2
  simp only [Bool.or_eq_false_iff] at h
  unfold clearTagIf; rw [hnew]
  exact boundsMalformed_eq_false_of_capBoundsCheckMalformed_false h.2.2

/-- Input-unconstrained `capWellFormed` postcondition of `setCapAddrChecked` when
    `minimal_integrity_checks = false`. -/
theorem pureSail_setCapAddrChecked_dest_wf (hfull : sys_cheri_minimal_integrity_checks = false)
    (c : Capability) (addr : BitVec 64) (allowSealedUnchanged : Bool) :
    PureSail (setCapAddrChecked c addr allowSealedUnchanged) capWellFormed := by
  unfold setCapAddrChecked
  refine PureSail.bind (pureSail_setCapAddr c addr) fun ⟨rep, newCap⟩ ⟨hnew, _⟩ => ?_
  dsimp only at hnew
  refine PureSail.pure fun ht' => ?_
  have h := (clearTagIf_tag_eq_true ht').2
  simp only [Bool.or_eq_false_iff] at h
  unfold clearTagIf; rw [hnew]
  exact capIsMalformed_eq_false_of_capBoundsCheckMalformed_false_full hfull h.2.2

/-- Postcondition of `setCapAddrChecked c addr allowSealedUnchanged`. -/
structure SetCapAddrCheckedSpec (c : Capability) (addr : BitVec 64)
    (allowSealedUnchanged : Bool) (c' : Capability) : Prop where
  preservesWellFormed : capWellFormed c → capWellFormed c'
  authorityLeStrict : capWellFormed c → capLeqStrict c' c
  addressEq : c'.address = addr
  unsealedWhenDisallowed : allowSealedUnchanged = false → c'.tag = true → c'.sealed = false
  preservesCanonical : CapCanonical c → CapCanonical c'

theorem SetCapAddrCheckedSpec.authorityLe {c : Capability} {addr : BitVec 64}
    {allowSealedUnchanged : Bool} {c' : Capability}
    (h : SetCapAddrCheckedSpec c addr allowSealedUnchanged c') (hwf : capWellFormed c) :
    capLeq c' c := (h.authorityLeStrict hwf).toCapLeq

/-- Unified `setCapAddrChecked` spec: preserves well-formedness and strict authority
    monotonicity, sets the exact address, unseals whenever `allowSealedUnchanged = false`
    and tagged, and preserves `CapCanonical`. -/
theorem pureSail_setCapAddrChecked (c : Capability) (addr : BitVec 64)
    (allowSealedUnchanged : Bool) :
    PureSail (setCapAddrChecked c addr allowSealedUnchanged)
      (SetCapAddrCheckedSpec c addr allowSealedUnchanged) := by
  unfold setCapAddrChecked
  refine PureSail.bind (pureSail_setCapAddr c addr) fun ⟨rep, newCap⟩ ⟨hnew, hrep⟩ => ?_
  dsimp only at hnew hrep
  refine PureSail.pure ⟨?_, fun hwf => ⟨?_, ?_⟩, by unfold clearTagIf; rw [hnew], ?_,
    fun hcan => by unfold clearTagIf; rw [hnew]; exact hcan⟩
  · intro hwf ht'
    have ht : c.tag = true := by rw [hnew] at ht'; exact (clearTagIf_tag_eq_true ht').1
    unfold clearTagIf; rw [hnew]; exact hwf ht
  · intro ht'
    obtain ⟨ht, hcond⟩ := clearTagIf_tag_eq_true ht'
    simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hcond
    obtain ⟨hrep_t, hseal, _⟩ := hcond
    obtain ⟨base, top, hb1, hb2, _, _⟩ := hrep hrep_t
    have ht_c : c.tag = true := by rw [hnew] at ht; exact ht
    obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht_c
    refine ⟨ht_c, fun _ => by unfold clearTagIf; rw [hnew]; exact hwf ht_c, hwf,
            ⟨base, top, base, top, hb2, hb1, Nat.le_refl _, Nat.le_refl _⟩,
            ⟨_, _, by rw [← hp, hnew]; rfl, hp, permsLeq_refl _⟩,
            by unfold clearTagIf; rw [hnew]; exact Nat.le_refl _, fun hs => ?_⟩
    unfold clearTagIf; rw [hnew]
    unfold capIsSealed at hseal
    simp only [hs, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hseal
    exact Or.inl (by
      rw [hnew] at ht'; cases c; simp only [clearTagIf] at ht' ⊢; dsimp only at ht_c ⊢; rw [ht', hseal.2, ht_c])
  · intro ht' hs
    obtain ⟨ht, hcond⟩ := clearTagIf_tag_eq_true ht'
    simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hcond
    have hseal := hcond.2.1
    unfold capIsSealed at hseal
    simp only [hs, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hseal
    have ht_c : c.tag = true := by rw [hnew] at ht; exact ht
    unfold clearTagIf; rw [hnew]
    rw [hnew] at ht'; cases c; simp only [clearTagIf] at ht' ⊢; dsimp only at ht_c ⊢; rw [ht', hseal.2, ht_c]
  · intro hall ht'
    have hcond := (clearTagIf_tag_eq_true ht').2
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, hall, Functions.not, Bool.not_false,
               Bool.true_or] at hcond
    unfold clearTagIf; rw [hnew]
    rcases hcond.2.1 with h | h
    · exact h
    · cases h

theorem pureSail_incCapAddrChecked (c : Capability) (delta : BitVec 64) :
    PureSail (incCapAddrChecked c delta)
      (fun c' => (capWellFormed c → capWellFormed c') ∧ (capWellFormed c → capLeq c' c) ∧ (CapCanonical c → CapCanonical c')) :=
  (pureSail_setCapAddrChecked c (c.address + delta) false).weaken fun _ h =>
    ⟨h.preservesWellFormed, h.authorityLe, h.preservesCanonical⟩

theorem pureSail_incCapAddrChecked_strict (c : Capability) (delta : BitVec 64) :
    PureSail (incCapAddrChecked c delta)
      (fun c' => (capWellFormed c → capWellFormed c') ∧ (capWellFormed c → capLeqStrict c' c) ∧ (CapCanonical c → CapCanonical c')) :=
  (pureSail_setCapAddrChecked c (c.address + delta) false).weaken fun _ h =>
    ⟨h.preservesWellFormed, h.authorityLeStrict, h.preservesCanonical⟩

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
    PureSail (restrictLoadedG loaded auth) (fun derived => CapDerivedFrom derived loaded) := by
  unfold restrictLoadedG
  refine PureSail.bind (PureSail.andM_both (PureSail.pure id) fun _ =>
    PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.bind (pureSail_canLG auth) fun _ _ => PureSail.pure fun _ => trivial) fun restrictG hres => ?_
  cases restrictG
  · exact PureSail.pure (CapDerivedFrom.refl loaded)
  · have hz : sys_cheri_zylg = true := (hres rfl).1
    have hmal_eq : capIsMalformed { loaded with g := 0#1 } = capIsMalformed loaded := by
      unfold capIsMalformed permsMalformed capReservedValid boundsMalformed; simp [hz]
    have hgb_eq : capBounds { loaded with g := 0#1 } = capBounds loaded := by
      have hbm_eq : capBoundsCheckMalformed { loaded with g := 0#1 } = capBoundsCheckMalformed loaded := by
        unfold capBoundsCheckMalformed boundsMalformed; rw [hmal_eq]
      unfold capBounds getCapBounds getCapBoundsBits; rw [hbm_eq]
    have hga_eq : getArchPerms { loaded with g := 0#1 } = getArchPerms loaded := by
      unfold getArchPerms getCapPermsAndMode; rw [hmal_eq]
    refine PureSail.pure ⟨fun hwf ht => hmal_eq.trans (hwf ht), id, fun hwf hb ht => ?_⟩
    obtain ⟨b, t, hbt⟩ := hb ht
    obtain ⟨p, hp, hget⟩ := capPackedPerms_some_of_wf hwf ht
    have hp' : capPackedPerms { loaded with g := 0#1 } = some (packPerms p 0#1 loaded.sd_perms) := by
      unfold capPackedPerms; rw [hga_eq, hget]
    exact ⟨ht, fun ht' => hmal_eq.trans (hwf ht'), hwf, ⟨b, t, b, t, hgb_eq.trans hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
           ⟨_, _, hp', hp, permsLeq_packPerms (archPermsLeq_refl p) (by bv_decide) BitVec.and_self⟩,
           Nat.zero_le _, fun _ => by
             have hb1 : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
             rcases hb1 loaded.g with hg | hg
             · exact Or.inl (by cases loaded; simp at hg ⊢; exact hg.symm)
             · exact Or.inr ⟨hz, hg, rfl⟩⟩

private theorem pureSail_restrictLoadedG_strict (hz : sys_cheri_zylg = false) (loaded auth : Capability) :
    PureSail (restrictLoadedG loaded auth) (fun c' => c' = loaded) := by
  unfold restrictLoadedG
  refine PureSail.bind (PureSail.andM_both (PureSail.pure id) fun _ =>
    PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.bind (pureSail_canLG auth) fun _ _ => PureSail.pure fun _ => trivial) fun restrictG hres => ?_
  cases restrictG
  · exact PureSail.pure rfl
  · exfalso; have := (hres rfl).1; rw [hz] at this; cases this

private theorem archPermsLeq_clearWLM_LG (p : ArchPerms) (clearWLM clearLG : Bool) :
    archPermsLeq
      { p with W := p.W && Functions.not clearWLM,
               LM := p.LM && Functions.not clearWLM,
               LG := p.LG && Functions.not clearLG } p = true := by
  rcases p with ⟨_, _, _, _, _, _, _, _⟩; unfold archPermsLeq Functions.not; dsimp only; bv_decide

private theorem pureSail_legalizeLoadedArchPerms (loaded auth : Capability) :
    PureSail (legalizeLoadedArchPerms loaded auth) (fun derived => StrictCapDerivedFrom derived loaded) := by
  unfold legalizeLoadedArchPerms
  refine PureSail.bind (PureSail.andM_both (PureSail.pure id) fun _ =>
    PureSail.bind (pureSail_canLM auth) fun _ _ => PureSail.pure fun _ => trivial) fun clearWLM hWLM =>
    PureSail.bind (PureSail.andM_both (PureSail.pure id) fun _ =>
      PureSail.andM_both (PureSail.pure id) fun _ =>
        PureSail.bind (pureSail_canLG auth) fun _ _ => PureSail.pure fun _ => trivial) fun clearLG hLG => ?_
  dsimp only
  cases hclr : (clearWLM || clearLG)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact PureSail.pure (StrictCapDerivedFrom.refl loaded)
  · have huns : loaded.sealed = false := by
      have htu : (loaded.tag && Functions.not (capIsSealed loaded)) = true := by
        cases clearWLM <;> cases clearLG <;> simp at hclr
        · exact (hLG rfl).2.1
        · exact (hWLM rfl).1
        · exact (hWLM rfl).1
      simp [capIsSealed, Functions.not] at htu; exact htu.2
    simp only [↓reduceIte]; unfold getArchPermsLegalized; simp only [bind_assoc]
    refine PureSail.bind (pureSail_getArchPerms_zylg loaded) fun optP hoptP => ?_
    cases optP with
    | none =>
      simp only [pure_bind]
      exact (pureSail_setArchPerms loaded _).weaken fun c' ⟨heq, hwf_imp, _⟩ =>
        ⟨hwf_imp, fun hcan => by rw [heq]; exact hcan,
         fun hwf _ => capLeqStrict_of_untagged (by
           cases ht' : c'.tag with
           | false => rfl
           | true => have hm := hwf (by rw [heq] at ht'; exact ht'); rw [hoptP] at hm; cases hm) loaded⟩
    | some p =>
      simp only [pure_bind]
      exact (pureSail_setArchPerms loaded _).weaken fun c' ⟨heq, hwf_imp, hleq⟩ =>
        ⟨hwf_imp, fun hcan => by rw [heq]; exact hcan,
         fun hwf hb => hleq hwf hb (fun _ => huns) fun p0 _ hp0 => by
          rw [hoptP.2.1] at hp0
          have h1 := archPermsLeq_of_packPerms_eq (Option.some.inj hp0)
            (match hz : sys_cheri_zylg with
             | false => Or.inr (hoptP.2.2 hz)
             | true => Or.inl rfl)
          exact archPermsLeq_trans (archPermsLeq_clearWLM_LG p clearWLM clearLG) h1⟩

theorem pureSail_legalizeLoadedPermissions (loaded auth : Capability) :
    PureSail (legalizeLoadedPermissions loaded auth) (fun derived => CapDerivedFrom derived loaded) := by
  unfold legalizeLoadedPermissions
  refine PureSail.bind (pureSail_restrictLoadedG loaded auth) fun c1 h1 => ?_
  dsimp only; split
  · exact (pureSail_legalizeLoadedArchPerms c1 auth).weaken fun _ h2 => h2.toDerivedFrom.trans h1
  · exact PureSail.pure h1

theorem pureSail_legalizeLoadedPermissions_strict (hz : sys_cheri_zylg = false) (loaded auth : Capability) :
    PureSail (legalizeLoadedPermissions loaded auth) (fun derived => StrictCapDerivedFrom derived loaded) := by
  unfold legalizeLoadedPermissions
  refine PureSail.bind (pureSail_restrictLoadedG_strict hz loaded auth) fun c1 h1 => ?_
  rw [h1]; dsimp only; split
  · exact pureSail_legalizeLoadedArchPerms loaded auth
  · exact PureSail.pure (StrictCapDerivedFrom.refl loaded)

theorem pureSail_legalizeStoredPermissions (stored auth : Capability) :
    PureSail (legalizeStoredPermissions stored auth) (fun derived => StrictCapDerivedFrom derived stored) := by
  unfold legalizeStoredPermissions legalizeSL
  refine PureSail.bind
    (PureSail.andM (PureSail.pure (a := sys_cheri_zylg) trivial)
      (PureSail.bind (pureSail_canSL auth) fun _ _ => PureSail.pure trivial))
    fun cond _ => PureSail.pure ⟨fun hwf => capWellFormed_clearTagIf hwf _, id, fun hwf hb => ?_⟩
  cases cond
  · simpa [clearTagIf, Functions.not] using capLeqStrict_refl_of_bounds hwf hb
  · exact capLeqStrict_of_untagged (by simp [clearTagIf, Functions.not]) stored

/-! ### 5. Invalid Virtual Address Conversion (`validAddr`, `convertInvalidAddrBits`, `convertInvalidAddrCap`) -/

private theorem hartSupports_Ext_Sv57_true : hartSupports .Ext_Sv57 = true := by
  unfold hartSupports; decide

theorem validAddr_convertInvalidAddrBits_eq (a : BitVec 64) (h : validAddr a = true) :
    convertInvalidAddrBits a = a := by
  unfold convertInvalidAddrBits
  simp [sys_invalid_addr_conversion, h]

private theorem replicateBits_one_7 (b : BitVec 1) :
    BitVec.replicateBits b 7 = if b = 0#1 then 0x00#7 else 0x7F#7 := by
  decide +revert

private theorem extractLsb_eq_bv {w : Nat} (x : BitVec w) (hi lo : Nat) :
    Sail.BitVec.extractLsb x hi lo = (x >>> lo).setWidth (hi - lo + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
        BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

private theorem access_eq_bv {w : Nat} (x : BitVec w) (i : Nat) :
    BitVec.access x i = (x >>> i).setWidth 1 := by
  ext j hj
  have hj0 : j = 0 := by omega
  subst hj0
  by_cases h : i < w
  · simp [BitVec.access, getElem!_pos, BitVec.getElem_ofBool, BitVec.getElem_setWidth, h]
  · have hle : w ≤ i := Nat.le_of_not_lt h
    simp only [BitVec.access, BitVec.getElem_ofBool, BitVec.getElem_setWidth,
               BitVec.getLsbD_ushiftRight, Nat.add_zero]
    rw [getElem!_def, BitVec.getElem?_eq_none hle]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hle))).symm

private theorem signExtend_eq_bv {w m : Nat} (x : BitVec w) :
    Sail.BitVec.signExtend x m = x.signExtend m := rfl

private theorem validAddr_eq_bv (a : BitVec 64) :
    validAddr a = (a == (a.setWidth 57).signExtend 64) := by
  unfold validAddr
  simp only [sys_invalid_addr_conversion, hartSupports_Ext_Sv57_true, Functions.not,
             Bool.not_true, Bool.false_eq_true, ↓reduceIte, sign_extend, signExtend_eq_bv,
             extractLsb_eq_bv, BitVec.ushiftRight_zero]

private theorem convertInvalidAddrBits_eq_bv (a : BitVec 64) :
    convertInvalidAddrBits a =
      if a == (a.setWidth 57).signExtend 64 then a
      else (if (a >>> 56).setWidth 1 = 1#1 then 0x00#7 else 0x7F#7) +++ a.setWidth 57 := by
  unfold convertInvalidAddrBits
  rw [validAddr_eq_bv]
  simp only [sys_invalid_addr_conversion, hartSupports_Ext_Sv57_true, Functions.not,
             Bool.not_true, Bool.false_or, ↓reduceIte, replicateBits_one_7,
             extractLsb_eq_bv, BitVec.ushiftRight_zero, Complement.complement]
  cases h : (a == (a.setWidth 57).signExtend 64) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  bv_decide

theorem convertInvalidAddrBits_invalid_not_valid (a : BitVec 64) (h : validAddr a = false) :
    validAddr (convertInvalidAddrBits a) = false := by
  rw [validAddr_eq_bv] at h ⊢
  rw [convertInvalidAddrBits_eq_bv]
  bv_decide

theorem convertInvalidAddrBits_idempotent (a : BitVec 64) :
    convertInvalidAddrBits (convertInvalidAddrBits a) = convertInvalidAddrBits a := by
  rw [convertInvalidAddrBits_eq_bv, convertInvalidAddrBits_eq_bv]
  bv_decide

/-- If a non-malformed, canonical capability has infinite bounds (`base = 0 ∧ top ≥ 2^64`),
    then mutating `address` leaves `capBounds` completely unchanged (because `decodedBoundsInfinite`
    is impossible for `E < 51`, and forces `B = 0` for `E ∈ {51, 52}`). -/
theorem capBounds_with_address_of_infinite (c : Capability) (a : BitVec 64)
    (hm : capIsMalformed c = false) (hcan : CapCanonical c)
    (hinf : ∃ top, capBounds c = some (0, top) ∧ top ≥ 2 ^ 64) :
    capBounds { c with address := a } = capBounds c := by
  obtain ⟨top, hbt, htop_ge⟩ := hinf
  have ⟨hbm, _, _⟩ := capIsMalformed_false_parts hm
  have hE_ge0 : 0 ≤ c.E := by
    cases hie : c.internal_exponent with
    | false =>
      have h0 : c.E = 0 := by unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.1
      rw [h0]; decide
    | true =>
      unfold boundsMalformed at hbm
      rw [hie] at hbm
      simp only [Bool.true_and, Bool.or_eq_false_iff] at hbm
      have hge : (c.E <b 0) = false := hbm.2.1
      change decide (c.E < 0) = false at hge
      exact Int.not_lt.mp (of_decide_eq_false hge)
  have hE_le52 : c.E ≤ 52 := by
    cases hie : c.internal_exponent with
    | false =>
      have h0 : c.E = 0 := by unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.1
      rw [h0]; decide
    | true =>
      unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.2.1
  have hE_ie : c.E ≥ 51 → c.internal_exponent = true := fun h51 => by
    cases hie : c.internal_exponent with
    | false =>
      have h0 : c.E = 0 := by unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.1
      rw [h0] at h51; exact absurd h51 (by decide)
    | true => rfl
  have hge0_b : (c.E ≥b 0) = true := decide_eq_true hE_ge0
  have heval : ∀ x : BitVec 64,
      let R := c.B - (0b01#2 +++ (zeros (n := (Functions.cap_mantissa_width -i 2))))
      let a_mid := Sail.BitVec.truncate (shiftr x c.E) Functions.cap_mantissa_width
      let aHi := if zopz0zI_u a_mid R then (1 : Int) else 0
      let bHi := if zopz0zI_u c.B R then (1 : Int) else 0
      let tHi := if zopz0zI_u c.T R then (1 : Int) else 0
      let a_top := shiftr x (c.E +i Functions.cap_mantissa_width)
      let base0 : BitVec 65 := Sail.BitVec.truncate ((BitVec.addInt a_top (bHi -i aHi)) +++ (c.B +++ zeros (n := c.E))) 65
      let top0 : BitVec 65 := Sail.BitVec.truncate ((BitVec.addInt a_top (tHi -i aHi)) +++ (c.T +++ zeros (n := c.E))) 65
      let base2 : BitVec 2 := 0#1 +++ BitVec.join1 [BitVec.access base0 63]
      let top2 : BitVec 2 := Sail.BitVec.extractLsb top0 64 63
      let top1 : BitVec 65 := if (c.E <b 51) && zopz0zK_u (top2 - base2) 0b01#2
                              then BitVec.update top0 64 (Complement.complement (BitVec.access top0 64))
                              else top0
      capBounds { c with address := x } = some ((Sail.BitVec.extractLsb base0 63 0).toNat, top1.toNat) := by
    intro x
    unfold capBounds getCapBounds getCapBoundsBits
    have hm' : capIsMalformed { c with address := x } = false := hm
    simp only [capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm', Bool.false_eq_true, ↓reduceIte, hge0_b, sail_assert, PreSail.sail_assert,
               Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               Functions.cap_addr_width, Functions.cap_len_width, Functions.cap_max_E, BitVec.toNatInt]
    rfl
  have hc_eq : { c with address := c.address } = c := by cases c; rfl
  have hbt' := heval c.address
  rw [hc_eq, hbt, Option.some.injEq, Prod.mk.injEq] at hbt'
  obtain ⟨hb0_nat, htop_nat⟩ := hbt'
  by_cases h51 : c.E < 51
  · exfalso
    have hlt : (c.E <b 51) = true := decide_eq_true h51
    have hlt_bv : ∀ (base0 top0 : BitVec 65),
        base0.setWidth 64 = 0#64 →
        (if zopz0zK_u (Sail.BitVec.extractLsb top0 64 63 - (0#1 +++ BitVec.join1 [BitVec.access base0 63])) 0b01#2
         then BitVec.update top0 64 (Complement.complement (BitVec.access top0 64))
         else top0).toNat < 2 ^ 64 := by
      intro base0 top0 hbase
      have hb63 : (base0 >>> 63).setWidth 1 = 0#1 := by bv_decide
      have hjoin1 : ∀ b : BitVec 1, BitVec.join1 [b] = b := by decide +revert
      have hgt2 : ∀ a b : BitVec 2, zopz0zK_u a b = decide (a > b) := by decide +revert
      have hlt65 : (if (top0 >>> 63).setWidth 2 - (0#1 +++ 0#1) > 1#2
                    then BitVec.update top0 64 (~~~((top0 >>> 64).setWidth 1))
                    else top0) < (1#65 <<< 64) := by
        simp only [BitVec.update, Sail.BitVec.updateSubrange']
        bv_decide
      rw [access_eq_bv, access_eq_bv, extractLsb_eq_bv, hb63, hjoin1, hgt2]
      simp only [Complement.complement, decide_eq_true_eq]
      exact lt_of_lt_of_eq (BitVec.lt_def.mp hlt65) (by decide)
    have hbase0_zero : ∀ v : BitVec 65, (Sail.BitVec.extractLsb v 63 0).toNat = 0 → v.setWidth 64 = 0#64 := by
      intro v hv
      have h0 : Sail.BitVec.extractLsb v 63 0 = 0#64 := BitVec.eq_of_toNat_eq hv
      rw [extractLsb_eq_bv, BitVec.ushiftRight_zero] at h0
      exact h0
    simp only [hlt, Bool.true_and] at htop_nat
    have htop_lt : top < 2 ^ 64 := by
      rw [htop_nat]
      exact hlt_bv _ _ (hbase0_zero _ hb0_nat.symm)
    exact Nat.not_lt_of_ge htop_ge htop_lt
  · have hE_cases : c.E = 51 ∨ c.E = 52 := by
      have hge51 : 51 ≤ c.E := Int.not_lt.mp h51
      have hsub : c.E - 51 = 0 ∨ c.E - 51 = 1 := by
        have h0 : 0 ≤ c.E - 51 := Int.sub_nonneg.mpr hge51
        have h1 : c.E - 51 ≤ 1 := by
          have := Int.sub_le_sub_right hE_le52 51; simpa using this
        have hn : (c.E - 51).toNat ≤ 1 := by
          exact_mod_cast (Int.toNat_of_nonneg h0 ▸ h1)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with hz | ho
        · left; rw [← Int.toNat_of_nonneg h0, hz]; rfl
        · right; rw [← Int.toNat_of_nonneg h0, ho]; rfl
      rcases hsub with hz | ho
      · left; exact Int.eq_of_sub_eq_zero hz
      · right; have := congrArg (· + 51) ho; simpa using this
    have hie := hE_ie (by rcases hE_cases with h | h <;> rw [h] <;> decide)
    have hB_zero : c.B = 0#14 := by
      rcases hE_cases with hE51 | hE52
      · unfold boundsMalformed at hbm
        rw [hie, hE51] at hbm
        have hB13 : (c.B >>> 13).setWidth 1 = 0#1 := by
          simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                     Functions.cap_max_E, Functions.cap_mantissa_width] at hbm
          have := hbm.1.2
          have h13 : (14 -i 1) = 13 := by decide
          rcases this with h | h
          · simp at h
          · rw [← access_eq_bv]; simpa [bne_eq_false_iff_eq, h13] using h
        have h0_64 : ∀ (hi_bits : BitVec 64) (B : BitVec 14),
            ((Sail.BitVec.truncate (hi_bits +++ (B +++ 0#51)) 65).setWidth 64) = 0#64 →
            (B >>> 13).setWidth 1 = 0#1 →
            B = 0#14 := fun hi_bits B h0 h13 => by
          have : (hi_bits +++ (B +++ 0#51)).setWidth 64 = 0#64 := by
            simpa [Sail.BitVec.truncate, BitVec.truncate] using h0
          bv_decide
        have hb0_51 : (Sail.BitVec.extractLsb
            (Sail.BitVec.truncate ((BitVec.addInt (shiftr c.address (51 +i Functions.cap_mantissa_width))
              ((if zopz0zI_u c.B (c.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0) -i
               (if zopz0zI_u (Sail.BitVec.truncate (shiftr c.address 51) Functions.cap_mantissa_width)
                  (c.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0))) +++
              (c.B +++ 0#51)) 65) 63 0) = 0#64 := by
          have h := hb0_nat.symm
          rw [hE51] at h
          exact BitVec.eq_of_toNat_eq (by simpa [zeros] using h)
        rw [extractLsb_eq_bv, BitVec.ushiftRight_zero] at hb0_51
        exact h0_64 _ c.B hb0_51 hB13
      · unfold boundsMalformed at hbm
        rw [hie, hE52] at hbm
        simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                   Functions.cap_max_E, Functions.cap_mantissa_width,
                   show (zeros (n := 14)) = 0#14 by rfl] at hbm
        rcases hbm.1.1 with h | h
        · cases h
        · simpa [bne_eq_false_iff_eq] using h
    have hE_eq_false : (c.E <b 51) = false := decide_eq_false h51
    have hsame_hi : ∀ x : BitVec 64,
        let R := c.B - (0b01#2 +++ (zeros (n := (Functions.cap_mantissa_width -i 2))))
        zopz0zI_u (Sail.BitVec.truncate (shiftr x c.E) Functions.cap_mantissa_width) R = true ∧
        shiftr x (c.E +i Functions.cap_mantissa_width) = shiftr c.address (c.E +i Functions.cap_mantissa_width) := fun x => by
      have hlt_large : ∀ (n : Nat), 51 ≤ n → ∀ y : BitVec 64,
          zopz0zI_u (Sail.BitVec.truncate (shiftr y (n : Int)) 14) (0#14 - (0b01#2 +++ 0#12)) = true := fun n hn y => by
        change decide ((Sail.BitVec.truncate (y >>> n) 14).toNatInt < (0#14 - (0b01#2 +++ 0#12)).toNatInt) = true
        have hy : (y >>> n).toNat < 8192 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ 51 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
          have hlt := y.isLt
          have hdiv : y.toNat / 2 ^ n ≤ y.toNat / 2 ^ 51 := Nat.div_le_div_left hpow (by omega)
          omega
        have hl : (Sail.BitVec.truncate (y >>> n) 14).toNat < 12288 := by
          simp only [Sail.BitVec.truncate, BitVec.truncate, BitVec.toNat_setWidth]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hr : (0#14 - (0b01#2 +++ 0#12)).toNat = 12288 := by decide
        exact decide_eq_true (show ((Sail.BitVec.truncate (y >>> n) 14).toNat : Int) < ((0#14 - (0b01#2 +++ 0#12)).toNat : Int) by
          rw [hr]; exact_mod_cast hl)
      have hshr_ge64 : ∀ (n : Nat), 64 ≤ n → ∀ y : BitVec 64, shiftr y (n : Int) = 0#64 := fun n hn y => by
        apply BitVec.eq_of_toNat_eq
        change (y >>> n).toNat = 0
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
        exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hpow)
      rcases hE_cases with hE51 | hE52
      · rw [hE51, hB_zero]; exact ⟨hlt_large 51 (by omega) x, (hshr_ge64 65 (by omega) x).trans (hshr_ge64 65 (by omega) c.address).symm⟩
      · rw [hE52, hB_zero]; exact ⟨hlt_large 52 (by omega) x, (hshr_ge64 66 (by omega) x).trans (hshr_ge64 66 (by omega) c.address).symm⟩
    have h1 := hsame_hi a
    have h2 := hsame_hi c.address
    rw [heval a, ← hc_eq, heval c.address]
    simp only [hE_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h1.1, h2.1, h1.2]

/-- Postcondition of `convertInvalidAddrCap cap`. -/
structure ConvertInvalidAddrCapSpec (cap c' : Capability) : Prop where
  addressEq : c'.address = convertInvalidAddrBits cap.address
  exponentEq : c'.E = cap.E
  sealedEq : c'.sealed = cap.sealed
  tagImplies : c'.tag = true → cap.tag = true
  preservesWellFormed : capWellFormed cap → capWellFormed c'
  preservesCanonical : CapCanonical cap → CapCanonical c'
  authorityLeStrict : capWellFormed cap → CapCanonical cap →
    (cap.tag = true → ∃ b t, capBounds cap = some (b, t)) → capLeqStrict c' cap

theorem ConvertInvalidAddrCapSpec.authorityLe {cap c' : Capability}
    (h : ConvertInvalidAddrCapSpec cap c') (hwf : capWellFormed cap) (hcan : CapCanonical cap)
    (hb : cap.tag = true → ∃ b t, capBounds cap = some (b, t)) : capLeq c' cap :=
  (h.authorityLeStrict hwf hcan hb).toCapLeq

/-- Under configurable invalid virtual address translation (`invalid_addr_conversion = true`,
    `accurate_tag_clearing = false`), `convertInvalidAddrCap` is state-independent, converts
    `address` via `convertInvalidAddrBits`, preserves `E` and `sealed`, never creates a tag,
    preserves `capWellFormed` and `CapCanonical`, and is strictly authority-monotone
    (`capLeqStrict c' cap`) for every well-formed canonical capability. -/
theorem pureSail_convertInvalidAddrCap (cap : Capability) :
    PureSail (convertInvalidAddrCap cap) (ConvertInvalidAddrCapSpec cap) := by
  unfold convertInvalidAddrCap; dsimp only
  simp only [sys_cheri_accurate_tag_clearing, Bool.false_and, Bool.or_false,
             _root_.andM, pure_bind, toBool]
  cases hms : (Functions.not ((convertInvalidAddrBits cap.address != cap.address) && capIsSealed cap)) with
  | false =>
    simp only [pure_bind]
    refine PureSail.pure ⟨rfl, rfl, rfl, fun ht => by simp [clearTagIf, Functions.not] at ht,
      fun _ ht => by simp [clearTagIf, Functions.not] at ht,
      fun hcan => by unfold clearTagIf; exact hcan,
      fun _ _ _ => capLeqStrict_of_untagged (by simp [clearTagIf, Functions.not]) cap⟩
  | true =>
    simp only [bind_assoc, pure_bind]
    refine PureSail.bind (pureSail_capBoundsInfinite cap) fun inf hinf_spec => ?_
    refine PureSail.pure ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro ht'; exact (clearTagIf_tag_eq_true ht').1
    · intro hwf; exact capWellFormed_clearTagIf (capWellFormed_with_address hwf _) _
    · intro hcan; unfold clearTagIf; exact hcan
    · intro hwf hcan hb
      refine ⟨fun ht' => ?_, fun ht' hs => ?_⟩
      · obtain ⟨ht, hret_not_false⟩ := clearTagIf_tag_eq_true ht'
        have htag_cap : cap.tag = true := ht
        have hret : (inf || validAddr cap.address) = true := by
          simp only [Functions.not, Bool.not_eq_false'] at hret_not_false
          exact hret_not_false
        have hclear_eq : clearTagIf { cap with address := convertInvalidAddrBits cap.address }
            (Functions.not (inf || validAddr cap.address)) =
            { cap with address := convertInvalidAddrBits cap.address } := by
          rw [hret_not_false]; cases cap; simp [clearTagIf, Functions.not]
        rw [hclear_eq]
        by_cases hmod : convertInvalidAddrBits cap.address = cap.address
        · have hceq : { cap with address := convertInvalidAddrBits cap.address } = cap := by
            rw [hmod]
          rw [hceq]
          exact capLeq_refl_of_bounds hwf hb htag_cap
        · have haddrMod : (convertInvalidAddrBits cap.address != cap.address) = true := bne_iff_ne.mpr hmod
          have huns : cap.sealed = false := by
            simp only [Functions.not, haddrMod, Bool.true_and, Bool.not_eq_true', capIsSealed] at hms
            exact hms
          have hinv : validAddr cap.address = false := by
            cases hv : validAddr cap.address
            · rfl
            · exfalso; exact hmod (validAddr_convertInvalidAddrBits_eq cap.address hv)
          have hinf_true : inf = true := by
            rw [hinv, Bool.or_false] at hret; exact hret
          have hbounds_inf : ∃ top, capBounds cap = some (0, top) ∧ top ≥ 2 ^ 64 := hinf_spec hinf_true
          have hbeq := capBounds_with_address_of_infinite cap (convertInvalidAddrBits cap.address) (hwf htag_cap) hcan hbounds_inf
          obtain ⟨b, t, hbt⟩ := hb htag_cap
          obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf htag_cap
          refine ⟨htag_cap, capWellFormed_with_address hwf _, hwf,
                  ⟨b, t, b, t, hbeq.trans hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
                  ⟨_, _, by unfold capPackedPerms getArchPerms getCapPermsAndMode at *; exact hp, hp, permsLeq_refl _⟩,
                  Nat.le_refl _, fun hs => by rw [huns] at hs; cases hs⟩
      · obtain ⟨ht, hret_not_false⟩ := clearTagIf_tag_eq_true ht'
        have hmod : convertInvalidAddrBits cap.address = cap.address := by
          cases hcmp : (convertInvalidAddrBits cap.address != cap.address) with
          | false => exact bne_eq_false_iff_eq.mp hcmp
          | true => simp [Functions.not, hcmp, capIsSealed, hs] at hms
        rw [hret_not_false]; cases cap; simp only [clearTagIf, Functions.not, Bool.not_false] at ht ⊢
        rw [hmod]; simp [ht]

theorem pureSail_setCapCSRAddr (c : Capability) (addr : BitVec 64) :
    PureSail (setCapCSRAddr c addr)
      (fun c' => (capWellFormed c → capWellFormed c') ∧ (capWellFormed c → capLeqStrict c' c) ∧ (CapCanonical c → CapCanonical c')) := by
  unfold setCapCSRAddr
  refine PureSail.bind (pureSail_setCapAddrChecked c addr false) fun c1 hspec =>
    PureSail.bind (PureSail.orM (PureSail.pure trivial) ((pureSail_capBoundsInfinite c1).weaken fun _ _ => trivial)) fun ok _ =>
      PureSail.pure ⟨fun hwf => capWellFormed_clearTagIf (hspec.preservesWellFormed hwf) (Functions.not ok),
                     fun hwf => ?_, hspec.preservesCanonical⟩
  cases ok
  · exact capLeqStrict_of_untagged (by simp [clearTagIf, Functions.not]) c
  · simpa [clearTagIf, Functions.not] using hspec.authorityLeStrict hwf

/-! ### 6. Permission Legalization Rules & Malformed Zeroing -/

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
      _get_BitPerms_G res = (if sys_cheri_zylg then 0#1 else 1#1) ∧ _get_BitPerms_SDP res = 0#4 := by
  intro s res s' hrun
  unfold getCapPermsLegalized at hrun; simp only [hm, ↓reduceIte, pure_ok_iff] at hrun
  refine ⟨hrun.1.symm, ?_, ?_⟩
  · rw [← hrun.1]; cases hz : sys_cheri_zylg <;> simp only [packPerms, hz, ↓reduceIte, Bool.false_eq_true] <;> rfl
  · rw [← hrun.1]; cases hz : sys_cheri_zylg <;> simp only [packPerms, hz, ↓reduceIte, Bool.false_eq_true] <;> rfl

end CheriProofs
