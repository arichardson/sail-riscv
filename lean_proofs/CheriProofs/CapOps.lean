/-
  CheriProofs.CapOps
  ==================
  Pure capability operation proofs:
  1. **Well-formedness** (`capWellFormed`): every CHERI capability constructor and
     modifier preserves `capWellFormed`.
  2. **Authority monotonicity** (`capLeq`): every CHERI capability modifier
     (clearing tags, sealing, changing mode, clearing permissions, subset-checking,
     load/store legalization, and—under the two CHERI Concentrate compression facts—
     setting addresses and tightening bounds) never increases authority.
-/

import CheriProofs.Authority

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Pure CHERI Concentrate Compression Properties

Following Bauereiss et al. (Morello ESOP 2022), we separate the two pure 64-bit
CHERI Concentrate floating-point bounds compression facts from the ISA-level
control-flow and authority proofs. Every other property (tags, reserved bits,
permissions, sealing, `capIsSubset`, register/CSR/memory rules) is proved directly
with zero extra assumptions. -/

structure CheriCompressionProps : Prop where
  /-- Updating a capability's address within its representable region (`setCapAddr`
      returning `exact = true`) preserves its decoded `[base, top]` bounds. -/
  setCapAddr_preserves_bounds :
    ∀ (c : Capability) (addr : BitVec 64) (s s' : State),
      capWellFormed c → c.tag = true →
      (setCapAddr c addr).run s = EStateM.Result.ok (true, { c with address := addr }) s' →
      capBounds { c with address := addr } = capBounds c

  /-- Tightening bounds to a sub-interval `[newBase, newBase + len]` that lies inside `c`
      (`inCapBoundsNoWrap c newBase len = true`) never widens `c`'s decoded `[base, top]`
      when the resulting capability is not malformed. -/
  setCapBounds_monotonic :
    ∀ (c newCap : Capability) (newBase : BitVec 64) (len : BitVec 64)
      (exact : Bool) (s s' : State),
      capWellFormed c → c.tag = true →
      (inCapBoundsNoWrap c newBase (BitVec.toNatInt len)).run s = EStateM.Result.ok true s' →
      setCapBounds c newBase ((zero_extend (m := 65) newBase) + (zero_extend (m := 65) len)) = (exact, newCap) →
      capIsMalformed newCap = false →
      ∃ b1 t1 b2 t2,
        capBounds newCap = some (b1, t1) ∧
        capBounds c = some (b2, t2) ∧
        b2 ≤ b1 ∧ t1 ≤ t2

  /-- Tightening bounds with a 9-bit immediate length (`YBNDSWI`) never widens `c`'s bounds. -/
  setCapBounds_imm_monotonic :
    ∀ (c newCap : Capability) (newBase : BitVec 64) (len : CapLenBits)
      (exact : Bool) (s s' : State),
      capWellFormed c → c.tag = true →
      (inCapBoundsNoWrap c newBase (BitVec.toNatInt len)).run s = EStateM.Result.ok true s' →
      setCapBounds c newBase ((zero_extend (m := 65) newBase) + len) = (exact, newCap) →
      capIsMalformed newCap = false →
      ∃ b1 t1 b2 t2,
        capBounds newCap = some (b1, t1) ∧
        capBounds c = some (b2, t2) ∧
        b2 ≤ b1 ∧ t1 ≤ t2

/-! ### 2. Basic Well-Formedness Lemmas -/

theorem capWellFormed_null_cap : capWellFormed null_cap := by
  intro h; cases h

theorem capWellFormed_root_cap : capWellFormed root_cap := by
  intro _; decide

theorem capWellFormed_of_tag_false {c : Capability} (h : c.tag = false) : capWellFormed c := by
  intro ht; rw [h] at ht; cases ht

theorem capWellFormed_clearTag (c : Capability) : capWellFormed (clearTag c) :=
  capWellFormed_of_tag_false rfl

theorem capWellFormed_clearTagIf {c : Capability} (hwf : capWellFormed c) (cond : Bool) :
    capWellFormed (clearTagIf c cond) := by
  intro htag
  unfold clearTagIf at htag ⊢
  cases cond <;> simp [Functions.not] at htag ⊢
  exact hwf htag

theorem capWellFormed_clearTagIf_malformed (c : Capability) (other : Bool) :
    capWellFormed (clearTagIf c (other || capIsMalformed c)) := by
  intro htag
  unfold clearTagIf at htag ⊢
  cases h : other || capIsMalformed c <;> simp [h, Functions.not] at htag ⊢
  simp only [Bool.or_eq_false_iff] at h
  exact h.2

theorem capWellFormed_clearTagIf_malformed_mid (c : Capability) (a b : Bool) :
    capWellFormed (clearTagIf c (a || (capIsMalformed c || b))) := by
  intro htag
  unfold clearTagIf at htag ⊢
  cases h : a || (capIsMalformed c || b) <;> simp [h, Functions.not] at htag ⊢
  simp only [Bool.or_eq_false_iff] at h
  exact h.2.1

theorem capWellFormed_regval_into_reg (v : BitVec 64) : capWellFormed (regval_into_reg v) :=
  capWellFormed_of_tag_false rfl

theorem capWellFormed_bitsToCap_false (v : BitVec 128) : capWellFormed (bitsToCap false v) :=
  capWellFormed_of_tag_false rfl

theorem capWellFormed_with_address {c : Capability} (hwf : capWellFormed c) (a : BitVec 64) :
    capWellFormed { c with address := a } := by
  intro htag
  have hm := hwf htag
  simpa [capIsMalformed, capReservedValid, permsMalformed, boundsMalformed] using hm

theorem capWellFormed_with_g {c : Capability} (hwf : capWellFormed c) (g' : BitVec 1) :
    capWellFormed { c with g := g' } := by
  intro htag
  have hm := hwf htag
  simpa [capIsMalformed, capReservedValid, permsMalformed, boundsMalformed] using hm

theorem capWellFormed_with_sd_perms {c : Capability} (hwf : capWellFormed c) (sd' : BitVec 4) :
    capWellFormed { c with sd_perms := sd' } := by
  intro htag
  have hm := hwf htag
  simpa [capIsMalformed, capReservedValid, permsMalformed, boundsMalformed] using hm

theorem capWellFormed_with_sealed {c : Capability} (hwf : capWellFormed c) (s' : Bool) :
    capWellFormed { c with sealed := s' } := by
  intro htag
  have hm := hwf htag
  simpa [capIsMalformed, capReservedValid, permsMalformed, boundsMalformed] using hm

theorem capWellFormed_sealCap {c : Capability} (hwf : capWellFormed c) :
    capWellFormed (sealCap c) :=
  capWellFormed_with_sealed hwf true

theorem capWellFormed_unsealCap {c : Capability} (hwf : capWellFormed c) :
    capWellFormed (unsealCap c) :=
  capWellFormed_with_sealed hwf false

/-! ### 3. Exhaustive Finite Proofs for RV64 Architectural Permissions -/

/-- Bitwise ordering on `ArchPerms`: every permission bit set in `p1` is also set in `p2`. -/
def archPermsLeq (p1 p2 : ArchPerms) : Bool :=
  (!p1.R || p2.R) && (!p1.W || p2.W) && (!p1.C || p2.C) && (!p1.X || p2.X) &&
  (!p1.LM || p2.LM) && (!p1.SL || p2.SL) && (!p1.LG || p2.LG) && (!p1.ASR || p2.ASR)

/-- Encode an 8-bit mask as an `ArchPerms` record (for exhaustive 256-case checking). -/
private def archPermsOfBV (b : BitVec 8) : ArchPerms :=
  { R := b.getLsbD 0, W := b.getLsbD 1, C := b.getLsbD 2, X := b.getLsbD 3,
    LM := b.getLsbD 4, SL := b.getLsbD 5, LG := b.getLsbD 6, ASR := b.getLsbD 7 }

private theorem archPerms_eq_ofBV (p : ArchPerms) :
    p = archPermsOfBV (BitVec.ofBool p.ASR +++ BitVec.ofBool p.LG +++ BitVec.ofBool p.SL +++
                       BitVec.ofBool p.LM +++ BitVec.ofBool p.X +++ BitVec.ofBool p.C +++
                       BitVec.ofBool p.W +++ BitVec.ofBool p.R) := by
  cases p; cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;>
  cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> rfl

/-- Legalizing RV64 permissions NEVER grants any new permission bit (verified over all 512 cases). -/
private theorem legalizePermsAndMode_64_sub_bv :
    ∀ (b : BitVec 8) (m : BitVec 1),
      archPermsLeq (legalizePermsAndMode_64 (archPermsOfBV b) (pointer_mode_encdec_backwards m)).1
        (archPermsOfBV b) = true := by
  decide

theorem legalizePermsAndMode_sub (p : ArchPerms) (m : PointerMode) :
    archPermsLeq (legalizePermsAndMode p m).1 p = true := by
  have hp := archPerms_eq_ofBV p
  rw [hp]
  cases m with
  | IntPtrMode => exact legalizePermsAndMode_64_sub_bv _ 0#1
  | CapPtrMode => exact legalizePermsAndMode_64_sub_bv _ 1#1

/-- Every legalized `(perms, mode)` encodes to a valid 9-bit `ap_p` and decodes back
    to the exact same legalized `ArchPerms` (verified exhaustively over all 512 cases). -/
private theorem ap_p_legalize_valid_and_roundtrip_bv :
    ∀ (b : BitVec 8) (m : BitVec 1),
      (let lp := legalizePermsAndMode_64 (archPermsOfBV b) (pointer_mode_encdec_backwards m)
       match (ap_p_encdec_64_backwards lp).run default with
       | EStateM.Result.ok ap _ =>
         ap_p_encdec_64_forwards_matches ap &&
         match (ap_p_encdec_64_forwards ap).run default with
         | EStateM.Result.ok dec _ => dec.1 == lp.1
         | EStateM.Result.error _ _ => false
       | EStateM.Result.error _ _ => false) = true := by
  decide

/-- Every valid 9-bit `ap_p` decodes cleanly on the default state (512 cases). -/
private theorem ap_p_valid_decodes_bv :
    ∀ (ap : BitVec 9),
      ap_p_encdec_64_forwards_matches ap = true →
      (match (ap_p_encdec_64_forwards ap).run default with
       | EStateM.Result.ok _ _ => true
       | EStateM.Result.error _ _ => false) = true := by
  decide

/-- Explicit bit-concatenation form of `packPerms` (makes bit-level reasoning instant for `bv_decide`). -/
theorem packPerms_eq_bv (p : ArchPerms) (g : BitVec 1) (sd : BitVec 4) :
    packPerms p g sd =
      (0#40 ++ 0b11111#5 ++ BitVec.ofBool p.R ++ BitVec.ofBool p.X ++
       BitVec.ofBool p.ASR ++ 0b111111#6 ++ sd ++ BitVec.ofBool p.C ++
       g ++ BitVec.ofBool p.SL ++ BitVec.ofBool p.LG ++
       BitVec.ofBool p.LM ++ BitVec.ofBool p.W) := by
  rcases p with ⟨r, w, c, x, lm, sl, lg, asr⟩
  have h1 : packPerms { R := r, W := w, C := c, X := x, LM := lm, SL := sl, LG := lg, ASR := asr } g sd =
      BitVec.updateSubrange'
        (BitVec.updateSubrange'
          (BitVec.updateSubrange'
            (BitVec.updateSubrange'
              (BitVec.updateSubrange'
                (BitVec.updateSubrange'
                  (BitVec.updateSubrange'
                    (BitVec.updateSubrange'
                      (BitVec.updateSubrange'
                        (BitVec.updateSubrange'
                          (BitVec.updateSubrange'
                            (BitVec.updateSubrange' 0#64 19 5 0b11111#5)
                            10 6 0b111111#6)
                          6 4 sd)
                        16 1 (BitVec.ofBool asr))
                      17 1 (BitVec.ofBool x))
                    18 1 (BitVec.ofBool r))
                  0 1 (BitVec.ofBool w))
                5 1 (BitVec.ofBool c))
              1 1 (BitVec.ofBool lm))
            3 1 (BitVec.ofBool sl))
          2 1 (BitVec.ofBool lg))
        4 1 g := by
    cases r <;> cases w <;> cases c <;> cases x <;>
    cases lm <;> cases sl <;> cases lg <;> cases asr <;> rfl
  rw [h1]; clear h1
  dsimp only [BitVec.updateSubrange']
  bv_decide

/-- `packPerms` is monotone: if `archPermsLeq p1 p2`, `g1 ≤ g2`, and `sd1 &&& sd2 = sd1`,
    then `permsLeq (packPerms p1 g1 sd1) (packPerms p2 g2 sd2)`. -/
theorem permsLeq_packPerms {p1 p2 : ArchPerms} {g1 g2 : BitVec 1} {sd1 sd2 : BitVec 4}
    (hp : archPermsLeq p1 p2 = true) (hg : (g1 &&& g2) = g1) (hsd : (sd1 &&& sd2) = sd1) :
    permsLeq (packPerms p1 g1 sd1) (packPerms p2 g2 sd2) := by
  unfold permsLeq
  rw [packPerms_eq_bv, packPerms_eq_bv]
  rcases p1 with ⟨r1, w1, c1, x1, lm1, sl1, lg1, asr1⟩
  rcases p2 with ⟨r2, w2, c2, x2, lm2, sl2, lg2, asr2⟩
  unfold archPermsLeq at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
  dsimp only
  bv_decide

/-! ### 4. State-Independence of `getCapBounds`, `getArchPerms`, `ap_p_decode`, `ap_p_encode` -/

/-- Helper: a Sail pattern-match `match opt with | some r => pure r | _ => assert false; throw`
    never modifies registers and can only succeed when `opt = some r`. -/
private theorem preservesRegs_match_option {α : Type} (opt : Option α) (msg : String) :
    PreservesRegs
      (match opt with
       | .some r => (pure r : SailM α)
       | _ => do sail_assert false msg; throw Error.Exit)
      (fun r => opt = some r) := by
  cases opt with
  | none =>
    intro s a s' hrun
    simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
          MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
  | some r =>
    exact PreservesRegs.pure rfl

theorem preservesRegs_ap_p_decode (ap : BitVec 9) :
    PreservesRegs (ap_p_decode ap)
      (fun res => (ap_p_decode ap).run default = EStateM.Result.ok res default) := by
  intro s a s'
  unfold ap_p_decode ap_p_encdec_64_forwards
  dsimp only [EStateM.run]
  split
  · split
    · intro hrun
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨rfl, rfl, trivial⟩
    · intro hrun
      simp [Bind.bind, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
            MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
  · intro hrun
    simp [Bind.bind, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
          MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

theorem preservesRegs_ap_p_encode (pm : ArchPerms × PointerMode) :
    PreservesRegs (ap_p_encode pm)
      (fun res => (ap_p_encode pm).run default = EStateM.Result.ok res default) := by
  rcases pm with ⟨⟨R, W, C, X, LM, SL, LG, ASR⟩, P⟩
  unfold ap_p_encode ap_p_encdec_64_backwards
  dsimp only
  split
  · refine PreservesRegs.pure ?_
    simp [EStateM.run, Pure.pure, EStateM.pure]
  · intro s a s' hrun
    simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
          MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

/-! ### 5. Helper `PreservesRegs` Lemmas for Pure Capability Queries -/

theorem preservesRegs_getCapBoundsBits (c : Capability) :
    PreservesRegs (getCapBoundsBits c)
      (fun res => capBounds c = res.map (fun p => (BitVec.toNatInt p.1, BitVec.toNatInt p.2))) := by
  intro s a s' hrun
  unfold getCapBoundsBits at hrun
  unfold capBounds getCapBounds getCapBoundsBits
  cases hm : capIsMalformed c
  · rw [hm] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
               LeanRV64D.sail_assert, PreSail.sail_assert] at hrun ⊢
    cases he : (c.E ≥b 0)
    · rw [he] at hrun
      simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
    · rw [he] at hrun
      simp [Pure.pure, EStateM.pure] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨rfl, rfl⟩
  · rw [hm] at hrun
    simp [Pure.pure, EStateM.run, EStateM.pure] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨rfl, rfl⟩

theorem preservesRegs_getCapBounds (c : Capability) :
    PreservesRegs (getCapBounds c) (fun res => capBounds c = res) := by
  unfold getCapBounds
  refine PreservesRegs.bind (preservesRegs_getCapBoundsBits c) ?_
  intro res hres
  cases res with
  | none => exact PreservesRegs.pure hres
  | some p => exact PreservesRegs.pure hres

theorem preservesRegs_getCapPermsAndMode (c : Capability) :
    PreservesRegs (getCapPermsAndMode c)
      (fun res => match res with
        | none => capIsMalformed c = true
        | some (p, _) => capIsMalformed c = false ∧ capPackedPerms c = some (packPerms p c.g c.sd_perms)) := by
  unfold getCapPermsAndMode
  cases hm : capIsMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine PreservesRegs.bind (preservesRegs_ap_p_decode c.ap_p) ?_
    intro ⟨p, m⟩ hdec
    refine PreservesRegs.pure ⟨trivial, ?_⟩
    unfold capPackedPerms getArchPerms getCapPermsAndMode
    simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind]
    rw [show (ap_p_decode c.ap_p) default = EStateM.Result.ok (p, m) default from hdec]
    rfl
  · simp only [↓reduceIte]
    exact PreservesRegs.pure trivial

theorem preservesRegs_getArchPerms (c : Capability) :
    PreservesRegs (getArchPerms c)
      (fun res => match res with
        | none => capIsMalformed c = true
        | some p => capIsMalformed c = false ∧ capPackedPerms c = some (packPerms p c.g c.sd_perms)) := by
  unfold getArchPerms
  refine PreservesRegs.bind (preservesRegs_getCapPermsAndMode c) ?_
  intro res hres
  cases res with
  | none => exact PreservesRegs.pure hres
  | some pm => exact PreservesRegs.pure hres

theorem preservesRegs_getArchPermsLegalized (c : Capability) :
    PreservesRegs (getArchPermsLegalized c) (fun _ => True) := by
  unfold getArchPermsLegalized
  refine PreservesRegs.bind (preservesRegs_getArchPerms c) ?_
  intro res _
  cases res <;> exact PreservesRegs.pure trivial

theorem preservesRegs_getCapMode (c : Capability) :
    PreservesRegs (getCapMode c) (fun _ => True) := by
  unfold getCapMode
  refine PreservesRegs.bind (preservesRegs_getCapPermsAndMode c) ?_
  intro res _
  cases res <;> exact PreservesRegs.pure trivial

theorem preservesRegs_canR (c : Capability) : PreservesRegs (canR c) (fun _ => True) := by
  unfold canR; exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) (fun _ _ => PreservesRegs.pure trivial)
theorem preservesRegs_canW (c : Capability) : PreservesRegs (canW c) (fun _ => True) := by
  unfold canW; exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) (fun _ _ => PreservesRegs.pure trivial)
theorem preservesRegs_canC (c : Capability) : PreservesRegs (canC c) (fun _ => True) := by
  unfold canC; exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) (fun _ _ => PreservesRegs.pure trivial)
theorem preservesRegs_canX (c : Capability) : PreservesRegs (canX c) (fun _ => True) := by
  unfold canX; exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) (fun _ _ => PreservesRegs.pure trivial)
theorem preservesRegs_canLM (c : Capability) : PreservesRegs (canLM c) (fun _ => True) := by
  unfold canLM; exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) (fun _ _ => PreservesRegs.pure trivial)
theorem preservesRegs_canSL (c : Capability) : PreservesRegs (canSL c) (fun _ => True) := by
  unfold canSL; exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) (fun _ _ => PreservesRegs.pure trivial)
theorem preservesRegs_canLG (c : Capability) : PreservesRegs (canLG c) (fun _ => True) := by
  unfold canLG; exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) (fun _ _ => PreservesRegs.pure trivial)
theorem preservesRegs_canASR (c : Capability) : PreservesRegs (canASR c) (fun _ => True) := by
  unfold canASR; exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) (fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_capBoundsInfinite (c : Capability) :
    PreservesRegs (capBoundsInfinite c) (fun _ => True) := by
  unfold capBoundsInfinite
  refine PreservesRegs.bind (preservesRegs_getCapBounds c) ?_
  intro res _
  cases res <;> exact PreservesRegs.pure trivial

theorem preservesRegs_inCapBounds (c : Capability) (addr : BitVec 64) (size : Nat) :
    PreservesRegs (inCapBounds c addr size) (fun _ => True) := by
  unfold inCapBounds
  refine PreservesRegs.bind (preservesRegs_getCapBounds c) ?_
  intro res _
  cases res <;> exact PreservesRegs.pure trivial

theorem preservesRegs_inCapBoundsNoWrap (c : Capability) (addr : BitVec 64) (size : Nat) :
    PreservesRegs (inCapBoundsNoWrap c addr size) (fun _ => True) := by
  unfold inCapBoundsNoWrap
  refine PreservesRegs.bind (preservesRegs_getCapBounds c) ?_
  intro res _
  cases res <;> exact PreservesRegs.pure trivial

/-! ### 6. Key `capLeq` Theorems for Capability Primitives -/

/-- Any well-formed capability with valid `E ≥ 0` has decoded bounds. -/
theorem capBounds_some_of_wf {c : Capability} (hwf : capWellFormed c) (htag : c.tag = true)
    (he : (c.E ≥b 0) = true) :
    ∃ b t, capBounds c = some (b, t) := by
  have hm := hwf htag
  unfold capBounds getCapBounds getCapBoundsBits
  simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
             LeanRV64D.sail_assert, PreSail.sail_assert, he, Pure.pure, EStateM.pure]
  exact ⟨_, _, rfl⟩

private theorem capIsMalformed_false_parts {c : Capability} (hm : capIsMalformed c = false) :
    boundsMalformed c = false ∧ permsMalformed c = false ∧ capReservedValid c = true := by
  unfold capIsMalformed at hm
  simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hm
  exact ⟨hm.2.2, hm.2.1, hm.1⟩

private theorem archPermsLeq_trans {p1 p2 p3 : ArchPerms}
    (h12 : archPermsLeq p1 p2 = true) (h23 : archPermsLeq p2 p3 = true) :
    archPermsLeq p1 p3 = true := by
  rcases p1 with ⟨r1, w1, c1, x1, lm1, sl1, lg1, asr1⟩
  rcases p2 with ⟨r2, w2, c2, x2, lm2, sl2, lg2, asr2⟩
  rcases p3 with ⟨r3, w3, c3, x3, lm3, sl3, lg3, asr3⟩
  unfold archPermsLeq at *
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
  bv_decide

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
    have hrun' : (ap_p_decode c.ap_p) default = EStateM.Result.ok pm default := by
      have hpr := preservesRegs_ap_p_decode c.ap_p default pm s' hrun
      exact hpr.2
    refine ⟨pm.1, ?_, ?_⟩
    · unfold capPackedPerms getArchPerms getCapPermsAndMode
      simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
                 Pure.pure, EStateM.pure]
      rw [hrun']
      rfl
    · unfold getArchPerms getCapPermsAndMode
      simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
                 Pure.pure, EStateM.pure]
      rw [hrun']
      rfl

/-- A capability in `derivableFrom S` already has decoded bounds when tagged. -/
theorem derivableFrom_bounds {S : Capability → Prop} {c : Capability}
    (hd : (derivableFrom S).holds c) (htag : c.tag = true) :
    ∃ b t, capBounds c = some (b, t) := by
  rcases hd with huntag | ⟨_, _, hle⟩
  · rw [huntag] at htag; cases htag
  · obtain ⟨_, _, _, ⟨b, t, _, _, hb, _, _, _⟩, _⟩ := hle htag
    exact ⟨b, t, hb⟩

/-- Reflexivity of `capLeq` for any capability that is well-formed and has decoded bounds when tagged. -/
theorem capLeq_refl_of_bounds {c : Capability} (hwf : capWellFormed c)
    (hb : c.tag = true → ∃ b t, capBounds c = some (b, t)) :
    capLeq c c := by
  intro ht
  obtain ⟨b, t, hbt⟩ := hb ht
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  exact ⟨ht, hwf, hwf,
         ⟨b, t, b, t, hbt, hbt, Nat.le_refl b, Nat.le_refl t⟩,
         ⟨packPerms p c.g c.sd_perms, packPerms p c.g c.sd_perms, hp, hp, permsLeq_refl _⟩,
         Nat.le_refl _, fun hs => ⟨hs, rfl⟩⟩

/-! ### 7. Capability Modifier Lemmas (Well-Formedness + Monotonicity) -/

/-- `legalizePermsAndMode` + `ap_p_encode` produces a valid 9-bit `ap_p` that decodes back
    to the legalized `ArchPerms`. -/
private theorem ap_p_encode_legalize_roundtrip (perms : ArchPerms) (mode : PointerMode)
    (ap : BitVec 9)
    (hrun : (ap_p_encode (legalizePermsAndMode perms mode)).run default = EStateM.Result.ok ap default) :
    ap_p_encdec_64_forwards_matches ap = true ∧
    ∃ m', (ap_p_decode ap).run default =
      EStateM.Result.ok ((legalizePermsAndMode perms mode).1, m') default := by
  have h : (let lp := legalizePermsAndMode perms mode
            match (ap_p_encdec_64_backwards lp).run default with
            | EStateM.Result.ok ap _ =>
              ap_p_encdec_64_forwards_matches ap &&
              match (ap_p_encdec_64_forwards ap).run default with
              | EStateM.Result.ok dec _ => dec.1 == lp.1
              | EStateM.Result.error _ _ => false
            | EStateM.Result.error _ _ => false) = true := by
    have hp := archPerms_eq_ofBV perms
    rw [hp]
    unfold legalizePermsAndMode
    cases mode with
    | CapPtrMode => exact ap_p_legalize_valid_and_roundtrip_bv _ 0#1
    | IntPtrMode => exact ap_p_legalize_valid_and_roundtrip_bv _ 1#1
  dsimp only at h
  have hrun' : (ap_p_encdec_64_backwards (legalizePermsAndMode perms mode)).run default =
      EStateM.Result.ok ap default := hrun
  rw [hrun'] at h
  dsimp only at h
  cases hdec : (ap_p_encdec_64_forwards ap).run default with
  | error _ _ =>
    rw [hdec] at h
    simp at h
  | ok dec s' =>
    rw [hdec] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hvalid, hbeq⟩ := h
    have hpeq : dec.1 = (legalizePermsAndMode perms mode).1 := by
      cases dec1 : dec.1 with
      | mk r1 w1 c1 x1 lm1 sl1 lg1 asr1 =>
        cases lp1 : (legalizePermsAndMode perms mode).1 with
        | mk r2 w2 c2 x2 lm2 sl2 lg2 asr2 =>
          rw [dec1, lp1] at hbeq
          have : r1 = r2 ∧ w1 = w2 ∧ c1 = c2 ∧ x1 = x2 ∧ lm1 = lm2 ∧ sl1 = sl2 ∧ lg1 = lg2 ∧ asr1 = asr2 := by
            simp only [BEq.beq, instBEqArchPerms.beq] at hbeq
            bv_decide
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
          rfl
    have hdec' : (ap_p_decode ap).run default = EStateM.Result.ok dec default :=
      (preservesRegs_ap_p_decode ap default dec s' hdec).2
    refine ⟨hvalid, dec.2, ?_⟩
    rw [← hpeq]
    exact hdec'

/-- `setCapPermsAndMode` never modifies registers, always produces valid permission bits,
    preserves `capWellFormed`, and yields the legalized `ArchPerms`. -/
theorem preservesRegs_setCapPermsAndMode (cap : Capability) (perms : ArchPerms) (mode : PointerMode) :
    PreservesRegs (setCapPermsAndMode cap (perms, mode))
      (fun c' =>
        c' = { cap with ap_p := c'.ap_p } ∧
        permsMalformed c' = false ∧
        (capWellFormed cap → capWellFormed c') ∧
        (capIsMalformed c' = false →
          capPackedPerms c' = some (packPerms (legalizePermsAndMode perms mode).1 cap.g cap.sd_perms))) := by
  unfold setCapPermsAndMode
  refine PreservesRegs.bind (preservesRegs_ap_p_encode (legalizePermsAndMode perms mode)) ?_
  intro ap hap
  obtain ⟨hvalid, m', hdec⟩ := ap_p_encode_legalize_roundtrip perms mode ap hap
  refine PreservesRegs.pure ⟨rfl, ?_, ?_, ?_⟩
  · unfold permsMalformed ap_p_valid_bits
    simp [hvalid, Functions.not]
  · intro hwf ht
    have hm := hwf ht
    have ⟨hb, _, hr⟩ := capIsMalformed_false_parts hm
    unfold capIsMalformed permsMalformed ap_p_valid_bits
    have hb' : boundsMalformed { cap with ap_p := ap } = false := hb
    have hr' : capReservedValid { cap with ap_p := ap } = true := hr
    simp [hb', hr', hvalid, Functions.not]
  · intro hm'
    unfold capPackedPerms getArchPerms getCapPermsAndMode
    simp only [hm', Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
               Pure.pure, EStateM.pure]
    rw [show (ap_p_decode ap) default = EStateM.Result.ok ((legalizePermsAndMode perms mode).1, m') default from hdec]
    rfl

/-- Changing `ap_p` does not affect `capBounds`. -/
theorem capBounds_with_ap_p (cap : Capability) (ap : BitVec 9)
    (hm1 : capIsMalformed cap = false) (hm2 : capIsMalformed { cap with ap_p := ap } = false) :
    capBounds { cap with ap_p := ap } = capBounds cap := by
  unfold capBounds getCapBounds getCapBoundsBits
  simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]

/-- Changing `g` does not affect `capIsMalformed` or `capBounds`. -/
theorem capIsMalformed_with_g (cap : Capability) (g : BitVec 1) :
    capIsMalformed { cap with g := g } = capIsMalformed cap := rfl

theorem capBounds_with_g (cap : Capability) (g : BitVec 1) :
    capBounds { cap with g := g } = capBounds cap := rfl

/-- `setArchPerms` preserves `capWellFormed`, and is monotone (`capLeq c' cap`) whenever
    the requested `perms` are a subset of `cap`'s current permissions. -/
theorem preservesRegs_setArchPerms (cap : Capability) (perms : ArchPerms) :
    PreservesRegs (setArchPerms cap perms)
      (fun c' =>
        c' = { cap with ap_p := c'.ap_p } ∧
        (capWellFormed cap → capWellFormed c') ∧
        (capWellFormed cap →
          (cap.tag = true → ∃ b t, capBounds cap = some (b, t)) →
          (∀ p, cap.tag = true → capPackedPerms cap = some (packPerms p cap.g cap.sd_perms) →
            archPermsLeq perms p = true) →
          capLeq c' cap)) := by
  unfold setArchPerms
  refine PreservesRegs.bind (preservesRegs_getCapMode cap) ?_
  intro mode _
  refine PreservesRegs.weaken (preservesRegs_setCapPermsAndMode cap perms mode) ?_
  intro c' ⟨heq, _, hwf_imp, hpack⟩
  refine ⟨heq, hwf_imp, ?_⟩
  intro hwf hb hsub ht'
  have ht : cap.tag = true := by rw [heq] at ht'; exact ht'
  have hwf' := hwf_imp hwf
  have hm := hwf ht
  have hm' := hwf' ht'
  obtain ⟨b, t, hbt⟩ := hb ht
  have hbt' : capBounds c' = some (b, t) := by
    rw [heq, capBounds_with_ap_p cap c'.ap_p hm (by rwa [← heq]), hbt]
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  have hle_p : archPermsLeq (legalizePermsAndMode perms mode).1 p = true :=
    archPermsLeq_trans (legalizePermsAndMode_sub perms mode) (hsub p ht hp)
  have hp' : capPackedPerms c' = some (packPerms (legalizePermsAndMode perms mode).1 cap.g cap.sd_perms) :=
    hpack hm'
  refine ⟨ht, hwf', hwf,
          ⟨b, t, b, t, hbt', hbt, Nat.le_refl b, Nat.le_refl t⟩,
          ⟨_, _, hp', hp, permsLeq_packPerms hle_p BitVec.and_self BitVec.and_self⟩,
          by rw [heq]; exact Nat.le_refl _,
          fun hs => by rw [heq]; exact ⟨hs, rfl⟩⟩

/-- `packPerms` is injective on `ArchPerms` (holding `g` and `sd_perms` fixed). -/
theorem packPerms_inj {p1 p2 : ArchPerms} {g : BitVec 1} {sd : BitVec 4}
    (h : packPerms p1 g sd = packPerms p2 g sd) : p1 = p2 := by
  rw [packPerms_eq_bv, packPerms_eq_bv] at h
  rcases p1 with ⟨r1, w1, c1, x1, lm1, sl1, lg1, asr1⟩
  rcases p2 with ⟨r2, w2, c2, x2, lm2, sl2, lg2, asr2⟩
  dsimp only at h
  have : r1 = r2 ∧ w1 = w2 ∧ c1 = c2 ∧ x1 = x2 ∧ lm1 = lm2 ∧ sl1 = sl2 ∧ lg1 = lg2 ∧ asr1 = asr2 := by
    bv_decide
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  rfl

/-- `setCapMode` preserves `capWellFormed` and is ALWAYS authority-monotone (`capLeq c' cap`). -/
theorem preservesRegs_setCapMode (cap : Capability) (mode : PointerMode) :
    PreservesRegs (setCapMode cap mode)
      (fun c' =>
        (capWellFormed cap → capWellFormed c') ∧
        (capWellFormed cap →
          (cap.tag = true → ∃ b t, capBounds cap = some (b, t)) →
          capLeq c' cap)) := by
  unfold setCapMode getArchPermsLegalized
  simp only [bind_assoc]
  refine PreservesRegs.bind (preservesRegs_getArchPerms cap) ?_
  intro optP hoptP
  cases optP with
  | none =>
    simp only [pure_bind]
    refine PreservesRegs.weaken (preservesRegs_setCapPermsAndMode cap null_perms mode) ?_
    intro c' ⟨heq, _, hwf_imp, _⟩
    refine ⟨hwf_imp, fun hwf _ ht' => ?_⟩
    have ht : cap.tag = true := by rw [heq] at ht'; exact ht'
    have hm := hwf ht
    rw [hoptP] at hm; cases hm
  | some p =>
    simp only [pure_bind]
    refine PreservesRegs.weaken (preservesRegs_setCapPermsAndMode cap p mode) ?_
    intro c' ⟨heq, _, hwf_imp, hpack⟩
    refine ⟨hwf_imp, fun hwf hb ht' => ?_⟩
    have ht : cap.tag = true := by rw [heq] at ht'; exact ht'
    have hwf' := hwf_imp hwf
    have hm := hwf ht
    have hm' := hwf' ht'
    obtain ⟨b, t, hbt⟩ := hb ht
    have hbt' : capBounds c' = some (b, t) := by
      rw [heq, capBounds_with_ap_p cap c'.ap_p hm (by rwa [← heq]), hbt]
    have hp' : capPackedPerms c' = some (packPerms (legalizePermsAndMode p mode).1 cap.g cap.sd_perms) :=
      hpack hm'
    refine ⟨ht, hwf', hwf,
            ⟨b, t, b, t, hbt', hbt, Nat.le_refl b, Nat.le_refl t⟩,
            ⟨_, _, hp', hoptP.2,
              permsLeq_packPerms (legalizePermsAndMode_sub p mode) BitVec.and_self BitVec.and_self⟩,
            by rw [heq]; exact Nat.le_refl _,
            fun hs => by rw [heq]; exact ⟨hs, rfl⟩⟩

/-- `capBoundsEqual c1 c2` never modifies registers; when it returns `true`, both capabilities
    have identical decoded bounds `some (base, top)`. -/
theorem preservesRegs_capBoundsEqual (c1 c2 : Capability) :
    PreservesRegs (capBoundsEqual c1 c2)
      (fun eq => eq = true →
        ∃ base top, capBounds c1 = some (base, top) ∧ capBounds c2 = some (base, top)) := by
  unfold capBoundsEqual
  refine PreservesRegs.bind (preservesRegs_getCapBounds c1) ?_
  intro b1 hb1
  refine PreservesRegs.bind (preservesRegs_getCapBounds c2) ?_
  intro b2 hb2
  cases b1 with
  | none => exact PreservesRegs.pure (fun h => by cases h)
  | some p1 =>
    rcases p1 with ⟨base1, top1⟩
    cases b2 with
    | none => exact PreservesRegs.pure (fun h => by cases h)
    | some p2 =>
      rcases p2 with ⟨base2, top2⟩
      refine PreservesRegs.pure ?_
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨base1, top1, hb1, hb2⟩

/-- `setCapAddr c addr` never modifies registers; when `representable = true`, both `c` and
    `newCap = { c with address := addr }` are non-malformed and share the exact same bounds. -/
theorem preservesRegs_setCapAddr (c : Capability) (addr : BitVec 64) :
    PreservesRegs (setCapAddr c addr)
      (fun res =>
        res.2 = { c with address := addr } ∧
        (res.1 = true →
          ∃ base top, capBounds c = some (base, top) ∧ capBounds res.2 = some (base, top) ∧
          capIsMalformed c = false ∧ capIsMalformed res.2 = false)) := by
  unfold setCapAddr
  refine PreservesRegs.bind (preservesRegs_capBoundsEqual c { c with address := addr }) ?_
  intro rep hrep
  refine PreservesRegs.pure ⟨rfl, ?_⟩
  intro htrue
  obtain ⟨base, top, hb1, hb2⟩ := hrep htrue
  have hm1 : capIsMalformed c = false := by
    cases hm : capIsMalformed c
    · rfl
    · unfold capBounds getCapBounds getCapBoundsBits at hb1
      simp [hm, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hb1
  have hm2 : capIsMalformed { c with address := addr } = false := hm1
  exact ⟨base, top, hb1, hb2, hm1, hm2⟩

/-- `setCapAddrChecked` ALWAYS produces a well-formed capability with `capLeq c' c`
    (even without assuming `capWellFormed c`!). -/
theorem preservesRegs_setCapAddrChecked (c : Capability) (addr : BitVec 64)
    (allowSealedUnchanged : Bool) :
    PreservesRegs (setCapAddrChecked c addr allowSealedUnchanged)
      (fun c' => capWellFormed c' ∧ capLeq c' c) := by
  unfold setCapAddrChecked
  refine PreservesRegs.bind (preservesRegs_setCapAddr c addr) ?_
  intro ⟨rep, newCap⟩ ⟨hnew, hrep⟩
  dsimp only at hnew hrep
  refine PreservesRegs.pure ?_
  constructor
  · intro ht'
    unfold clearTagIf at ht'
    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff,
               Bool.not_eq_false'] at ht'
    obtain ⟨_, _, _, hm_f⟩ := ht'
    unfold clearTagIf
    rw [hnew]
    exact hm_f
  · intro ht'
    unfold clearTagIf at ht'
    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff,
               Bool.not_eq_false'] at ht'
    obtain ⟨ht, hrep_t, hseal, hm_f⟩ := ht'
    obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep hrep_t
    have hwf : capWellFormed c := fun _ => hm1
    have hwf' : capWellFormed (clearTagIf newCap (Functions.not rep ||
        ((capIsSealed c && (Functions.not allowSealedUnchanged || addr != c.address)) ||
         capIsMalformed c))) := fun _ => by
      unfold clearTagIf; exact hm2
    have hcb' : capBounds (clearTagIf newCap (Functions.not rep ||
        ((capIsSealed c && (Functions.not allowSealedUnchanged || addr != c.address)) ||
         capIsMalformed c))) = some (base, top) := by
      rw [← hb2]; rfl
    have ht_c : c.tag = true := by rw [hnew] at ht; exact ht
    obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht_c
    have hp' : capPackedPerms (clearTagIf newCap (Functions.not rep ||
        ((capIsSealed c && (Functions.not allowSealedUnchanged || addr != c.address)) ||
         capIsMalformed c))) = some (packPerms p c.g c.sd_perms) := by
      rw [← hp, hnew]; rfl
    refine ⟨ht_c, hwf', hwf,
            ⟨base, top, base, top, hcb', hb1, Nat.le_refl base, Nat.le_refl top⟩,
            ⟨_, _, hp', hp, permsLeq_refl _⟩,
            by unfold clearTagIf; rw [hnew]; exact Nat.le_refl _, ?_⟩
    intro hs
    unfold clearTagIf
    rw [hnew]
    refine ⟨hs, ?_⟩
    unfold capIsSealed at hseal
    simp only [hs, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hseal
    exact hseal.2

/-- Same as `preservesRegs_setCapAddrChecked`, additionally recording that the returned
    capability's address is `addr`. -/
theorem preservesRegs_setCapAddrChecked_full (c : Capability) (addr : BitVec 64)
    (allowSealedUnchanged : Bool) :
    PreservesRegs (setCapAddrChecked c addr allowSealedUnchanged)
      (fun c' => capWellFormed c' ∧ capLeq c' c ∧ c'.address = addr) := by
  intro s c' s' hrun
  have h1 := preservesRegs_setCapAddrChecked c addr allowSealedUnchanged s c' s' hrun
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
  unfold setCapAddrChecked at hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hrun
  cases hset : (setCapAddr c addr) s with
  | error _ _ => rw [hset] at hrun; cases hrun
  | ok res s'' =>
    rw [hset] at hrun
    have h2 := (preservesRegs_setCapAddr c addr s res s'' hset).2.1
    cases hrun
    unfold clearTagIf
    rw [h2]

/-- `incCapAddrChecked` ALWAYS produces a well-formed capability with `capLeq c' c`. -/
theorem preservesRegs_incCapAddrChecked (c : Capability) (delta : BitVec 64) :
    PreservesRegs (incCapAddrChecked c delta)
      (fun c' => capWellFormed c' ∧ capLeq c' c) :=
  preservesRegs_setCapAddrChecked c (c.address + delta) false

/-- `capIsSubset c0 c1`: when `true`, `c0` is well-formed and its bounds, permissions, and `G`
    bit are all subsets of `c1`. In particular, if `c1` is tagged and unsealed, then
    `capLeq { c0 with tag := true } c1`! -/
theorem preservesRegs_capIsSubset (c0 c1 : Capability) :
    PreservesRegs (capIsSubset c0 c1)
      (fun b => b = true →
        capIsMalformed c0 = false ∧
        capIsMalformed c1 = false ∧
        (∃ b0 t0 b1 t1,
          capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧
          b1 ≤ b0 ∧ t0 ≤ t1) ∧
        (∃ p0 p1,
          capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧
          permsLeq p0 p1) ∧
        c0.g.toNat ≤ c1.g.toNat) := by
  unfold capIsSubset
  simp only [bind_assoc]
  refine PreservesRegs.bind (preservesRegs_getCapBounds c0) ?_
  intro b0 hb0
  refine PreservesRegs.bind (preservesRegs_getCapBounds c1) ?_
  intro b1 hb1
  have hcont : ∀ (bounds_subset : Bool),
      (bounds_subset = true →
        ∃ b0' t0' b1' t1',
          capBounds c0 = some (b0', t0') ∧ capBounds c1 = some (b1', t1') ∧
          b1' ≤ b0' ∧ t0' ≤ t1') →
      PreservesRegs
        (getArchPerms c0 >>= fun p0 =>
         getArchPerms c1 >>= fun p1 =>
         (match (p0, p1) with
          | (none, _) => pure false
          | (_, none) => pure false
          | (some c0_arch_perms, some c1_arch_perms) =>
            pure ((packPerms c0_arch_perms c0.g c0.sd_perms &&&
                   packPerms c1_arch_perms c1.g c1.sd_perms) ==
                  packPerms c0_arch_perms c0.g c0.sd_perms)) >>= fun perms_subset =>
         pure (bounds_subset && (perms_subset &&
           (zopz0zIzJ_u c0.g c1.g && (capReservedValid c0 && capReservedValid c1)))))
        (fun b => b = true →
          capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
          (∃ b0' t0' b1' t1', capBounds c0 = some (b0', t0') ∧ capBounds c1 = some (b1', t1') ∧
            b1' ≤ b0' ∧ t0' ≤ t1') ∧
          (∃ p0 p1, capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧ permsLeq p0 p1) ∧
          c0.g.toNat ≤ c1.g.toNat) := by
    intro bounds_subset hbounds
    refine PreservesRegs.bind (preservesRegs_getArchPerms c0) ?_
    intro p0 hp0
    refine PreservesRegs.bind (preservesRegs_getArchPerms c1) ?_
    intro p1 hp1
    cases p0 with
    | none =>
      simp only [pure_bind]
      exact PreservesRegs.pure (fun h => by simp at h)
    | some c0_ap =>
      cases p1 with
      | none =>
        simp only [pure_bind]
        exact PreservesRegs.pure (fun h => by simp at h)
      | some c1_ap =>
        simp only [pure_bind]
        refine PreservesRegs.pure ?_
        intro hall
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        obtain ⟨hb_t, hp_t, hlev_t, _⟩ := hall
        have hgle : c0.g.toNat ≤ c1.g.toNat := by
          unfold zopz0zIzJ_u at hlev_t
          simpa [BitVec.toNatInt, decide_eq_true_eq] using hlev_t
        exact ⟨hp0.1, hp1.1, hbounds hb_t,
               ⟨packPerms c0_ap c0.g c0.sd_perms, packPerms c1_ap c1.g c1.sd_perms,
                hp0.2, hp1.2, hp_t⟩, hgle⟩
  cases b0 with
  | none =>
    simp only [pure_bind]
    exact hcont false (fun h => by cases h)
  | some p0 =>
    rcases p0 with ⟨c0_base, c0_top⟩
    cases b1 with
    | none =>
      simp only [pure_bind]
      exact hcont false (fun h => by cases h)
    | some p1 =>
      rcases p1 with ⟨c1_base, c1_top⟩
      simp only [pure_bind]
      refine hcont ((c0_base ≥b c1_base) && (c0_top ≤b c1_top)) ?_
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨c0_base, c0_top, c1_base, c1_top, hb0, hb1, h.1, h.2⟩

private theorem archPermsLeq_refl (p : ArchPerms) : archPermsLeq p p = true := by
  rcases p with ⟨r, w, c, x, lm, sl, lg, asr⟩
  cases r <;> cases w <;> cases c <;> cases x <;>
    cases lm <;> cases sl <;> cases lg <;> cases asr <;> rfl

/-- `restrictLoadedG` preserves `capWellFormed` and is monotone (`capLeq c' loaded`). -/
theorem preservesRegs_restrictLoadedG (loaded auth : Capability) :
    PreservesRegs (restrictLoadedG loaded auth)
      (fun c' =>
        (capWellFormed loaded → capWellFormed c') ∧
        (capWellFormed loaded →
          (loaded.tag = true → ∃ b t, capBounds loaded = some (b, t)) →
          capLeq c' loaded)) := by
  unfold restrictLoadedG
  refine PreservesRegs.bind
    (PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind (preservesRegs_canLG auth) (fun _ _ => PreservesRegs.pure trivial))) ?_
  intro restrictG _
  cases restrictG
  · refine PreservesRegs.pure ⟨id, fun hwf hb => capLeq_refl_of_bounds hwf hb⟩
  · refine PreservesRegs.pure ⟨fun hwf ht => hwf ht, ?_⟩
    intro hwf hb ht
    obtain ⟨b, t, hbt⟩ := hb ht
    obtain ⟨p, hp, hget⟩ := capPackedPerms_some_of_wf hwf ht
    have hp' : capPackedPerms { loaded with g := 0#1 } = some (packPerms p 0#1 loaded.sd_perms) := by
      unfold capPackedPerms
      have hget' : (getArchPerms { loaded with g := 0#1 }).run default = EStateM.Result.ok (some p) default := hget
      rw [hget']
    refine ⟨ht, fun ht' => hwf ht', hwf,
            ⟨b, t, b, t, hbt, hbt, Nat.le_refl b, Nat.le_refl t⟩,
            ⟨_, _, hp', hp, permsLeq_packPerms (archPermsLeq_refl p) (by bv_decide) BitVec.and_self⟩,
            Nat.zero_le _, fun hs => ⟨hs, rfl⟩⟩

private theorem archPermsLeq_clearWLM_LG (p : ArchPerms) (clearWLM clearLG : Bool) :
    archPermsLeq
      { p with W := p.W && Functions.not clearWLM,
               LM := p.LM && Functions.not clearWLM,
               LG := p.LG && Functions.not clearLG } p = true := by
  rcases p with ⟨r, w, c, x, lm, sl, lg, asr⟩
  unfold archPermsLeq
  simp only [Bool.not_or_self, Bool.true_and, Bool.and_true, Functions.not]
  cases w <;> cases lm <;> cases lg <;> cases clearWLM <;> cases clearLG <;> rfl

/-- `legalizeLoadedArchPerms` preserves `capWellFormed` and is monotone (`capLeq c' loaded`). -/
theorem preservesRegs_legalizeLoadedArchPerms (loaded auth : Capability) :
    PreservesRegs (legalizeLoadedArchPerms loaded auth)
      (fun c' =>
        (capWellFormed loaded → capWellFormed c') ∧
        (capWellFormed loaded →
          (loaded.tag = true → ∃ b t, capBounds loaded = some (b, t)) →
          capLeq c' loaded)) := by
  unfold legalizeLoadedArchPerms
  refine PreservesRegs.bind
    (PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind (preservesRegs_canLM auth) (fun _ _ => PreservesRegs.pure trivial))) ?_
  intro clearWLM _
  refine PreservesRegs.bind
    (PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind (preservesRegs_canLG auth) (fun _ _ => PreservesRegs.pure trivial))) ?_
  intro clearLG _
  dsimp only
  cases hcond : (clearWLM || clearLG)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact PreservesRegs.pure ⟨id, fun hwf hb => capLeq_refl_of_bounds hwf hb⟩
  · simp only [↓reduceIte]
    unfold getArchPermsLegalized
    simp only [bind_assoc]
    refine PreservesRegs.bind (preservesRegs_getArchPerms loaded) ?_
    intro optP hoptP
    cases optP with
    | none =>
      simp only [pure_bind]
      refine PreservesRegs.weaken (preservesRegs_setArchPerms loaded _) ?_
      intro c' ⟨heq, hwf_imp, _⟩
      refine ⟨hwf_imp, fun hwf _ ht' => ?_⟩
      have ht : loaded.tag = true := by rw [heq] at ht'; exact ht'
      have hm := hwf ht
      rw [hoptP] at hm; cases hm
    | some p =>
      simp only [pure_bind]
      refine PreservesRegs.weaken (preservesRegs_setArchPerms loaded _) ?_
      intro c' ⟨_, hwf_imp, hleq⟩
      refine ⟨hwf_imp, fun hwf hb => hleq hwf hb ?_⟩
      intro p0 _ hp0
      have hpeq : packPerms p0 loaded.g loaded.sd_perms = packPerms p loaded.g loaded.sd_perms := by
        rw [hoptP.2] at hp0
        exact (Option.some.inj hp0).symm
      have hp0_eq : p0 = p := packPerms_inj hpeq
      subst hp0_eq
      exact archPermsLeq_clearWLM_LG p0 clearWLM clearLG

/-- `legalizeLoadedPermissions` preserves `capWellFormed` and is monotone (`capLeq c' loaded`). -/
theorem preservesRegs_legalizeLoadedPermissions (loaded auth : Capability) :
    PreservesRegs (legalizeLoadedPermissions loaded auth)
      (fun c' =>
        (capWellFormed loaded → capWellFormed c') ∧
        (capWellFormed loaded →
          (loaded.tag = true → ∃ b t, capBounds loaded = some (b, t)) →
          capLeq c' loaded)) := by
  unfold legalizeLoadedPermissions
  refine PreservesRegs.bind (preservesRegs_restrictLoadedG loaded auth) ?_
  intro c1 ⟨hwf1, hle1⟩
  dsimp only
  split
  · refine PreservesRegs.weaken (preservesRegs_legalizeLoadedArchPerms c1 auth) ?_
    intro c2 ⟨hwf2, hle2⟩
    refine ⟨fun hwf => hwf2 (hwf1 hwf), fun hwf hb => ?_⟩
    have h1 := hle1 hwf hb
    have hb1 : c1.tag = true → ∃ b t, capBounds c1 = some (b, t) := by
      intro ht1
      obtain ⟨_, _, _, ⟨b, t, _, _, hbt, _, _, _⟩, _⟩ := h1 ht1
      exact ⟨b, t, hbt⟩
    exact capLeq_trans (hle2 (hwf1 hwf) hb1) h1
  · exact PreservesRegs.pure ⟨hwf1, hle1⟩

/-- `legalizeSL` / `legalizeStoredPermissions` preserves `capWellFormed` and is monotone. -/
theorem preservesRegs_legalizeStoredPermissions (stored auth : Capability) :
    PreservesRegs (legalizeStoredPermissions stored auth)
      (fun c' =>
        (capWellFormed stored → capWellFormed c') ∧
        (capWellFormed stored →
          (stored.tag = true → ∃ b t, capBounds stored = some (b, t)) →
          capLeq c' stored)) := by
  unfold legalizeStoredPermissions legalizeSL
  simp only [pure_bind]
  refine PreservesRegs.bind (preservesRegs_canSL auth) ?_
  intro sl _
  refine PreservesRegs.pure ⟨fun hwf => capWellFormed_clearTagIf hwf _, ?_⟩
  intro hwf hb
  cases h : (Functions.not sl && (stored.g == zeros (n := 1)))
  · simpa [clearTagIf, Functions.not] using capLeq_refl_of_bounds hwf hb
  · exact capLeq_of_untagged (by simp [clearTagIf, Functions.not]) stored

/-- `convertInvalidAddrCap` never modifies registers and returns the capability unchanged
    in RV64D (where `convertInvalidAddrBits addr = addr` and `validAddr addr = true`). -/
theorem preservesRegs_convertInvalidAddrCap (cap : Capability) :
    PreservesRegs (convertInvalidAddrCap cap) (fun c' => c' = cap) := by
  unfold convertInvalidAddrCap convertInvalidAddrBits validAddr
  dsimp only
  simp only [bne_self_eq_false, Bool.false_and, Functions.not, Bool.not_false,
             _root_.andM, pure_bind, toBool, Bool.true_or, Bool.or_true, bind_assoc]
  refine PreservesRegs.bind (preservesRegs_capBoundsInfinite cap) ?_
  intro _ _
  exact PreservesRegs.pure (by simp [clearTagIf, Functions.not])

/-- `setCapCSRAddr` ALWAYS produces a well-formed capability with `capLeq c' c`. -/
theorem preservesRegs_setCapCSRAddr (c : Capability) (addr : BitVec 64) :
    PreservesRegs (setCapCSRAddr c addr)
      (fun c' => capWellFormed c' ∧ capLeq c' c) := by
  unfold setCapCSRAddr
  refine PreservesRegs.bind (preservesRegs_setCapAddrChecked c addr false) ?_
  intro c1 ⟨hwf1, hle1⟩
  refine PreservesRegs.bind
    (PreservesRegs.orM (PreservesRegs.pure trivial) (preservesRegs_capBoundsInfinite c1)) ?_
  intro ok _
  refine PreservesRegs.pure ⟨capWellFormed_clearTagIf hwf1 (Functions.not ok), ?_⟩
  cases ok
  · exact capLeq_of_untagged (by simp [clearTagIf, Functions.not]) c
  · simpa [clearTagIf, Functions.not] using hle1

end CheriProofs
