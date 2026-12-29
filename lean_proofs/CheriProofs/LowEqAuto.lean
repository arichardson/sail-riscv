import Lean
import CheriProofs.SailAuto
import CheriProofs.CtrlEffect
import LeanRV64D.RiscvVmemAccess

/-!
# Low-Equivalence Non-Interference Engine (`LowEqAuto`)

Defines `LowEq SecretPAddr s1 s2` (architectural registers, `cycleCount`, and all
RAM bytes & capability tags outside `SecretPAddr` agree), `ExternNonInterf`
(the 5 opaque state-mutating externs in `RiscvExtras.lean` respect `LowEq`),
`LowEqRel` / `LowEqRelME`, and a syntax-directed `MetaM` automation engine
(`loweq_auto`, `derive_loweq`, `derive_loweq_execute`) reusing `SailAuto.lean`.

Unlike `NonCapAuto` / `PureCtrlRel`, `LowEqRel` imposes no restriction on
register writes (writing identical values to identical registers preserves
`s1.regs = s2.regs`) and allows `write_ram` (writing identical bytes and tag
metadata to the same physical address preserves `LowEq SecretPAddr`). Only
unbounded RAM/tag reads and `translateAddr` (which may read PTEs) are in the
fail-closed blacklist `lowEqForbiddenFns`.
-/

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. `LowEq`, `ExternNonInterf`, and `LowEqRel` -/

/-- Two states are low-equivalent outside `SecretPAddr` when all architectural
    registers, `cycleCount`, and all RAM bytes and capability tags outside
    `SecretPAddr` agree identically. -/
structure LowEq (SecretPAddr : BitVec 64 → Prop) (s1 s2 : State) : Prop where
  regs : s1.regs = s2.regs
  cycleCount : s1.cycleCount = s2.cycleCount
  memTags : MemTagsEqOutside SecretPAddr s1 s2

theorem LowEq.refl (SecretPAddr : BitVec 64 → Prop) (s : State) :
    LowEq SecretPAddr s s :=
  ⟨rfl, rfl, MemTagsEqOutside.refl SecretPAddr s⟩

theorem LowEq.symm {SecretPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : LowEq SecretPAddr s1 s2) : LowEq SecretPAddr s2 s1 :=
  ⟨h.regs.symm, h.cycleCount.symm,
   ⟨fun a ha => (h.memTags.memEqOutside a ha).symm,
    fun a ha b => (h.memTags.tagsEqOutside a ha b).symm⟩⟩

theorem LowEq.trans {SecretPAddr : BitVec 64 → Prop} {s1 s2 s3 : State}
    (h12 : LowEq SecretPAddr s1 s2) (h23 : LowEq SecretPAddr s2 s3) :
    LowEq SecretPAddr s1 s3 :=
  ⟨h12.regs.trans h23.regs, h12.cycleCount.trans h23.cycleCount, h12.memTags.trans h23.memTags⟩

theorem LowEq.ctrlRegsEq {SecretPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : LowEq SecretPAddr s1 s2) : CtrlRegsEq s1 s2 :=
  ⟨fun _ _ => by rw [h.regs], by unfold MstatusCtrlEq; rw [h.regs]⟩

theorem LowEq.tlbEq {SecretPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : LowEq SecretPAddr s1 s2) : TlbEq s1 s2 := by
  unfold TlbEq; rw [h.regs]

theorem LowEq.tlbSubset {SecretPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : LowEq SecretPAddr s1 s2) : TlbSubset s1 s2 :=
  h.tlbEq.toSubset

/-- A computation respects `LowEq SecretPAddr` when any succeeding run from `s1`
    can be matched by a run from any low-equivalent `s2` yielding the same
    result value and low-equivalent post-states. -/
def LowEqRel (SecretPAddr : BitVec 64 → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s1 s2 a s1', LowEq SecretPAddr s1 s2 → m.run s1 = .ok a s1' →
    ∃ s2', m.run s2 = .ok a s2' ∧ LowEq SecretPAddr s1' s2'

/-- `SailME` variant of `LowEqRel`. -/
abbrev LowEqRelME (SecretPAddr : BitVec 64 → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  LowEqRel SecretPAddr m

/-- Non-interference contract for the 5 opaque state-mutating externs in
    `RiscvExtras.lean` (`write_tag_bool`, `load_reservation`,
    `cancel_reservation`, `plat_term_write`, `get_16_random_bits`). -/
structure ExternNonInterf (SecretPAddr : BitVec 64 → Prop) : Prop where
  write_tag_bool_ni : ∀ ta t, LowEqRel SecretPAddr (write_tag_bool ta t)
  load_reservation_ni : ∀ addr, LowEqRel SecretPAddr (load_reservation addr)
  cancel_reservation_ni : LowEqRel SecretPAddr (cancel_reservation ())
  plat_term_write_ni : ∀ {α : Type} (v : α), LowEqRel SecretPAddr (plat_term_write v)
  get_16_random_bits_ni : LowEqRel SecretPAddr (get_16_random_bits ())

/-! ### 2. Closure Rules for `LowEqRel` and `LowEqRelME` -/

theorem LowEqRel.pure {S : BitVec 64 → Prop} {α : Type} (a : α) :
    LowEqRel S (Pure.pure a : SailM α) :=
  fun _ s2 _ _ hlow h => by
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h
    exact ⟨s2, rfl, hlow⟩

theorem LowEqRel.bind {S : BitVec 64 → Prop} {α β : Type}
    {m : SailM α} {f : α → SailM β}
    (hm : LowEqRel S m) (hf : ∀ a, LowEqRel S (f a)) :
    LowEqRel S (m >>= f) :=
  fun s1 s2 b s1' hlow hrun => by
    sail_step hrun => a, sm1, h1
    obtain ⟨sm2, h2, hlow_m⟩ := hm s1 s2 a sm1 hlow h1
    obtain ⟨s2', h3, hlow'⟩ := hf a sm1 sm2 b s1' hlow_m hrun
    exact ⟨s2', by rw [esm_bind_ok h2]; exact h3, hlow'⟩

theorem LowEqRel.bind_sail_assert {S : BitVec 64 → Prop} {α : Type}
    (cond : Bool) (msg : String) (f : PUnit → SailM α)
    (hf : cond = true → LowEqRel S (f PUnit.unit)) :
    LowEqRel S (LeanRV64D.sail_assert cond msg >>= f) :=
  fun s1 s2 a s1' hlow hrun => by
    sail_step hrun => u, sm1, hu
    obtain ⟨hc, hsm1⟩ := sail_assert_ok_elim hu
    subst hc; cases u
    have ha2 : (LeanRV64D.sail_assert true msg).run s2 = .ok PUnit.unit s2 := rfl
    obtain ⟨s2', h2, hlow'⟩ := hf rfl sm1 s2 a s1' (hsm1.symm ▸ hlow) hrun
    exact ⟨s2', by rw [esm_bind_ok ha2]; exact h2, hlow'⟩

theorem LowEqRel.map {S : BitVec 64 → Prop} {α β : Type} (g : α → β) {m : SailM α}
    (hm : LowEqRel S m) : LowEqRel S (g <$> m) := by
  rw [map_eq_pure_bind]
  exact LowEqRel.bind hm fun a => LowEqRel.pure (g a)

theorem LowEqRel.seqRight {S : BitVec 64 → Prop} {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : LowEqRel S m1) (h2 : LowEqRel S m2) : LowEqRel S (m1 *> m2) :=
  LowEqRel.bind h1 fun _ => h2

theorem LowEqRel.seqLeft {S : BitVec 64 → Prop} {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : LowEqRel S m1) (h2 : LowEqRel S m2) : LowEqRel S (m1 <* m2) :=
  LowEqRel.bind h1 fun a => LowEqRel.bind h2 fun _ => LowEqRel.pure a

theorem LowEqRel.andM {S : BitVec 64 → Prop} {m1 m2 : SailM Bool}
    (h1 : LowEqRel S m1) (h2 : LowEqRel S m2) : LowEqRel S (m1 <&&> m2) :=
  LowEqRel.bind h1 fun b => by
    cases hb : toBool b
    · exact LowEqRel.pure b
    · exact h2

theorem LowEqRel.orM {S : BitVec 64 → Prop} {m1 m2 : SailM Bool}
    (h1 : LowEqRel S m1) (h2 : LowEqRel S m2) : LowEqRel S (m1 <||> m2) :=
  LowEqRel.bind h1 fun b => by
    cases hb : toBool b
    · exact h2
    · exact LowEqRel.pure b

theorem LowEqRel.readReg {S : BitVec 64 → Prop} (r : Register) :
    LowEqRel S (LeanRV64D.readReg r) :=
  fun s1 s2 v s1' hlow hrun => by
    obtain ⟨hg, hs1'⟩ := readReg_ok_elim hrun
    subst hs1'
    exact ⟨s2, readReg_eval (hlow.regs ▸ hg), hlow⟩

theorem LowEqRel.writeReg {S : BitVec 64 → Prop} (htag : TagRamContract)
    (r : Register) (v : RegisterType r) :
    LowEqRel S (LeanRV64D.writeReg r v) :=
  fun s1 s2 u s1' hlow hrun => by
    cases u
    have hs1' := writeReg_ok_elim hrun
    subst hs1'
    refine ⟨{ s2 with regs := s2.regs.insert r v }, rfl, ?_⟩
    refine ⟨by dsimp only; rw [hlow.regs], hlow.cycleCount, ⟨?_, ?_⟩⟩
    · intro a ha; exact hlow.memTags.memEqOutside a ha
    · intro a ha b
      rw [htag.read_indep_regs_mem _ s1 _ s1.mem b,
          htag.read_indep_regs_mem _ s2 _ s2.mem b]
      exact hlow.memTags.tagsEqOutside a ha b

theorem LowEqRel.readRegRef {S : BitVec 64 → Prop} {α : Type}
    (ref : RegisterRef RegisterType α) :
    LowEqRel S (PreSail.readRegRef (c := trivialChoiceSource) (ue := exception) ref) := by
  cases ref with
  | Reg r => exact LowEqRel.readReg r

theorem LowEqRel.reg_deref {S : BitVec 64 → Prop} {α : Type}
    (ref : RegisterRef RegisterType α) :
    LowEqRel S (PreSail.reg_deref (c := trivialChoiceSource) (ue := exception) ref) := by
  cases ref with
  | Reg r => exact LowEqRel.readReg r

theorem LowEqRel.sail_assert {S : BitVec 64 → Prop} (p : Bool) (msg : String) :
    LowEqRel S (LeanRV64D.sail_assert p msg) :=
  fun s1 s2 u s1' hlow hrun => by
    obtain ⟨hp, hs1'⟩ := sail_assert_ok_elim hrun
    subst hp; subst hs1'; cases u
    exact ⟨s2, rfl, hlow⟩

theorem LowEqRel.sailThrow {S : BitVec 64 → Prop} {α : Type} (e : exception) :
    LowEqRel S (LeanRV64D.sailThrow e : SailM α) :=
  fun _ _ _ _ _ h => by
    simp [LeanRV64D.sailThrow, PreSail.sailThrow, EStateM.run, EStateM.throw] at h

theorem LowEqRel.throw_error {S : BitVec 64 → Prop} {α : Type} (e : Sail.Error exception) :
    LowEqRel S (throw e : SailM α) :=
  fun _ _ _ _ _ h => by
    simp [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at h

theorem LowEqRel.monadExcept_throw {S : BitVec 64 → Prop} {α : Type} (e : Sail.Error exception) :
    LowEqRel S (MonadExcept.throw e : SailM α) :=
  LowEqRel.throw_error e

theorem LowEqRel.throwThe_error {S : BitVec 64 → Prop} {α : Type} (e : Sail.Error exception) :
    LowEqRel S (throwThe (Sail.Error exception) e : SailM α) :=
  LowEqRel.throw_error e

theorem LowEqRel.internal_error {S : BitVec 64 → Prop} {α : Type}
    (file : String) (line : Int) (s : String) :
    LowEqRel S (LeanRV64D.Functions.internal_error file line s : SailM α) :=
  fun _ _ _ _ _ h => False.elim (internal_error_not_ok h)

theorem LowEqRel.choose {S : BitVec 64 → Prop} (p : Sail.Primitive) :
    LowEqRel S (PreSail.choose (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) p) :=
  fun s1 s2 a s1' hlow hrun => by
    simp only [PreSail.choose, EStateM.run, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hrun
    cases hrun
    have hc1 : trivialChoiceSource.nextState p s1.choiceState = s1.choiceState := rfl
    have hc2 : trivialChoiceSource.nextState p s2.choiceState = s2.choiceState := rfl
    have hch : trivialChoiceSource.choose p s1.choiceState = trivialChoiceSource.choose p s2.choiceState := rfl
    refine ⟨s2, ?_, ?_⟩
    · simp only [PreSail.choose, EStateM.run, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, hch, hc2]
    · simpa [hc1] using hlow

theorem LowEqRel.undefined_unit {S : BitVec 64 → Prop} (u : Unit) :
    LowEqRel S (PreSail.undefined_unit (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) :=
  LowEqRel.pure ()

theorem LowEqRel.undefined_bit {S : BitVec 64 → Prop} (u : Unit) :
    LowEqRel S (PreSail.undefined_bit (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) :=
  LowEqRel.choose .bit

theorem LowEqRel.undefined_bool {S : BitVec 64 → Prop} (u : Unit) :
    LowEqRel S (PreSail.undefined_bool (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) :=
  LowEqRel.choose .bool

theorem LowEqRel.undefined_int {S : BitVec 64 → Prop} (u : Unit) :
    LowEqRel S (PreSail.undefined_int (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) :=
  LowEqRel.choose .int

theorem LowEqRel.undefined_nat {S : BitVec 64 → Prop} (u : Unit) :
    LowEqRel S (PreSail.undefined_nat (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) :=
  LowEqRel.choose .nat

theorem LowEqRel.undefined_string {S : BitVec 64 → Prop} (u : Unit) :
    LowEqRel S (PreSail.undefined_string (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) :=
  LowEqRel.choose .string

theorem LowEqRel.undefined_bitvector {S : BitVec 64 → Prop} (n : Nat) :
    LowEqRel S (PreSail.undefined_bitvector (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) n) :=
  LowEqRel.choose (.bitvector n)

theorem LowEqRel.undefined_range {S : BitVec 64 → Prop} (lo hi : Int) :
    LowEqRel S (PreSail.undefined_range (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) lo hi) :=
  LowEqRel.bind (LowEqRel.undefined_int ()) fun _ => LowEqRel.pure _

theorem LowEqRel.undefined_vector {S : BitVec 64 → Prop} {α : Type} (n : Nat) (a : α) :
    LowEqRel S (PreSail.undefined_vector (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) n a) :=
  LowEqRel.pure _

theorem LowEqRel.internal_pick {S : BitVec 64 → Prop} {α : Type} (l : List α) :
    LowEqRel S (PreSail.internal_pick (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) l) := by
  cases l with
  | nil => exact fun _ _ _ _ _ h => by simp [PreSail.internal_pick, EStateM.run] at h
  | cons a as => exact LowEqRel.bind (LowEqRel.choose _) fun _ => LowEqRel.pure _

theorem LowEqRel.sail_barrier {S : BitVec 64 → Prop} {α : Type} (a : α) :
    LowEqRel S (PreSail.sail_barrier (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) a) :=
  LowEqRel.pure ()

theorem LowEqRel.sail_cache_op {S : BitVec 64 → Prop} (a : Unit) :
    LowEqRel S (LeanRV64D.ConcurrencyInterfaceV1.sail_cache_op a) :=
  LowEqRel.pure ()

theorem LowEqRel.sail_tlbi {S : BitVec 64 → Prop} (a : Unit) :
    LowEqRel S (LeanRV64D.ConcurrencyInterfaceV1.sail_tlbi a) :=
  LowEqRel.pure ()

theorem LowEqRel.get_cycle_count {S : BitVec 64 → Prop} (u : Unit) :
    LowEqRel S (PreSail.get_cycle_count (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) :=
  fun s1 s2 n s1' hlow hrun => by
    simp only [PreSail.get_cycle_count, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get] at hrun ⊢
    cases hrun
    exact ⟨s2, by rw [hlow.cycleCount]; rfl, hlow⟩

theorem LowEqRel.wX {S : BitVec 64 → Prop} (htag : TagRamContract) (r : regno) (v : BitVec 64) :
    LowEqRel S (LeanRV64D.Functions.wX r v) := by
  unfold LeanRV64D.Functions.wX
  rcases r with ⟨n⟩
  dsimp only
  refine LowEqRel.bind ?_ fun _ => by split <;> exact LowEqRel.pure ()
  unfold LeanRV64D.Functions.wX_full; dsimp only
  split <;> first | exact LowEqRel.pure () | exact LowEqRel.writeReg htag _ _

theorem LowEqRel.wX_bits {S : BitVec 64 → Prop} (htag : TagRamContract) (r : regidx) (v : BitVec 64) :
    LowEqRel S (LeanRV64D.Functions.wX_bits r v) := by
  unfold LeanRV64D.Functions.wX_bits; rcases r with ⟨i⟩; exact LowEqRel.wX htag _ v

theorem LowEqRel.set_next_pc {S : BitVec 64 → Prop} (htag : TagRamContract) (v : BitVec 64) :
    LowEqRel S (LeanRV64D.Functions.set_next_pc v) := by
  unfold LeanRV64D.Functions.set_next_pc
  dsimp only
  exact LowEqRel.writeReg htag Register.nextPC _

theorem LowEqRel.ite_ctx {S : BitVec 64 → Prop} {α : Type} {c : Prop} [Decidable c]
    {t e : SailM α} (ht : c → LowEqRel S t) (he : ¬ c → LowEqRel S e) :
    LowEqRel S (if c then t else e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem LowEqRel.dite {S : BitVec 64 → Prop} {α : Type} {c : Prop} [Decidable c]
    {t : c → SailM α} {e : ¬ c → SailM α}
    (ht : ∀ h, LowEqRel S (t h)) (he : ∀ h, LowEqRel S (e h)) :
    LowEqRel S (if h : c then t h else e h) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem LowEqRel.cond_ctx {S : BitVec 64 → Prop} {α : Type} (b : Bool) (t e : SailM α)
    (ht : b = true → LowEqRel S t) (he : b = false → LowEqRel S e) :
    LowEqRel S (cond b t e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem LowEqRel.option_casesOn {S : BitVec 64 → Prop} {α β : Type}
    (opt : Option α) (n : SailM β) (f : α → SailM β)
    (hn : LowEqRel S n) (hf : ∀ a, LowEqRel S (f a)) :
    LowEqRel S (Option.casesOn opt n f) := by
  cases opt
  · exact hn
  · exact hf _

theorem LowEqRel.forIn_list {S : BitVec 64 → Prop} {α β : Type}
    (l : List α) (init : β) (f : α → β → SailM (ForInStep β))
    (hf : ∀ a b, LowEqRel S (f a b)) :
    LowEqRel S (forIn l init f) := by
  induction l generalizing init with
  | nil => exact LowEqRel.pure init
  | cons a rest ih =>
    simp only [List.forIn_cons]
    refine LowEqRel.bind (hf a init) fun step => ?_
    cases step with
    | done b => exact LowEqRel.pure b
    | yield b => exact ih b

private theorem intRange_measure_lt' (r : _root_.IntRange) {i : Int} (hmem : i ∈ r) :
    (if r.step > 0 then (r.stop - (i + r.step) + 1).toNat else (i + r.step - r.stop + 1).toNat) <
    (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) := by
  have hpos := r.step_pos
  by_cases hgt : r.step > 0
  · simp only [hgt, ↓reduceIte]
    have hm : r.start ≤ i ∧ i ≤ r.stop := by simpa [Membership.mem, hgt] using hmem.1
    omega
  · simp only [hgt, ↓reduceIte]
    have hm : r.stop ≤ i ∧ i ≤ r.start := by simpa [Membership.mem, hgt] using hmem.1
    omega

theorem LowEqRel.forIn'_intRange {S : BitVec 64 → Prop} {β : Type}
    (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailM (ForInStep β))
    (hf : ∀ i hi b, LowEqRel S (f i hi b)) :
    LowEqRel S (ForIn'.forIn' r init f) := by
  intro s1 s2 res s1' hlow hrun
  have go : ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      ∀ s1 s2 out s1', LowEq S s1 s2 →
        (_root_.IntRange.forIn'.loop r f b i hs).run s1 = .ok out s1' →
        ∃ s2', (_root_.IntRange.forIn'.loop r f b i hs).run s2 = .ok out s2' ∧ LowEq S s1' s2' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b i hs hk s1 s2 out s1' hlow hl
      unfold _root_.IntRange.forIn'.loop at hl ⊢
      by_cases hmem : i ∈ r
      · simp only [hmem, ↓reduceDIte] at hl ⊢
        sail_step hl => step, sm1, hsm1
        obtain ⟨sm2, hsm2, hlow_m⟩ := hf i hmem b s1 s2 step sm1 hlow hsm1
        rw [esm_bind_ok hsm2]
        cases step with
        | done b' =>
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
          exact ⟨sm2, rfl, hlow_m⟩
        | yield b' =>
          have hlt := hk ▸ intRange_measure_lt' r hmem
          exact ih _ hlt b' (i + r.step) _ rfl sm1 sm2 out s1' hlow_m hl
      · simp only [hmem, ↓reduceDIte] at hl ⊢
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
        exact ⟨s2, rfl, hlow⟩
  exact go _ init r.start (by simp) rfl s1 s2 res s1' hlow hrun

theorem LowEqRel.forIn_intRange {S : BitVec 64 → Prop} {β : Type}
    (r : _root_.IntRange) (init : β) (f : Int → β → SailM (ForInStep β))
    (hf : ∀ i b, LowEqRel S (f i b)) :
    LowEqRel S (ForIn.forIn r init f) :=
  LowEqRel.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

/-! `SailME` closure rules -/

theorem LowEqRelME.pure {S : BitVec 64 → Prop} {ε α : Type} (a : α) :
    LowEqRelME S (Pure.pure a : SailME ε α) :=
  LowEqRel.pure (Except.ok a)

theorem LowEqRelME.throw {S : BitVec 64 → Prop} {ε α : Type} (e : ε) :
    LowEqRelME S (SailME.throw e : SailME ε α) :=
  LowEqRel.pure (Except.error (Sum.inr e))

theorem LowEqRelME.throw_top {S : BitVec 64 → Prop} {ε α : Type} (e : Sail.Error exception ⊕ ε) :
    LowEqRelME S (MonadExceptOf.throw e : SailME ε α) :=
  LowEqRel.pure (Except.error e)

theorem LowEqRelME.throw_error {S : BitVec 64 → Prop} {ε α : Type} (e : Sail.Error exception) :
    LowEqRelME S (MonadExceptOf.throw (Sum.inl e : Sail.Error exception ⊕ ε) : SailME ε α) :=
  LowEqRel.pure (Except.error (Sum.inl e))


theorem LowEqRelME.internal_error {S : BitVec 64 → Prop} {ε α : Type}
    (file : String) (line : Int) (s : String) :
    LowEqRelME S (LeanRV64D.Functions.internal_error file line s : SailME ε α) :=
  LowEqRel.internal_error file line s

theorem LowEqRelME.lift {S : BitVec 64 → Prop} {ε α : Type} {m : SailM α}
    (hm : LowEqRel S m) : LowEqRelME S (liftM m : SailME ε α) :=
  LowEqRel.bind hm fun a => LowEqRel.pure (Except.ok a)

theorem LowEqRelME.bind {S : BitVec 64 → Prop} {ε α β : Type}
    {m : SailME ε α} {f : α → SailME ε β}
    (hm : LowEqRelME S m) (hf : ∀ a, LowEqRelME S (f a)) :
    LowEqRelME S (m >>= f) :=
  LowEqRel.bind hm fun r => by
    cases r with
    | error e => exact LowEqRel.pure (Except.error e)
    | ok a => exact hf a

theorem LowEqRelME.map {S : BitVec 64 → Prop} {ε α β : Type} (g : α → β) {m : SailME ε α}
    (hm : LowEqRelME S m) : LowEqRelME S (g <$> m) := by
  rw [map_eq_pure_bind]
  exact LowEqRelME.bind hm fun a => LowEqRelME.pure (g a)

theorem LowEqRelME.seqRight {S : BitVec 64 → Prop} {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : LowEqRelME S m1) (h2 : LowEqRelME S m2) : LowEqRelME S (m1 *> m2) :=
  LowEqRelME.bind h1 fun _ => h2

theorem LowEqRelME.seqLeft {S : BitVec 64 → Prop} {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : LowEqRelME S m1) (h2 : LowEqRelME S m2) : LowEqRelME S (m1 <* m2) :=
  LowEqRelME.bind h1 fun a => LowEqRelME.bind h2 fun _ => LowEqRelME.pure a

theorem LowEqRelME.andM {S : BitVec 64 → Prop} {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : LowEqRelME S m1) (h2 : LowEqRelME S m2) : LowEqRelME S (m1 <&&> m2) :=
  LowEqRelME.bind h1 fun b => by
    cases hb : toBool b
    · exact LowEqRelME.pure b
    · exact h2

theorem LowEqRelME.orM {S : BitVec 64 → Prop} {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : LowEqRelME S m1) (h2 : LowEqRelME S m2) : LowEqRelME S (m1 <||> m2) :=
  LowEqRelME.bind h1 fun b => by
    cases hb : toBool b
    · exact h2
    · exact LowEqRelME.pure b

theorem LowEqRelME.run {S : BitVec 64 → Prop} {ε : Type} {m : SailME ε ε}
    (hm : LowEqRelME S m) : LowEqRel S (SailME.run m) :=
  LowEqRel.bind hm fun r => by
    cases r with
    | error e =>
      cases e with
      | inl err => exact LowEqRel.throw_error err
      | inr v => exact LowEqRel.pure v
    | ok a => exact LowEqRel.pure a

theorem LowEqRelME.map_error {S : BitVec 64 → Prop} {ε₁ ε₂ α : Type}
    (g : (Sail.Error exception ⊕ ε₁) → (Sail.Error exception ⊕ ε₂))
    {m : SailME ε₁ α} (hm : LowEqRelME S m) :
    LowEqRelME S (ExceptT.map_error m g) := by
  unfold ExceptT.map_error
  refine LowEqRel.bind hm fun r => ?_
  cases r with
  | error e => exact LowEqRel.pure (Except.error (g e))
  | ok a => exact LowEqRel.pure (Except.ok a)

theorem LowEqRelME.ite_ctx {S : BitVec 64 → Prop} {ε α : Type} {c : Prop} [Decidable c]
    {t e : SailME ε α} (ht : c → LowEqRelME S t) (he : ¬ c → LowEqRelME S e) :
    LowEqRelME S (if c then t else e) :=
  LowEqRel.ite_ctx ht he

theorem LowEqRelME.dite {S : BitVec 64 → Prop} {ε α : Type} {c : Prop} [Decidable c]
    {t : c → SailME ε α} {e : ¬ c → SailME ε α}
    (ht : ∀ h, LowEqRelME S (t h)) (he : ∀ h, LowEqRelME S (e h)) :
    LowEqRelME S (if h : c then t h else e h) :=
  LowEqRel.dite ht he

theorem LowEqRelME.cond_ctx {S : BitVec 64 → Prop} {ε α : Type} (b : Bool) (t e : SailME ε α)
    (ht : b = true → LowEqRelME S t) (he : b = false → LowEqRelME S e) :
    LowEqRelME S (cond b t e) :=
  LowEqRel.cond_ctx b t e ht he

theorem LowEqRelME.option_casesOn {S : BitVec 64 → Prop} {ε α β : Type}
    (opt : Option α) (n : SailME ε β) (f : α → SailME ε β)
    (hn : LowEqRelME S n) (hf : ∀ a, LowEqRelME S (f a)) :
    LowEqRelME S (Option.casesOn opt n f) :=
  LowEqRel.option_casesOn opt n f hn hf

theorem LowEqRelME.forIn'_intRange {S : BitVec 64 → Prop} {ε β : Type}
    (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b, LowEqRelME S (f i hi b)) :
    LowEqRelME S (ForIn'.forIn' r init f) := by
  intro s1 s2 res s1' hlow hrun
  have go : ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      ∀ s1 s2 out s1', LowEq S s1 s2 →
        (ExceptT.run (_root_.IntRange.forIn'.loop r f b i hs)).run s1 = .ok out s1' →
        ∃ s2', (ExceptT.run (_root_.IntRange.forIn'.loop r f b i hs)).run s2 = .ok out s2' ∧ LowEq S s1' s2' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b i hs hk s1 s2 out s1' hlow hl
      unfold _root_.IntRange.forIn'.loop at hl ⊢
      by_cases hmem : i ∈ r
      · simp only [hmem, ↓reduceDIte] at hl ⊢
        sail_step hl => e1, sm1, hsm1
        obtain ⟨sm2, hsm2, hlow_m⟩ := hf i hmem b s1 s2 e1 sm1 hlow hsm1
        cases e1 with
        | error e =>
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
          refine ⟨sm2, ?_, hlow_m⟩
          dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
          rw [show (f i hmem b) s2 = .ok (Except.error e) sm2 from hsm2]; rfl
        | ok step =>
          cases step with
          | done b' =>
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
            refine ⟨sm2, ?_, hlow_m⟩
            dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
            rw [show (f i hmem b) s2 = .ok (Except.ok (ForInStep.done b')) sm2 from hsm2]; rfl
          | yield b' =>
            have hlt := hk ▸ intRange_measure_lt' r hmem
            obtain ⟨s2', hrec, hlow'⟩ := ih _ hlt b' (i + r.step) _ rfl sm1 sm2 out s1' hlow_m hl
            refine ⟨s2', ?_, hlow'⟩
            dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
            rw [show (f i hmem b) s2 = .ok (Except.ok (ForInStep.yield b')) sm2 from hsm2]; exact hrec
      · simp only [hmem, ↓reduceDIte] at hl ⊢
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
        exact ⟨s2, rfl, hlow⟩
  exact go _ init r.start (by simp) rfl s1 s2 res s1' hlow hrun

theorem LowEqRelME.forIn_intRange {S : BitVec 64 → Prop} {ε β : Type}
    (r : _root_.IntRange) (init : β) (f : Int → β → SailME ε (ForInStep β))
    (hf : ∀ i b, LowEqRelME S (f i b)) :
    LowEqRelME S (ForIn.forIn r init f) :=
  LowEqRelME.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

/-! Bridge from `PureSail` / `StateEq` (state-independent or read-only-register) -/

theorem PureSail.toLowEqRel {S : BitVec 64 → Prop} {α : Type} {m : SailM α} {Q : α → Prop}
    (hm : PureSail m Q) : LowEqRel S m :=
  fun s1 s2 a s1' hlow hrun => by
    obtain ⟨hs1', _, hindep⟩ := hm s1 a s1' hrun
    subst hs1'
    exact ⟨s2, hindep s2, hlow⟩

/-! ### 3. `writeBytes`, `write_ram`, and Extern Rules -/

theorem LowEqRel.writeBytes {S : BitVec 64 → Prop} (htag : TagRamContract)
    {n : Nat} (addr : Nat) (val : BitVec (8 * n)) :
    LowEqRel S (PreSail.writeBytes addr val : SailM Bool) :=
  fun s1 s2 b s1' hlow hrun => by
    obtain ⟨mem1, h1, h1_out, h1_in⟩ := writeBytes_spec addr val s1
    obtain ⟨mem2, h2, h2_out, h2_in⟩ := writeBytes_spec addr val s2
    rw [h1] at hrun; cases hrun
    refine ⟨{ s2 with mem := mem2 }, h2, ?_⟩
    refine ⟨hlow.regs, hlow.cycleCount, ⟨?_, ?_⟩⟩
    · intro a ha
      by_cases hin : addr ≤ a.toNat ∧ a.toNat < addr + n
      · let i : Fin n := ⟨a.toNat - addr, by omega⟩
        have heq : addr + i.val = a.toNat := by dsimp [i]; omega
        have hi1 := h1_in i; have hi2 := h2_in i
        rw [heq] at hi1 hi2
        rw [hi1, hi2]
      · have hout : a.toNat < addr ∨ addr + n ≤ a.toNat := by omega
        rw [h1_out a.toNat hout, h2_out a.toNat hout]
        exact hlow.memTags.memEqOutside a ha
    · intro a ha tagb
      rw [htag.read_indep_regs_mem _ s1 s1.regs mem1 tagb,
          htag.read_indep_regs_mem _ s2 s2.regs mem2 tagb]
      exact hlow.memTags.tagsEqOutside a ha tagb

theorem LowEqRel.writeRAM_meta {S : BitVec 64 → Prop} (heni : ExternNonInterf S)
    (addr : BitVec 64) (width : Nat) (tag : Bool) :
    LowEqRel S (LeanRV64D.Functions.__WriteRAM_Meta addr width tag) := by
  unfold __WriteRAM_Meta
  refine LowEqRel.bind (LowEqRel.sail_assert _ _) fun _ => ?_
  refine LowEqRel.bind (LowEqRel.andM (LowEqRel.pure _) ?_) fun tag' => ?_
  · unfold is_taggable
    refine LowEqRel.bind (LowEqRel.readReg Register.pma_regions) fun pmas => ?_
    cases matching_pma pmas (physaddr.Physaddr addr) width with
    | none => exact LowEqRel.internal_error _ _ _
    | some reg => exact LowEqRel.pure reg.attributes.taggable
  · dsimp only
    refine LowEqRel.bind (LowEqRel.forIn_intRange _ () _ fun i _ => ?_) fun _ => LowEqRel.pure ()
    exact LowEqRel.bind (heni.write_tag_bool_ni _ _) fun _ =>
      LowEqRel.bind (LowEqRel.pure _) fun _ => LowEqRel.pure _

theorem LowEqRel.write_ram {S : BitVec 64 → Prop} (htag : TagRamContract)
    (heni : ExternNonInterf S) (wk : write_kind) (pa : physaddr) (width : Nat)
    (data : BitVec (8 * width)) (meta' : Bool) :
    LowEqRel S (LeanRV64D.Functions.write_ram wk pa width data meta') := by
  unfold LeanRV64D.Functions.write_ram
  rcases pa with ⟨addr⟩
  dsimp only
  refine LowEqRel.bind ?_ fun r => ?_
  · unfold ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write
    dsimp only
    refine LowEqRel.bind (LowEqRel.writeBytes htag addr.toNat data) fun b => LowEqRel.pure _
  · cases r with
    | Err _ => exact LowEqRel.pure false
    | Ok _ =>
      exact LowEqRel.bind (LowEqRel.writeRAM_meta heni addr width meta') fun _ => LowEqRel.pure true

theorem LowEqRel.load_reservation {S : BitVec 64 → Prop} (heni : ExternNonInterf S) (addr : Arch.pa) :
    LowEqRel S (load_reservation addr) :=
  heni.load_reservation_ni addr

theorem LowEqRel.cancel_reservation {S : BitVec 64 → Prop} (heni : ExternNonInterf S) (u : Unit) :
    LowEqRel S (cancel_reservation u) :=
  heni.cancel_reservation_ni

theorem LowEqRel.plat_term_write {S : BitVec 64 → Prop} (heni : ExternNonInterf S) {α : Type} (v : α) :
    LowEqRel S (plat_term_write v) :=
  heni.plat_term_write_ni v

theorem LowEqRel.get_16_random_bits {S : BitVec 64 → Prop} (heni : ExternNonInterf S) (u : Unit) :
    LowEqRel S (get_16_random_bits u) :=
  heni.get_16_random_bits_ni

private theorem lowEqRel_currentlyEnabled_aux (S : BitVec 64 → Prop) :
    ∀ n : Nat,
      (∀ ext : extension, (currentlyEnabled_measure ext).toNat ≤ n → LowEqRel S (currentlyEnabled ext)) ∧
      (3 ≤ n → LowEqRel S (virtual_memory_supported ()))
  | 0 => by
    refine ⟨fun ext h => ?_, fun h => by omega⟩
    cases ext <;>
      first
      | (rw [currentlyEnabled.eq_def]; exact LowEqRel.pure _)
      | (rw [currentlyEnabled.eq_def]; exact LowEqRel.andM (LowEqRel.pure _)
          (LowEqRel.bind (LowEqRel.readReg _) fun _ => LowEqRel.pure _))
      | (rw [currentlyEnabled.eq_def]; exact LowEqRel.bind (LowEqRel.readReg _) fun _ => LowEqRel.pure _)
      | (exfalso; revert h; decide)
  | n + 1 => by
    obtain ⟨ih_ext, ih_vm⟩ := lowEqRel_currentlyEnabled_aux S n
    have hZicsr : LowEqRel S (currentlyEnabled .Ext_Zicsr) := by
      rw [currentlyEnabled.eq_def]; exact LowEqRel.pure _
    have hvm : 3 ≤ n + 1 → LowEqRel S (virtual_memory_supported ()) := fun hn => by
      rw [virtual_memory_supported.eq_def]
      exact LowEqRel.orM (ih_ext .Ext_Sv32 (by simp [currentlyEnabled_measure]; omega))
        (LowEqRel.orM (ih_ext .Ext_Sv39 (by simp [currentlyEnabled_measure]; omega))
          (LowEqRel.orM (ih_ext .Ext_Sv48 (by simp [currentlyEnabled_measure]; omega))
            (ih_ext .Ext_Sv57 (by simp [currentlyEnabled_measure]; omega))))
    refine ⟨fun ext h => ?_, hvm⟩
    by_cases hle : (currentlyEnabled_measure ext).toNat ≤ n
    · exact ih_ext ext hle
    · cases ext <;>
        (simp only [currentlyEnabled_measure, Int.reduceToNat] at h hle;
         first
         | (exfalso; omega)
         | (rw [currentlyEnabled.eq_def];
            repeat
              first
              | exact LowEqRel.pure _
              | exact LowEqRel.readReg _
              | exact hZicsr
              | exact ih_ext _ (by simp [currentlyEnabled_measure]; omega)
              | exact ih_vm (by omega)
              | apply LowEqRel.andM
              | apply LowEqRel.orM
              | (apply LowEqRel.bind;
                 first | exact LowEqRel.readReg _ | exact ih_ext _ (by simp [currentlyEnabled_measure]; omega);
                 intro _)))

/-- Every `currentlyEnabled ext` query across all RISC-V extensions respects `LowEq`. -/
theorem lowEqRel_currentlyEnabled (S : BitVec 64 → Prop) (ext : extension) :
    LowEqRel S (currentlyEnabled ext) :=
  (lowEqRel_currentlyEnabled_aux S (currentlyEnabled_measure ext).toNat).1 ext (Nat.le_refl _)

theorem lowEqRel_virtual_memory_supported (S : BitVec 64 → Prop) :
    LowEqRel S (virtual_memory_supported ()) :=
  (lowEqRel_currentlyEnabled_aux S 3).2 (Nat.le_refl 3)

/-! ### 4. Syntax-Directed `loweq_auto` / `derive_loweq` / `derive_loweq_execute` -/

namespace LowEqAuto

open Lean Meta Elab Tactic Command
open SailAuto

/-- Fail-closed blacklist of memory-read and address-translation functions that
    could observe RAM/tag bytes inside `SecretPAddr`. -/
def lowEqForbiddenFns : Std.HashSet Name :=
  Std.HashSet.ofList [
    ``LeanRV64D.Functions.read_ram,
    ``PreSail.readBytes,
    ``PreSail.readByte,
    ``PreSail.sail_mem_read,
    ``LeanRV64D.Functions.__ReadRAM_Meta,
    ``_root_.read_tag_bool,
    ``LeanRV64D.Functions.translateAddr,
    ``LeanRV64D.Functions.pt_walk,
    ``LeanRV64D.Functions.translate,
    ``LeanRV64D.Functions.translate_TLB_miss,
    ``LeanRV64D.Functions.translate_TLB_hit,
    ``LeanRV64D.Functions.vmem_read,
    ``LeanRV64D.Functions.vmem_write,
    ``LeanRV64D.Functions.vmem_read_priv_meta,
    ``LeanRV64D.Functions.vmem_read_priv,
    ``LeanRV64D.Functions.vmem_read_meta,
    ``LeanRV64D.Functions.vmem_read_vaddr,
    ``LeanRV64D.Functions.mem_read_cap,
    ``LeanRV64D.Functions.mem_read_priv_meta,
    ``LeanRV64D.Functions.mem_read_priv,
    ``LeanRV64D.Functions.mem_read,
    ``LeanRV64D.Functions.checked_mem_read,
    ``LeanRV64D.Functions.phys_mem_read,
    ``LeanRV64D.Functions.read_pte,
    ``LeanRV64D.sailTryCatch,
    ``PreSail.sailTryCatch
  ]

/-- Persistent rule cache mapping Sail function names to proved `LowEqRel` / `LowEqRelME` theorems. -/
initialize lowEqExt : SimplePersistentEnvExtension (Name × Name) (Std.HashMap Name Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries =>
      entries.foldl (init := {}) fun acc arr =>
        arr.foldl (init := acc) fun m (k, v) => m.insert k v
    addEntryFn := fun m (k, v) => m.insert k v
  }

/-- Built-in `LowEqRel` / `PureSail` rules for mutually-recursive or hot Sail helpers. -/
def builtinLowEqRules : Std.HashMap Name Name :=
  Std.HashMap.ofList [
    (``LeanRV64D.Functions.currentlyEnabled, ``lowEqRel_currentlyEnabled),
    (``LeanRV64D.Functions.virtual_memory_supported, ``lowEqRel_virtual_memory_supported),
    (``LeanRV64D.Functions.canR, ``pureSail_canR),
    (``LeanRV64D.Functions.canW, ``pureSail_canW),
    (``LeanRV64D.Functions.canX, ``pureSail_canX),
    (``LeanRV64D.Functions.canASR, ``pureSail_canASR),
    (``LeanRV64D.Functions.canC, ``pureSail_canC),
    (``LeanRV64D.Functions.canLM, ``pureSail_canLM),
    (``LeanRV64D.Functions.canSL, ``pureSail_canSL),
    (``LeanRV64D.Functions.canLG, ``pureSail_canLG),
    (``LeanRV64D.Functions.getCapBounds, ``pureSail_getCapBounds),
    (``LeanRV64D.Functions.inCapBounds, ``pureSail_inCapBounds),
    (``LeanRV64D.Functions.inCapBoundsNoWrap, ``pureSail_inCapBoundsNoWrap),
    (``LeanRV64D.Functions.capBoundsInfinite, ``pureSail_capBoundsInfinite),
    (``LeanRV64D.Functions.getCapMode, ``pureSail_getCapMode),
    (``LeanRV64D.Functions.getArchPerms, ``pureSail_getArchPerms),
    (``LeanRV64D.Functions.getCapPermsLegalized, ``pureSail_getCapPermsLegalized)
  ]

/-- Context threaded through `proveLowEq`. -/
private structure Ctx where
  secret : Expr
  htag : Expr
  heni : Expr
  meErrTy : Option Expr := none
  localProofs : LocalMonadicProofs := {}
  autoCache : Bool := false
  failedCache : Option (IO.Ref (Std.HashSet Name)) := none
  inProgress : Std.HashSet Name := {}

private def relName (isME : Bool) (suffix : String) : Name :=
  (if isME then ``LowEqRelME else ``LowEqRel).str suffix

private def mkGoal (secret e : Expr) (isME : Bool) : MetaM Expr :=
  if isME then mkAppM ``LowEqRelME #[secret, e]
  else mkAppM ``LowEqRel #[secret, e]

private def tryApplyRule (thmName : Name) (e : Expr) (isME : Bool) (ctx : Ctx) : MetaM (Option Expr) := do
  let info ← getConstInfo thmName
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let thmExpr := mkConst thmName lvls
  let thmType := info.instantiateTypeLevelParams lvls
  let (mvars, _, concl) ← forallMetaTelescope thmType
  let concl := concl.consumeMData
  let predName := concl.getAppFn.constName?
  let conclArgs := concl.getAppArgs
  let some (expectedTarget, wrapper) ← do
    if predName == some ``LowEqRelME && isME && conclArgs.size ≥ 4 then
      pure (some (conclArgs[3]!, fun p => pure p))
    else if predName == some ``LowEqRel && !isME && conclArgs.size ≥ 3 then
      pure (some (conclArgs[2]!, fun p => pure p))
    else if predName == some ``PureSail && !isME && conclArgs.size ≥ 2 then
      pure (some (conclArgs[1]!, fun p => mkAppOptM ``PureSail.toLowEqRel #[some ctx.secret, none, none, none, some p]))
    else
      pure none
    | return none
  -- Fill context parameters (`SecretPAddr`, `TagRamContract`, `ExternNonInterf`) before unifying target
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then
      let mvTy ← instantiateMVars (← inferType mv)
      if ← isDefEq mvTy (← inferType ctx.secret) then
        if ← isDefEq mv ctx.secret then continue
      if ← isDefEq mvTy (mkConst ``TagRamContract) then
        mv.mvarId!.assign ctx.htag
      else if ← isDefEq mvTy (← inferType ctx.heni) then
        mv.mvarId!.assign ctx.heni
  if !(← isDefEq expectedTarget e) then
    return none
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then
      return none
  let raw ← instantiateMVars (mkAppN thmExpr mvars)
  return some (← wrapper raw)

private partial def proveLowEq (e : Expr) (isME : Bool) (ctx : Ctx) : MetaM Expr := do
  let e := e.consumeMData
  -- 1. Let-expressions & join-point sharing
  if let .letE n t v b _ := e then
    match ← classifyMonadicType t with
    | none =>
      return ← withLetDecl n t v fun x => do
        let p ← proveLowEq (b.instantiate1 x) isME ctx
        mkLetFVars #[x] p
    | some (arity, valIsME, valErrTy) =>
      return ← mkJoinPointProof e n t v b arity valIsME valErrTy "_le"
        isME ctx.meErrTy ctx.localProofs
        (fun target targetME => mkGoal ctx.secret target targetME)
        (fun body bodyME lp errTy => proveLowEq body bodyME { ctx with localProofs := lp, meErrTy := errTy })
  -- 2. Lambda redexes and let-headed applications
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isLambda then
    return ← proveLowEq e.headBeta isME ctx
  if let .letE n t v b _ := fn then
    return ← withLetDecl n t v fun x => do
      let p ← proveLowEq (mkAppN (b.instantiate1 x) args) isME ctx
      mkLetFVars #[x] p
  -- 3. Local join-point variable call
  if fn.isFVar then
    if let some (arity, valIsME, _, px) := ctx.localProofs[fn.fvarId!]? then
      if valIsME == isME && args.size == arity then
        return mkAppN px args
  -- 3b. Projected `ForIn.forIn` / `ForIn'.forIn'`
  if let .proj sName 0 _ := fn then
    if sName == ``ForIn && args.size ≥ 4 then
      let col := args[1]!; let init := args[2]!; let bodyFn := args[3]!
      if (← inferType col).consumeMData.isConstOf ``_root_.IntRange then
        let pb ← forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
          let prf ← proveLowEq (mkAppN bodyFn xs[:2]).headBeta isME ctx
          mkLambdaFVars xs[:2] prf
        return ← if isME then mkAppOptM ``LowEqRelME.forIn_intRange #[some ctx.secret, ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
                 else mkAppOptM ``LowEqRel.forIn_intRange #[some ctx.secret, none, some col, some init, some bodyFn, some pb]
    if sName == ``ForIn' && args.size ≥ 4 then
      let col := args[1]!; let init := args[2]!; let bodyFn := args[3]!
      if (← inferType col).consumeMData.isConstOf ``_root_.IntRange then
        let pb ← forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
          let prf ← proveLowEq (mkAppN bodyFn xs[:3]).headBeta isME ctx
          mkLambdaFVars xs[:3] prf
        return ← if isME then mkAppOptM ``LowEqRelME.forIn'_intRange #[some ctx.secret, ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
                 else mkAppOptM ``LowEqRel.forIn'_intRange #[some ctx.secret, none, some col, some init, some bodyFn, some pb]
  -- 4. Constant head dispatch
  let some c := fn.constName?
    | throwError "loweq_auto: unsupported non-constant head in:\n  {e}"
  if c == ``id && args.size ≥ 2 then
    return ← proveLowEq (mkAppN args[1]! args[2:]) isME ctx
  -- 4a. Monad combinators
  if c == ``Pure.pure || c == ``EStateM.pure || c == ``ExceptT.pure then
    let val := args[args.size - 1]!
    return ← if isME then mkAppOptM ``LowEqRelME.pure #[some ctx.secret, ctx.meErrTy, none, some val]
             else mkAppOptM ``LowEqRel.pure #[some ctx.secret, none, some val]
  if c == ``Bind.bind || c == ``EStateM.bind || c == ``ExceptT.bind then
    let m := args[args.size - 2]!
    let f := args[args.size - 1]!
    let pm ← proveLowEq m isME ctx
    let fTy ← inferType f
    let dom ← match fTy with
      | .forallE _ d _ _ => pure d
      | _ => match ← whnfD fTy with
        | .forallE _ d _ _ => pure d
        | _ => throwError "loweq_auto: expected function type for bind continuation: {fTy}"
    let pf ← withLocalDeclD `x dom fun x => do
      let pb ← proveLowEq (mkApp f x).headBeta isME ctx
      mkLambdaFVars #[x] pb
    return ← if isME then mkAppOptM ``LowEqRelME.bind #[some ctx.secret, ctx.meErrTy, none, none, some m, some f, some pm, some pf]
             else mkAppOptM ``LowEqRel.bind #[some ctx.secret, none, none, some m, some f, some pm, some pf]
  if c == ``SeqRight.seqRight then
    let m1 := args[args.size - 2]!; let m2 := args[args.size - 1]!
    let p1 ← proveLowEq m1 isME ctx; let p2 ← proveLowEq m2 isME ctx
    return ← if isME then mkAppOptM ``LowEqRelME.seqRight #[some ctx.secret, ctx.meErrTy, none, none, some m1, some m2, some p1, some p2]
             else mkAppOptM ``LowEqRel.seqRight #[some ctx.secret, none, none, some m1, some m2, some p1, some p2]
  if c == ``SeqLeft.seqLeft then
    let m1 := args[args.size - 2]!; let m2 := args[args.size - 1]!
    let p1 ← proveLowEq m1 isME ctx; let p2 ← proveLowEq m2 isME ctx
    return ← if isME then mkAppOptM ``LowEqRelME.seqLeft #[some ctx.secret, ctx.meErrTy, none, none, some m1, some m2, some p1, some p2]
             else mkAppOptM ``LowEqRel.seqLeft #[some ctx.secret, none, none, some m1, some m2, some p1, some p2]
  if c == ``Functor.map then
    let fnArg := args[args.size - 2]!; let m := args[args.size - 1]!
    let pm ← proveLowEq m isME ctx
    return ← if isME then mkAppOptM ``LowEqRelME.map #[some ctx.secret, ctx.meErrTy, none, none, some fnArg, some m, some pm]
             else mkAppOptM ``LowEqRel.map #[some ctx.secret, none, none, some fnArg, some m, some pm]
  if c == ``andM then
    let m1 := args[args.size - 2]!; let m2 := args[args.size - 1]!
    let p1 ← proveLowEq m1 isME ctx; let p2 ← proveLowEq m2 isME ctx
    return ← if isME then mkAppOptM ``LowEqRelME.andM #[some ctx.secret, ctx.meErrTy, some m1, some m2, some p1, some p2]
             else mkAppOptM ``LowEqRel.andM #[some ctx.secret, some m1, some m2, some p1, some p2]
  if c == ``orM then
    let m1 := args[args.size - 2]!; let m2 := args[args.size - 1]!
    let p1 ← proveLowEq m1 isME ctx; let p2 ← proveLowEq m2 isME ctx
    return ← if isME then mkAppOptM ``LowEqRelME.orM #[some ctx.secret, ctx.meErrTy, some m1, some m2, some p1, some p2]
             else mkAppOptM ``LowEqRel.orM #[some ctx.secret, some m1, some m2, some p1, some p2]
  if (c == ``LeanRV64D.SailME.run || c == ``PreSail.PreSailME.run) && !isME then
    let inner := args[args.size - 1]!
    let errTy? ← match ← classifyMonadicType (← inferType inner) with
      | some (_, true, et) => pure et
      | _ => pure none
    let pi ← proveLowEq inner true { ctx with meErrTy := errTy? }
    return ← mkAppOptM ``LowEqRelME.run #[some ctx.secret, errTy?, some inner, some pi]
  if (c == ``LeanRV64D.SailME.throw || c == ``PreSail.PreSailME.throw) && isME then
    let errVal := args[args.size - 1]!
    let a ← whnfR (← inferType e)
    let retAlpha := if h : a.getAppArgs.size > 0 then some a.getAppArgs[a.getAppArgs.size - 1] else none
    return ← mkAppOptM ``LowEqRelME.throw #[some ctx.secret, ctx.meErrTy, retAlpha, some errVal]
  if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe || c == ``EStateM.throw then
    let errVal := args[args.size - 1]!
    let a ← whnfR (← inferType e)
    let retAlpha := if h : a.getAppArgs.size > 0 then some a.getAppArgs[a.getAppArgs.size - 1] else none
    let expected ← mkGoal ctx.secret e isME
    if isME then
      for cand in #[``LowEqRelME.throw_top, ``LowEqRelME.throw_error] do
        if let some p ← tryMeta (mkAppOptM cand #[some ctx.secret, ctx.meErrTy, retAlpha, some errVal]) then
          if ← isDefEq (← inferType p) expected then return p
      return ← mkAppOptM ``LowEqRelME.throw_top #[some ctx.secret, ctx.meErrTy, retAlpha, some errVal]
    else
      for cand in #[``LowEqRel.throw_error, ``LowEqRel.monadExcept_throw, ``LowEqRel.throwThe_error] do
        if let some p ← tryMeta (mkAppOptM cand #[some ctx.secret, retAlpha, some errVal]) then
          if ← isDefEq (← inferType p) expected then return p
      return ← mkAppOptM ``LowEqRel.throwThe_error #[some ctx.secret, retAlpha, some errVal]
  if (c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift || c == ``ExceptT.lift) && isME then
    let inner := args[args.size - 1]!
    let pi ← proveLowEq inner false { ctx with meErrTy := none }
    return ← mkAppOptM ``LowEqRelME.lift #[some ctx.secret, ctx.meErrTy, none, some inner, some pi]
  if c == ``ExceptT.map_error && isME then
    let inner := args[args.size - 2]!
    let innerErr? ← match ← classifyMonadicType (← inferType inner) with
      | some (_, true, et) => pure et
      | _ => pure none
    let pi ← proveLowEq inner true { ctx with meErrTy := innerErr? }
    return ← mkAppOptM ``LowEqRelME.map_error #[some ctx.secret, innerErr?, ctx.meErrTy, none, some args[args.size - 1]!, some inner, some pi]
  -- 4b. Conditionals
  if c == ``ite && args.size ≥ 5 then
    let condP := args[1]!; let decInst := args[2]!
    let tBr := mkAppN args[3]! args[5:]; let eBr := mkAppN args[4]! args[5:]
    let pt ← withLocalDeclD `_hcond condP fun hc => do mkLambdaFVars #[hc] (← proveLowEq tBr isME ctx)
    let pe ← withLocalDeclD `_hcond (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveLowEq eBr isME ctx)
    if args.size == 5 then
      let mTy := args[0]!.consumeMData.headBeta
      let mFn := mTy.getAppFn
      let mTyArgs := mTy.getAppArgs
      if isME then
        if let some errTy := ctx.meErrTy then
          if mFn.isConstOf ``LeanRV64D.SailME && mTyArgs.size == 2 then
            return mkAppN (mkConst ``LowEqRelME.ite_ctx) #[ctx.secret, errTy, mTyArgs[1]!, condP, decInst, tBr, eBr, pt, pe]
        return ← mkAppOptM ``LowEqRelME.ite_ctx #[some ctx.secret, ctx.meErrTy, none, some condP, some decInst, some tBr, some eBr, some pt, some pe]
      else
        if mFn.isConstOf ``LeanRV64D.SailM && mTyArgs.size == 1 then
          return mkAppN (mkConst ``LowEqRel.ite_ctx) #[ctx.secret, mTyArgs[0]!, condP, decInst, tBr, eBr, pt, pe]
        return ← mkAppOptM ``LowEqRel.ite_ctx #[some ctx.secret, none, some condP, some decInst, some tBr, some eBr, some pt, some pe]
    else
      return ← mkAppM (relName isME "ite_ctx") #[pt, pe]
  if c == ``dite && args.size ≥ 5 then
    let condP := args[1]!; let decInst := args[2]!
    let tFn := args[3]!; let eFn := args[4]!; let extra := args[5:]
    let pt ← withLocalDeclD `_hcond condP fun hc => do
      mkLambdaFVars #[hc] (← proveLowEq (mkAppN (mkApp tFn hc).headBeta extra) isME ctx)
    let pe ← withLocalDeclD `_hcond (mkNot condP) fun hc => do
      mkLambdaFVars #[hc] (← proveLowEq (mkAppN (mkApp eFn hc).headBeta extra) isME ctx)
    if args.size == 5 then
      let mTy := args[0]!.consumeMData.headBeta
      let mFn := mTy.getAppFn
      let mTyArgs := mTy.getAppArgs
      if isME then
        if let some errTy := ctx.meErrTy then
          if mFn.isConstOf ``LeanRV64D.SailME && mTyArgs.size == 2 then
            return mkAppN (mkConst ``LowEqRelME.dite) #[ctx.secret, errTy, mTyArgs[1]!, condP, decInst, tFn, eFn, pt, pe]
        return ← mkAppOptM ``LowEqRelME.dite #[some ctx.secret, ctx.meErrTy, none, some condP, some decInst, some tFn, some eFn, some pt, some pe]
      else
        if mFn.isConstOf ``LeanRV64D.SailM && mTyArgs.size == 1 then
          return mkAppN (mkConst ``LowEqRel.dite) #[ctx.secret, mTyArgs[0]!, condP, decInst, tFn, eFn, pt, pe]
        return ← mkAppOptM ``LowEqRel.dite #[some ctx.secret, none, some condP, some decInst, some tFn, some eFn, some pt, some pe]
    else
      return ← mkAppM (relName isME "dite") #[pt, pe]
  if c == ``cond && args.size ≥ 4 then
    let bExpr := args[1]!; let tBr := mkAppN args[2]! args[4:]; let eBr := mkAppN args[3]! args[4:]
    let pt ← withLocalDeclD `_hcond (← mkEq bExpr (mkConst ``Bool.true)) fun hc => do
      mkLambdaFVars #[hc] (← proveLowEq tBr isME ctx)
    let pe ← withLocalDeclD `_hcond (← mkEq bExpr (mkConst ``Bool.false)) fun hc => do
      mkLambdaFVars #[hc] (← proveLowEq eBr isME ctx)
    if args.size == 4 then
      return ← if isME then mkAppOptM ``LowEqRelME.cond_ctx #[some ctx.secret, ctx.meErrTy, none, some bExpr, some tBr, some eBr, some pt, some pe]
               else mkAppOptM ``LowEqRel.cond_ctx #[some ctx.secret, none, some bExpr, some tBr, some eBr, some pt, some pe]
    else
      return ← mkAppM (relName isME "cond_ctx") #[pt, pe]
  -- 4c. Bounded IntRange loops
  if c == ``ForIn.forIn && args.size ≥ 7 then
    let col := args[4]!; let init := args[5]!; let bodyFn := args[6]!
    if (← inferType col).consumeMData.isConstOf ``_root_.IntRange then
      let pb ← forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
        let prf ← proveLowEq (mkAppN bodyFn xs[:2]).headBeta isME ctx
        mkLambdaFVars xs[:2] prf
      return ← if isME then mkAppOptM ``LowEqRelME.forIn_intRange #[some ctx.secret, ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
               else mkAppOptM ``LowEqRel.forIn_intRange #[some ctx.secret, none, some col, some init, some bodyFn, some pb]
  if c == ``ForIn'.forIn' && args.size ≥ 8 then
    let col := args[5]!; let init := args[6]!; let bodyFn := args[7]!
    if (← inferType col).consumeMData.isConstOf ``_root_.IntRange then
      let pb ← forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
        let prf ← proveLowEq (mkAppN bodyFn xs[:3]).headBeta isME ctx
        mkLambdaFVars xs[:3] prf
      return ← if isME then mkAppOptM ``LowEqRelME.forIn'_intRange #[some ctx.secret, ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
               else mkAppOptM ``LowEqRel.forIn'_intRange #[some ctx.secret, none, some col, some init, some bodyFn, some pb]
  -- 4d0. `internal_error`
  if c == ``LeanRV64D.Functions.internal_error then
    if isME then
      let kA := args[0]!.consumeMData.headBeta
      let retAlpha := if kA.getAppFn.isConstOf ``Except && kA.getAppArgs.size == 2 then some kA.getAppArgs[1]! else none
      return ← mkAppOptM ``LowEqRelME.internal_error #[some ctx.secret, ctx.meErrTy, retAlpha, some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
    else
      return ← mkAppOptM ``LowEqRel.internal_error #[some ctx.secret, some args[0]!, some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
  -- 4d. Primitive Sail operations (`!isME`)
  if !isME then
    if c == ``LeanRV64D.readReg || c == ``PreSail.readReg then
      return ← mkAppOptM ``LowEqRel.readReg #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.writeReg || c == ``PreSail.writeReg then
      return ← mkAppOptM ``LowEqRel.writeReg #[some ctx.secret, some ctx.htag, some args[args.size - 2]!, some args[args.size - 1]!]
    if c == ``LeanRV64D.sail_assert || c == ``PreSail.sail_assert || c == ``PreSail.assert then
      return ← mkAppOptM ``LowEqRel.sail_assert #[some ctx.secret, some args[args.size - 2]!, some args[args.size - 1]!]
    if c == ``LeanRV64D.sailThrow || c == ``PreSail.sailThrow then
      let a ← whnfR (← inferType e)
      let retAlpha := if h : a.getAppArgs.size > 0 then some a.getAppArgs[a.getAppArgs.size - 1] else none
      return ← mkAppOptM ``LowEqRel.sailThrow #[some ctx.secret, retAlpha, some args[args.size - 1]!]
    if c == ``LeanRV64D.Functions.wX then
      return ← mkAppOptM ``LowEqRel.wX #[some ctx.secret, some ctx.htag, some args[0]!, some args[1]!]
    if c == ``LeanRV64D.Functions.wX_bits then
      return ← mkAppOptM ``LowEqRel.wX_bits #[some ctx.secret, some ctx.htag, some args[0]!, some args[1]!]
    if c == ``LeanRV64D.Functions.set_next_pc then
      return ← mkAppOptM ``LowEqRel.set_next_pc #[some ctx.secret, some ctx.htag, some args[0]!]
    if c == ``LeanRV64D.Functions.write_ram then
      return ← mkAppOptM ``LowEqRel.write_ram #[some ctx.secret, some ctx.htag, some ctx.heni, some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!]
    if c == ``LeanRV64D.Functions.__WriteRAM_Meta then
      return ← mkAppOptM ``LowEqRel.writeRAM_meta #[some ctx.secret, some ctx.heni, some args[0]!, some args[1]!, some args[2]!]
    if c == ``_root_.write_tag_bool then
      return ← mkAppM ``ExternNonInterf.write_tag_bool_ni #[ctx.heni, args[0]!, args[1]!]
    if c == ``_root_.load_reservation then
      return ← mkAppM ``LowEqRel.load_reservation #[ctx.heni, args[args.size - 1]!]
    if c == ``_root_.cancel_reservation then
      return ← mkAppM ``LowEqRel.cancel_reservation #[ctx.heni, args[0]!]
    if c == ``_root_.plat_term_write then
      return ← mkAppM ``LowEqRel.plat_term_write #[ctx.heni, args[args.size - 1]!]
    if c == ``_root_.get_16_random_bits then
      return ← mkAppM ``LowEqRel.get_16_random_bits #[ctx.heni, args[0]!]
    if c == ``PreSail.choose then
      return ← mkAppOptM ``LowEqRel.choose #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_unit || c == ``PreSail.undefined_unit then
      return ← mkAppOptM ``LowEqRel.undefined_unit #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bit || c == ``PreSail.undefined_bit then
      return ← mkAppOptM ``LowEqRel.undefined_bit #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bool || c == ``PreSail.undefined_bool then
      return ← mkAppOptM ``LowEqRel.undefined_bool #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_int || c == ``PreSail.undefined_int then
      return ← mkAppOptM ``LowEqRel.undefined_int #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_nat || c == ``PreSail.undefined_nat then
      return ← mkAppOptM ``LowEqRel.undefined_nat #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_string || c == ``PreSail.undefined_string then
      return ← mkAppOptM ``LowEqRel.undefined_string #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bitvector || c == ``PreSail.undefined_bitvector then
      return ← mkAppOptM ``LowEqRel.undefined_bitvector #[some ctx.secret, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_range || c == ``PreSail.undefined_range then
      return ← mkAppOptM ``LowEqRel.undefined_range #[some ctx.secret, some args[args.size - 2]!, some args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_vector || c == ``PreSail.undefined_vector then
      return ← mkAppOptM ``LowEqRel.undefined_vector #[some ctx.secret, none, some args[args.size - 2]!, some args[args.size - 1]!]
    if c == ``LeanRV64D.internal_pick || c == ``PreSail.internal_pick then
      return ← mkAppOptM ``LowEqRel.internal_pick #[some ctx.secret, none, some args[args.size - 1]!]
    if c == ``PreSail.sail_barrier || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_barrier then
      return ← mkAppOptM ``LowEqRel.sail_barrier #[some ctx.secret, none, some args[args.size - 1]!]
    if c == ``PreSail.sail_cache_op || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_cache_op then
      return ← mkAppOptM ``LowEqRel.sail_cache_op #[some ctx.secret, none, some args[args.size - 1]!]
    if c == ``PreSail.sail_tlbi || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_tlbi then
      return ← mkAppOptM ``LowEqRel.sail_tlbi #[some ctx.secret, none, some args[args.size - 1]!]
    if c == ``PreSail.readRegRef then
      return ← mkAppOptM ``LowEqRel.readRegRef #[some ctx.secret, none, some args[args.size - 1]!]
    if c == ``PreSail.reg_deref then
      return ← mkAppOptM ``LowEqRel.reg_deref #[some ctx.secret, none, some args[args.size - 1]!]
    if c == ``PreSail.get_cycle_count then
      return ← mkAppOptM ``LowEqRel.get_cycle_count #[some ctx.secret, some args[args.size - 1]!]
  -- 4e. Fail-closed blacklist check
  if lowEqForbiddenFns.contains c then
    throwError "loweq_auto: REFUSED forbidden RAM-read/translate function `{c}`"
  -- 4f. Rule cache lookup (built-ins first, then persistent cache)
  if let some thmName := builtinLowEqRules[c]? then
    if let some prf ← tryApplyRule thmName e isME ctx then
      return prf
  let env ← getEnv
  if let some thmName := (lowEqExt.getState env)[c]? then
    if let some prf ← tryApplyRule thmName e isME ctx then
      return prf
  -- 4g. Pattern-match unfolding
  if let some e' ← tryUnfoldMatcher c fn args then
    let prf ← proveLowEq e' isME ctx
    let expected ← mkGoal ctx.secret e isME
    return mkApp2 (mkConst ``id [Level.zero]) expected prf
  let mkG (target : Expr) (targetME : Bool) : MetaM Expr := mkGoal ctx.secret target targetME
  let proveBr (body : Expr) (bodyME : Bool) (lp : LocalMonadicProofs) : MetaM Expr :=
    proveLowEq body bodyME { ctx with localProofs := lp }
  let proveEx (extBody : Expr) (extME : Bool) (errTy : Option Expr) : MetaM Expr :=
    proveLowEq extBody extME { ctx with meErrTy := errTy }
  -- 4h0. Equality transport
  if (c == ``Eq.rec || c == ``Eq.ndrec || c == ``Eq.ndrec_symm) && args.size ≥ 6 then
    return ← mkEqRecProof c fn.constLevels! args isME ctx.localProofs mkG proveBr proveEx
  -- 4h0b. Option.casesOn fast path
  if c == ``Option.casesOn && args.size == 5 && !isME then
    if let .lam _ _ mBody _ := args[1]! then
      if !mBody.hasLooseBVars && mBody.getAppFn.isConstOf ``LeanRV64D.SailM then
        let dom := args[0]!; let optExpr := args[2]!; let noneBr := args[3]!; let someFn := args[4]!
        let hn ← proveLowEq noneBr false ctx
        let hs ← withLocalDeclD `a dom fun a => do
          mkLambdaFVars #[a] (← proveLowEq (mkApp someFn a).headBeta false ctx)
        return ← mkAppOptM ``LowEqRel.option_casesOn #[some ctx.secret, some dom, none, some optExpr, some noneBr, some someFn, some hn, some hs]
  -- 4h1. T.casesOn
  if isCasesOnRecursor env c then
    if let some (.inductInfo indVal) := env.find? c.getPrefix then
      if args.size ≥ indVal.numParams + 1 + indVal.numIndices + 1 + indVal.numCtors then
        return ← mkCasesOnProof "loweq_auto" c fn.constLevels! indVal args isME ctx.localProofs mkG proveBr proveEx
  -- 4h2. T.rec
  if let some (.recInfo recVal) := env.find? c then
    if recVal.numMotives == 1 && !recVal.k then
      if args.size ≥ recVal.numParams + 1 + recVal.numMinors + recVal.numIndices + 1 then
        return ← mkRecProof "loweq_auto" c fn.constLevels! recVal args isME ctx.localProofs mkG proveBr proveEx
  -- 4i. Bottom-up auto-caching of Sail helper functions
  if let some (.defnInfo dinfo) := env.find? c then
    if ctx.autoCache && c.getPrefix == `LeanRV64D.Functions && !c.isInternal && !ctx.inProgress.contains c then
      let alreadyFailed ← match ctx.failedCache with
        | some ref => pure ((← ref.get).contains c)
        | none => pure false
      if !alreadyFailed && !(lowEqExt.getState env).contains c then
        let cached? ← tryMeta <| withLCtx {} {} do
          let secTy ← mkArrow (← mkAppM ``BitVec #[mkNatLit 64]) (mkSort Level.zero)
          withLocalDeclD `SecretPAddr secTy fun secret' => do
          let eniTy' ← mkAppM ``ExternNonInterf #[secret']
          withLocalDeclD `htag (mkConst ``TagRamContract) fun htag' =>
          withLocalDeclD `heni eniTy' fun heni' =>
          forallTelescope dinfo.type fun xs retTy => do
            let some (0, hIsME, hErrTy) ← classifyMonadicType retTy | throwError "not monadic"
            let appExpr := mkAppN (mkConst c (dinfo.levelParams.map Level.param)) xs
            let goalTy ← mkGoal secret' appExpr hIsME
            let some unfolded ← unfoldDefinition? appExpr | throwError "cannot unfold"
            let hCtx : Ctx := {
              secret := secret', htag := htag', heni := heni',
              meErrTy := hErrTy, autoCache := true,
              failedCache := ctx.failedCache, inProgress := ctx.inProgress.insert c
            }
            let prf ← proveLowEq unfolded hIsME hCtx
            let allBinds := #[secret', htag', heni'] ++ xs
            return (← mkForallFVars allBinds goalTy, ← mkLambdaFVars allBinds prf)
        match cached? with
        | some (fullTy, fullVal) =>
          let thmName := (`CheriProofs).str ("loweq_auto_" ++ c.getString!)
          if !(← getEnv).contains thmName then
            addDecl <| Declaration.thmDecl {
              name := thmName
              levelParams := dinfo.levelParams
              type := fullTy
              value := fullVal
            }
          modifyEnv fun env => lowEqExt.addEntry env (c, thmName)
          if let some prf ← tryApplyRule thmName e isME ctx then
            return prf
        | none =>
          if let some ref := ctx.failedCache then
            ref.modify (·.insert c)
    if let some e' ← unfoldDefinition? e then
      if e' != e then
        return ← proveLowEq e' isME { ctx with inProgress := ctx.inProgress.insert c }
  throwError "loweq_auto: cannot prove `LowEqRel` for `{c}` in:\n  {e}"

private def findCtxHyps (secret : Expr) : MetaM (Expr × Expr) := do
  let mut htag? : Option Expr := none
  let mut heni? : Option Expr := none
  let eniTy ← mkAppM ``ExternNonInterf #[secret]
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      if htag?.isNone && (← isDefEq ldecl.type (mkConst ``TagRamContract)) then
        htag? := some ldecl.toExpr
      if heni?.isNone && (← isDefEq ldecl.type eniTy) then
        heni? := some ldecl.toExpr
  let some htag := htag? | throwError "loweq_auto: missing `TagRamContract` hypothesis"
  let some heni := heni? | throwError "loweq_auto: missing `ExternNonInterf` hypothesis"
  return (htag, heni)

elab "loweq_auto" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let fn := target.getAppFn; let args := target.getAppArgs
    let (secret, mExpr, isME, meErrTy) ←
      if fn.isConstOf ``LowEqRel && args.size ≥ 3 then
        pure (args[0]!, args[2]!, false, none)
      else if fn.isConstOf ``LowEqRelME && args.size ≥ 4 then
        pure (args[0]!, args[3]!, true, some args[1]!)
      else
        throwError "loweq_auto: expected `LowEqRel` or `LowEqRelME` goal, got:\n  {target}"
    let (htag, heni) ← findCtxHyps secret
    let prf ← proveLowEq mExpr isME { secret, htag, heni, meErrTy }
    goal.assign prf

/-- `derive_loweq f₁ f₂ ...` proves and caches `LowEqRel` / `LowEqRelME` for each named Sail function. -/
elab "derive_loweq " ids:ident+ : command => do
  let failedRef ← IO.mkRef (∅ : Std.HashSet Name)
  for id in ids do
    liftTermElabM do
      let fnName ← realizeGlobalConstNoOverload id
      let info ← getConstInfo fnName
      let thmName := (`CheriProofs).str ("loweq_" ++ fnName.getString!)
      if (← getEnv).contains thmName then
        modifyEnv fun env => lowEqExt.addEntry env (fnName, thmName)
        return
      let (thmType, thmVal) ← do
        let secTy ← mkArrow (← mkAppM ``BitVec #[mkNatLit 64]) (mkSort Level.zero)
        withLocalDeclD `SecretPAddr secTy fun secret => do
        let eniTy ← mkAppM ``ExternNonInterf #[secret]
        withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
        withLocalDeclD `heni eniTy fun heni =>
        forallTelescope info.type fun xs retTy => do
          let some (0, isME, meErrTy) ← classifyMonadicType retTy
            | throwError "derive_loweq: `{fnName}` does not return `SailM` or `SailME`"
          let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
          let goalTy ← mkGoal secret appExpr isME
          let some unfolded ← unfoldDefinition? appExpr
            | throwError "derive_loweq: cannot unfold `{fnName}`"
          let prf ← proveLowEq unfolded isME {
            secret, htag, heni, meErrTy, autoCache := true, failedCache := some failedRef
          }
          let allBinds := #[secret, htag, heni] ++ xs
          return (← mkForallFVars allBinds goalTy, ← mkLambdaFVars allBinds prf)
      addDecl <| Declaration.thmDecl {
        name := thmName
        levelParams := info.levelParams
        type := thmType
        value := thmVal
      }
      modifyEnv fun env => lowEqExt.addEntry env (fnName, thmName)

/-- Fast syntactic BFS over `LeanRV64D.Functions.*` definitions to check whether
    `root` transitively references any `lowEqForbiddenFns` entry without crossing
    already-proved built-in or cached `LowEqRel` rules. -/
private def usesForbiddenTransitive (env : Environment) (root : Name) : Bool := Id.run do
  let cached := lowEqExt.getState env
  let mut visited : Std.HashSet Name := {}
  let mut worklist : Array Name := #[root]
  while !worklist.isEmpty do
    let cur := worklist.back!
    worklist := worklist.pop
    if lowEqForbiddenFns.contains cur then
      return true
    if visited.contains cur || builtinLowEqRules.contains cur || cached.contains cur then
      continue
    visited := visited.insert cur
    if cur.getPrefix != `LeanRV64D.Functions && cur != root then
      continue
    if let some info := env.find? cur then
      if let some val := info.value? then
        for c in val.getUsedConstants do
          if lowEqForbiddenFns.contains c then
            return true
          if !visited.contains c && c.getPrefix == `LeanRV64D.Functions then
            worklist := worklist.push c
  return false

/-- Prove and cache `LowEqRel` for every `execute_*` helper in `LeanRV64D.Functions.execute`
    that does not read RAM or call `translateAddr`. -/
elab "derive_loweq_execute" : command => do
  let failedRef ← IO.mkRef (∅ : Std.HashSet Name)
  let execInfo ← getConstInfo ``LeanRV64D.Functions.execute
  let some execVal := execInfo.value? | throwError "derive_loweq_execute: execute has no body"
  let mut execFns : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for c in execVal.getUsedConstants do
    if c.getPrefix == `LeanRV64D.Functions && c.getString!.startsWith "execute_" && !seen.contains c then
      seen := seen.insert c
      execFns := execFns.push c
  let mut provedCount := 0
  let mut skipped : Array (Name × String) := #[]
  for fnName in execFns do
    if lowEqForbiddenFns.contains fnName then
      skipped := skipped.push (fnName, "forbidden")
      continue
    if usesForbiddenTransitive (← getEnv) fnName then
      skipped := skipped.push (fnName, "transitively calls forbidden RAM-read/translate")
      continue
    if (lowEqExt.getState (← getEnv)).contains fnName then
      continue
    let ok ← liftTermElabM do
      try
        let info ← getConstInfo fnName
        let thmName := (`CheriProofs).str ("loweq_" ++ fnName.getString!)
        if (← getEnv).contains thmName then
          modifyEnv fun env => lowEqExt.addEntry env (fnName, thmName)
          return Except.ok ()
        let (thmType, thmVal) ← do
          let secTy ← mkArrow (← mkAppM ``BitVec #[mkNatLit 64]) (mkSort Level.zero)
          withLocalDeclD `SecretPAddr secTy fun secret => do
          let eniTy ← mkAppM ``ExternNonInterf #[secret]
          withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
          withLocalDeclD `heni eniTy fun heni =>
          forallTelescope info.type fun xs retTy => do
            let some (0, isME, meErrTy) ← classifyMonadicType retTy | throwError "not monadic"
            let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
            let goalTy ← mkGoal secret appExpr isME
            let some unfolded ← unfoldDefinition? appExpr | throwError "cannot unfold"
            let prf ← proveLowEq unfolded isME {
              secret, htag, heni, meErrTy, autoCache := true, failedCache := some failedRef
            }
            let allBinds := #[secret, htag, heni] ++ xs
            return (← mkForallFVars allBinds goalTy, ← mkLambdaFVars allBinds prf)
        addDecl <| Declaration.thmDecl {
          name := thmName
          levelParams := info.levelParams
          type := thmType
          value := thmVal
        }
        modifyEnv fun env => lowEqExt.addEntry env (fnName, thmName)
        return Except.ok ()
      catch e =>
        return Except.error (← e.toMessageData.toString)
    match ok with
    | .ok () => provedCount := provedCount + 1
    | .error msg => skipped := skipped.push (fnName, msg)
  if ← isTracingEnabledFor `CheriProofs.LowEqAuto then
    let mut lines := s!"derive_loweq_execute: proved {provedCount}/{execFns.size}, skipped {skipped.size}:\n"
    for (n, m) in skipped do
      lines := lines ++ s!"  SKIP {n}: {(m.splitOn "\n").headD m}\n"
    logInfo lines

initialize registerTraceClass `CheriProofs.LowEqAuto

end LowEqAuto

end CheriProofs
