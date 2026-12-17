/-
  CheriProofs.Basic
  =================
  Foundational definitions and Hoare-triple combinators for reasoning about
  the Sail-generated RV64D CHERI-Alliance RISC-V model (`LeanRV64D`).

  How to read this file (for Lean novices):
  - Sail translates every stateful RISC-V operation into a value of type `SailM α`,
    which is a function taking a machine `State` and returning either:
      • `EStateM.Result.ok a s'`   (normal return value `a : α` and updated state `s'`)
      • `EStateM.Result.error e s'` (exception / failed assertion)
  - A Hoare triple `PreservesInv I m Q` says:
      "If the machine starts in a state satisfying invariant `I`, and `m` finishes
       normally with result `a` and new state `s'`, then `s'` STILL satisfies `I`
       and the return value `a` satisfies `Q a`."
  - `PreservesRegs m Q` is an even stronger judgment for read-only helpers:
      "Running `m` does not modify ANY CPU register (`s'.regs = s.regs`)."
    Any `PreservesRegs` proof automatically lifts to `PreservesInv I` for ANY
    register-only invariant `I`!
-/

import LeanRV64D.CheriCapCommon
import LeanRV64D.CheriRegs
import LeanRV64D.CheriMem

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Machine State & Capability Well-Formedness -/

/-- The sequential machine state used by Sail's `SailM` monad. -/
abbrev State := SequentialState RegisterType trivialChoiceSource

/-- A capability is **well-formed** if, whenever its tag bit is `true`, it is not
    malformed according to Sail's `capIsMalformed` predicate (which checks that
    reserved bits are zero, architectural permissions are valid, and bounds encoding
    is valid). Untagged capabilities carry no authority and are always well-formed. -/
def capWellFormed (c : Capability) : Prop :=
  c.tag = true → capIsMalformed c = false

/-- Equivalent phrasing: it is impossible for a capability to be both tagged and malformed. -/
theorem capWellFormed_iff_not_tagged_and_malformed (c : Capability) :
    capWellFormed c ↔ ¬(c.tag = true ∧ capIsMalformed c = true) := by
  unfold capWellFormed
  cases h : capIsMalformed c <;> simp

/-- Unpacking `capWellFormed`: a tagged well-formed capability has zero reserved bits,
    valid permissions, and valid bounds. -/
theorem capWellFormed_parts {c : Capability} (hwf : capWellFormed c) (htag : c.tag = true) :
    capReservedValid c = true ∧ permsMalformed c = false ∧ boundsMalformed c = false := by
  have hm := hwf htag
  unfold capIsMalformed at hm
  simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2⟩

/-- Register-level well-formedness predicate: all 43 `Capability`-typed registers in RV64D
    must satisfy `capWellFormed`; all non-capability registers are unconstrained. -/
def RegValWellFormed : (r : Register) → RegisterType r → Prop
  | .x1, c | .x2, c | .x3, c | .x4, c | .x5, c | .x6, c | .x7, c | .x8, c
  | .x9, c | .x10, c | .x11, c | .x12, c | .x13, c | .x14, c | .x15, c | .x16, c
  | .x17, c | .x18, c | .x19, c | .x20, c | .x21, c | .x22, c | .x23, c | .x24, c
  | .x25, c | .x26, c | .x27, c | .x28, c | .x29, c | .x30, c | .x31, c
  | .PCC, c | .nextPCC, c | .ddc, c
  | .mtvec_y, c | .stvec_y, c | .mepc_y, c | .sepc_y, c
  | .mscratch_y, c | .sscratch_y, c
  | .mtidc, c | .stidc, c | .utidc, c => capWellFormed c
  | _, _ => True

/-- Every stored architectural register satisfies `RegValWellFormed`. -/
def StateWellFormed (s : State) : Prop :=
  ∀ (r : Register) (v : RegisterType r), s.regs.get? r = some v → RegValWellFormed r v

/-! ### 2. Generic Hoare-Triple Judgments (`PreservesInv` and `PreservesRegs`) -/

/-- Generic invariant-preservation Hoare triple `{ I } m { I ∧ Q }`.
    We reuse this single combinator library for:
    1. `StateWellFormed` (no tagged malformed/reserved capabilities),
    2. `StateBoundedBy Auth` (reachable capability monotonicity), and
    3. `PrivCsrsEq s0` (system register isolation). -/
def PreservesInv (I : State → Prop) {α : Type} (m : SailM α) (Q : α → Prop := fun _ => True) : Prop :=
  ∀ s a s', I s → m.run s = EStateM.Result.ok a s' → I s' ∧ Q a

/-- Shorthand for preserving `StateWellFormed`. -/
abbrev PreservesWF {α : Type} (m : SailM α) (Q : α → Prop := fun _ => True) : Prop :=
  PreservesInv StateWellFormed m Q

/-- Stronger judgment for computations that never modify any CPU register (`s'.regs = s.regs`). -/
def PreservesRegs {α : Type} (m : SailM α) (Q : α → Prop := fun _ => True) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' → s'.regs = s.regs ∧ Q a

/-- A state predicate depends only on CPU registers if equal `regs` implies equal truth. -/
def RegOnlyInv (I : State → Prop) : Prop :=
  ∀ s1 s2, s1.regs = s2.regs → I s1 → I s2

theorem regOnly_stateWellFormed : RegOnlyInv StateWellFormed := by
  intro s1 s2 hregs h1 r v hget
  rw [← hregs] at hget
  exact h1 r v hget

/-- Any register-preserving computation automatically preserves every register-only invariant `I`. -/
theorem PreservesRegs.toPreservesInv {I : State → Prop} (hI : RegOnlyInv I)
    {α : Type} {m : SailM α} {Q : α → Prop} (h : PreservesRegs m Q) :
    PreservesInv I m Q := by
  intro s a s' hs hrun
  obtain ⟨hregs, hq⟩ := h s a s' hrun
  exact ⟨hI s s' hregs.symm hs, hq⟩

theorem PreservesRegs.toPreservesWF {α : Type} {m : SailM α} {Q : α → Prop}
    (h : PreservesRegs m Q) : PreservesWF m Q :=
  h.toPreservesInv regOnly_stateWellFormed

/-! ### 3. Combinators for `PreservesInv` and `PreservesRegs` -/

theorem PreservesInv.pure {I : State → Prop} {α : Type} {a : α} {Q : α → Prop}
    (ha : Q a) : PreservesInv I (Pure.pure a : SailM α) Q := by
  intro s a' s' hs hrun
  simp only [Pure.pure, EStateM.run, EStateM.pure] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨hs, ha⟩

theorem PreservesRegs.pure {α : Type} {a : α} {Q : α → Prop}
    (ha : Q a) : PreservesRegs (Pure.pure a : SailM α) Q := by
  intro s a' s' hrun
  simp only [Pure.pure, EStateM.run, EStateM.pure] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨rfl, ha⟩

theorem PreservesInv.bind {I : State → Prop} {α β : Type} {m : SailM α} {f : α → SailM β}
    {P : α → Prop} {Q : β → Prop}
    (hm : PreservesInv I m P) (hf : ∀ a, P a → PreservesInv I (f a) Q) :
    PreservesInv I (m >>= f) Q := by
  intro s b s'' hs hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases h1 : m s with
  | error e s1 => rw [h1] at hrun; cases hrun
  | ok a s1 =>
    rw [h1] at hrun
    obtain ⟨hs1, hpa⟩ := hm s a s1 hs h1
    exact hf a hpa s1 b s'' hs1 hrun

theorem PreservesRegs.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    {P : α → Prop} {Q : β → Prop}
    (hm : PreservesRegs m P) (hf : ∀ a, P a → PreservesRegs (f a) Q) :
    PreservesRegs (m >>= f) Q := by
  intro s b s'' hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases h1 : m s with
  | error e s1 => rw [h1] at hrun; cases hrun
  | ok a s1 =>
    rw [h1] at hrun
    obtain ⟨hregs1, hpa⟩ := hm s a s1 h1
    obtain ⟨hregs2, hqb⟩ := hf a hpa s1 b s'' hrun
    exact ⟨hregs2.trans hregs1, hqb⟩

theorem PreservesInv.weaken {I : State → Prop} {α : Type} {m : SailM α} {P Q : α → Prop}
    (hm : PreservesInv I m P) (himp : ∀ a, P a → Q a) : PreservesInv I m Q := by
  intro s a s' hs hrun
  obtain ⟨hs', hp⟩ := hm s a s' hs hrun
  exact ⟨hs', himp a hp⟩

theorem PreservesRegs.weaken {α : Type} {m : SailM α} {P Q : α → Prop}
    (hm : PreservesRegs m P) (himp : ∀ a, P a → Q a) : PreservesRegs m Q := by
  intro s a s' hrun
  obtain ⟨hregs, hp⟩ := hm s a s' hrun
  exact ⟨hregs, himp a hp⟩

theorem PreservesInv.ite {I : State → Prop} {α : Type} {c : Prop} [Decidable c]
    {m1 m2 : SailM α} {Q : α → Prop}
    (h1 : c → PreservesInv I m1 Q) (h2 : ¬c → PreservesInv I m2 Q) :
    PreservesInv I (if c then m1 else m2) Q := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem PreservesRegs.ite {α : Type} {c : Prop} [Decidable c]
    {m1 m2 : SailM α} {Q : α → Prop}
    (h1 : c → PreservesRegs m1 Q) (h2 : ¬c → PreservesRegs m2 Q) :
    PreservesRegs (if c then m1 else m2) Q := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem PreservesInv.throw {I : State → Prop} {α : Type} (e : Error exception) (Q : α → Prop) :
    PreservesInv I (MonadExcept.throw e : SailM α) Q := by
  intro s a s' _ hrun
  simp only [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hrun
  cases hrun

theorem PreservesRegs.throw {α : Type} (e : Error exception) (Q : α → Prop) :
    PreservesRegs (MonadExcept.throw e : SailM α) Q := by
  intro s a s' hrun
  simp only [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hrun
  cases hrun

theorem PreservesRegs.assert (p : Bool) (msg : String) :
    PreservesRegs (LeanRV64D.sail_assert p msg) (fun _ => p = true) := by
  intro s a s' hrun
  simp only [LeanRV64D.sail_assert, PreSail.sail_assert, EStateM.run] at hrun
  cases hp : p
  · simp [hp, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
  · simp [hp, Pure.pure, EStateM.pure] at hrun
    obtain ⟨_, rfl⟩ := hrun
    exact ⟨rfl, rfl⟩

theorem PreservesInv.assert {I : State → Prop} (hI : RegOnlyInv I) (p : Bool) (msg : String) :
    PreservesInv I (LeanRV64D.sail_assert p msg) (fun _ => p = true) :=
  (PreservesRegs.assert p msg).toPreservesInv hI

theorem PreservesWF.assert (p : Bool) (msg : String) :
    PreservesWF (LeanRV64D.sail_assert p msg) (fun _ => p = true) :=
  PreservesInv.assert regOnly_stateWellFormed p msg

theorem PreservesRegs.readReg (r : Register) :
    PreservesRegs (LeanRV64D.readReg r) (fun _ => True) := by
  intro s a s' hrun
  simp only [LeanRV64D.readReg, PreSail.readReg, EStateM.run, Bind.bind, EStateM.bind,
             get, getThe, MonadStateOf.get, EStateM.get] at hrun
  cases hget : s.regs.get? r with
  | none =>
    rw [hget] at hrun
    simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
  | some v =>
    rw [hget] at hrun
    simp [Pure.pure, EStateM.pure] at hrun
    obtain ⟨_, rfl⟩ := hrun
    exact ⟨rfl, trivial⟩

theorem PreservesWF.readReg (r : Register) :
    PreservesWF (LeanRV64D.readReg r) (RegValWellFormed r) := by
  intro s a s' hwf hrun
  simp only [LeanRV64D.readReg, PreSail.readReg, EStateM.run, Bind.bind, EStateM.bind,
             get, getThe, MonadStateOf.get, EStateM.get] at hrun
  cases hget : s.regs.get? r with
  | none =>
    rw [hget] at hrun
    simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
  | some v =>
    rw [hget] at hrun
    simp [Pure.pure, EStateM.pure] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hwf, hwf r v hget⟩

theorem PreservesWF.writeReg (r : Register) (v : RegisterType r) (hv : RegValWellFormed r v) :
    PreservesWF (LeanRV64D.writeReg r v) (fun _ => True) := by
  intro s a s' hwf hrun
  simp only [LeanRV64D.writeReg, PreSail.writeReg, EStateM.run, modify, modifyGet,
             MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hrun
  obtain ⟨_, rfl⟩ := hrun
  refine ⟨?_, trivial⟩
  intro r' v' hget
  dsimp only at hget
  rw [Std.ExtDHashMap.get?_insert] at hget
  split at hget
  · rename_i heq
    have hrr : r = r' := by simpa [beq_iff_eq] using heq
    subst hrr
    simp only [cast_eq, Option.some.injEq] at hget
    subst hget
    exact hv
  · exact hwf r' v' hget

/-- Short-circuiting monadic `&&` (`<&&>`) combinators. -/
theorem PreservesRegs.andM {m1 m2 : SailM Bool}
    (h1 : PreservesRegs m1 (fun _ => True)) (h2 : PreservesRegs m2 (fun _ => True)) :
    PreservesRegs (m1 <&&> m2) (fun _ => True) := by
  unfold _root_.andM
  refine PreservesRegs.bind h1 ?_
  intro b _
  cases b
  · exact PreservesRegs.pure trivial
  · exact h2

theorem PreservesRegs.orM {m1 m2 : SailM Bool}
    (h1 : PreservesRegs m1 (fun _ => True)) (h2 : PreservesRegs m2 (fun _ => True)) :
    PreservesRegs (m1 <||> m2) (fun _ => True) := by
  unfold _root_.orM
  refine PreservesRegs.bind h1 ?_
  intro b _
  cases b
  · exact h2
  · exact PreservesRegs.pure trivial

theorem PreservesInv.andM {I : State → Prop} {m1 m2 : SailM Bool}
    (h1 : PreservesInv I m1 (fun _ => True)) (h2 : PreservesInv I m2 (fun _ => True)) :
    PreservesInv I (m1 <&&> m2) (fun _ => True) := by
  unfold _root_.andM
  refine PreservesInv.bind h1 ?_
  intro b _
  cases b
  · exact PreservesInv.pure trivial
  · exact h2

theorem PreservesInv.orM {I : State → Prop} {m1 m2 : SailM Bool}
    (h1 : PreservesInv I m1 (fun _ => True)) (h2 : PreservesInv I m2 (fun _ => True)) :
    PreservesInv I (m1 <||> m2) (fun _ => True) := by
  unfold _root_.orM
  refine PreservesInv.bind h1 ?_
  intro b _
  cases b
  · exact h2
  · exact PreservesInv.pure trivial

/-- Postcondition-carrying `<&&>`: if `m1 <&&> m2` returns `true`, both `P1` and `P2` hold! -/
theorem PreservesInv.andM_both {I : State → Prop} {m1 m2 : SailM Bool} {P1 P2 : Prop}
    (h1 : PreservesInv I m1 (fun b => b = true → P1))
    (h2 : P1 → PreservesInv I m2 (fun b => b = true → P2)) :
    PreservesInv I (m1 <&&> m2) (fun b => b = true → P1 ∧ P2) := by
  unfold _root_.andM
  refine PreservesInv.bind h1 ?_
  intro b hb
  cases b
  · exact PreservesInv.pure (fun h => by cases h)
  · exact (h2 (hb rfl)).weaken (fun b2 hb2 h => ⟨hb rfl, hb2 h⟩)

theorem PreservesRegs.andM_both {m1 m2 : SailM Bool} {P1 P2 : Prop}
    (h1 : PreservesRegs m1 (fun b => b = true → P1))
    (h2 : P1 → PreservesRegs m2 (fun b => b = true → P2)) :
    PreservesRegs (m1 <&&> m2) (fun b => b = true → P1 ∧ P2) := by
  unfold _root_.andM
  refine PreservesRegs.bind h1 ?_
  intro b hb
  cases b
  · exact PreservesRegs.pure (fun h => by cases h)
  · exact (h2 (hb rfl)).weaken (fun b2 hb2 h => ⟨hb rfl, hb2 h⟩)

/-! ### 4. Explicit Architectural & Platform Assumptions -/

/-- Explicit assumption that platform externs (reservations, terminal I/O, RNG)
    do not mutate CPU registers. -/
structure PlatformExternsPreserveRegs : Prop where
  load_reservation_regs : ∀ addr, PreservesRegs (load_reservation addr)
  cancel_reservation_regs : PreservesRegs (cancel_reservation ())
  plat_term_write_regs : ∀ {α : Type} (x : α), PreservesRegs (plat_term_write x)
  plat_term_read_regs : PreservesRegs (plat_term_read ())
  get_16_random_bits_regs : PreservesRegs (get_16_random_bits ())

/-! ### 5. SailM Execution Helpers & `sail_step` Tactic

These tiny lemmas let instruction-level proofs step through `do`-blocks linearly
without repeating nested `cases ... | error => ... | ok => ...` boilerplate. -/

/-- Forward rewrite for `(m >>= f).run s` when `m.run s = ok a s1`. -/
theorem esm_bind_ok {α β : Type} {m : SailM α} {f : α → SailM β} {s s1 : State} {a : α}
    (h : m.run s = EStateM.Result.ok a s1) :
    (m >>= f).run s = (f a).run s1 := by
  simp only [Bind.bind, EStateM.run, EStateM.bind] at h ⊢
  rw [h]

/-- Backward elimination for `(m >>= f).run s = ok b s'`: extracts the intermediate
    value `a`, intermediate state `s1`, and both sub-executions in one step. -/
theorem bind_ok_elim {α β : Type} {m : SailM α} {f : α → SailM β} {s s' : State} {b : β}
    (h : (m >>= f).run s = EStateM.Result.ok b s') :
    ∃ a s1, m.run s = EStateM.Result.ok a s1 ∧ (f a).run s1 = EStateM.Result.ok b s' := by
  simp only [Bind.bind, EStateM.run, EStateM.bind] at h
  cases hm : m s with
  | error e s1 => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, hm, h⟩

/-- Characterization of `(pure a).run s = ok b s'`. -/
theorem pure_ok_iff {α : Type} {a b : α} {s s' : State} :
    (Pure.pure a : SailM α).run s = EStateM.Result.ok b s' ↔ a = b ∧ s = s' := by
  simp [Pure.pure, EStateM.run, EStateM.pure]

theorem andM_pure_false {m : SailM Bool} {s : State} :
    ((Pure.pure false : SailM Bool) <&&> m).run s = EStateM.Result.ok false s := rfl

theorem andM_pure_true {m : SailM Bool} {s : State} :
    ((Pure.pure true : SailM Bool) <&&> m).run s = m.run s := rfl

theorem orM_pure_true {m : SailM Bool} {s : State} :
    ((Pure.pure true : SailM Bool) <||> m).run s = EStateM.Result.ok true s := rfl

theorem orM_pure_false {m : SailM Bool} {s : State} :
    ((Pure.pure false : SailM Bool) <||> m).run s = m.run s := rfl

/-- `internal_error` always throws and can never return `EStateM.Result.ok`. -/
theorem internal_error_not_ok {α : Type} {file : String} {line : Int} {msg : String}
    {s s' : State} {a : α}
    (h : (internal_error file line msg : SailM α).run s = EStateM.Result.ok a s') : False := by
  unfold internal_error at h
  simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
        MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h

/-- `sail_assert b msg` succeeds iff `b = true` and leaves the state unchanged. -/
theorem sail_assert_ok_elim {b : Bool} {msg : String} {s s' : State} {u : Unit}
    (h : (LeanRV64D.sail_assert b msg).run s = EStateM.Result.ok u s') :
    b = true ∧ s' = s := by
  simp only [LeanRV64D.sail_assert, PreSail.sail_assert, EStateM.run] at h
  cases b
  · simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  · simp [Pure.pure, EStateM.pure] at h
    exact ⟨rfl, h.symm⟩

/-- `readReg r` succeeds iff `s.regs.get? r = some v` and leaves the state unchanged. -/
theorem readReg_ok_elim {r : Register} {s s' : State} {v : RegisterType r}
    (h : (LeanRV64D.readReg r).run s = EStateM.Result.ok v s') :
    s.regs.get? r = some v ∧ s' = s := by
  simp only [LeanRV64D.readReg, PreSail.readReg, EStateM.run, Bind.bind, EStateM.bind,
             get, getThe, MonadStateOf.get, EStateM.get] at h
  cases hget : s.regs.get? r with
  | none =>
    rw [hget] at h
    simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  | some v0 =>
    rw [hget] at h
    simp [Pure.pure, EStateM.pure] at h
    exact ⟨h.1 ▸ rfl, h.2.symm⟩

/-- If `(m1 <&&> m2).run s = ok true s'`, both `m1` and `m2` returned `true`. -/
theorem andM_ok_true {m1 m2 : SailM Bool} {s s' : State}
    (h : (m1 <&&> m2).run s = EStateM.Result.ok true s') :
    ∃ s1, m1.run s = EStateM.Result.ok true s1 ∧ m2.run s1 = EStateM.Result.ok true s' := by
  unfold _root_.andM at h
  obtain ⟨b, s1, hb, h2⟩ := bind_ok_elim h
  cases b
  · have := (pure_ok_iff.mp h2).1; cases this
  · exact ⟨s1, hb, h2⟩

/-- If `(m1 <||> m2).run s = ok true s'`, either `m1` returned `true` or `m1` returned `false`
    and `m2` returned `true`. -/
theorem orM_ok_true {m1 m2 : SailM Bool} {s s' : State}
    (h : (m1 <||> m2).run s = EStateM.Result.ok true s') :
    m1.run s = EStateM.Result.ok true s' ∨
    ∃ s1, m1.run s = EStateM.Result.ok false s1 ∧ m2.run s1 = EStateM.Result.ok true s' := by
  unfold _root_.orM at h
  obtain ⟨b, s1, hb, h2⟩ := bind_ok_elim h
  cases b
  · exact Or.inr ⟨s1, hb, h2⟩
  · have ⟨_, hs⟩ := pure_ok_iff.mp h2; exact Or.inl (hs ▸ hb)

/-- Step forward through one `>>=` in a `SailM` hypothesis `h : (m >>= f).run s = ok b s'`. -/
macro "sail_step " h:ident " => " a:rcasesPat ", " s:rcasesPat ", " ha:rcasesPat : tactic =>
  `(tactic| obtain ⟨$a, $s, $ha, $h⟩ := bind_ok_elim $h)

end CheriProofs
