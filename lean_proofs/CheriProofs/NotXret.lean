/-
  CheriProofs.NotXret
  ===================
  Zero-assumption proof that Sail's top-level executor `execute` never returns
  `Trap (_, CTL_MRET/CTL_SRET, _)`, plus the lightweight `PostSail` / `PostSailME`
  postcondition combinators reused by decoder proofs in `CtrlAndMemSafety`.
-/

import Lean
import CheriProofs.Basic
import CheriProofs.SailAuto
import LeanRV64D.RiscvInstsEnd

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Zero-Assumption Proof That `execute` Never Returns `Trap (_, CTL_MRET/CTL_SRET, _)` -/

/-- `ExecutionResult` is not a synthetic `Trap (_, CTL_MRET (), _)` or `Trap (_, CTL_SRET (), _)`.
    In Sail, `execute_MRET` and `execute_SRET` call `exception_handler` directly (gated by
    `PCC.ASR`), so those two arms in `try_step` are unreachable across all 386 instructions. -/
def NotXretResult : ExecutionResult → Prop
  | .Trap (_, .CTL_MRET (), _) => False
  | .Trap (_, .CTL_SRET (), _) => False
  | _ => True

/-- `ExecutionResult` is not any `.Trap _`. In Sail, `execute_ECALL` is the sole
    instruction that returns `.Trap _`. -/
def NotTrapResult : ExecutionResult → Prop
  | .Trap _ => False
  | _ => True

theorem NotTrapResult.toNotXret {r : ExecutionResult} (h : NotTrapResult r) : NotXretResult r := by
  cases r with
  | Trap _ => exact False.elim h
  | _ => trivial

private def NotTrapResultErr {α : Type} : Result α ExecutionResult → Prop
  | .Ok _ => True
  | .Err r => NotTrapResult r

private def NotTrapResultOpt : Option ExecutionResult → Prop
  | none => True
  | some r => NotTrapResult r

/-- Pure result postcondition for a `SailM` computation whenever it returns `.ok a`. -/
def PostSail {α : Type} (P : α → Prop) (m : SailM α) : Prop :=
  ∀ s a s', m.run s = .ok a s' → P a

/-- Pure result/early-return postcondition for a `SailME` computation (`Q` on `.inr` errors, `P` on `.ok`). -/
def PostSailME {ε α : Type} (Q : ε → Prop) (P : α → Prop) (m : SailME ε α) : Prop :=
  ∀ s r s', (ExceptT.run m).run s = .ok r s' →
    match r with
    | .ok a => P a
    | .error (.inl _) => True
    | .error (.inr e) => Q e

private theorem PostSail.triv {α : Type} (m : SailM α) : PostSail (fun _ => True) m :=
  fun _ _ _ _ => trivial

theorem PostSail.pure {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    PostSail P (Pure.pure a : SailM α) :=
  fun _ _ _ h => (pure_ok_iff.mp h).1 ▸ ha

theorem PostSail.bind {α β : Type} {P : β → Prop} (m : SailM α) {f : α → SailM β}
    (hf : ∀ a, PostSail P (f a)) : PostSail P (m >>= f) :=
  fun _s b s' h => let ⟨a, s1, _, h2⟩ := bind_ok_elim h; hf a s1 b s' h2

theorem PostSail.bind_spec {α β : Type} {Pa : α → Prop} {Pb : β → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : PostSail Pa m) (hf : ∀ a, Pa a → PostSail Pb (f a)) :
    PostSail Pb (m >>= f) :=
  fun s b s' h => let ⟨a, s1, h1, h2⟩ := bind_ok_elim h; hf a (hm s a s1 h1) s1 b s' h2

theorem PostSail.seqRight {α β : Type} {P : β → Prop} (m1 : SailM α) {m2 : SailM β}
    (h2 : PostSail P m2) : PostSail P (m1 *> m2) :=
  PostSail.bind m1 fun _ => h2

theorem PostSail.map {α β : Type} {P : β → Prop} (f : α → β) (m : SailM α)
    (hf : ∀ a, P (f a)) : PostSail P (f <$> m) :=
  fun s b s' h => by
    change (EStateM.bind m (fun a => EStateM.pure (f a))).run s = .ok b s' at h
    let ⟨a, _, _, h2⟩ := bind_ok_elim h
    exact (pure_ok_iff.mp h2).1 ▸ hf a

theorem PostSail.ite_ctx {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → PostSail P t) (he : ¬ c → PostSail P e) : PostSail P (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht hc
  · exact he hc

theorem PostSail.dite {α : Type} {P : α → Prop} {c : Prop} [Decidable c]
    {t : c → SailM α} {e : ¬ c → SailM α}
    (ht : ∀ h, PostSail P (t h)) (he : ∀ h, PostSail P (e h)) :
    PostSail P (if h : c then t h else e h) := by
  by_cases hc : c <;> simp only [hc, ↓reduceDIte]
  · exact ht hc
  · exact he hc

theorem PostSail.cond_ctx {α : Type} {P : α → Prop} {b : Bool} {t e : SailM α}
    (ht : b = true → PostSail P t) (he : b = false → PostSail P e) :
    PostSail P (cond b t e) := by
  cases b
  · exact he rfl
  · exact ht rfl

theorem PostSail.option_casesOn {α β : Type} {P : β → Prop}
    (o : Option α) (n : SailM β) (s : α → SailM β)
    (hn : PostSail P n) (hs : ∀ a, PostSail P (s a)) :
    PostSail P (Option.casesOn (motive := fun _ => SailM β) o n s) := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem PostSail.option_casesOn_spec {α β : Type} {Q : Option α → Prop} {P : β → Prop}
    (o : Option α) (n : SailM β) (s : α → SailM β)
    (ho : Q o) (hn : PostSail P n) (hs : ∀ a, Q (some a) → PostSail P (s a)) :
    PostSail P (Option.casesOn (motive := fun _ => SailM β) o n s) := by
  cases o with
  | none => exact hn
  | some a => exact hs a ho

theorem PostSail.internal_error {α : Type} {P : α → Prop} (f : String) (l : Int) (msg : String) :
    PostSail P (LeanRV64D.Functions.internal_error f l msg : SailM α) :=
  fun _ _ _ h => False.elim (internal_error_not_ok h)

theorem PostSail.sailThrow {α : Type} {P : α → Prop} (e : exception) :
    PostSail P (LeanRV64D.sailThrow e : SailM α) :=
  fun _ _ _ h => by simp [LeanRV64D.sailThrow, PreSail.sailThrow, EStateM.run, EStateM.throw] at h

theorem PostSail.throwThe_error {α : Type} {P : α → Prop} (e : Sail.Error exception) :
    PostSail P (throwThe (Sail.Error exception) e : SailM α) :=
  fun _ _ _ h => by simp [throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at h

theorem PostSail.monadExcept_throw {α : Type} {P : α → Prop} (e : Sail.Error exception) :
    PostSail P (MonadExcept.throw e : SailM α) :=
  PostSail.throwThe_error e

theorem PostSail.throw_error {α : Type} {P : α → Prop} (e : Sail.Error exception) :
    PostSail P (throw e : SailM α) :=
  PostSail.throwThe_error e

theorem PostSailME.pure {ε α : Type} {Q : ε → Prop} {P : α → Prop} {a : α} (ha : P a) :
    PostSailME Q P (Pure.pure a : SailME ε α) :=
  fun _ _ _ h => by rw [← (pure_ok_iff.mp h).1]; exact ha

theorem PostSailME.throw {ε α : Type} {Q : ε → Prop} {P : α → Prop} {e : ε} (he : Q e) :
    PostSailME Q P (SailME.throw e : SailME ε α) :=
  fun _ _ _ h => by rw [← (pure_ok_iff.mp h).1]; exact he

private theorem PostSailME.throw_sum {ε α : Type} {Q : ε → Prop} {P : α → Prop}
    (e : Sail.Error exception ⊕ ε)
    (he : match e with | .inl _ => True | .inr v => Q v) :
    PostSailME Q P (MonadExceptOf.throw (ε := Sail.Error exception ⊕ ε) e : SailME ε α) :=
  fun _ _ _ h => by
    rw [← (pure_ok_iff.mp h).1]
    cases e with
    | inl _ => trivial
    | inr _ => exact he

private theorem PostSailME.throwThe_sail_error {ε α : Type} {Q : ε → Prop} {P : α → Prop}
    (e : Sail.Error exception) :
    PostSailME Q P (throwThe (Sail.Error exception) e : SailME ε α) :=
  fun _ _ _ h => by
    simp only [throwThe, MonadExceptOf.throw, MonadExcept.throw, ExceptT.run, EStateM.run] at h
    cases h <;> trivial

private theorem PostSailME.monadExceptOf_sail_error {ε α : Type} {Q : ε → Prop} {P : α → Prop}
    (e : Sail.Error exception) :
    PostSailME Q P (MonadExceptOf.throw e : SailME ε α) :=
  PostSailME.throwThe_sail_error e

private theorem PostSailME.monadExcept_throw_sail_error {ε α : Type} {Q : ε → Prop} {P : α → Prop}
    (e : Sail.Error exception) :
    PostSailME Q P (MonadExcept.throw e : SailME ε α) :=
  PostSailME.throwThe_sail_error e

private theorem PostSailME.lift_spec {ε α : Type} {Q : ε → Prop} {P : α → Prop} {m : SailM α}
    (hm : PostSail P m) : PostSailME Q P (liftM m : SailME ε α) :=
  fun s _ s' h => by
    sail_step h => a, s1, h1
    rw [← (pure_ok_iff.mp h).1]
    exact hm s a s1 h1

theorem PostSailME.lift {ε α : Type} {Q : ε → Prop} (m : SailM α) :
    PostSailME Q (fun _ => True) (liftM m : SailME ε α) :=
  PostSailME.lift_spec (PostSail.triv m)

private theorem PostSailME.bind_triv {ε α β : Type} {Q : ε → Prop} {Pa : α → Prop} {P : β → Prop}
    {m : SailME ε α} {f : α → SailME ε β}
    (hm : PostSailME Q Pa m) (hf : ∀ a, PostSailME Q P (f a)) :
    PostSailME Q P (m >>= f) :=
  fun s r s' h => by
    sail_step h => e1, s1, h1
    have h1p := hm s e1 s1 h1
    cases e1 with
    | error e => rw [← (pure_ok_iff.mp h).1]; cases e <;> exact h1p
    | ok a => exact hf a s1 r s' h

theorem PostSailME.bind_spec {ε α β : Type} {Q : ε → Prop} {Pa : α → Prop} {Pb : β → Prop}
    {m : SailME ε α} {f : α → SailME ε β}
    (hm : PostSailME Q Pa m) (hf : ∀ a, Pa a → PostSailME Q Pb (f a)) :
    PostSailME Q Pb (m >>= f) :=
  fun s r s' h => by
    sail_step h => e1, s1, h1
    have h1p := hm s e1 s1 h1
    cases e1 with
    | error e => rw [← (pure_ok_iff.mp h).1]; cases e <;> exact h1p
    | ok a => exact hf a h1p s1 r s' h

theorem PostSailME.seqRight {ε α β : Type} {Q : ε → Prop} {Pa : α → Prop} {P : β → Prop}
    {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : PostSailME Q Pa m1) (h2 : PostSailME Q P m2) :
    PostSailME Q P (m1 *> m2) :=
  PostSailME.bind_triv h1 fun _ => h2

theorem PostSailME.ite_ctx {ε α : Type} {Q : ε → Prop} {P : α → Prop}
    {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : c → PostSailME Q P t) (he : ¬ c → PostSailME Q P e) :
    PostSailME Q P (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht hc
  · exact he hc

theorem PostSailME.dite {ε α : Type} {Q : ε → Prop} {P : α → Prop}
    {c : Prop} [Decidable c] {t : c → SailME ε α} {e : ¬ c → SailME ε α}
    (ht : ∀ h, PostSailME Q P (t h)) (he : ∀ h, PostSailME Q P (e h)) :
    PostSailME Q P (if h : c then t h else e h) := by
  by_cases hc : c <;> simp only [hc, ↓reduceDIte]
  · exact ht hc
  · exact he hc

theorem PostSailME.cond_ctx {ε α : Type} {Q : ε → Prop} {P : α → Prop}
    {b : Bool} {t e : SailME ε α}
    (ht : b = true → PostSailME Q P t) (he : b = false → PostSailME Q P e) :
    PostSailME Q P (cond b t e) := by
  cases b
  · exact he rfl
  · exact ht rfl

theorem PostSailME.run {α : Type} {P : α → Prop} {m : SailME α α}
    (hm : PostSailME P P m) : PostSail P (SailME.run m) :=
  fun s a s' h => by
    sail_step h => r, s1, h1
    have hp := hm s r s1 h1
    cases r with
    | ok v => rw [← (pure_ok_iff.mp h).1]; exact hp
    | error e =>
      cases e with
      | inl _ => simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at h
      | inr v => rw [← (pure_ok_iff.mp h).1]; exact hp

theorem PostSailME.internal_error {ε α : Type} {Q : ε → Prop} {P : α → Prop}
    (f : String) (l : Int) (msg : String) :
    PostSailME Q P (LeanRV64D.Functions.internal_error f l msg : SailME ε α) :=
  fun _ _ _ h => by
    unfold LeanRV64D.Functions.internal_error at h
    simp [Bind.bind, ExceptT.run, EStateM.run, EStateM.bind,
          LeanRV64D.sail_assert, PreSail.sail_assert, MonadExcept.throw, throwThe,
          MonadExceptOf.throw, EStateM.throw] at h

theorem PostSailME.sailThrow {ε α : Type} {Q : ε → Prop} {P : α → Prop} (e : exception) :
    PostSailME Q P (LeanRV64D.sailThrow e : SailME ε α) :=
  fun _ _ _ h => by
    simp [LeanRV64D.sailThrow, PreSail.sailThrow, ExceptT.run, EStateM.run, EStateM.throw] at h

private theorem PostSailME.intRange_loop {ε β : Type} {Q : ε → Prop}
    (r : _root_.IntRange) (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b, PostSailME Q (fun _ => True) (f i hi b)) :
    ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      PostSailME Q (fun _ => True) (_root_.IntRange.forIn'.loop r f b i hs) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b i hs hk
    unfold _root_.IntRange.forIn'.loop
    refine PostSailME.dite (fun hmem => ?_) (fun _ => PostSailME.pure trivial)
    refine PostSailME.bind_triv (hf i hmem b) fun step => ?_
    cases step with
    | done _ => exact PostSailME.pure trivial
    | yield b' =>
      have hpos := r.step_pos
      have hlt : (if r.step > 0 then (r.stop - (i + r.step) + 1).toNat else (i + r.step - r.stop + 1).toNat) < k := by
        rw [← hk]
        split
        · rename_i hgt
          have hm : r.start ≤ i ∧ i ≤ r.stop := by simpa [Membership.mem, hgt] using hmem.1
          omega
        · rename_i hle
          have hm : r.stop ≤ i ∧ i ≤ r.start := by simpa [Membership.mem, hle] using hmem.1
          omega
      exact ih _ hlt b' (i + r.step) _ rfl

theorem PostSailME.forIn'_intRange {ε β : Type} {Q : ε → Prop} (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b, PostSailME Q (fun _ => True) (f i hi b)) :
    PostSailME Q (fun _ => True) (ForIn'.forIn' r init f) :=
  PostSailME.intRange_loop r f hf _ init r.start (by simp) rfl

theorem PostSailME.forIn_intRange {ε β : Type} {Q : ε → Prop} (r : _root_.IntRange) (init : β)
    (f : Int → β → SailME ε (ForInStep β))
    (hf : ∀ i b, PostSailME Q (fun _ => True) (f i b)) :
    PostSailME Q (fun _ => True) (ForIn.forIn r init f) :=
  PostSailME.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

private theorem PostSail.intRange_loop {β : Type} (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailM (ForInStep β)) :
    PostSail (fun _ => True) (ForIn'.forIn' r init f) :=
  PostSail.triv _

private theorem post_cap_mem_standard_errors (auth_val : Capability) (vaddr : virtaddr)
    (acc : CapAccessType) :
    PostSail NotTrapResultOpt (cap_mem_standard_errors auth_val vaddr acc) := by
  unfold cap_mem_standard_errors
  refine PostSail.bind _ fun _ => ?_
  refine PostSail.ite_ctx (fun _ => PostSail.pure trivial) fun _ => ?_
  refine PostSail.ite_ctx (fun _ => PostSail.pure trivial) fun _ => PostSail.pure trivial

private theorem post_vmem_read_not_xret (rs : regidx) (offset : BitVec 64) (width : Nat)
    (acc : AccessType ext_access_type) (aq rl res : Bool) :
    PostSail NotTrapResultErr (vmem_read rs offset width acc aq rl res) := by
  unfold vmem_read
  refine PostSailME.run ?_
  refine PostSailME.bind_triv
    (PostSailME.bind_triv (PostSailME.lift _) fun r => by
      cases r with
      | Ext_DataAddr_OK _ => exact PostSailME.pure trivial
      | Ext_DataAddr_Error _ => exact PostSailME.throw trivial)
    fun vaddr => ?_
  refine PostSailME.bind_triv (Pa := fun _ => True)
    (PostSailME.ite_ctx
      (fun _ => PostSailME.ite_ctx (fun _ => PostSailME.throw trivial) (fun _ => PostSailME.pure trivial))
      (fun _ => PostSailME.ite_ctx (fun _ => PostSailME.throw trivial) (fun _ => PostSailME.pure trivial)))
    fun _ => ?_
  refine PostSailME.bind_triv (PostSailME.lift _) fun ⟨n, bytes⟩ => ?_
  dsimp only
  unfold misaligned_order
  split <;>
    (refine PostSailME.bind_triv (Pa := fun _ => True) ?_ (fun _ => PostSailME.pure trivial)
     first
     | (have hdec : sys_misaligned_order_decreasing = true := by assumption
        clear hdec
        refine PostSailME.bind_triv
          (sailME_forIn_loop_post NotTrapResultErr (fun _ => True)
            (fun _ => True) (fun st => st.2.2) _ ?_ _ trivial)
          (fun _ => PostSailME.pure trivial))
     | refine PostSailME.bind_triv
         (sailME_forIn_loop_post NotTrapResultErr (fun _ => True)
           (fun st => st.2.2 ≤ (n - 1).toNat) (fun st => (n - 1).toNat - st.2.2) _ ?_ _ (Nat.zero_le _))
         (fun _ => PostSailME.pure trivial))
  all_goals
    intro ⟨data, finished, i⟩ hinv s r s' hstep
    sail_step hstep => r1, s1, h1
    cases r1 with
    | error e =>
      obtain ⟨hr, _⟩ := pure_ok_iff.mp hstep
      subst hr
      cases e with
      | inl _ => trivial
      | inr e =>
        sail_step h1 => tr, s2, h2
        cases tr with
        | error e' =>
          have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
          sail_step h2 => a, s3, h3; cases (pure_ok_iff.mp h2).1
        | ok trv =>
          cases trv with
          | Err _ => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he; trivial
          | Ok p =>
            sail_step h1 => mr, s3, h3
            cases mr with
            | error e' =>
              have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
              sail_step h3 => a, s4, h4; cases (pure_ok_iff.mp h3).1
            | ok mrv =>
              cases mrv with
              | Err _ => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he; trivial
              | Ok _ =>
                sail_step h1 => ru, s4, h4
                cases ru with
                | error e' =>
                  cases res
                  · simp [Bool.false_eq_true, ↓reduceIte, Pure.pure, ExceptT.pure, ExceptT.mk, EStateM.pure, EStateM.run] at h4
                  · simp only [↓reduceIte] at h4; sail_step h4 => a, s5, h5; cases (pure_ok_iff.mp h4).1
                | ok _ => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
    | ok data' =>
      simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                 EStateM.run, EStateM.pure, EStateM.bind] at hstep
      first
      | by_cases hi : i = 0
        · simp [hi, EStateM.pure] at hstep; obtain ⟨rfl, _⟩ := hstep; trivial
        · have hbeq : (i == (0 : Int).toNat) = false := beq_false_of_ne (by simpa using hi)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep; dsimp only; exact ⟨trivial, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep; cases hstep; trivial
      | by_cases hi : i = (n - 1).toNat
        · simp [hi, EStateM.pure] at hstep; obtain ⟨rfl, _⟩ := hstep; trivial
        · have hbeq : (i == (n - 1).toNat) = false := beq_false_of_ne hi
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep; dsimp only at hinv ⊢; exact ⟨by omega, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep; cases hstep; trivial

private theorem post_vmem_write_addr_not_xret (vaddr : virtaddr) (width : Nat)
    (data : BitVec (8 * width)) (acc : AccessType ext_access_type) (aq rl res : Bool) :
    PostSail NotTrapResultErr (vmem_write_addr vaddr width data acc aq rl res) := by
  unfold vmem_write_addr
  refine PostSailME.run ?_
  refine PostSailME.bind_triv (PostSailME.lift _) fun ⟨n, bytes⟩ => ?_
  dsimp only
  unfold misaligned_order
  split <;>
    (refine PostSailME.bind_triv (Pa := fun _ => True) ?_ (fun _ => PostSailME.pure trivial)
     first
     | (have hdec : sys_misaligned_order_decreasing = true := by assumption
        clear hdec
        refine PostSailME.bind_triv
          (sailME_forIn_loop_post NotTrapResultErr (fun _ => True)
            (fun _ => True) (fun st => st.2.1) _ ?_ _ trivial)
          (fun _ => PostSailME.pure trivial))
     | refine PostSailME.bind_triv
         (sailME_forIn_loop_post NotTrapResultErr (fun _ => True)
           (fun st => st.2.1 ≤ (n - 1).toNat) (fun st => (n - 1).toNat - st.2.1) _ ?_ _ (Nat.zero_le _))
         (fun _ => PostSailME.pure trivial))
  all_goals
    intro ⟨finished, i, ws⟩ hinv s r s' hstep
    sail_step hstep => r1, s1, h1
    cases r1 with
    | error e =>
      obtain ⟨hr, _⟩ := pure_ok_iff.mp hstep
      subst hr
      cases e with
      | inl _ => trivial
      | inr e =>
        sail_step h1 => tr, s2, h2
        cases tr with
        | error _ =>
          have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
          sail_step h2 => a, s3, h3; cases (pure_ok_iff.mp h2).1
        | ok trv =>
          cases trv with
          | Err _ => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he; trivial
          | Ok p =>
            dsimp only [ExceptT.bindCont] at h1
            split at h1
            · sail_step h1 => rm, s3, h3
              cases rm with
              | error _ =>
                have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
                sail_step h3 => a, s4, h4; cases (pure_ok_iff.mp h3).1
              | ok _ =>
                sail_step h1 => rp, s4, h4
                cases rp with
                | error _ =>
                  have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
                  sail_step h4 => a, s5, h5; cases (pure_ok_iff.mp h4).1
                | ok _ =>
                  sail_step h1 => re, s5, h5
                  cases re with
                  | error _ =>
                    have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
                    sail_step h5 => a, s6, h6; cases (pure_ok_iff.mp h5).1
                  | ok _ =>
                    sail_step h1 => pac, s6, h6
                    cases pac with
                    | error _ =>
                      have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
                      sail_step h6 => a, s7, h7; cases (pure_ok_iff.mp h6).1
                    | ok pacv =>
                      cases pacv with
                      | some _ => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he; trivial
                      | none => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
            · sail_step h1 => ea, s3, h3
              cases ea with
              | error _ =>
                have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
                sail_step h3 => a, s4, h4; cases (pure_ok_iff.mp h3).1
              | ok eav =>
                cases eav with
                | Err _ => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he; trivial
                | Ok _ =>
                  sail_step h1 => mw, s4, h4
                  cases mw with
                  | error _ =>
                    have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
                    sail_step h4 => a, s5, h5; cases (pure_ok_iff.mp h4).1
                  | ok mwv =>
                    cases mwv with
                    | Err _ => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he; trivial
                    | Ok _ => have ⟨he, _⟩ := pure_ok_iff.mp h1; cases he
    | ok ws1 =>
      simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                 EStateM.run, EStateM.pure, EStateM.bind] at hstep
      first
      | by_cases hi : i = 0
        · simp [hi, EStateM.pure] at hstep; obtain ⟨rfl, _⟩ := hstep; trivial
        · have hbeq : (i == (0 : Int).toNat) = false := beq_false_of_ne (by simpa using hi)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep; dsimp only; exact ⟨trivial, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep; cases hstep; trivial
      | by_cases hi : i = (n - 1).toNat
        · simp [hi, EStateM.pure] at hstep; obtain ⟨rfl, _⟩ := hstep; trivial
        · have hbeq : (i == (n - 1).toNat) = false := beq_false_of_ne hi
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep; dsimp only at hinv ⊢; exact ⟨by omega, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep; cases hstep; trivial

private theorem post_vmem_write_not_xret (rs_addr : regidx) (offset : BitVec 64) (width : Nat)
    (data : BitVec (8 * width)) (acc : AccessType ext_access_type) (aq rl res : Bool) :
    PostSail NotTrapResultErr (vmem_write rs_addr offset width data acc aq rl res) := by
  unfold vmem_write
  refine PostSailME.run ?_
  refine PostSailME.bind_triv
    (PostSailME.bind_triv (PostSailME.lift _) fun r => by
      cases r with
      | Ext_DataAddr_OK _ => exact PostSailME.pure trivial
      | Ext_DataAddr_Error _ => exact PostSailME.throw trivial)
    fun vaddr => ?_
  refine PostSailME.ite_ctx (fun _ => PostSailME.pure trivial) (fun _ => ?_)
  have hwa := post_vmem_write_addr_not_xret vaddr width data acc aq rl res
  intro s r s' hrun
  sail_step hrun => b, s1, h1
  have hp := hwa s b s1 h1
  rw [← (pure_ok_iff.mp hrun).1]; exact hp

section NotXretAuto

open Lean Meta Elab Tactic Command

private def notXretThmName (fnName : Name) : Name :=
  (`CheriProofs).str ("notxret_" ++ fnName.getString!)

private def isCasesOnRecursor (env : Environment) (c : Name) : Bool :=
  match c with
  | .str indName "casesOn" =>
    match env.find? indName with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

private structure NotTrapCtx where
  meErrTy : Option Expr := none
  resVars : Std.HashMap FVarId Expr := {}
  optVars : Std.HashMap FVarId Expr := {}
  nxVars : Std.HashMap FVarId Expr := {}
  localProofs : Std.HashMap FVarId (Nat × Bool × Option Expr × Expr) := {}
  inProgress : Std.HashSet Name := {}
  unfoldDepth : Nat := 0

private def isExecResTy (ty : Expr) : MetaM (Option (Bool × Option Expr)) := do
  let ty ← whnfR ty
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if fn.isConstOf ``LeanRV64D.SailM && args.size == 1 then
    let a ← whnfR args[0]!
    if a.isConstOf ``LeanRV64D.ExecutionResult then
      return some (false, none)
  if fn.isConstOf ``EStateM && args.size == 3 then
    let a ← whnfR args[2]!
    if a.isConstOf ``LeanRV64D.ExecutionResult then
      return some (false, none)
    if a.isAppOfArity ``Except 2 then
      let err ← whnfR a.getAppArgs[0]!
      if err.isAppOfArity ``Sum 2 then
        let rErr ← whnfR err.getAppArgs[1]!
        if rErr.isConstOf ``LeanRV64D.ExecutionResult then
          return some (true, some rErr)
  if fn.isConstOf ``LeanRV64D.SailME && args.size == 2 then
    let err ← whnfR args[0]!
    if err.isConstOf ``LeanRV64D.ExecutionResult then
      return some (true, some err)
  if fn.isConstOf ``ExceptT && args.size == 3 then
    let err ← whnfR args[0]!
    if err.isConstOf ``LeanRV64D.ExecutionResult then
      return some (true, some err)
    if err.isAppOfArity ``Sum 2 then
      let rErr ← whnfR err.getAppArgs[1]!
      if rErr.isConstOf ``LeanRV64D.ExecutionResult then
        return some (true, some rErr)
  return none

private def classifyMonadicArity (ty : Expr) : MetaM (Option (Nat × Bool × Option Expr)) :=
  forallTelescope ty fun xs ret => do
    match ← isExecResTy ret with
    | some (isME, errTy) => return some (xs.size, isME, errTy)
    | none => return none

private partial def proveNotTrapResultVal (val : Expr) (ctx : NotTrapCtx) : MetaM Expr := do
  let v := val.consumeMData.headBeta
  if let .letE n ty lv body _ := v then
    return ← withLetDecl n ty lv fun x => do
      let p ← proveNotTrapResultVal (body.instantiate1 x) ctx
      mkLetFVars #[x] p
  if v.isFVar then
    if let some h := ctx.nxVars[v.fvarId!]? then
      return h
  let ty ← mkAppM ``NotTrapResult #[v]
  let tyR ← whnf ty
  if tyR.isConstOf ``True then
    return mkConst ``True.intro
  let fn := v.getAppFn
  let args := v.getAppArgs
  if let some c := fn.constName? then
    if c == ``ite && args.size ≥ 5 then
      let condP := args[1]!
      let decInst := args[2]!
      let tBr := mkAppN args[3]! args[5:]
      let eBr := mkAppN args[4]! args[5:]
      let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveNotTrapResultVal tBr ctx)
      let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveNotTrapResultVal eBr ctx)
      return ← mkAppOptM ``dite #[some ty, some condP, some decInst, some pt, some pe]
    if c == ``dite && args.size ≥ 5 then
      let condP := args[1]!
      let decInst := args[2]!
      let extra := args[5:]
      let pt ← withLocalDeclD `_hc condP fun hc => do
        mkLambdaFVars #[hc] (← proveNotTrapResultVal (mkAppN (mkApp args[3]! hc).headBeta extra) ctx)
      let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do
        mkLambdaFVars #[hc] (← proveNotTrapResultVal (mkAppN (mkApp args[4]! hc).headBeta extra) ctx)
      return ← mkAppOptM ``dite #[some ty, some condP, some decInst, some pt, some pe]
    if c == ``cond && args.size ≥ 4 then
      let bExpr := args[1]!
      let tBr := mkAppN args[2]! args[4:]
      let eBr := mkAppN args[3]! args[4:]
      let motive ← withLocalDeclD `_b (mkConst ``Bool) fun b => do
        mkLambdaFVars #[b] (← mkAppM ``NotTrapResult #[mkAppN (mkConst ``cond fn.constLevels!) (#[args[0]!, b, args[2]!, args[3]!] ++ args[4:])])
      let pf ← proveNotTrapResultVal eBr ctx
      let pt ← proveNotTrapResultVal tBr ctx
      return mkAppN (mkConst ``Bool.casesOn [Level.zero]) #[motive, bExpr, pf, pt]
    let env ← getEnv
    if let some v' ← SailAuto.tryUnfoldMatcher c fn args then
      let prf ← proveNotTrapResultVal v' ctx
      return mkApp2 (mkConst ``id [Level.zero]) ty prf
    if isCasesOnRecursor env c then
      let indName := c.getPrefix
      if let some (.inductInfo indVal) := env.find? indName then
        let numParams := indVal.numParams
        let numIndices := indVal.numIndices
        let numCtors := indVal.numCtors
        let motiveIdx := numParams
        let majorIdx := numParams + 1 + numIndices
        let minorsStart := majorIdx + 1
        if args.size ≥ minorsStart + numCtors then
          let lvls := fn.constLevels!
          let propLvls := Level.zero :: lvls.tail!
          let params := args[:numParams].toArray
          let oldMotive := args[motiveIdx]!
          let indices := args[numParams + 1 : majorIdx].toArray
          let major := args[majorIdx]!
          let minors := args[minorsStart : minorsStart + numCtors].toArray
          let extra := args[minorsStart + numCtors :].toArray
          let newMotive ← forallTelescope (← inferType oldMotive) fun mVars _ => do
            let eAbs := mkAppN (mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ mVars ++ minors)) extra
            mkLambdaFVars mVars (← mkAppM ``NotTrapResult #[eAbs])
          let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive] ++ indices ++ #[major])
          let mut newMinors : Array Expr := #[]
          let mut curType ← inferType headPrefix
          for i in [:numCtors] do
            curType ← whnfD curType
            let .forallE _ minorExpectedTy restTy _ := curType
              | throwError "notxret_auto: unexpected casesOn type for value `{c}`"
            let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
              let branchBody := (mkAppN (mkAppN minors[i]! allVars) extra).headBeta
              mkLambdaFVars allVars (← proveNotTrapResultVal branchBody ctx)
            newMinors := newMinors.push newMinor
            curType := restTy.instantiate1 newMinor
          return mkAppN headPrefix newMinors
    if c.getPrefix == `LeanRV64D.Functions && ctx.unfoldDepth < 16 then
      if let some v' ← unfoldDefinition? v then
        let prf ← proveNotTrapResultVal v' { ctx with unfoldDepth := ctx.unfoldDepth + 1 }
        return mkApp2 (mkConst ``id [Level.zero]) ty prf
  throwError "notxret_auto: cannot prove NotTrapResult for:\n  {v}\n(reduced to {tyR})"

private def matchKnownPostHelper (m : Expr) : MetaM (Option (Name × Array Expr × Bool)) := do
  let m := m.consumeMData.headBeta
  let fn := m.getAppFn
  let args := m.getAppArgs
  let some c := fn.constName? | return none
  if c == ``LeanRV64D.Functions.cap_mem_standard_errors && args.size == 3 then
    return some (``post_cap_mem_standard_errors, args, true)
  if c == ``LeanRV64D.Functions.vmem_read && args.size == 7 then
    return some (``post_vmem_read_not_xret, args, false)
  if c == ``LeanRV64D.Functions.vmem_write_addr && args.size == 7 then
    return some (``post_vmem_write_addr_not_xret, args, false)
  if c == ``LeanRV64D.Functions.vmem_write && args.size == 8 then
    return some (``post_vmem_write_not_xret, args, false)
  return none

private def mkPostAlphaP (e : Expr) (isME : Bool) : MetaM (Expr × Expr) := do
  let eTy ← whnfR (← inferType e)
  let rawA := eTy.getAppArgs[eTy.getAppArgs.size - 1]!
  let a ← if isME && eTy.isAppOf ``EStateM then
    let r ← whnfR rawA
    if r.isAppOfArity ``Except 2 then pure r.getAppArgs[1]! else pure rawA
  else pure rawA
  if (← whnfR a).isConstOf ``LeanRV64D.ExecutionResult then
    return (a, mkConst ``NotTrapResult)
  let pFn ← withLocalDeclD `_x a fun x => mkLambdaFVars #[x] (mkConst ``True)
  return (a, pFn)

private def mkPostGoal (e : Expr) (isME : Bool) : MetaM Expr := do
  let (a, pFn) ← mkPostAlphaP e isME
  if isME then
    mkAppOptM ``PostSailME #[some (mkConst ``LeanRV64D.ExecutionResult), some a, some (mkConst ``NotTrapResult), some pFn, some e]
  else
    mkAppOptM ``PostSail #[some a, some pFn, some e]

private partial def proveNotTrapResult (e : Expr) (isME : Bool) (ctx : NotTrapCtx) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if let .letE n ty val body _ := e then
    match ← classifyMonadicArity ty with
    | none =>
      return ← withLetDecl n ty val fun x => do
        let p ← proveNotTrapResult (body.instantiate1 x) isME ctx
        mkLetFVars #[x] p
    | some (arity, valIsME, valErrTy) =>
      return ← SailAuto.mkJoinPointProof e n ty val body arity valIsME valErrTy "_nx"
        isME ctx.meErrTy ctx.localProofs mkPostGoal
        (fun b bME lp errTy => proveNotTrapResult b bME { ctx with localProofs := lp, meErrTy := errTy })
  if !isME then
    let eTy ← whnfR (← inferType e)
    let retA := eTy.getAppArgs[eTy.getAppArgs.size - 1]!
    if !(← whnfR retA).isConstOf ``LeanRV64D.ExecutionResult then
      return ← mkAppM ``PostSail.triv #[e]
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isLambda then
    return ← proveNotTrapResult e.headBeta isME ctx
  if let .letE n t v b _ := fn then
    return ← withLetDecl n t v fun x => do
      let p ← proveNotTrapResult (mkAppN (b.instantiate1 x) args) isME ctx
      mkLetFVars #[x] p
  if fn.isFVar then
    if let some (arity, valIsME, _, px) := ctx.localProofs[fn.fvarId!]? then
      if valIsME == isME && args.size == arity then
        return mkAppN px args
  if let .proj sName 0 _ := fn then
    if sName == ``ForIn && args.size ≥ 4 && isME then
      let col := args[1]!
      let init := args[2]!
      let bodyFn := args[3]!
      if (← inferType col).consumeMData.isConstOf ``_root_.IntRange then
        let pb ← forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
          mkLambdaFVars xs[:2] (← proveNotTrapResult (mkAppN bodyFn xs[:2]).headBeta true ctx)
        return ← mkAppOptM ``PostSailME.forIn_intRange #[ctx.meErrTy, none, some (mkConst ``NotTrapResult), some col, some init, some bodyFn, some pb]
    if sName == ``ForIn' && args.size ≥ 4 && isME then
      let col := args[1]!
      let init := args[2]!
      let bodyFn := args[3]!
      if (← inferType col).consumeMData.isConstOf ``_root_.IntRange then
        let pb ← forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
          mkLambdaFVars xs[:3] (← proveNotTrapResult (mkAppN bodyFn xs[:3]).headBeta true ctx)
        return ← mkAppOptM ``PostSailME.forIn'_intRange #[ctx.meErrTy, none, some (mkConst ``NotTrapResult), some col, some init, some bodyFn, some pb]
  let some c := fn.constName?
    | throwError "notxret_auto: non-constant head in:\n  {e}"
  if c == ``id && args.size ≥ 2 then
    return ← proveNotTrapResult (mkAppN args[1]! args[2:]) isME ctx
  if c == ``Pure.pure || c == ``EStateM.pure || c == ``ExceptT.pure then
    let val := args[args.size - 1]!
    if isME then
      let (a, pFn) ← mkPostAlphaP e true
      let valTy ← whnfR (← inferType val)
      if valTy.isConstOf ``LeanRV64D.ExecutionResult then
        let hv ← proveNotTrapResultVal val ctx
        return ← mkAppOptM ``PostSailME.pure #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some val, some hv]
      else
        return ← mkAppOptM ``PostSailME.pure #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some val, some (mkConst ``True.intro)]
    else
      let hv ← proveNotTrapResultVal val ctx
      return ← mkAppOptM ``PostSail.pure #[some (mkConst ``LeanRV64D.ExecutionResult), some (mkConst ``NotTrapResult), some val, some hv]
  if c == ``Bind.bind || c == ``EStateM.bind || c == ``ExceptT.bind then
    let m := args[args.size - 2]!
    let f := args[args.size - 1]!
    let fTy ← inferType f
    let dom ← match fTy with
      | .forallE _ d _ _ => pure d
      | _ => match ← whnfD fTy with
        | .forallE _ d _ _ => pure d
        | _ => throwError "notxret_auto: expected function type for bind cont: {fTy}"
    let domIsExec := (← whnfR dom).isConstOf ``LeanRV64D.ExecutionResult
    if !isME then
      if let some (thm, hArgs, isOpt) ← matchKnownPostHelper m then
        let hm ← mkAppM thm hArgs
        let pf ← withLocalDeclD `x dom fun x => do
          let pTy ← if isOpt then mkAppM ``NotTrapResultOpt #[x] else mkAppM ``NotTrapResultErr #[x]
          withLocalDeclD `_hx pTy fun hx => do
            let ctx' :=
              if isOpt then { ctx with optVars := ctx.optVars.insert x.fvarId! hx }
              else { ctx with resVars := ctx.resVars.insert x.fvarId! hx }
            let pb ← proveNotTrapResult (mkApp f x).headBeta false ctx'
            mkLambdaFVars #[x, hx] pb
        return ← mkAppOptM ``PostSail.bind_spec #[none, none, none, none, some m, some f, some hm, some pf]
      if domIsExec then
        let pm ← proveNotTrapResult m false ctx
        let pf ← withLocalDeclD `x dom fun x => do
          let pTy ← mkAppM ``NotTrapResult #[x]
          withLocalDeclD `_hx pTy fun hx => do
            let pb ← proveNotTrapResult (mkApp f x).headBeta false { ctx with nxVars := ctx.nxVars.insert x.fvarId! hx }
            mkLambdaFVars #[x, hx] pb
        return ← mkAppOptM ``PostSail.bind_spec #[none, none, none, none, some m, some f, some pm, some pf]
      let pf ← withLocalDeclD `x dom fun x => do
        let pb ← proveNotTrapResult (mkApp f x).headBeta false ctx
        mkLambdaFVars #[x] pb
      return ← mkAppOptM ``PostSail.bind #[none, none, none, some m, some f, some pf]
    else
      let mInner := SailAuto.unwrapLiftM m
      if let some (thm, hArgs, isOpt) ← matchKnownPostHelper mInner then
        let hmSail ← mkAppM thm hArgs
        let hm ← mkAppOptM ``PostSailME.lift_spec #[ctx.meErrTy, none, some (mkConst ``NotTrapResult), none, some mInner, some hmSail]
        let pf ← withLocalDeclD `x dom fun x => do
          let pTy ← if isOpt then mkAppM ``NotTrapResultOpt #[x] else mkAppM ``NotTrapResultErr #[x]
          withLocalDeclD `_hx pTy fun hx => do
            let ctx' :=
              if isOpt then { ctx with optVars := ctx.optVars.insert x.fvarId! hx }
              else { ctx with resVars := ctx.resVars.insert x.fvarId! hx }
            let pb ← proveNotTrapResult (mkApp f x).headBeta true ctx'
            mkLambdaFVars #[x, hx] pb
        return ← mkAppOptM ``PostSailME.bind_spec #[ctx.meErrTy, none, none, some (mkConst ``NotTrapResult), none, none, some m, some f, some hm, some pf]
      let pm ← proveNotTrapResult m true ctx
      if domIsExec then
        let pf ← withLocalDeclD `x dom fun x => do
          let pTy ← mkAppM ``NotTrapResult #[x]
          withLocalDeclD `_hx pTy fun hx => do
            let pb ← proveNotTrapResult (mkApp f x).headBeta true { ctx with nxVars := ctx.nxVars.insert x.fvarId! hx }
            mkLambdaFVars #[x, hx] pb
        return ← mkAppOptM ``PostSailME.bind_spec #[ctx.meErrTy, none, none, some (mkConst ``NotTrapResult), none, none, some m, some f, some pm, some pf]
      let pf ← withLocalDeclD `x dom fun x => do
        let pb ← proveNotTrapResult (mkApp f x).headBeta true ctx
        mkLambdaFVars #[x] pb
      return ← mkAppOptM ``PostSailME.bind_triv #[ctx.meErrTy, none, none, some (mkConst ``NotTrapResult), none, none, some m, some f, some pm, some pf]
  if c == ``SeqRight.seqRight then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    if !isME then
      let p2 ← proveNotTrapResult m2 false ctx
      return ← mkAppOptM ``PostSail.seqRight #[none, none, none, some m1, some m2, some p2]
    else
      let p1 ← proveNotTrapResult m1 true ctx
      let p2 ← proveNotTrapResult m2 true ctx
      return ← mkAppOptM ``PostSailME.seqRight #[ctx.meErrTy, none, none, some (mkConst ``NotTrapResult), none, none, some m1, some m2, some p1, some p2]
  if c == ``Functor.map && !isME then
    let fnArg := args[args.size - 2]!
    let m := args[args.size - 1]!
    let fTy ← inferType fnArg
    let dom ← match ← whnfD fTy with
      | .forallE _ d _ _ => pure d
      | _ => throwError "notxret_auto: expected fn in map: {fTy}"
    let pf ← withLocalDeclD `x dom fun x => do
      let hx ← proveNotTrapResultVal (mkApp fnArg x).headBeta ctx
      mkLambdaFVars #[x] hx
    return ← mkAppOptM ``PostSail.map #[none, none, none, some fnArg, some m, some pf]
  if (c == ``LeanRV64D.SailME.run || c == ``PreSail.PreSailME.run) && !isME then
    let inner := args[args.size - 1]!
    let pi ← proveNotTrapResult inner true { ctx with meErrTy := some (mkConst ``LeanRV64D.ExecutionResult) }
    return ← mkAppOptM ``PostSailME.run #[none, none, some inner, some pi]
  if (c == ``LeanRV64D.SailME.throw || c == ``PreSail.PreSailME.throw) && isME then
    let (a, pFn) ← mkPostAlphaP e true
    let errVal := args[args.size - 1]!
    let hv ← proveNotTrapResultVal errVal ctx
    return ← mkAppOptM ``PostSailME.throw #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some errVal, some hv]
  if (c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift || c == ``ExceptT.lift) && isME then
    let (a, _) ← mkPostAlphaP e true
    let inner := args[args.size - 1]!
    return ← mkAppOptM ``PostSailME.lift #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some inner]
  if c == ``LeanRV64D.Functions.internal_error then
    let (a, pFn) ← mkPostAlphaP e isME
    if isME then
      return ← mkAppOptM ``PostSailME.internal_error #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
    else
      return ← mkAppOptM ``PostSail.internal_error #[some a, some pFn, some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
  if c == ``LeanRV64D.sailThrow || c == ``PreSail.sailThrow then
    let (a, pFn) ← mkPostAlphaP e isME
    if isME then
      return ← mkAppOptM ``PostSailME.sailThrow #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some args[args.size - 1]!]
    else
      return ← mkAppOptM ``PostSail.sailThrow #[some a, some pFn, some args[args.size - 1]!]
  if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe || c == ``EStateM.throw then
    let (a, pFn) ← mkPostAlphaP e isME
    let errVal := args[args.size - 1]!
    if isME then
      let expected ← mkPostGoal e true
      let errTy ← whnfR (← inferType errVal)
      if errTy.isAppOf ``Sail.Error then
        for cand in #[``PostSailME.throwThe_sail_error, ``PostSailME.monadExceptOf_sail_error, ``PostSailME.monadExcept_throw_sail_error] do
          try
            let p ← mkAppOptM cand #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some errVal]
            if ← isDefEq (← inferType p) expected then return p
          catch _ => pure ()
        return ← mkAppOptM ``PostSailME.throwThe_sail_error #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some errVal]
      if errTy.isAppOf ``Sum then
        let hv ← match errVal.consumeMData.getAppFn.constName?, errVal.consumeMData.getAppArgs with
          | some ``Sum.inl, _ => pure (mkConst ``True.intro)
          | some ``Sum.inr, sArgs => proveNotTrapResultVal sArgs[sArgs.size - 1]! ctx
          | _, _ => throwError "notxret_auto: unexpected Sum throw value {errVal}"
        return ← mkAppOptM ``PostSailME.throw_sum #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some errVal, some hv]
      let hv ← proveNotTrapResultVal errVal ctx
      return ← mkAppOptM ``PostSailME.throw #[ctx.meErrTy, some a, some (mkConst ``NotTrapResult), some pFn, some errVal, some hv]
    else
      let expected ← mkPostGoal e false
      for cand in #[``PostSail.throw_error, ``PostSail.monadExcept_throw, ``PostSail.throwThe_error] do
        try
          let p ← mkAppOptM cand #[some a, some pFn, some errVal]
          if ← isDefEq (← inferType p) expected then return p
        catch _ => pure ()
      return ← mkAppOptM ``PostSail.throwThe_error #[some a, some pFn, some errVal]
  if c == ``ite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tBr := mkAppN args[3]! args[5:]
    let eBr := mkAppN args[4]! args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveNotTrapResult tBr isME ctx)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveNotTrapResult eBr isME ctx)
    if args.size == 5 then
      return ← if isME then mkAppOptM ``PostSailME.ite_ctx #[ctx.meErrTy, none, some (mkConst ``NotTrapResult), none, some condP, some decInst, some tBr, some eBr, some pt, some pe]
               else mkAppOptM ``PostSail.ite_ctx #[none, none, some condP, some decInst, some tBr, some eBr, some pt, some pe]
    else
      return ← if isME then mkAppM ``PostSailME.ite_ctx #[pt, pe] else mkAppM ``PostSail.ite_ctx #[pt, pe]
  if c == ``dite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tFn := args[3]!
    let eFn := args[4]!
    let extra := args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveNotTrapResult (mkAppN (mkApp tFn hc).headBeta extra) isME ctx)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveNotTrapResult (mkAppN (mkApp eFn hc).headBeta extra) isME ctx)
    if args.size == 5 then
      return ← if isME then mkAppOptM ``PostSailME.dite #[ctx.meErrTy, none, some (mkConst ``NotTrapResult), none, some condP, some decInst, some tFn, some eFn, some pt, some pe]
               else mkAppOptM ``PostSail.dite #[none, none, some condP, some decInst, some tFn, some eFn, some pt, some pe]
    else
      return ← if isME then mkAppM ``PostSailME.dite #[pt, pe] else mkAppM ``PostSail.dite #[pt, pe]
  if c == ``cond && args.size ≥ 4 then
    let bExpr := args[1]!
    let tBr := mkAppN args[2]! args[4:]
    let eBr := mkAppN args[3]! args[4:]
    let pt ← withLocalDeclD `_hc (← mkEq bExpr (mkConst ``Bool.true)) fun hc => do mkLambdaFVars #[hc] (← proveNotTrapResult tBr isME ctx)
    let pe ← withLocalDeclD `_hc (← mkEq bExpr (mkConst ``Bool.false)) fun hc => do mkLambdaFVars #[hc] (← proveNotTrapResult eBr isME ctx)
    if args.size == 4 then
      return ← if isME then mkAppOptM ``PostSailME.cond_ctx #[ctx.meErrTy, none, some (mkConst ``NotTrapResult), none, some bExpr, some tBr, some eBr, some pt, some pe]
               else mkAppOptM ``PostSail.cond_ctx #[none, none, some bExpr, some tBr, some eBr, some pt, some pe]
    else
      return ← if isME then mkAppM ``PostSailME.cond_ctx #[pt, pe] else mkAppM ``PostSail.cond_ctx #[pt, pe]
  if c == ``ForIn.forIn && args.size ≥ 7 && isME then
    let col := args[4]!
    let init := args[5]!
    let bodyFn := args[6]!
    if (← inferType col).consumeMData.isConstOf ``_root_.IntRange then
      let pb ← forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
        mkLambdaFVars xs[:2] (← proveNotTrapResult (mkAppN bodyFn xs[:2]).headBeta true ctx)
      return ← mkAppOptM ``PostSailME.forIn_intRange #[ctx.meErrTy, none, some (mkConst ``NotTrapResult), some col, some init, some bodyFn, some pb]
  if c == ``ForIn'.forIn' && args.size ≥ 8 && isME then
    let col := args[5]!
    let init := args[6]!
    let bodyFn := args[7]!
    if (← inferType col).consumeMData.isConstOf ``_root_.IntRange then
      let pb ← forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
        mkLambdaFVars xs[:3] (← proveNotTrapResult (mkAppN bodyFn xs[:3]).headBeta true ctx)
      return ← mkAppOptM ``PostSailME.forIn'_intRange #[ctx.meErrTy, none, some (mkConst ``NotTrapResult), some col, some init, some bodyFn, some pb]
  let env ← getEnv
  if let some e' ← SailAuto.tryUnfoldMatcher c fn args then
    let prf ← proveNotTrapResult e' isME ctx
    let expected ← mkPostGoal e isME
    return mkApp2 (mkConst ``id [Level.zero]) expected prf
  let proveBr (body : Expr) (bodyME : Bool) (lp : SailAuto.LocalMonadicProofs) : MetaM Expr :=
    proveNotTrapResult body bodyME { ctx with localProofs := lp }
  let proveEx (extBody : Expr) (extME : Bool) (errTy : Option Expr) : MetaM Expr :=
    proveNotTrapResult extBody extME { ctx with meErrTy := errTy }
  if (c == ``Eq.rec || c == ``Eq.ndrec || c == ``Eq.ndrec_symm) && args.size ≥ 6 then
    return ← SailAuto.mkEqRecProof c fn.constLevels! args isME ctx.localProofs mkPostGoal proveBr proveEx classifyMonadicArity
  if isCasesOnRecursor env c then
    let indName := c.getPrefix
    if let some (.inductInfo indVal) := env.find? indName then
      let numParams := indVal.numParams
      let numIndices := indVal.numIndices
      let numCtors := indVal.numCtors
      let motiveIdx := numParams
      let majorIdx := numParams + 1 + numIndices
      let minorsStart := majorIdx + 1
      if args.size ≥ minorsStart + numCtors then
        let major := args[majorIdx]!
        let optHyp? := if major.consumeMData.isFVar then ctx.optVars[major.consumeMData.fvarId!]? else none
        let resHyp? := if major.consumeMData.isFVar then ctx.resVars[major.consumeMData.fvarId!]? else none
        if optHyp?.isNone && resHyp?.isNone then
          return ← SailAuto.mkCasesOnProof "notxret_auto" c fn.constLevels! indVal args isME ctx.localProofs
            mkPostGoal proveBr proveEx classifyMonadicArity
        let lvls := fn.constLevels!
        let propLvls := Level.zero :: lvls.tail!
        let params := args[:numParams].toArray
        let oldMotive := args[motiveIdx]!
        let indices := args[numParams + 1 : majorIdx].toArray
        let minors := args[minorsStart : minorsStart + numCtors].toArray
        let extra := args[minorsStart + numCtors :].toArray
        let newMotive ← forallTelescope (← inferType oldMotive) fun mVars _ => do
          let eBase := mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ mVars ++ minors)
          let eAbs := mkAppN eBase extra
          let g ← mkPostGoal eAbs isME
          if optHyp?.isSome then
            let hTy ← mkAppM ``NotTrapResultOpt #[mVars.back!]
            mkLambdaFVars mVars (mkForall `_hopt .default hTy g)
          else
            let hTy ← mkAppM ``NotTrapResultErr #[mVars.back!]
            mkLambdaFVars mVars (mkForall `_hres .default hTy g)
        let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive] ++ indices ++ #[major])
        let mut newMinors : Array Expr := #[]
        let mut curType ← inferType headPrefix
        for i in [:numCtors] do
          let minorExpr := minors[i]!
          curType ← whnfD curType
          let .forallE _ minorExpectedTy restTy _ := curType
            | throwError "notxret_auto: unexpected casesOn type for `{c}`"
          let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
            let fields : Array Expr := allVars[:allVars.size - 1].toArray
            let branchBody := (mkAppN (mkAppN minorExpr fields) extra).headBeta
            let mut ctx' := ctx
            if fields.size == 1 then
              let hVar := allVars.back!
              let fTy ← whnfR (← inferType fields[0]!)
              if fTy.isConstOf ``LeanRV64D.ExecutionResult then
                ctx' := { ctx with nxVars := ctx.nxVars.insert fields[0]!.fvarId! hVar }
            let prf ← proveNotTrapResult branchBody isME ctx'
            mkLambdaFVars allVars prf
          newMinors := newMinors.push newMinor
          curType := restTy.instantiate1 newMinor
        let mut res := mkAppN headPrefix newMinors
        if let some h := optHyp? then res := mkApp res h
        if let some h := resHyp? then res := mkApp res h
        return res
  if let some (.recInfo recVal) := env.find? c then
    if recVal.numMotives == 1 && !recVal.k then
      if args.size ≥ recVal.numParams + 1 + recVal.numMinors + recVal.numIndices + 1 then
        return ← SailAuto.mkRecProof "notxret_auto" c fn.constLevels! recVal args isME ctx.localProofs
          mkPostGoal proveBr proveEx classifyMonadicArity
  let candName := notXretThmName c
  if env.contains candName then
    let prf ← mkAppM candName args
    return prf
  if let some (.defnInfo dinfo) := env.find? c then
    if c.getPrefix == `LeanRV64D.Functions && !c.isInternal && !ctx.inProgress.contains c then
      if let some (hIsME, hErrTy) ← isExecResTy (← forallTelescope dinfo.type fun _ r => pure r) then
        if !env.contains candName then
          let (fullTy, fullVal) ← withLCtx {} {} do
            forallTelescope dinfo.type fun xs _ => do
              let appExpr := mkAppN (mkConst c (dinfo.levelParams.map Level.param)) xs
              let goalTy ← mkPostGoal appExpr hIsME
              let some unfolded ← unfoldDefinition? appExpr | throwError "notxret_auto: cannot unfold {c}"
              let prf ← proveNotTrapResult unfolded hIsME { meErrTy := hErrTy, inProgress := ctx.inProgress.insert c }
              return (← mkForallFVars xs goalTy, ← mkLambdaFVars xs prf)
          if !(← getEnv).contains candName then
            addDecl <| Declaration.thmDecl {
              name := candName
              levelParams := dinfo.levelParams
              type := fullTy
              value := fullVal
            }
          return ← mkAppM candName args
    if ctx.unfoldDepth < 16 then
      if let some e' ← unfoldDefinition? e then
        let prf ← proveNotTrapResult e' isME { ctx with unfoldDepth := ctx.unfoldDepth + 1 }
        let expected ← mkPostGoal e isME
        return mkApp2 (mkConst ``id [Level.zero]) expected prf
  throwError "notxret_auto: cannot discharge `{c}` (depth={ctx.unfoldDepth}) in:\n  {e}"

elab "derive_not_xret_execute" : command => do
  let execInfo ← getConstInfo ``LeanRV64D.Functions.execute
  let some execVal := execInfo.value? | throwError "derive_not_xret_execute: execute has no body"
  let mut execFns : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for c in execVal.getUsedConstants do
    if c.getPrefix == `LeanRV64D.Functions && c.getString!.startsWith "execute_" && !seen.contains c then
      seen := seen.insert c
      execFns := execFns.push c
  for fnName in execFns do
    if fnName == ``LeanRV64D.Functions.execute_ECALL then continue
    let thmName := notXretThmName fnName
    if (← getEnv).contains thmName then continue
    liftTermElabM do
      let info ← getConstInfo fnName
      let isMonadic ← forallTelescope info.type fun _ r => isExecResTy r
      let some (false, _) := isMonadic | return
      let (thmType, thmVal) ← forallTelescope info.type fun xs _ => do
        let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
        let goalTy ← mkPostGoal appExpr false
        let some unfolded ← unfoldDefinition? appExpr | throwError "derive_not_xret_execute: cannot unfold {fnName}"
        let prf ←
          try proveNotTrapResult unfolded false {}
          catch e => throwError "derive_not_xret_execute ({fnName}):\n{e.toMessageData}"
        return (← mkForallFVars xs goalTy, ← mkLambdaFVars xs prf)
      addDecl <| Declaration.thmDecl {
        name := thmName
        levelParams := info.levelParams
        type := thmType
        value := thmVal
      }

derive_not_xret_execute

private def dispatchNotXretImpl : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let args := target.consumeMData.getAppArgs
    if args.size < 3 then throwError "dispatch_not_xret: unexpected goal {target}"
    let mExpr := args[2]!.consumeMData
    let mFn := mExpr.getAppFn
    let mArgs := mExpr.getAppArgs
    if mFn.isConstOf ``Pure.pure || mFn.isConstOf ``EStateM.pure then
      let val := mArgs[mArgs.size - 1]!
      let hv ← proveNotTrapResultVal val {}
      let prf ← mkAppOptM ``PostSail.pure #[some (mkConst ``LeanRV64D.ExecutionResult), some (mkConst ``NotTrapResult), some val, some hv]
      goal.assign prf
      return
    let some c := mFn.constName? | throwError "dispatch_not_xret: non-const {mExpr}"
    let thmName := notXretThmName c
    if !(← getEnv).contains thmName then
      throwError "dispatch_not_xret: missing theorem for {c}"
    let prf ← mkAppM thmName mArgs
    goal.assign prf

elab "dispatch_not_xret" : tactic => dispatchNotXretImpl

end NotXretAuto

/-- Exact specification of `execute_ECALL`: leaves state completely unchanged and
    returns `Trap (priv, CTL_TRAP t, pc)` with `PC = some pc`. -/
theorem execute_ECALL_spec (u : Unit) (s : State) (res : ExecutionResult) (s' : State)
    (hrun : (execute_ECALL u).run s = .ok res s') :
    s' = s ∧ ∃ p t pc, res = .Trap (p, .CTL_TRAP t, pc) ∧ s.regs.get? Register.PC = some pc := by
  have hcp : ∀ {sa sb : State} {p : Privilege}, (cur_privilege ()).run sa = .ok p sb → sb = sa := by
    intro sa sb p h
    unfold cur_privilege at h
    sail_step h => dbg, s1, h1
    obtain ⟨_, hs1⟩ := readReg_ok_elim h1; rw [hs1] at h
    cases dbg
    · exact (readReg_ok_elim h).2
    · exact (pure_ok_iff.mp h).2.symm
  unfold execute_ECALL at hrun
  sail_step hrun => t, s1, h1
  have hs1 : s1 = s := by
    sail_step h1 => exc, s2, h2
    have hs2 : s2 = s := by
      sail_step h2 => p, s3, h3
      rw [hcp h3] at h2
      cases p <;> exact (pure_ok_iff.mp h2).2.symm
    rw [hs2] at h1
    exact (pure_ok_iff.mp h1).2.symm
  rw [hs1] at hrun
  sail_step hrun => p, s2, h2
  have hs2 := hcp h2
  rw [hs2] at hrun
  sail_step hrun => pc, s3, h3
  obtain ⟨hpc, hs3⟩ := readReg_ok_elim h3
  rw [hs3] at hrun
  obtain ⟨rfl, hs'⟩ := pure_ok_iff.mp hrun
  exact ⟨hs'.symm, p, t, pc, rfl, hpc⟩

private theorem execute_not_trap_or_ecall (instr : instruction) :
    (∃ u, execute instr = execute_ECALL u) ∨ PostSail NotTrapResult (execute instr) := by
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals first
    | exact Or.inr (by dispatch_not_xret)
    | exact Or.inl ⟨_, rfl⟩

/-- **All 386 Instructions Never Return `Trap (_, CTL_MRET/CTL_SRET, _)`**
    (zero hardware assumptions): `CTL_MRET` and `CTL_SRET` in `try_step` are dead code
    because `execute_MRET` and `execute_SRET` invoke `exception_handler` directly. -/
theorem execute_not_xret_trap (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hrun : (execute instr).run s = .ok res s') :
    NotXretResult res := by
  rcases execute_not_trap_or_ecall instr with ⟨u, heq⟩ | hnt
  · rw [heq] at hrun
    obtain ⟨_, _, _, _, rfl, _⟩ := execute_ECALL_spec u s res s' hrun
    trivial
  · exact (hnt s res s' hrun).toNotXret

/-- **Zero-Assumption Trap PC Coupling Across All 386 Instructions**:
    `execute_ECALL` is the sole instruction returning `.Trap (priv, ctl, pc)`, and it
    leaves the entire state unchanged with `Register.PC = some pc`. -/
theorem execute_trap_pc_eq_PC (instr : instruction) (s : State)
    (priv : Privilege) (ctl : ctl_result) (pc : BitVec 64) (s' : State)
    (hrun : (execute instr).run s = .ok (.Trap (priv, ctl, pc)) s') :
    s'.regs.get? Register.PC = some pc ∧ s' = s := by
  rcases execute_not_trap_or_ecall instr with ⟨u, heq⟩ | hnt
  · rw [heq] at hrun
    obtain ⟨hs', _, _, _, hres, hpc⟩ := execute_ECALL_spec u s _ s' hrun
    injection hres with ht; injection ht with _ hctl_pc; injection hctl_pc with _ hpc_eq
    subst hpc_eq
    exact ⟨hs' ▸ hpc, hs'⟩
  · exact False.elim (hnt s _ s' hrun)

end CheriProofs
