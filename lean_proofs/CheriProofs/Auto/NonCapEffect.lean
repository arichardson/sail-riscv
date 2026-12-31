/-
  CheriProofs.Auto.NonCapEffect
  ========================
  Fast-path relational effect predicate (`NonCapRel` / `NonCapRelME`) for
  instructions and Sail helpers that never create/escalate capabilities and never
  write tagged capabilities to RAM:

  - Every capability register either keeps its exact prior value OR (for non-privileged,
    non-`PCC` registers like `x1`–`x31`) is overwritten with an untagged `CapCanonical`
    capability (as written by `wX_bits` / `wX`).
  - Every 16-byte aligned RAM slot that remains tagged in `s'` was already tagged in `s`
    with identical bytes (as preserved by `StateEq`, `PreservesCapState`, and
    `write_ram ... false`).

  `NonCapRel m` simultaneously implies BOTH `PreservesInv FullWellFormed m` AND
  `∀ Auth s0, PreservesInv (FullUnprivInv Auth s0) m` — proving well-formedness,
  authority monotonicity, `StateCanonical`, privileged CSR isolation, and RAM closure
  in a single pass.

  This module uses `Basic.lean`'s assumption-free `Lean.Order.MonadTail` instance
  for `EStateM` so `Lean.Loop.forIn_eq_of_monadTail` discharges the terminating
  `repeat` loops in `vmem_read` and `vmem_write_addr` alongside total `IntRange` loops.
-/

import CheriProofs.Memory.MemorySubsystem

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open physaddr

/-! ### 1. `NonCapStep`, `NonCapRel`, & `NonCapRelME` -/

/-- Value predicate for GPR capability registers (`x1`–`x31`):
    untagged and 129-bit `CapCanonical` (e.g., results of `wX_bits` / `wX`). -/
def RegValUntaggedCanon : (r : Register) → RegisterType r → Prop
  | .x1, c | .x2, c | .x3, c | .x4, c | .x5, c | .x6, c | .x7, c | .x8, c
  | .x9, c | .x10, c | .x11, c | .x12, c | .x13, c | .x14, c | .x15, c | .x16, c
  | .x17, c | .x18, c | .x19, c | .x20, c | .x21, c | .x22, c | .x23, c | .x24, c
  | .x25, c | .x26, c | .x27, c | .x28, c | .x29, c | .x30, c | .x31, c =>
    c.tag = false ∧ CapCanonical c
  | _, _ => False

/-- `true` for the 31 mutable integer/capability GPR registers (`x1`–`x31`). -/
def isGprCapReg : Register → Bool
  | .x1 | .x2 | .x3 | .x4 | .x5 | .x6 | .x7 | .x8
  | .x9 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16
  | .x17 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24
  | .x25 | .x26 | .x27 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

/-- Value predicate asserting a GPR register value is untagged (`tag = false`). -/
def RegValUntagged : (r : Register) → RegisterType r → Prop
  | .x1, c | .x2, c | .x3, c | .x4, c | .x5, c | .x6, c | .x7, c | .x8, c
  | .x9, c | .x10, c | .x11, c | .x12, c | .x13, c | .x14, c | .x15, c | .x16, c
  | .x17, c | .x18, c | .x19, c | .x20, c | .x21, c | .x22, c | .x23, c | .x24, c
  | .x25, c | .x26, c | .x27, c | .x28, c | .x29, c | .x30, c | .x31, c =>
    c.tag = false
  | _, _ => True

/-- Every mutable GPR (`x1`–`x31`) present in `s` has `tag = false`. -/
def AllGprsUntagged (s : State) : Prop :=
  ∀ r, isGprCapReg r = true → ∀ v : RegisterType r, s.regs.get? r = some v → RegValUntagged r v

/-- Registers whose values cannot be changed by `NonCapStep` except for untagged
    canonical writes to GPRs (`x1`–`x31`): all 43 capability registers plus
    `debug_mode_active`, `true_cur_privilege`, `hart_state`, and `PC`. -/
def isCapOrModeReg (r : Register) : Bool :=
  isCapReg r || (r == Register.debug_mode_active) ||
    (r == Register.true_cur_privilege) || (r == Register.hart_state) ||
    (r == Register.PC)

/-- Reflexive, transitive state relation capturing every non-capability instruction:
    1. Every capability register either keeps its exact prior value or (for GPRs
       `x1`–`x31`) holds an untagged `CapCanonical` capability.
    2. `debug_mode_active`, `true_cur_privilege`, and `hart_state` are unchanged.
    3. Every 16-byte aligned RAM slot that remains tagged in `s'` was already tagged in
       `s` with the exact same 16 bytes.
    4. `PC` is unchanged. -/
def NonCapStep (s s' : State) : Prop :=
  (∀ r, isCapReg r = true →
    s'.regs.get? r = s.regs.get? r ∨
    ∃ v : RegisterType r, s'.regs.get? r = some v ∧ RegValUntaggedCanon r v) ∧
  ModeRegsEq s s' ∧
  (∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
    Sail.BitVec.extractLsb addr 3 0 = 0#4 →
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' →
    (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' →
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s ∧
    (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s) ∧
  s'.regs.get? Register.PC = s.regs.get? Register.PC

theorem NonCapStep.utidc_eq {s s' : State} (h : NonCapStep s s') :
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  rcases h.1 Register.utidc rfl with heq | ⟨_, _, huc⟩
  · exact heq
  · exact False.elim huc

theorem NonCapStep.pcc_eq {s s' : State} (h : NonCapStep s s') :
    s'.regs.get? Register.PCC = s.regs.get? Register.PCC := by
  rcases h.1 Register.PCC rfl with heq | ⟨_, _, huc⟩
  · exact heq
  · exact False.elim huc

theorem NonCapStep.nextPcc_eq {s s' : State} (h : NonCapStep s s') :
    s'.regs.get? Register.nextPCC = s.regs.get? Register.nextPCC := by
  rcases h.1 Register.nextPCC rfl with heq | ⟨_, _, huc⟩
  · exact heq
  · exact False.elim huc

theorem NonCapStep.ddc_eq {s s' : State} (h : NonCapStep s s') :
    s'.regs.get? Register.ddc = s.regs.get? Register.ddc := by
  rcases h.1 Register.ddc rfl with heq | ⟨_, _, huc⟩
  · exact heq
  · exact False.elim huc

theorem NonCapStep.preserves_allGprsUntagged {s s' : State} (h : NonCapStep s s')
    (hg : AllGprsUntagged s) : AllGprsUntagged s' := by
  intro r hr v hget
  have hcap : isCapReg r = true := by cases r <;> simp [isGprCapReg, isCapReg] at hr ⊢
  rcases h.1 r hcap with heq | ⟨v', hv', huc⟩
  · exact hg r hr v (heq ▸ hget)
  · rw [hv'] at hget; cases hget
    cases r <;> simp [isGprCapReg, RegValUntagged, RegValUntaggedCanon] at hr huc ⊢ <;> exact huc.1

theorem NonCapStep.pc_eq {s s' : State} (h : NonCapStep s s') :
    s'.regs.get? Register.PC = s.regs.get? Register.PC := h.2.2.2

theorem NonCapStep.refl (s : State) : NonCapStep s s :=
  ⟨fun _ _ => Or.inl rfl, ModeRegsEq.refl s, fun _ _ _ _ h1 h2 => ⟨h1, h2⟩, rfl⟩

theorem NonCapStep.trans {s1 s2 s3 : State}
    (h12 : NonCapStep s1 s2) (h23 : NonCapStep s2 s3) : NonCapStep s1 s3 := by
  refine ⟨fun r hr => ?_, h12.2.1.trans h23.2.1, fun addr v o halign hrt3 hrb3 => ?_,
          h23.2.2.2.trans h12.2.2.2⟩
  · rcases h23.1 r hr with heq | hnew
    · rw [heq]; exact h12.1 r hr
    · exact Or.inr hnew
  · obtain ⟨hrt2, hrb2⟩ := h23.2.2.1 addr v o halign hrt3 hrb3
    exact h12.2.2.1 addr v o halign hrt2 hrb2

/-- Every successful run of `m : SailM α` satisfies the state relation `R s s'`. -/
abbrev RelM (R : State → State → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' → R s s'

/-- `SailME` counterpart of `RelM`: every successful `ExceptT.run` satisfies `R s s'`. -/
abbrev RelME (R : State → State → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  ∀ s r s', (ExceptT.run m).run s = EStateM.Result.ok r s' → R s s'

namespace RelM
theorem pure {R : State → State → Prop} (hrefl : ∀ s, R s s) {α : Type} (a : α) :
    RelM R (Pure.pure a : SailM α) :=
  fun s _ _ h => (pure_ok_iff.mp h).2 ▸ hrefl s

theorem bind {R : State → State → Prop} (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : RelM R m) (hf : ∀ a, RelM R (f a)) : RelM R (m >>= f) :=
  fun s b s' hrun => by
    sail_step hrun => a, s1, h1
    exact htrans s s1 s' (hm s a s1 h1) (hf a s1 b s' hrun)

theorem ite_ctx {R : State → State → Prop} {α : Type} {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → RelM R t) (he : ¬ c → RelM R e) : RelM R (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem dite {R : State → State → Prop} {α : Type} {c : Prop} [Decidable c]
    {t : c → SailM α} {e : ¬ c → SailM α}
    (ht : ∀ h, RelM R (t h)) (he : ∀ h, RelM R (e h)) :
    RelM R (if h : c then t h else e h) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact ht hc
  · simp only [hc, ↓reduceDIte]; exact he hc

theorem cond_ctx {R : State → State → Prop} {α : Type} {b : Bool} {t e : SailM α}
    (ht : b = true → RelM R t) (he : b = false → RelM R e) : RelM R (cond b t e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem seqRight {R : State → State → Prop} (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {α β : Type} {m1 : SailM α} {m2 : SailM β} (h1 : RelM R m1) (h2 : RelM R m2) :
    RelM R (m1 *> m2) :=
  bind htrans h1 fun _ => h2

theorem seqLeft {R : State → State → Prop} (hrefl : ∀ s, R s s)
    (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {α β : Type} {m1 : SailM α} {m2 : SailM β} (h1 : RelM R m1) (h2 : RelM R m2) :
    RelM R (m1 <* m2) :=
  bind htrans h1 fun a => bind htrans h2 fun _ => pure hrefl a

theorem map {R : State → State → Prop} {α β : Type} (f : α → β) {m : SailM α} (hm : RelM R m) :
    RelM R (f <$> m) := fun s b s' h => by
  change (EStateM.bind m (fun a => EStateM.pure (f a))).run s = .ok b s' at h
  sail_step h => a, s1, h1
  obtain ⟨_, rfl⟩ := pure_ok_iff.mp h
  exact hm s a s1 h1

theorem bind_sail_assert {R : State → State → Prop} {α : Type} {c : Bool} {msg : String}
    {f : Unit → SailM α} (hf : c = true → RelM R (f ())) :
    RelM R (LeanRV64D.sail_assert c msg >>= f) := fun s a s' h => by
  obtain ⟨u, s1, ha, h2⟩ := bind_ok_elim h
  obtain ⟨hc, rfl⟩ := sail_assert_ok_elim ha
  exact hf hc _ a s' h2

theorem bind_spec {R : State → State → Prop} {α β : Type} {P : α → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : ∀ s a s', m.run s = .ok a s' → s' = s ∧ P a)
    (hf : ∀ a, P a → RelM R (f a)) : RelM R (m >>= f) := fun s b s' h => by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok_elim h
  obtain ⟨rfl, hpa⟩ := hm s a s1 h1
  exact hf a hpa _ b s' h2

theorem andM {R : State → State → Prop} (hrefl : ∀ s, R s s)
    (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {m1 m2 : SailM Bool} (h1 : RelM R m1) (h2 : RelM R m2) : RelM R (m1 <&&> m2) :=
  bind htrans h1 fun b => by cases b; exact pure hrefl false; exact h2

theorem orM {R : State → State → Prop} (hrefl : ∀ s, R s s)
    (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {m1 m2 : SailM Bool} (h1 : RelM R m1) (h2 : RelM R m2) : RelM R (m1 <||> m2) :=
  bind htrans h1 fun b => by cases b; exact h2; exact pure hrefl true
end RelM

namespace RelME
theorem pure {R : State → State → Prop} (hrefl : ∀ s, R s s) {ε α : Type} (a : α) :
    RelME R (Pure.pure a : SailME ε α) :=
  fun _ _ _ h => by rw [(pure_ok_iff.mp h).2]; exact hrefl _

theorem throw {R : State → State → Prop} (hrefl : ∀ s, R s s) {ε α : Type} (e : ε) :
    RelME R (SailME.throw e : SailME ε α) :=
  fun _ _ _ h => by rw [(pure_ok_iff.mp h).2]; exact hrefl _

theorem lift {R : State → State → Prop} {ε α : Type} {m : SailM α} (hm : RelM R m) :
    RelME R (liftM m : SailME ε α) := fun s r s' h => by
  sail_step h => a, s1, h1
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp h
  rw [← hs']; exact hm s a s1 h1

theorem bind {R : State → State → Prop} (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    (hm : RelME R m) (hf : ∀ a, RelME R (f a)) : RelME R (m >>= f) := fun s r s' h => by
  sail_step h => e1, s1, h1
  have hstep1 := hm s e1 s1 h1
  cases e1 with
  | error e =>
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp h
    rw [← hs']; exact hstep1
  | ok a =>
    exact htrans s s1 s' hstep1 (hf a s1 r s' h)

theorem ite_ctx {R : State → State → Prop} {ε α : Type} {c : Prop} [Decidable c]
    {t e : SailME ε α} (ht : c → RelME R t) (he : ¬ c → RelME R e) :
    RelME R (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem dite {R : State → State → Prop} {ε α : Type} {c : Prop} [Decidable c]
    {t : c → SailME ε α} {e : ¬ c → SailME ε α}
    (ht : ∀ h, RelME R (t h)) (he : ∀ h, RelME R (e h)) :
    RelME R (if h : c then t h else e h) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact ht hc
  · simp only [hc, ↓reduceDIte]; exact he hc

theorem cond_ctx {R : State → State → Prop} {ε α : Type} {b : Bool} {t e : SailME ε α}
    (ht : b = true → RelME R t) (he : b = false → RelME R e) :
    RelME R (cond b t e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem seqRight {R : State → State → Prop} (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β} (h1 : RelME R m1) (h2 : RelME R m2) :
    RelME R (m1 *> m2) :=
  bind htrans h1 fun _ => h2

theorem seqLeft {R : State → State → Prop} (hrefl : ∀ s, R s s)
    (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β} (h1 : RelME R m1) (h2 : RelME R m2) :
    RelME R (m1 <* m2) :=
  bind htrans h1 fun a => bind htrans h2 fun _ => pure hrefl a

theorem map {R : State → State → Prop} (hrefl : ∀ s, R s s)
    (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {ε α β : Type} (f : α → β) {m : SailME ε α} (hm : RelME R m) :
    RelME R (f <$> m) :=
  bind htrans hm fun a => pure hrefl (f a)

theorem andM {R : State → State → Prop} (hrefl : ∀ s, R s s)
    (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {ε : Type} {m1 m2 : SailME ε Bool} (h1 : RelME R m1) (h2 : RelME R m2) :
    RelME R (m1 <&&> m2) :=
  bind htrans h1 fun b => by cases b; exact pure hrefl false; exact h2

theorem orM {R : State → State → Prop} (hrefl : ∀ s, R s s)
    (htrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    {ε : Type} {m1 m2 : SailME ε Bool} (h1 : RelME R m1) (h2 : RelME R m2) :
    RelME R (m1 <||> m2) :=
  bind htrans h1 fun b => by cases b; exact h2; exact pure hrefl true

theorem run {R : State → State → Prop} {α : Type} {m : SailME α α} (hm : RelME R m) :
    RelM R (SailME.run m) := fun s a s' h => by
  sail_step h => r, s1, h1
  have hstep1 := hm s r s1 h1
  cases r with
  | ok v => obtain ⟨_, hs'⟩ := pure_ok_iff.mp h; rw [← hs']; exact hstep1
  | error e =>
    cases e with
    | inl _ => simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at h
    | inr v => obtain ⟨_, hs'⟩ := pure_ok_iff.mp h; rw [← hs']; exact hstep1
end RelME

/-- Every successful run of `m : SailM α` satisfies `NonCapStep s s'`. -/
abbrev NonCapRel {α : Type} (m : SailM α) : Prop := RelM NonCapStep m

/-- `SailME` counterpart of `NonCapRel`: every successful `ExceptT.run` satisfies `NonCapStep s s'`. -/
abbrev NonCapRelME {ε α : Type} (m : SailME ε α) : Prop := RelME NonCapStep m

theorem NonCapStep.preserves_ramCapsPredOn {Region : BitVec 64 → Prop} {P : Capability → Prop}
    {s s' : State} (hstep : NonCapStep s s') (hram : RamCapsPredOn Region P s) :
    RamCapsPredOn Region P s' := by
  intro addr v o hreg halign hrt hrb
  obtain ⟨hrt_s, hrb_s⟩ := hstep.2.2.1 addr v o halign hrt hrb
  exact hram addr v o hreg halign hrt_s hrb_s

theorem NonCapStep.preserves_fullWF {s s' : State}
    (hstep : NonCapStep s s') (hfull : FullWellFormed s) : FullWellFormed s' := by
  refine ⟨fun r v hget => ?_, hstep.preserves_ramCapsPredOn hfull.ram⟩
  cases hcap : isCapReg r with
  | false =>
    cases r <;> first | trivial | (simp [isCapReg] at hcap)
  | true =>
    rcases hstep.1 r hcap with heq | ⟨v0, hget0, huc⟩
    · exact hfull.state r v (heq ▸ hget)
    · rw [hget] at hget0; cases hget0
      cases r <;> first | exact False.elim huc | exact (by simp only [RegCapProp]; exact capWellFormed_of_tag_false huc.1)

theorem NonCapStep.preserves_fullUnprivOn {Region : BitVec 64 → Prop} {Auth : AuthoritySet}
    {s0 s s' : State} (hstep : NonCapStep s s') (hfull : FullUnprivInvOn Region Auth s0 s) :
    FullUnprivInvOn Region Auth s0 s' := by
  obtain ⟨⟨hb, hc, hp, hm⟩, hram⟩ := hfull
  refine ⟨⟨fun r v hget => ?_, fun r v hget => ?_, fun r hpriv => ?_, hm.trans hstep.2.1⟩,
          hstep.preserves_ramCapsPredOn hram⟩
  · cases hcap : isCapReg r with
    | false =>
      cases r <;> first | trivial | (simp [isCapReg] at hcap)
    | true =>
      rcases hstep.1 r hcap with heq | ⟨v0, hget0, huc⟩
      · exact hb r v (heq ▸ hget)
      · rw [hget] at hget0; cases hget0
        cases r <;> first | exact False.elim huc | exact Auth.untagged v huc.1
  · cases hcap : isCapReg r with
    | false =>
      cases r <;> first | trivial | (simp [isCapReg] at hcap)
    | true =>
      rcases hstep.1 r hcap with heq | ⟨v0, hget0, huc⟩
      · exact hc r v (heq ▸ hget)
      · rw [hget] at hget0; cases hget0
        cases r <;> first | exact False.elim huc | exact (by simp only [RegCapProp]; exact huc.2)
  · have hcap : isCapReg r = true := by
      cases r <;> simp [isPrivCapCsr, isCapReg] at hpriv ⊢
    rcases hstep.1 r hcap with heq | ⟨_, _, huc⟩
    · exact heq.trans (hp r hpriv)
    · cases r <;> simp [isPrivCapCsr] at hpriv <;> exact False.elim huc

theorem NonCapStep.preserves_fullUnpriv {Auth : AuthoritySet} {s0 s s' : State}
    (hstep : NonCapStep s s') (hfull : FullUnprivInv Auth s0 s) : FullUnprivInv Auth s0 s' :=
  hstep.preserves_fullUnprivOn hfull

theorem NonCapRel.toPreservesFullWF {α : Type} {m : SailM α} (h : NonCapRel m) :
    PreservesInv FullWellFormed m :=
  fun s _ s' hs hrun => ⟨(h s _ s' hrun).preserves_fullWF hs, trivial⟩

theorem NonCapRel.toPreservesFullUnprivOn {α : Type} {m : SailM α} (h : NonCapRel m)
    (Region : BitVec 64 → Prop) (Auth : AuthoritySet) (s0 : State) :
    PreservesInv (FullUnprivInvOn Region Auth s0) m :=
  fun s _ s' hs hrun => ⟨(h s _ s' hrun).preserves_fullUnprivOn hs, trivial⟩

theorem NonCapRel.toPreservesFullUnpriv {α : Type} {m : SailM α} (h : NonCapRel m)
    (Auth : AuthoritySet) (s0 : State) :
    PreservesInv (FullUnprivInv Auth s0) m :=
  h.toPreservesFullUnprivOn (fun _ => True) Auth s0

theorem NonCapRel.toPreservesRamCapsPredOn {Region : BitVec 64 → Prop} {P : Capability → Prop}
    {α : Type} {m : SailM α} (h : NonCapRel m) :
    PreservesInv (RamCapsPredOn Region P) m :=
  fun s _ s' hs hrun => ⟨(h s _ s' hrun).preserves_ramCapsPredOn hs, trivial⟩

/-! ### 2. O(1) Algebraic Combinators for `NonCapRel` & `NonCapRelME` -/

theorem StateEq.toNonCapRel {α : Type} {m : SailM α} (h : StateEq m) : NonCapRel m :=
  fun s a s' hrun => by rw [h s a s' hrun]; exact NonCapStep.refl s

theorem PreservesCapState.toNonCapRel {α : Type} {m : SailM α} (h : PreservesCapState m) :
    NonCapRel m := fun s a s' hrun => by
  obtain ⟨hcap, hpc, hmode, _, hmem, htags⟩ := h s a s' hrun
  refine ⟨fun r hr => Or.inl (hcap r hr).symm, hmode, fun addr v o _ hrt hrb => ?_, hpc⟩
  exact ⟨(htags _ true).mp hrt, (readBytes_congr 16 addr.toNat s' s (fun i _ => by rw [hmem]) (v, o)).mp hrb⟩

theorem PreservesCapRegsAndRam.toNonCapRel {α : Type} {m : SailM α} (h : PreservesCapRegsAndRam m) :
    NonCapRel m := fun s a s' hrun => by
  obtain ⟨hcap, hpc, hmode, hslots⟩ := h s a s' hrun
  exact ⟨fun r hr => Or.inl (hcap r hr).symm, hmode, hslots, hpc⟩

theorem nonCapRel_translateAddr (htag : TagRamContract) (hplat : PlatformExterns)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) :
    NonCapRel (translateAddr vAddr ac) :=
  (preservesCapRegsAndRam_translateAddr htag hplat vAddr ac).toNonCapRel

theorem NonCapRel.pure {α : Type} (a : α) : NonCapRel (Pure.pure a : SailM α) :=
  RelM.pure NonCapStep.refl a

theorem NonCapRel.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : NonCapRel m) (hf : ∀ a, NonCapRel (f a)) : NonCapRel (m >>= f) :=
  RelM.bind (R := NonCapStep) (fun _ _ _ => NonCapStep.trans) hm hf

theorem NonCapRel.ite_ctx {α : Type} {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → NonCapRel t) (he : ¬ c → NonCapRel e) : NonCapRel (if c then t else e) :=
  RelM.ite_ctx ht he

theorem NonCapRel.ite {α : Type} {c : Prop} [Decidable c] {t e : SailM α}
    (ht : NonCapRel t) (he : NonCapRel e) : NonCapRel (if c then t else e) :=
  RelM.ite_ctx (fun _ => ht) (fun _ => he)

theorem NonCapRel.dite {α : Type} {c : Prop} [Decidable c] {t : c → SailM α} {e : ¬ c → SailM α}
    (ht : ∀ h, NonCapRel (t h)) (he : ∀ h, NonCapRel (e h)) : NonCapRel (if h : c then t h else e h) :=
  RelM.dite ht he

theorem NonCapRel.cond_ctx {α : Type} {b : Bool} {t e : SailM α}
    (ht : b = true → NonCapRel t) (he : b = false → NonCapRel e) : NonCapRel (cond b t e) :=
  RelM.cond_ctx ht he

theorem NonCapRel.option_casesOn {α β : Type}
    (o : Option α) (n : SailM β) (s : α → SailM β)
    (hn : NonCapRel n) (hs : ∀ a, NonCapRel (s a)) :
    NonCapRel (Option.casesOn (motive := fun _ => SailM β) o n s) := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem NonCapRel.seqRight {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : NonCapRel m1) (h2 : NonCapRel m2) : NonCapRel (m1 *> m2) :=
  RelM.seqRight (R := NonCapStep) (fun _ _ _ => NonCapStep.trans) h1 h2

theorem NonCapRel.map {α β : Type} (f : α → β) {m : SailM α} (hm : NonCapRel m) :
    NonCapRel (f <$> m) :=
  RelM.map f hm

theorem NonCapRel.bind_sail_assert {α : Type} {c : Bool} {msg : String} {f : Unit → SailM α}
    (hf : c = true → NonCapRel (f ())) : NonCapRel (LeanRV64D.sail_assert c msg >>= f) :=
  RelM.bind_sail_assert hf

theorem NonCapRel.bind_spec {α β : Type} {P : α → Prop} {m : SailM α} {f : α → SailM β}
    (hm : ∀ s a s', m.run s = .ok a s' → s' = s ∧ P a)
    (hf : ∀ a, P a → NonCapRel (f a)) : NonCapRel (m >>= f) :=
  RelM.bind_spec hm hf

theorem NonCapRel.andM {m1 m2 : SailM Bool} (h1 : NonCapRel m1) (h2 : NonCapRel m2) :
    NonCapRel (m1 <&&> m2) :=
  RelM.andM (R := NonCapStep) NonCapStep.refl (fun _ _ _ => NonCapStep.trans) h1 h2

theorem NonCapRel.orM {m1 m2 : SailM Bool} (h1 : NonCapRel m1) (h2 : NonCapRel m2) :
    NonCapRel (m1 <||> m2) :=
  RelM.orM (R := NonCapStep) NonCapStep.refl (fun _ _ _ => NonCapStep.trans) h1 h2

theorem NonCapRel.readReg (r : Register) : NonCapRel (LeanRV64D.readReg r) :=
  (StateEq.readReg r).toNonCapRel

theorem NonCapRel.sail_assert (b : Bool) (msg : String) :
    NonCapRel (LeanRV64D.sail_assert b msg) :=
  (StateEq.sail_assert b msg).toNonCapRel

theorem NonCapRel.internal_error {α : Type} (f : String) (l : Int) (msg : String) :
    NonCapRel (internal_error f l msg : SailM α) :=
  (StateEq.internal_error f l msg).toNonCapRel

theorem NonCapRel.sailThrow {α : Type} (e : exception) :
    NonCapRel (LeanRV64D.sailThrow e : SailM α) := fun _ _ _ h => by
  simp [LeanRV64D.sailThrow, PreSail.sailThrow, EStateM.run, EStateM.throw] at h

theorem NonCapRel.writeReg_nonCap (htag : TagRamContract) (r : Register) (hnc : isCapOrModeReg r = false)
    (v : RegisterType r) : NonCapRel (LeanRV64D.writeReg r v) := fun s _ s' hrun => by
  rw [writeReg_ok_elim hrun]
  have hne_of : ∀ r', isCapOrModeReg r' = true → (r == r') = false := fun r' hr' =>
    beq_eq_false_iff_ne.mpr fun h => by subst h; rw [hnc] at hr'; cases hr'
  refine ⟨fun r' hr' => Or.inl ?_, ⟨?_, ?_, ?_⟩, fun addr w o _ hrt hrb => ?_, ?_⟩
  · dsimp only
    rw [Std.ExtDHashMap.get?_insert]
    simp [hne_of r' (by simp [isCapOrModeReg, hr'])]
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.debug_mode_active (by decide)]
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.true_cur_privilege (by decide)]
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.hart_state (by decide)]
  · exact ⟨(htag.read_indep_regs_mem _ s _ s.mem true).mp hrt,
           (readBytes_congr 16 addr.toNat { s with regs := s.regs.insert r v } s (fun _ _ => rfl) (w, o)).mp hrb⟩
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.PC (by decide)]

theorem NonCapRel.writeReg_untagged (htag : TagRamContract) (r : Register) (v : RegisterType r)
    (huc : RegValUntaggedCanon r v) : NonCapRel (LeanRV64D.writeReg r v) := fun s _ s' hrun => by
  rw [writeReg_ok_elim hrun]
  have hcap : isCapReg r = true := by
    cases r <;> first | rfl | exact False.elim huc
  have hne_dbg : (r == Register.debug_mode_active) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; cases hcap
  have hne_tr : (r == Register.true_cur_privilege) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; cases hcap
  have hne_hs : (r == Register.hart_state) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; cases hcap
  have hne_pc : (r == Register.PC) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; cases hcap
  refine ⟨fun r' _ => ?_, ⟨?_, ?_, ?_⟩, fun addr w o _ hrt hrb => ?_, ?_⟩
  · dsimp only
    rw [Std.ExtDHashMap.get?_insert]
    split
    · rename_i heq
      have hrr : r = r' := by simpa [beq_iff_eq] using heq
      subst hrr; exact Or.inr ⟨v, by simp, huc⟩
    · exact Or.inl rfl
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_dbg]
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_tr]
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_hs]
  · exact ⟨(htag.read_indep_regs_mem _ s _ s.mem true).mp hrt,
           (readBytes_congr 16 addr.toNat { s with regs := s.regs.insert r v } s (fun _ _ => rfl) (w, o)).mp hrb⟩
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_pc]

theorem NonCapRel.wX_full_untagged (htag : TagRamContract) (r : regno) (v : Capability)
    (ht : v.tag = false) (hcan : CapCanonical v) :
    NonCapRel (LeanRV64D.Functions.wX_full r v) := by
  cases r; unfold wX_full; dsimp only; split
  · exact NonCapRel.pure ()
  all_goals exact (by apply NonCapRel.writeReg_untagged htag; exact ⟨ht, hcan⟩)

theorem NonCapRel.wX (htag : TagRamContract) (r : regno) (v : BitVec 64) :
    NonCapRel (LeanRV64D.Functions.wX r v) := by
  cases r with | Regno n =>
  unfold LeanRV64D.Functions.wX; dsimp only
  refine NonCapRel.bind (NonCapRel.wX_full_untagged htag _ _ rfl capCanonical_null_cap) fun _ => ?_
  split
  · exact (stateEq_xreg_write_callback _ _).toNonCapRel
  · exact NonCapRel.pure ()

theorem NonCapRel.wX_bits (htag : TagRamContract) (r : regidx) (v : BitVec 64) :
    NonCapRel (LeanRV64D.Functions.wX_bits r v) := by
  cases r; exact NonCapRel.wX htag _ v

theorem NonCapRel.set_next_pc (htag : TagRamContract) (pc : BitVec 64) :
    NonCapRel (LeanRV64D.Functions.set_next_pc pc) :=
  NonCapRel.writeReg_nonCap htag Register.nextPC rfl (convertInvalidAddrBits pc)

theorem NonCapRel.write_ram_tag_false (htag : TagRamContract) (wk : write_kind)
    (paddr : physaddr) (width : Nat) (hw_bound : width ≤ 2 ^ 64 - 16)
    (data : BitVec (8 * width)) :
    NonCapRel (write_ram wk paddr width data false) := fun s a s' hrun => by
  obtain ⟨hregs, hslots⟩ := write_ram_tag_false_effect htag wk paddr width hw_bound data s a s' hrun
  exact ⟨fun r _ => Or.inl (by rw [hregs]), ModeRegsEq.of_regs_eq hregs.symm, hslots, by rw [hregs]⟩

theorem NonCapRel.phys_mem_write_false (htag : TagRamContract) (wk : write_kind)
    (paddr : physaddr) (width : Nat) (hw_bound : width ≤ 2 ^ 64 - 16)
    (data : BitVec (8 * width)) :
    NonCapRel (phys_mem_write wk paddr width data false) := by
  unfold phys_mem_write
  refine NonCapRel.ite (NonCapRel.pure _) ?_
  exact NonCapRel.bind (NonCapRel.write_ram_tag_false htag wk paddr width hw_bound data)
    fun _ => NonCapRel.pure _

theorem NonCapRel.checked_mem_write_false (htag : TagRamContract) (hplat : PlatformExterns)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width))
    (typ : AccessType ext_access_type) (priv : Privilege) (aq rl con : Bool) :
    NonCapRel (checked_mem_write pbmt paddr width data typ priv aq rl con false) := by
  unfold checked_mem_write
  refine NonCapRel.ite (NonCapRel.pure _) ?_
  refine NonCapRel.bind (stateEq_phys_access_check typ priv pbmt paddr width con).toNonCapRel fun r => ?_
  cases r with
  | some _ => exact NonCapRel.pure _
  | none =>
    refine NonCapRel.bind (stateEq_within_mmio_writable paddr width).toNonCapRel fun isMmio => ?_
    refine NonCapRel.ite (capState_mmio_write htag hplat paddr width data).toNonCapRel ?_
    refine NonCapRel.bind (stateEq_write_kind_of_flags aq rl con).toNonCapRel fun wk => ?_
    dsimp only
    cases ext_check_phys_mem_write wk paddr width data false with
    | Ext_PhysAddr_OK _ => exact NonCapRel.phys_mem_write_false htag wk paddr width hw_bound data
    | Ext_PhysAddr_Error _ => exact NonCapRel.pure _

theorem NonCapRel.mem_write_value_priv_meta_false (htag : TagRamContract) (hplat : PlatformExterns)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width))
    (typ : AccessType ext_access_type) (priv : Privilege) (aq rl con : Bool) :
    NonCapRel (mem_write_value_priv_meta pbmt paddr width data typ priv false aq rl con) := by
  unfold mem_write_value_priv_meta
  refine NonCapRel.ite (NonCapRel.pure _) ?_
  exact NonCapRel.bind
    (NonCapRel.checked_mem_write_false htag hplat pbmt paddr width hw_bound data typ priv aq rl con)
    fun _ => NonCapRel.pure _

theorem NonCapRel.mem_write_value_meta_false (htag : TagRamContract) (hplat : PlatformExterns)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width))
    (ext_acc : ext_access_type) (aq rl con : Bool) :
    NonCapRel (mem_write_value_meta pbmt paddr width data ext_acc false aq rl con) := by
  unfold mem_write_value_meta
  exact NonCapRel.bind (NonCapRel.readReg _) fun _ =>
    NonCapRel.bind stateEq_cur_privilege.toNonCapRel fun _ =>
      NonCapRel.bind (stateEq_effectivePrivilege _ _ _).toNonCapRel fun ep =>
        NonCapRel.mem_write_value_priv_meta_false htag hplat pbmt paddr width hw_bound data _ ep aq rl con

theorem NonCapRel.mem_write_value_false (htag : TagRamContract) (hplat : PlatformExterns)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width))
    (aq rl con : Bool) :
    NonCapRel (mem_write_value pbmt paddr width data aq rl con) :=
  NonCapRel.mem_write_value_meta_false htag hplat pbmt paddr width hw_bound data _ aq rl con

theorem NonCapRel.mem_write_value_priv_false (htag : TagRamContract) (hplat : PlatformExterns)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width))
    (priv : Privilege) (aq rl con : Bool) :
    NonCapRel (mem_write_value_priv pbmt paddr width data priv aq rl con) :=
  NonCapRel.mem_write_value_priv_meta_false htag hplat pbmt paddr width hw_bound data _ priv aq rl con

theorem stateEq_mem_write_ea (addr : physaddr) (width : Nat) (aq rl con : Bool) :
    StateEq (mem_write_ea addr width aq rl con) := by
  unfold mem_write_ea
  refine StateEq.ite (StateEq.pure _) ?_
  exact StateEq.bind (stateEq_write_kind_of_flags aq rl con) fun _ => StateEq.pure _

theorem NonCapRelME.pure {ε α : Type} (a : α) : NonCapRelME (Pure.pure a : SailME ε α) :=
  RelME.pure NonCapStep.refl a

theorem NonCapRelME.throw {ε α : Type} (e : ε) : NonCapRelME (SailME.throw e : SailME ε α) :=
  RelME.throw NonCapStep.refl e

theorem NonCapRelME.lift {ε α : Type} {m : SailM α} (hm : NonCapRel m) :
    NonCapRelME (liftM m : SailME ε α) :=
  RelME.lift hm

theorem NonCapRelME.bind {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    (hm : NonCapRelME m) (hf : ∀ a, NonCapRelME (f a)) : NonCapRelME (m >>= f) :=
  RelME.bind (R := NonCapStep) (fun _ _ _ => NonCapStep.trans) hm hf

theorem NonCapRelME.ite_ctx {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : c → NonCapRelME t) (he : ¬ c → NonCapRelME e) : NonCapRelME (if c then t else e) :=
  RelME.ite_ctx ht he

theorem NonCapRelME.ite {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : NonCapRelME t) (he : NonCapRelME e) : NonCapRelME (if c then t else e) :=
  RelME.ite_ctx (fun _ => ht) (fun _ => he)

theorem NonCapRelME.cond_ctx {ε α : Type} {b : Bool} {t e : SailME ε α}
    (ht : b = true → NonCapRelME t) (he : b = false → NonCapRelME e) :
    NonCapRelME (cond b t e) :=
  RelME.cond_ctx ht he

theorem NonCapRelME.seqRight {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : NonCapRelME m1) (h2 : NonCapRelME m2) : NonCapRelME (m1 *> m2) :=
  RelME.seqRight (R := NonCapStep) (fun _ _ _ => NonCapStep.trans) h1 h2

theorem NonCapRelME.map {ε α β : Type} (f : α → β) {m : SailME ε α} (hm : NonCapRelME m) :
    NonCapRelME (f <$> m) :=
  RelME.map (R := NonCapStep) NonCapStep.refl (fun _ _ _ => NonCapStep.trans) f hm

theorem NonCapRelME.dite {ε α : Type} {c : Prop} [Decidable c]
    {t : c → SailME ε α} {e : ¬ c → SailME ε α}
    (ht : ∀ h, NonCapRelME (t h)) (he : ∀ h, NonCapRelME (e h)) :
    NonCapRelME (if h : c then t h else e h) :=
  RelME.dite ht he

theorem NonCapRelME.andM {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : NonCapRelME m1) (h2 : NonCapRelME m2) : NonCapRelME (m1 <&&> m2) :=
  RelME.andM (R := NonCapStep) NonCapStep.refl (fun _ _ _ => NonCapStep.trans) h1 h2

theorem NonCapRelME.orM {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : NonCapRelME m1) (h2 : NonCapRelME m2) : NonCapRelME (m1 <||> m2) :=
  RelME.orM (R := NonCapStep) NonCapStep.refl (fun _ _ _ => NonCapStep.trans) h1 h2

theorem NonCapRelME.run {α : Type} {m : SailME α α} (hm : NonCapRelME m) :
    NonCapRel (SailME.run m) :=
  RelME.run hm

/-! ### 3. Total `IntRange` Loops (`for i in [...]i do`) -/

theorem NonCapRel.forIn'_intRange {β : Type} (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailM (ForInStep β))
    (hf : ∀ i hi b, NonCapRel (f i hi b)) :
    NonCapRel (ForIn'.forIn' r init f) :=
  fun _ _ _ h => intRange_forIn'_rel NonCapStep.refl NonCapStep.trans r init f
    (fun i hi b s step s' hr => hf i hi b s step s' hr) h

theorem NonCapRel.forIn_intRange {β : Type} (r : _root_.IntRange) (init : β)
    (f : Int → β → SailM (ForInStep β))
    (hf : ∀ i b, NonCapRel (f i b)) :
    NonCapRel (ForIn.forIn r init f) :=
  NonCapRel.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

theorem NonCapRelME.forIn'_intRange {ε β : Type} (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b, NonCapRelME (f i hi b)) :
    NonCapRelME (ForIn'.forIn' r init f) :=
  fun _ _ _ h => intRange_forIn'_rel_ME NonCapStep.refl NonCapStep.trans r init f
    (fun i hi b s res s' hr => hf i hi b s res s' hr) h

theorem NonCapRelME.forIn_intRange {ε β : Type} (r : _root_.IntRange) (init : β)
    (f : Int → β → SailME ε (ForInStep β))
    (hf : ∀ i b, NonCapRelME (f i b)) :
    NonCapRelME (ForIn.forIn r init f) :=
  NonCapRelME.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

/-! ### 4. Terminating `vmem_read`/`vmem_write` & Lift Helpers -/

theorem NonCapRelME.bind_lift_spec {ε α β : Type} {P : α → Prop} {m : SailM α} {f : α → SailME ε β}
    (hm : ∀ s a s', m.run s = .ok a s' → s' = s ∧ P a)
    (hf : ∀ a, P a → NonCapRelME (f a)) :
    NonCapRelME ((liftM m : SailME ε α) >>= f) := fun s r s' h => by
  change (EStateM.bind (EStateM.bind m (fun a => EStateM.pure (Except.ok a)))
    (ExceptT.bindCont f)).run s = .ok r s' at h
  unfold EStateM.run EStateM.bind EStateM.pure at h
  cases hma : m s with
  | error e s2 => rw [hma] at h; cases h
  | ok a s2 =>
    obtain ⟨rfl, hpa⟩ := hm s a s2 hma
    rw [hma] at h
    exact hf a hpa _ r s' h

theorem NonCapRelME.bind_lift_sail_assert {ε α : Type} {c : Bool} {msg : String} {f : Unit → SailME ε α}
    (hf : c = true → NonCapRelME (f ())) :
    NonCapRelME ((liftM (LeanRV64D.sail_assert c msg) : SailME ε Unit) >>= f) :=
  NonCapRelME.bind_lift_spec
    (fun _ _ _ h => let ⟨hc, hs'⟩ := sail_assert_ok_elim h; ⟨hs', hc⟩)
    (fun _ hc => hf hc)

/-- Terminating `repeat`-loop invariance for `SailME` via `Lean.Loop.forIn_eq_of_monadTail`
    (zero extra assumptions): if every iteration preserves `NonCapRelME`, maintains a loop
    invariant `Inv`, and strictly decreases `measure : β → Nat` on `.yield`, then the whole
    `Lean.Loop.forIn` loop preserves `NonCapRelME`. -/
theorem NonCapRelME.forIn_loop_terminating {ε β : Type}
    (Inv : β → Prop) (measure : β → Nat)
    (f : Unit → β → SailME ε (ForInStep β))
    (hf : ∀ b, Inv b → NonCapRelME (f () b))
    (hdec : ∀ b s b' s', Inv b →
      (ExceptT.run (f () b)).run s = .ok (.ok (.yield b')) s' →
      Inv b' ∧ measure b' < measure b)
    (init : β) (hinit : Inv init) :
    NonCapRelME (ForIn.forIn (Lean.Loop.mk) init f) :=
  fun _ _ _ h => forIn_loop_terminating_rel (R := NonCapStep) (fun h1 h2 => h1.trans h2) Inv measure f
    (fun b hb s r s' hr => hf b hb s r s' hr) hdec init hinit h

theorem stateEq_ext_data_get_addr (base_reg : regidx) (offset : BitVec 64)
    (acc : AccessType ext_access_type) (width : Nat) :
    StateEq (ext_data_get_addr base_reg offset acc width) := by
  unfold ext_data_get_addr
  refine StateEq.bind (StateEq.sail_assert _ _) fun _ => ?_
  refine StateEq.bind (stateEq_get_cheri_mode_cap_addr base_reg offset) fun p => ?_
  cases p with | mk auth_cap newAddr =>
  refine StateEq.bind ?_ fun ok => ?_
  · cases acc with
    | Read t => cases t with
      | Data => exact StateEq.bind (pureSail_canR _).toStateEq fun _ => StateEq.pure _
      | Tagged => exact StateEq.internal_error _ _ _
    | Write t => cases t with
      | Data => exact StateEq.bind (pureSail_canW _).toStateEq fun _ => StateEq.pure _
      | Tagged => exact StateEq.internal_error _ _ _
    | ReadWrite p => cases p with | mk t1 t2 => cases t1 <;> cases t2 <;> first
      | exact StateEq.bind (pureSail_canR _).toStateEq fun _ =>
          StateEq.bind (pureSail_canW _).toStateEq fun _ => StateEq.pure _
      | exact StateEq.internal_error _ _ _
    | Cache c => cases c with
      | CleanFlush | Inval =>
        exact StateEq.bind (pureSail_canR _).toStateEq fun _ =>
          StateEq.bind (pureSail_canW _).toStateEq fun _ => StateEq.pure _
      | Zero => exact StateEq.bind (pureSail_canW _).toStateEq fun _ => StateEq.pure _
    | InstructionFetch _ => exact StateEq.internal_error _ _ _
  · rcases ok with ⟨_, _, _⟩
    dsimp only
    have hany : StateEq (anyByteInCapBounds auth_cap (bits_of_virtaddr newAddr) width) := by
      unfold anyByteInCapBounds
      exact StateEq.bind (StateEq.sail_assert _ _) fun _ =>
        StateEq.bind (pureSail_getCapBounds _).toStateEq fun b => by cases b <;> exact StateEq.pure _
    exact StateEq.bind
      (StateEq.andM (StateEq.pure _) (StateEq.andM (StateEq.pure _) (StateEq.andM (StateEq.pure _)
        (StateEq.andM (StateEq.pure _) (StateEq.andM
          (StateEq.orM (StateEq.pure _) (pureSail_capBoundsInfinite _).toStateEq)
          (StateEq.andM hany (StateEq.orM (StateEq.pure _) (pureSail_inCapBounds _ _ _).toStateEq)))))))
      fun _ => StateEq.ite (StateEq.pure _) (StateEq.pure _)

private theorem countTrailingZeros_lt_64 {x : BitVec 64} (hne : x ≠ 0#64) :
    BitVec.countTrailingZeros x < 64 := by
  have hrev : x.reverse ≠ 0#64 := fun h => hne (by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have h1 := congrArg (fun bv : BitVec 64 => bv[63 - i]'(by omega)) h
    simp only [BitVec.getElem_reverse, BitVec.getElem_zero] at h1
    have hsub : 63 - (63 - i) = i := by omega
    simpa [BitVec.getMsbD, show 63 - i < 64 by omega, hsub, BitVec.getLsbD_eq_getElem hi] using h1)
  have hclz : x.reverse.clz < BitVec.ofNat 64 64 := BitVec.clz_lt_iff_ne_zero.mpr hrev
  unfold BitVec.countTrailingZeros BitVec.countLeadingZeros
  exact hclz

theorem split_misaligned_spec (vaddr : virtaddr) (width : Nat) :
    ∀ s res s', (split_misaligned vaddr width).run s = .ok res s' →
      s' = s ∧ (width ≤ 2 ^ 64 - 16 → res.2.toNat ≤ 2 ^ 64 - 16) := by
  intro s res s' h
  unfold split_misaligned at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h
    exact ⟨rfl, fun hw => by dsimp only; omega⟩
  · rename_i hnot_aligned
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h
      exact ⟨rfl, fun _ => by dsimp only; omega⟩
    · sail_step h => _, s1, ha
      obtain ⟨hassert, hs1⟩ := sail_assert_ok_elim ha
      rw [hs1] at h
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h
      refine ⟨rfl, fun hw => ?_⟩
      dsimp only
      let bpa : Int := (2 : Int) ^ ((BitVec.countTrailingZeros (bits_of_virtaddr vaddr) : Nat) : Int)
      have hpow : 0 < bpa := Int.pow_pos (by omega)
      rcases Nat.eq_zero_or_pos width with rfl | hw_pos
      · have hne : bits_of_virtaddr vaddr ≠ 0#64 := by
          intro hzero
          apply hnot_aligned
          cases vaddr with | Virtaddr a =>
          simp only [bits_of_virtaddr] at hzero
          subst hzero
          simp [is_aligned_vaddr, BitVec.toNatInt]
        have hlt64 : BitVec.countTrailingZeros (bits_of_virtaddr vaddr) < 64 :=
          countTrailingZeros_lt_64 hne
        have hle63 : BitVec.countTrailingZeros (bits_of_virtaddr vaddr) ≤ 63 := by omega
        have hbpa_le : bpa.toNat ≤ 2 ^ 63 := by
          change ((2 : Int) ^ (BitVec.countTrailingZeros (bits_of_virtaddr vaddr))).toNat ≤ 2 ^ 63
          have hpow_nat : ((2 : Int) ^ (BitVec.countTrailingZeros (bits_of_virtaddr vaddr))).toNat =
              2 ^ (BitVec.countTrailingZeros (bits_of_virtaddr vaddr)) := by
            norm_cast
          rw [hpow_nat]
          exact Nat.pow_le_pow_right (by omega) hle63
        omega
      · have hq_nonneg : 0 ≤ Int.tdiv (width : Int) bpa := Int.tdiv_nonneg (by omega) (by omega)
        have hprod_nonneg : 0 ≤ Int.tdiv (width : Int) bpa * bpa := Int.mul_nonneg hq_nonneg (by omega)
        have hmul_nat : width = (Int.tdiv (width : Int) bpa * bpa).toNat := by
          simpa [bpa, beq_iff_eq] using hassert
        have hmul : (width : Int) = Int.tdiv (width : Int) bpa * bpa := by omega
        have hq_pos : 0 < Int.tdiv (width : Int) bpa := by
          by_cases hpos : 0 < Int.tdiv (width : Int) bpa
          · exact hpos
          · have hle0 : Int.tdiv (width : Int) bpa ≤ 0 := by omega
            have hprod : Int.tdiv (width : Int) bpa * bpa ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg hle0 (by omega)
            omega
        have hbytes_le : bpa ≤ (width : Int) := by
          have h1 : 1 * bpa ≤ Int.tdiv (width : Int) bpa * bpa :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        omega

/-- `vmem_read` satisfies `NonCapRel` for ANY `width : Nat` (zero preconditions, zero loop assumptions, both Svade & Svadu!). -/
theorem nonCapRel_vmem_read (htag : TagRamContract) (hplat : PlatformExterns)
    (rs : regidx) (offset : BitVec 64) (width : Nat)
    (acc : AccessType ext_access_type) (aq rl res : Bool) :
    NonCapRel (vmem_read rs offset width acc aq rl res) := by
  unfold vmem_read
  refine NonCapRelME.run ?_
  refine NonCapRelME.bind
    (NonCapRelME.bind (NonCapRelME.lift (stateEq_ext_data_get_addr rs offset acc width).toNonCapRel) fun r => by
      cases r with
      | Ext_DataAddr_OK v => exact NonCapRelME.pure v
      | Ext_DataAddr_Error e => exact NonCapRelME.throw _)
    fun vaddr => ?_
  refine NonCapRelME.bind
    (NonCapRelME.ite
      (NonCapRelME.ite (NonCapRelME.throw _) (NonCapRelME.pure ()))
      (NonCapRelME.ite (NonCapRelME.throw _) (NonCapRelME.pure ())))
    fun _ => ?_
  refine NonCapRelME.bind_lift_spec (split_misaligned_spec vaddr width) fun ⟨n, bytes⟩ _ => ?_
  dsimp only
  unfold misaligned_order
  split
  · -- Decreasing: first = n - 1, last = 0, step = -1
    refine NonCapRelME.bind ?_ (fun _ => NonCapRelME.pure _)
    refine NonCapRelME.bind
      (NonCapRelME.forIn_loop_terminating
        (Inv := fun _ => True) (measure := fun st => st.2.2) _ ?_ ?_ _ trivial)
      (fun _ => NonCapRelME.pure _)
    · intro ⟨data, finished, i⟩ _
      refine NonCapRelME.bind
        (NonCapRelME.bind (NonCapRelME.lift (nonCapRel_translateAddr htag hplat _ _)) fun tr => by
          cases tr with
          | Err _ => exact NonCapRelME.throw _
          | Ok p =>
            rcases p with ⟨paddr, pbmt, _⟩
            refine NonCapRelME.bind (NonCapRelME.lift (stateEq_mem_read _ _ _ _ _ _ _).toNonCapRel) fun mr => by
              cases mr with
              | Err _ => exact NonCapRelME.throw _
              | Ok _ =>
                exact NonCapRelME.bind
                  (NonCapRelME.ite (NonCapRelME.lift (hplat.load_reservation_capState _).toNonCapRel) (NonCapRelME.pure ()))
                  fun _ => NonCapRelME.pure _)
        fun _ => by
          dsimp only
          split <;> exact NonCapRelME.bind (NonCapRelME.pure _) fun _ =>
            NonCapRelME.ite (NonCapRelME.pure _) (NonCapRelME.bind (NonCapRelME.pure _) fun _ => NonCapRelME.pure _)
    · intro ⟨data, finished, i⟩ st ⟨d', f', i'⟩ st' _ hstep
      sail_step hstep => r1, s1, _
      cases r1 with
      | error _ => cases (pure_ok_iff.mp hstep).1
      | ok data' =>
        simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                   EStateM.run, EStateM.pure, EStateM.bind] at hstep
        by_cases hi0 : i = 0
        · simp [hi0, EStateM.pure] at hstep
        · have hbeq : (i == (0 : Int).toNat) = false := beq_false_of_ne (by simpa using hi0)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep
            dsimp only
            exact ⟨trivial, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep
            cases hstep
  · -- Increasing: first = 0, last = n - 1, step = 1
    refine NonCapRelME.bind ?_ (fun _ => NonCapRelME.pure _)
    refine NonCapRelME.bind
      (NonCapRelME.forIn_loop_terminating
        (Inv := fun st => st.2.2 ≤ (n - 1).toNat)
        (measure := fun st => (n - 1).toNat - st.2.2) _ ?_ ?_ _ (Nat.zero_le _))
      (fun _ => NonCapRelME.pure _)
    · intro ⟨data, finished, i⟩ _
      refine NonCapRelME.bind
        (NonCapRelME.bind (NonCapRelME.lift (nonCapRel_translateAddr htag hplat _ _)) fun tr => by
          cases tr with
          | Err _ => exact NonCapRelME.throw _
          | Ok p =>
            rcases p with ⟨paddr, pbmt, _⟩
            refine NonCapRelME.bind (NonCapRelME.lift (stateEq_mem_read _ _ _ _ _ _ _).toNonCapRel) fun mr => by
              cases mr with
              | Err _ => exact NonCapRelME.throw _
              | Ok _ =>
                exact NonCapRelME.bind
                  (NonCapRelME.ite (NonCapRelME.lift (hplat.load_reservation_capState _).toNonCapRel) (NonCapRelME.pure ()))
                  fun _ => NonCapRelME.pure _)
        fun _ => by
          dsimp only
          split <;> exact NonCapRelME.bind (NonCapRelME.pure _) fun _ =>
            NonCapRelME.ite (NonCapRelME.pure _) (NonCapRelME.bind (NonCapRelME.pure _) fun _ => NonCapRelME.pure _)
    · intro ⟨data, finished, i⟩ st ⟨d', f', i'⟩ st' hle hstep
      sail_step hstep => r1, s1, _
      cases r1 with
      | error _ => cases (pure_ok_iff.mp hstep).1
      | ok data' =>
        simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                   EStateM.run, EStateM.pure, EStateM.bind] at hstep
        by_cases hil : i = (n - 1).toNat
        · simp [hil, EStateM.pure] at hstep
        · have hbeq : (i == (n - 1).toNat) = false := beq_false_of_ne hil
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep
            dsimp only at hle ⊢
            exact ⟨by omega, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep
            cases hstep

/-- `vmem_write_addr` satisfies `NonCapRel` for any `width ≤ 2^64 - 16` (zero loop assumptions, both Svade & Svadu!). -/
theorem nonCapRel_vmem_write_addr (htag : TagRamContract) (hplat : PlatformExterns)
    (vaddr : virtaddr) (width : Nat) (hw_bound : width ≤ 2 ^ 64 - 16)
    (data : BitVec (8 * width)) (acc : AccessType ext_access_type) (aq rl res : Bool) :
    NonCapRel (vmem_write_addr vaddr width data acc aq rl res) := by
  unfold vmem_write_addr
  refine NonCapRelME.run ?_
  refine NonCapRelME.bind_lift_spec (split_misaligned_spec vaddr width) fun ⟨n, bytes⟩ hbytes => ?_
  have hb_nat_bound : bytes.toNat ≤ 2 ^ 64 - 16 := hbytes hw_bound
  dsimp only
  unfold misaligned_order
  split
  · refine NonCapRelME.bind ?_ (fun _ => NonCapRelME.pure _)
    refine NonCapRelME.bind
      (NonCapRelME.forIn_loop_terminating
        (Inv := fun _ => True) (measure := fun st => st.2.1) _ ?_ ?_ _ trivial)
      (fun _ => NonCapRelME.pure _)
    · intro ⟨finished, i, ws⟩ _
      refine NonCapRelME.bind
        (NonCapRelME.bind (NonCapRelME.lift (nonCapRel_translateAddr htag hplat _ _)) fun tr => by
          cases tr with
          | Err _ => exact NonCapRelME.throw _
          | Ok p =>
            rcases p with ⟨paddr, pbmt, _⟩
            refine NonCapRelME.ite ?_ ?_
            · exact NonCapRelME.bind (NonCapRelME.lift (NonCapRel.readReg _)) fun _ =>
                NonCapRelME.bind (NonCapRelME.lift stateEq_cur_privilege.toNonCapRel) fun _ =>
                NonCapRelME.bind (NonCapRelME.lift (stateEq_effectivePrivilege _ _ _).toNonCapRel) fun effPriv =>
                NonCapRelME.bind (NonCapRelME.lift (stateEq_phys_access_check _ _ _ _ _ _).toNonCapRel) fun pac => by
                  cases pac with
                  | some _ => exact NonCapRelME.throw _
                  | none => exact NonCapRelME.pure false
            · refine NonCapRelME.bind (NonCapRelME.lift (stateEq_mem_write_ea _ _ _ _ _).toNonCapRel) fun ea => ?_
              cases ea with
              | Err _ => exact NonCapRelME.throw _
              | Ok _ =>
                exact NonCapRelME.bind
                  (NonCapRelME.lift (NonCapRel.mem_write_value_false htag hplat pbmt paddr bytes.toNat hb_nat_bound _ aq rl res))
                  fun mw => by
                    cases mw with
                    | Err _ => exact NonCapRelME.throw _
                    | Ok _ => exact NonCapRelME.pure _)
        fun _ => by
          dsimp only
          split <;> exact NonCapRelME.bind (NonCapRelME.pure _) fun _ =>
            NonCapRelME.ite (NonCapRelME.pure _) (NonCapRelME.bind (NonCapRelME.pure _) fun _ => NonCapRelME.pure _)
    · intro ⟨finished, i, ws⟩ st ⟨f', i', ws'⟩ st' _ hstep
      sail_step hstep => r1, s1, _
      cases r1 with
      | error _ => cases (pure_ok_iff.mp hstep).1
      | ok ws1 =>
        simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                   EStateM.run, EStateM.pure, EStateM.bind] at hstep
        by_cases hi0 : i = 0
        · simp [hi0, EStateM.pure] at hstep
        · have hbeq : (i == (0 : Int).toNat) = false := beq_false_of_ne (by simpa using hi0)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep
            dsimp only
            exact ⟨trivial, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep
            cases hstep
  · refine NonCapRelME.bind ?_ (fun _ => NonCapRelME.pure _)
    refine NonCapRelME.bind
      (NonCapRelME.forIn_loop_terminating
        (Inv := fun st => st.2.1 ≤ (n - 1).toNat)
        (measure := fun st => (n - 1).toNat - st.2.1) _ ?_ ?_ _ (Nat.zero_le _))
      (fun _ => NonCapRelME.pure _)
    · intro ⟨finished, i, ws⟩ _
      refine NonCapRelME.bind
        (NonCapRelME.bind (NonCapRelME.lift (nonCapRel_translateAddr htag hplat _ _)) fun tr => by
          cases tr with
          | Err _ => exact NonCapRelME.throw _
          | Ok p =>
            rcases p with ⟨paddr, pbmt, _⟩
            refine NonCapRelME.ite ?_ ?_
            · exact NonCapRelME.bind (NonCapRelME.lift (NonCapRel.readReg _)) fun _ =>
                NonCapRelME.bind (NonCapRelME.lift stateEq_cur_privilege.toNonCapRel) fun _ =>
                NonCapRelME.bind (NonCapRelME.lift (stateEq_effectivePrivilege _ _ _).toNonCapRel) fun effPriv =>
                NonCapRelME.bind (NonCapRelME.lift (stateEq_phys_access_check _ _ _ _ _ _).toNonCapRel) fun pac => by
                  cases pac with
                  | some _ => exact NonCapRelME.throw _
                  | none => exact NonCapRelME.pure false
            · refine NonCapRelME.bind (NonCapRelME.lift (stateEq_mem_write_ea _ _ _ _ _).toNonCapRel) fun ea => ?_
              cases ea with
              | Err _ => exact NonCapRelME.throw _
              | Ok _ =>
                exact NonCapRelME.bind
                  (NonCapRelME.lift (NonCapRel.mem_write_value_false htag hplat pbmt paddr bytes.toNat hb_nat_bound _ aq rl res))
                  fun mw => by
                    cases mw with
                    | Err _ => exact NonCapRelME.throw _
                    | Ok _ => exact NonCapRelME.pure _)
        fun _ => by
          dsimp only
          split <;> exact NonCapRelME.bind (NonCapRelME.pure _) fun _ =>
            NonCapRelME.ite (NonCapRelME.pure _) (NonCapRelME.bind (NonCapRelME.pure _) fun _ => NonCapRelME.pure _)
    · intro ⟨finished, i, ws⟩ st ⟨f', i', ws'⟩ st' hle hstep
      sail_step hstep => r1, s1, _
      cases r1 with
      | error _ => cases (pure_ok_iff.mp hstep).1
      | ok ws1 =>
        simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                   EStateM.run, EStateM.pure, EStateM.bind] at hstep
        by_cases hil : i = (n - 1).toNat
        · simp [hil, EStateM.pure] at hstep
        · have hbeq : (i == (n - 1).toNat) = false := beq_false_of_ne hil
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep
            dsimp only at hle ⊢
            exact ⟨by omega, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep
            cases hstep

/-- `vmem_write` satisfies `NonCapRel` for any `width ≤ 2^64 - 16`. -/
theorem nonCapRel_vmem_write (htag : TagRamContract) (hplat : PlatformExterns)
    (rs_addr : regidx) (offset : BitVec 64) (width : Nat)
    (hw_bound : width ≤ 2 ^ 64 - 16)
    (data : BitVec (8 * width)) (acc : AccessType ext_access_type) (aq rl res : Bool) :
    NonCapRel (vmem_write rs_addr offset width data acc aq rl res) := by
  unfold vmem_write
  refine NonCapRelME.run ?_
  refine NonCapRelME.bind
    (NonCapRelME.bind (NonCapRelME.lift (stateEq_ext_data_get_addr rs_addr offset acc width).toNonCapRel) fun r => by
      cases r with
      | Ext_DataAddr_OK v => exact NonCapRelME.pure v
      | Ext_DataAddr_Error e => exact NonCapRelME.throw _)
    fun vaddr => ?_
  exact NonCapRelME.ite (NonCapRelME.pure _)
    (NonCapRelME.lift (nonCapRel_vmem_write_addr htag hplat vaddr width hw_bound data acc aq rl res))

/-! ### 5. Width-Bound Specifications for Vector & Cache-Block Stores -/

theorem vlewidth_bytesnumber_bound (w : vlewidth) :
    (vlewidth_bytesnumber_forwards w).toNat ≤ 2 ^ 64 - 16 := by
  cases w <;> decide

theorem get_sew_bytes_spec :
    ∀ s b s', (get_sew_bytes ()).run s = .ok b s' → s' = s ∧ b.toNat ≤ 2 ^ 64 - 16 := by
  intro s b s' h
  unfold get_sew_bytes get_sew get_sew_pow sew_pow_val_forwards at h
  obtain ⟨sew, s1, hsew, h⟩ := bind_ok_elim h
  obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h
  obtain ⟨sp, s2, hsp, hsew⟩ := bind_ok_elim hsew
  obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hsew
  obtain ⟨v, s3, hv, hsp⟩ := bind_ok_elim hsp
  obtain ⟨_, hs3⟩ := readReg_ok_elim hv
  rw [hs3] at hsp
  obtain ⟨y, s4, hy, hsp⟩ := bind_ok_elim hsp
  obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hy
  dsimp only at hsp
  split at hsp
  all_goals
    try (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hsp; exact ⟨rfl, by decide⟩)
    try (obtain ⟨_, _, ha, _⟩ := bind_ok_elim hsp; obtain ⟨hc, _⟩ := sail_assert_ok_elim ha; cases hc)

/-! ### 6. Additional Sail Primitive `NonCapRel` & `StateEq` Lemmas -/

theorem NonCapRel.throw_error {α : Type} (e : Sail.Error exception) :
    NonCapRel (EStateM.throw e : SailM α) := fun _ _ _ h => by
  simp [EStateM.run, EStateM.throw] at h

theorem NonCapRel.monadExcept_throw {α : Type} (e : Sail.Error exception) :
    NonCapRel (MonadExcept.throw e : SailM α) :=
  NonCapRel.throw_error e

theorem NonCapRel.throwThe_error {α : Type} (e : Sail.Error exception) :
    NonCapRel (throwThe (Sail.Error exception) e : SailM α) :=
  NonCapRel.throw_error e

theorem NonCapRelME.throw_error {ε α : Type} (e : Sail.Error exception) :
    NonCapRelME (MonadExceptOf.throw e : SailME ε α) := fun s _ s' h => by
  rw [(pure_ok_iff.mp h).2]; exact NonCapStep.refl _

theorem NonCapRelME.monadExcept_throw {ε α : Type} (e : Sail.Error exception ⊕ ε) :
    NonCapRelME (MonadExceptOf.throw (ε := Sail.Error exception ⊕ ε) e : SailME ε α) := fun s _ s' h => by
  rw [(pure_ok_iff.mp h).2]; exact NonCapStep.refl _

theorem NonCapRelME.throw_top {ε α : Type} (e : Sail.Error exception) :
    NonCapRelME (MonadExcept.throw e : SailME ε α) :=
  NonCapRelME.throw_error e

theorem NonCapRelME.internal_error {ε α : Type} (f : String) (l : Int) (msg : String) :
    NonCapRelME (internal_error f l msg : SailME ε α) := fun _ _ _ h =>
  False.elim (internal_error_not_ok h)

theorem NonCapRelME.map_error {ε ε' α : Type} (f : (Sail.Error exception ⊕ ε) → (Sail.Error exception ⊕ ε'))
    {m : SailME ε α} (hm : NonCapRelME m) :
    NonCapRelME (ExceptT.map_error m f) := by
  intro s r s' h
  unfold ExceptT.map_error ExceptT.run at h
  obtain ⟨r1, s1, h1, h2⟩ := bind_ok_elim h
  have hs := hm s r1 s1 h1
  cases r1 with
  | ok a => obtain ⟨_, hs'⟩ := pure_ok_iff.mp h2; rw [← hs']; exact hs
  | error e => obtain ⟨_, hs'⟩ := pure_ok_iff.mp h2; rw [← hs']; exact hs

theorem StateEq.choose (p : Sail.Primitive) :
    StateEq (PreSail.choose (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) p) := by
  intro s a s' h
  simp [PreSail.choose, modifyGet, MonadStateOf.modifyGet, EStateM.run, EStateM.modifyGet] at h
  obtain ⟨_, rfl⟩ := h
  cases s; rfl

theorem NonCapRel.choose (p : Sail.Primitive) :
    NonCapRel (PreSail.choose (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) p) :=
  (StateEq.choose p).toNonCapRel

theorem NonCapRel.undefined_unit (u : Unit) : NonCapRel (LeanRV64D.undefined_unit u) :=
  NonCapRel.pure ()

theorem NonCapRel.undefined_bit (u : Unit) : NonCapRel (LeanRV64D.undefined_bit u) :=
  NonCapRel.choose .bit

theorem NonCapRel.undefined_bool (u : Unit) : NonCapRel (LeanRV64D.undefined_bool u) :=
  NonCapRel.choose .bool

theorem NonCapRel.undefined_int (u : Unit) : NonCapRel (LeanRV64D.undefined_int u) :=
  NonCapRel.choose .int

theorem NonCapRel.undefined_nat (u : Unit) : NonCapRel (LeanRV64D.undefined_nat u) :=
  NonCapRel.choose .nat

theorem NonCapRel.undefined_string (u : Unit) : NonCapRel (LeanRV64D.undefined_string u) :=
  NonCapRel.choose .string

theorem NonCapRel.undefined_bitvector (n : Nat) : NonCapRel (LeanRV64D.undefined_bitvector n) :=
  NonCapRel.choose (.bitvector n)

theorem NonCapRel.undefined_range (lo hi : Int) : NonCapRel (LeanRV64D.undefined_range lo hi) :=
  NonCapRel.bind (NonCapRel.choose .int) fun _ => NonCapRel.pure _

theorem NonCapRel.undefined_vector {α : Type} (n : Nat) (a : α) :
    NonCapRel (LeanRV64D.undefined_vector n a) :=
  NonCapRel.pure _

theorem NonCapRel.internal_pick {α : Type} (l : List α) : NonCapRel (LeanRV64D.internal_pick l) := by
  cases l with
  | nil => exact fun _ _ _ h => by simp [LeanRV64D.internal_pick, PreSail.internal_pick, EStateM.run] at h
  | cons a as => exact NonCapRel.bind (NonCapRel.choose _) fun _ => NonCapRel.pure _

theorem NonCapRel.sail_barrier {α : Type} (x : α) :
    NonCapRel (PreSail.sail_barrier (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) x) :=
  NonCapRel.pure ()

theorem NonCapRel.sail_cache_op (x : Unit) :
    NonCapRel (LeanRV64D.ConcurrencyInterfaceV1.sail_cache_op x) :=
  NonCapRel.pure ()

theorem NonCapRel.sail_tlbi (x : Unit) :
    NonCapRel (LeanRV64D.ConcurrencyInterfaceV1.sail_tlbi x) :=
  NonCapRel.pure ()

theorem NonCapRel.readRegRef {α : Type} (r : @RegisterRef Register RegisterType α) :
    NonCapRel (PreSail.readRegRef (c := trivialChoiceSource) (ue := exception) r) := by
  cases r; exact NonCapRel.readReg _

theorem NonCapRel.reg_deref {α : Type} (r : @RegisterRef Register RegisterType α) :
    NonCapRel (PreSail.reg_deref (c := trivialChoiceSource) (ue := exception) r) := by
  cases r; exact NonCapRel.readReg _

theorem NonCapRel.get_cycle_count (u : Unit) :
    NonCapRel (PreSail.get_cycle_count (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) := by
  intro s a s' h
  simp [PreSail.get_cycle_count, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get,
        EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h
  obtain ⟨_, rfl⟩ := h
  exact NonCapStep.refl _

theorem NonCapRel.seqLeft {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : NonCapRel m1) (h2 : NonCapRel m2) : NonCapRel (m1 <* m2) :=
  NonCapRel.bind h1 fun a => NonCapRel.bind h2 fun _ => NonCapRel.pure a

theorem NonCapRelME.seqLeft {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : NonCapRelME m1) (h2 : NonCapRelME m2) : NonCapRelME (m1 <* m2) :=
  NonCapRelME.bind h1 fun a => NonCapRelME.bind h2 fun _ => NonCapRelME.pure a

end CheriProofs
