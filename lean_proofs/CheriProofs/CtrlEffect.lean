/-
  CheriProofs.CtrlEffect
  ======================
  Relational effect predicate (`PureCtrlStep`, `PureCtrlRel`, `PureCtrlRelME`)
  for instructions and Sail helpers that simultaneously preserve:
    - `NonCapStep` (all capability registers, mode registers, and tagged RAM slots),
    - `CtrlRegsEq` (all `isCtrlReg` registers and all non-`FS`/`VS`/`SD` bits of `mstatus`),
    - `TlbEq` (the hardware `tlb` register), and
    - `MemTagsEq` (all raw RAM bytes and all tag-RAM bits).

  Also proves `PureCtrlRel` for `dirty_fd_context`, `dirty_v_context`, and
  `vmem_read` (under Svade, `plat_enable_dirty_update = false`).
-/

import CheriProofs.NonCapEffect

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Protected Registers & `PureCtrlStep` / `PureCtrlRel` / `PureCtrlRelME` -/

/-- Registers that cannot be modified by `PureCtrlStep` (except untagged canonical
    writes to unprivileged non-`PCC` cap registers and `FS`/`VS`/`SD` in `mstatus`). -/
def isProtectedReg (r : Register) : Bool :=
  isCapOrModeReg r || isCtrlReg r || (r == Register.mstatus) || (r == Register.tlb)

/-- Reflexive, transitive state relation preserving capability state, control CSRs
    (including non-`FS`/`VS`/`SD` bits of `mstatus`), `tlb`, raw RAM bytes, and tags. -/
def PureCtrlStep (s s' : State) : Prop :=
  NonCapStep s s' ∧ CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEq s s'

theorem PureCtrlStep.refl (s : State) : PureCtrlStep s s :=
  ⟨NonCapStep.refl s, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s⟩

theorem PureCtrlStep.trans {s1 s2 s3 : State}
    (h12 : PureCtrlStep s1 s2) (h23 : PureCtrlStep s2 s3) : PureCtrlStep s1 s3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩

/-- Every successful run of `m : SailM α` satisfies `PureCtrlStep s s'`. -/
def PureCtrlRel {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' → PureCtrlStep s s'

/-- `SailME` counterpart of `PureCtrlRel`. -/
def PureCtrlRelME {ε α : Type} (m : SailME ε α) : Prop :=
  ∀ s r s', (ExceptT.run m).run s = EStateM.Result.ok r s' → PureCtrlStep s s'

/-! ### 2. Algebraic Combinators for `PureCtrlRel` & `PureCtrlRelME` -/

theorem StateEq.toPureCtrlRel {α : Type} {m : SailM α} (h : StateEq m) : PureCtrlRel m :=
  fun s a s' hrun => by rw [h s a s' hrun]; exact PureCtrlStep.refl s

theorem PreservesCapState.toPureCtrlRel_of_tlbEq {α : Type} {m : SailM α}
    (hc : PreservesCapState m) (ht : ∀ s a s', m.run s = .ok a s' → TlbEq s s') :
    PureCtrlRel m := fun s a s' hrun => by
  obtain ⟨hcap, _, hmode, hctrl, hmem, htags⟩ := hc s a s' hrun
  refine ⟨⟨fun r hr => Or.inl (hcap r hr).symm, hmode, fun addr v o _ hrt hrb =>
      ⟨(htags _ true).mp hrt, (readBytes_congr 16 addr.toNat s' s (fun _ _ => by rw [hmem]) (v, o)).mp hrb⟩⟩,
    hctrl, ht s a s' hrun, ⟨hmem, htags⟩⟩

theorem pureCtrlRel_translateAddr (hdu : Functions.plat_enable_dirty_update = false)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) :
    PureCtrlRel (translateAddr vAddr ac) :=
  (stateEq_translateAddr_of_svade hdu vAddr ac).toPureCtrlRel

theorem PureCtrlRel.pure {α : Type} (a : α) : PureCtrlRel (Pure.pure a : SailM α) :=
  (StateEq.pure a).toPureCtrlRel

theorem PureCtrlRel.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : PureCtrlRel m) (hf : ∀ a, PureCtrlRel (f a)) : PureCtrlRel (m >>= f) :=
  fun s b s' hrun => by
    sail_step hrun => a, s1, h1
    exact (hm s a s1 h1).trans (hf a s1 b s' hrun)

theorem PureCtrlRel.ite_ctx {α : Type} {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → PureCtrlRel t) (he : ¬ c → PureCtrlRel e) : PureCtrlRel (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem PureCtrlRel.dite {α : Type} {c : Prop} [Decidable c] {t : c → SailM α} {e : ¬ c → SailM α}
    (ht : ∀ h, PureCtrlRel (t h)) (he : ∀ h, PureCtrlRel (e h)) :
    PureCtrlRel (if h : c then t h else e h) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact ht hc
  · simp only [hc, ↓reduceDIte]; exact he hc

theorem PureCtrlRel.cond_ctx {α : Type} {b : Bool} {t e : SailM α}
    (ht : b = true → PureCtrlRel t) (he : b = false → PureCtrlRel e) :
    PureCtrlRel (cond b t e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem PureCtrlRel.seqRight {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : PureCtrlRel m1) (h2 : PureCtrlRel m2) : PureCtrlRel (m1 *> m2) :=
  PureCtrlRel.bind h1 fun _ => h2

theorem PureCtrlRel.seqLeft {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : PureCtrlRel m1) (h2 : PureCtrlRel m2) : PureCtrlRel (m1 <* m2) :=
  PureCtrlRel.bind h1 fun a => PureCtrlRel.bind h2 fun _ => PureCtrlRel.pure a

theorem PureCtrlRel.map {α β : Type} (f : α → β) {m : SailM α} (hm : PureCtrlRel m) :
    PureCtrlRel (f <$> m) := fun s b s' h => by
  change (EStateM.bind m (fun a => EStateM.pure (f a))).run s = .ok b s' at h
  sail_step h => a, s1, h1
  obtain ⟨_, rfl⟩ := pure_ok_iff.mp h
  exact hm s a s1 h1

theorem PureCtrlRel.bind_sail_assert {α : Type} {c : Bool} {msg : String} {f : Unit → SailM α}
    (hf : c = true → PureCtrlRel (f ())) : PureCtrlRel (LeanRV64D.sail_assert c msg >>= f) :=
  fun s a s' h => by
    obtain ⟨u, s1, ha, h2⟩ := bind_ok_elim h
    obtain ⟨hc, rfl⟩ := sail_assert_ok_elim ha
    exact hf hc _ a s' h2

theorem PureCtrlRel.bind_spec {α β : Type} {P : α → Prop} {m : SailM α} {f : α → SailM β}
    (hm : ∀ s a s', m.run s = .ok a s' → s' = s ∧ P a)
    (hf : ∀ a, P a → PureCtrlRel (f a)) : PureCtrlRel (m >>= f) := fun s b s' h => by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok_elim h
  obtain ⟨rfl, hpa⟩ := hm s a s1 h1
  exact hf a hpa _ b s' h2

theorem PureCtrlRel.andM {m1 m2 : SailM Bool} (h1 : PureCtrlRel m1) (h2 : PureCtrlRel m2) :
    PureCtrlRel (m1 <&&> m2) :=
  PureCtrlRel.bind h1 fun b => by cases b; exact PureCtrlRel.pure false; exact h2

theorem PureCtrlRel.orM {m1 m2 : SailM Bool} (h1 : PureCtrlRel m1) (h2 : PureCtrlRel m2) :
    PureCtrlRel (m1 <||> m2) :=
  PureCtrlRel.bind h1 fun b => by cases b; exact h2; exact PureCtrlRel.pure true

theorem PureCtrlRel.readReg (r : Register) : PureCtrlRel (LeanRV64D.readReg r) :=
  (StateEq.readReg r).toPureCtrlRel

theorem PureCtrlRel.sail_assert (b : Bool) (msg : String) :
    PureCtrlRel (LeanRV64D.sail_assert b msg) :=
  (StateEq.sail_assert b msg).toPureCtrlRel

theorem PureCtrlRel.internal_error {α : Type} (f : String) (l : Int) (msg : String) :
    PureCtrlRel (internal_error f l msg : SailM α) :=
  (StateEq.internal_error f l msg).toPureCtrlRel

theorem PureCtrlRel.sailThrow {α : Type} (e : exception) :
    PureCtrlRel (LeanRV64D.sailThrow e : SailM α) := fun _ _ _ h => by
  simp [LeanRV64D.sailThrow, PreSail.sailThrow, EStateM.run, EStateM.throw] at h

theorem PureCtrlRel.throw_error {α : Type} (e : Sail.Error exception) :
    PureCtrlRel (EStateM.throw e : SailM α) := fun _ _ _ h => by
  simp [EStateM.run, EStateM.throw] at h

theorem PureCtrlRel.monadExcept_throw {α : Type} (e : Sail.Error exception) :
    PureCtrlRel (MonadExcept.throw e : SailM α) := PureCtrlRel.throw_error e

theorem PureCtrlRel.throwThe_error {α : Type} (e : Sail.Error exception) :
    PureCtrlRel (throwThe (Sail.Error exception) e : SailM α) := PureCtrlRel.throw_error e

theorem PureCtrlRel.choose (p : Sail.Primitive) :
    PureCtrlRel (PreSail.choose (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) p) := by
  intro s a s' h
  simp [PreSail.choose, modifyGet, MonadStateOf.modifyGet, EStateM.run, EStateM.modifyGet] at h
  obtain ⟨_, rfl⟩ := h
  cases s; exact PureCtrlStep.refl _

theorem PureCtrlRel.undefined_unit (u : Unit) : PureCtrlRel (LeanRV64D.undefined_unit u) := PureCtrlRel.pure ()
theorem PureCtrlRel.undefined_bit (u : Unit) : PureCtrlRel (LeanRV64D.undefined_bit u) := PureCtrlRel.choose .bit
theorem PureCtrlRel.undefined_bool (u : Unit) : PureCtrlRel (LeanRV64D.undefined_bool u) := PureCtrlRel.choose .bool
theorem PureCtrlRel.undefined_int (u : Unit) : PureCtrlRel (LeanRV64D.undefined_int u) := PureCtrlRel.choose .int
theorem PureCtrlRel.undefined_nat (u : Unit) : PureCtrlRel (LeanRV64D.undefined_nat u) := PureCtrlRel.choose .nat
theorem PureCtrlRel.undefined_string (u : Unit) : PureCtrlRel (LeanRV64D.undefined_string u) := PureCtrlRel.choose .string
theorem PureCtrlRel.undefined_bitvector (n : Nat) : PureCtrlRel (LeanRV64D.undefined_bitvector n) := PureCtrlRel.choose (.bitvector n)
theorem PureCtrlRel.undefined_range (lo hi : Int) : PureCtrlRel (LeanRV64D.undefined_range lo hi) :=
  PureCtrlRel.bind (PureCtrlRel.choose .int) fun _ => PureCtrlRel.pure _
theorem PureCtrlRel.undefined_vector {α : Type} (n : Nat) (a : α) :
    PureCtrlRel (LeanRV64D.undefined_vector n a) := PureCtrlRel.pure _
theorem PureCtrlRel.internal_pick {α : Type} (l : List α) : PureCtrlRel (LeanRV64D.internal_pick l) := by
  cases l with
  | nil => exact fun _ _ _ h => by simp [LeanRV64D.internal_pick, PreSail.internal_pick, EStateM.run] at h
  | cons _ _ => exact PureCtrlRel.bind (PureCtrlRel.choose _) fun _ => PureCtrlRel.pure _
theorem PureCtrlRel.sail_barrier {α : Type} (x : α) :
    PureCtrlRel (PreSail.sail_barrier (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) x) :=
  PureCtrlRel.pure ()
theorem PureCtrlRel.sail_cache_op (x : Unit) :
    PureCtrlRel (LeanRV64D.ConcurrencyInterfaceV1.sail_cache_op x) := PureCtrlRel.pure ()
theorem PureCtrlRel.sail_tlbi (x : Unit) :
    PureCtrlRel (LeanRV64D.ConcurrencyInterfaceV1.sail_tlbi x) := PureCtrlRel.pure ()
theorem PureCtrlRel.readRegRef {α : Type} (r : @RegisterRef Register RegisterType α) :
    PureCtrlRel (PreSail.readRegRef (c := trivialChoiceSource) (ue := exception) r) := by
  cases r; exact PureCtrlRel.readReg _
theorem PureCtrlRel.reg_deref {α : Type} (r : @RegisterRef Register RegisterType α) :
    PureCtrlRel (PreSail.reg_deref (c := trivialChoiceSource) (ue := exception) r) := by
  cases r; exact PureCtrlRel.readReg _
theorem PureCtrlRel.get_cycle_count (u : Unit) :
    PureCtrlRel (PreSail.get_cycle_count (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) := by
  intro s a s' h
  simp [PreSail.get_cycle_count, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get,
        EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h
  obtain ⟨_, rfl⟩ := h
  exact PureCtrlStep.refl _

theorem PureCtrlRel.writeReg_unprotected (htag : TagRamContract) (r : Register)
    (hnc : isProtectedReg r = false) (v : RegisterType r) :
    PureCtrlRel (LeanRV64D.writeReg r v) := fun s _ s' hrun => by
  have hnc_cm : isCapOrModeReg r = false := by
    cases h : isCapOrModeReg r <;> simp [isProtectedReg, h] at hnc ⊢
  have hne_of : ∀ r', isProtectedReg r' = true → (r == r') = false := fun r' hr' =>
    beq_eq_false_iff_ne.mpr fun h => by subst h; rw [hnc] at hr'; cases hr'
  have hstep := NonCapRel.writeReg_nonCap htag r hnc_cm v s () s' hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs'] at hstep ⊢
  refine ⟨hstep, ⟨fun r' hr' => ?_, ?_⟩, ?_, ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩⟩
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_of r' (by simp [isProtectedReg, hr'])]
  · unfold MstatusCtrlEq; dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.mstatus (by decide)]
  · unfold TlbEq; dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.tlb (by decide)]

theorem PureCtrlRel.writeReg_untagged (htag : TagRamContract) (r : Register) (v : RegisterType r)
    (huc : RegValUntaggedCanon r v) : PureCtrlRel (LeanRV64D.writeReg r v) := fun s _ s' hrun => by
  have hstep := NonCapRel.writeReg_untagged htag r v huc s () s' hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs'] at hstep ⊢
  have hnc_ctrl : ∀ r', isCtrlReg r' = true → (r == r') = false := fun r' hr' =>
    beq_eq_false_iff_ne.mpr fun h => by
      subst h; cases r <;> simp [RegValUntaggedCanon, isCtrlReg] at huc hr'
  have hne_ms : (r == Register.mstatus) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; exact False.elim huc
  have hne_tlb : (r == Register.tlb) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; exact False.elim huc
  refine ⟨hstep, ⟨fun r' hr' => ?_, ?_⟩, ?_, ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩⟩
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hnc_ctrl r' hr']
  · unfold MstatusCtrlEq; dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_ms]
  · unfold TlbEq; dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_tlb]

theorem PureCtrlRel.wX_full_untagged (htag : TagRamContract) (r : regno) (v : Capability)
    (ht : v.tag = false) (hcan : CapCanonical v) :
    PureCtrlRel (LeanRV64D.Functions.wX_full r v) := by
  cases r; unfold wX_full; dsimp only; split
  · exact PureCtrlRel.pure ()
  all_goals exact (by apply PureCtrlRel.writeReg_untagged htag; exact ⟨ht, hcan⟩)

theorem PureCtrlRel.wX (htag : TagRamContract) (r : regno) (v : BitVec 64) :
    PureCtrlRel (LeanRV64D.Functions.wX r v) := by
  cases r with | Regno n =>
  unfold LeanRV64D.Functions.wX; dsimp only
  refine PureCtrlRel.bind (PureCtrlRel.wX_full_untagged htag _ _ rfl capCanonical_null_cap) fun _ => ?_
  split
  · exact (stateEq_xreg_write_callback _ _).toPureCtrlRel
  · exact PureCtrlRel.pure ()

theorem PureCtrlRel.wX_bits (htag : TagRamContract) (r : regidx) (v : BitVec 64) :
    PureCtrlRel (LeanRV64D.Functions.wX_bits r v) := by
  cases r; exact PureCtrlRel.wX htag _ v

theorem PureCtrlRel.set_next_pc (htag : TagRamContract) (pc : BitVec 64) :
    PureCtrlRel (LeanRV64D.Functions.set_next_pc pc) :=
  PureCtrlRel.writeReg_unprotected htag Register.nextPC rfl pc

theorem PureCtrlRelME.pure {ε α : Type} (a : α) : PureCtrlRelME (Pure.pure a : SailME ε α) :=
  fun s _ s' h => by rw [(pure_ok_iff.mp h).2]; exact PureCtrlStep.refl _

theorem PureCtrlRelME.throw {ε α : Type} (e : ε) : PureCtrlRelME (SailME.throw e : SailME ε α) :=
  fun s _ s' h => by rw [(pure_ok_iff.mp h).2]; exact PureCtrlStep.refl _

theorem PureCtrlRelME.throw_error {ε α : Type} (e : Sail.Error exception) :
    PureCtrlRelME (MonadExceptOf.throw e : SailME ε α) := fun s _ s' h => by
  rw [(pure_ok_iff.mp h).2]; exact PureCtrlStep.refl _

theorem PureCtrlRelME.monadExcept_throw {ε α : Type} (e : Sail.Error exception ⊕ ε) :
    PureCtrlRelME (MonadExceptOf.throw (ε := Sail.Error exception ⊕ ε) e : SailME ε α) := fun s _ s' h => by
  rw [(pure_ok_iff.mp h).2]; exact PureCtrlStep.refl _

theorem PureCtrlRelME.throw_top {ε α : Type} (e : Sail.Error exception) :
    PureCtrlRelME (MonadExcept.throw e : SailME ε α) :=
  PureCtrlRelME.throw_error e

theorem PureCtrlRelME.internal_error {ε α : Type} (f : String) (l : Int) (msg : String) :
    PureCtrlRelME (internal_error f l msg : SailME ε α) := fun _ _ _ h =>
  False.elim (internal_error_not_ok h)

theorem PureCtrlRelME.lift {ε α : Type} {m : SailM α} (hm : PureCtrlRel m) :
    PureCtrlRelME (liftM m : SailME ε α) := fun s r s' h => by
  sail_step h => a, s1, h1
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp h
  rw [← hs']; exact hm s a s1 h1

theorem PureCtrlRelME.bind {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    (hm : PureCtrlRelME m) (hf : ∀ a, PureCtrlRelME (f a)) : PureCtrlRelME (m >>= f) :=
  fun s r s' h => by
    sail_step h => e1, s1, h1
    have hstep1 := hm s e1 s1 h1
    cases e1 with
    | error _ => obtain ⟨_, hs'⟩ := pure_ok_iff.mp h; rw [← hs']; exact hstep1
    | ok a => exact hstep1.trans (hf a s1 r s' h)

theorem PureCtrlRelME.ite_ctx {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : c → PureCtrlRelME t) (he : ¬ c → PureCtrlRelME e) : PureCtrlRelME (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem PureCtrlRelME.ite {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : PureCtrlRelME t) (he : PureCtrlRelME e) : PureCtrlRelME (if c then t else e) :=
  PureCtrlRelME.ite_ctx (fun _ => ht) (fun _ => he)

theorem PureCtrlRelME.cond_ctx {ε α : Type} {b : Bool} {t e : SailME ε α}
    (ht : b = true → PureCtrlRelME t) (he : b = false → PureCtrlRelME e) :
    PureCtrlRelME (cond b t e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem PureCtrlRelME.seqRight {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : PureCtrlRelME m1) (h2 : PureCtrlRelME m2) : PureCtrlRelME (m1 *> m2) :=
  PureCtrlRelME.bind h1 fun _ => h2

theorem PureCtrlRelME.seqLeft {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : PureCtrlRelME m1) (h2 : PureCtrlRelME m2) : PureCtrlRelME (m1 <* m2) :=
  PureCtrlRelME.bind h1 fun a => PureCtrlRelME.bind h2 fun _ => PureCtrlRelME.pure a

theorem PureCtrlRelME.map {ε α β : Type} (f : α → β) {m : SailME ε α} (hm : PureCtrlRelME m) :
    PureCtrlRelME (f <$> m) := PureCtrlRelME.bind hm fun a => PureCtrlRelME.pure (f a)

theorem PureCtrlRelME.map_error {ε ε' α : Type} (f : (Sail.Error exception ⊕ ε) → (Sail.Error exception ⊕ ε'))
    {m : SailME ε α} (hm : PureCtrlRelME m) : PureCtrlRelME (ExceptT.map_error m f) := by
  intro s r s' h
  unfold ExceptT.map_error ExceptT.run at h
  obtain ⟨r1, s1, h1, h2⟩ := bind_ok_elim h
  have hs := hm s r1 s1 h1
  cases r1 <;> (obtain ⟨_, hs'⟩ := pure_ok_iff.mp h2; rw [← hs']; exact hs)

theorem PureCtrlRelME.dite {ε α : Type} {c : Prop} [Decidable c]
    {t : c → SailME ε α} {e : ¬ c → SailME ε α}
    (ht : ∀ h, PureCtrlRelME (t h)) (he : ∀ h, PureCtrlRelME (e h)) :
    PureCtrlRelME (if h : c then t h else e h) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact ht hc
  · simp only [hc, ↓reduceDIte]; exact he hc

theorem PureCtrlRelME.andM {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : PureCtrlRelME m1) (h2 : PureCtrlRelME m2) : PureCtrlRelME (m1 <&&> m2) :=
  PureCtrlRelME.bind h1 fun b => by cases b; exact PureCtrlRelME.pure false; exact h2

theorem PureCtrlRelME.orM {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : PureCtrlRelME m1) (h2 : PureCtrlRelME m2) : PureCtrlRelME (m1 <||> m2) :=
  PureCtrlRelME.bind h1 fun b => by cases b; exact h2; exact PureCtrlRelME.pure true

theorem PureCtrlRelME.run {α : Type} {m : SailME α α} (hm : PureCtrlRelME m) :
    PureCtrlRel (SailME.run m) := fun s a s' h => by
  sail_step h => r, s1, h1
  have hstep1 := hm s r s1 h1
  cases r with
  | ok _ => obtain ⟨_, hs'⟩ := pure_ok_iff.mp h; rw [← hs']; exact hstep1
  | error e =>
    cases e with
    | inl _ => simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at h
    | inr _ => obtain ⟨_, hs'⟩ := pure_ok_iff.mp h; rw [← hs']; exact hstep1

theorem PureCtrlRelME.bind_lift_spec {ε α β : Type} {P : α → Prop} {m : SailM α} {f : α → SailME ε β}
    (hm : ∀ s a s', m.run s = .ok a s' → s' = s ∧ P a)
    (hf : ∀ a, P a → PureCtrlRelME (f a)) :
    PureCtrlRelME ((liftM m : SailME ε α) >>= f) := fun s r s' h => by
  change (EStateM.bind (EStateM.bind m (fun a => EStateM.pure (Except.ok a)))
    (ExceptT.bindCont f)).run s = .ok r s' at h
  unfold EStateM.run EStateM.bind EStateM.pure at h
  cases hma : m s with
  | error _ _ => rw [hma] at h; cases h
  | ok a s2 =>
    obtain ⟨rfl, hpa⟩ := hm s a s2 hma
    rw [hma] at h
    exact hf a hpa _ r s' h

theorem PureCtrlRelME.bind_lift_sail_assert {ε α : Type} {c : Bool} {msg : String}
    {f : Unit → SailME ε α} (hf : c = true → PureCtrlRelME (f ())) :
    PureCtrlRelME ((liftM (LeanRV64D.sail_assert c msg) : SailME ε Unit) >>= f) :=
  PureCtrlRelME.bind_lift_spec
    (fun _ _ _ h => let ⟨hc, hs'⟩ := sail_assert_ok_elim h; ⟨hs', hc⟩)
    (fun _ hc => hf hc)

theorem PureCtrlRel.forIn'_intRange {β : Type} (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailM (ForInStep β))
    (hf : ∀ i hi b, PureCtrlRel (f i hi b)) :
    PureCtrlRel (ForIn'.forIn' r init f) :=
  fun _ _ _ h => intRange_forIn'_rel PureCtrlStep.refl PureCtrlStep.trans r init f
    (fun i hi b s step s' hr => hf i hi b s step s' hr) h

theorem PureCtrlRel.forIn_intRange {β : Type} (r : _root_.IntRange) (init : β)
    (f : Int → β → SailM (ForInStep β))
    (hf : ∀ i b, PureCtrlRel (f i b)) :
    PureCtrlRel (ForIn.forIn r init f) :=
  PureCtrlRel.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

theorem PureCtrlRelME.forIn'_intRange {ε β : Type} (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b, PureCtrlRelME (f i hi b)) :
    PureCtrlRelME (ForIn'.forIn' r init f) :=
  fun _ _ _ h => intRange_forIn'_rel_ME PureCtrlStep.refl PureCtrlStep.trans r init f
    (fun i hi b s res s' hr => hf i hi b s res s' hr) h

theorem PureCtrlRelME.forIn_intRange {ε β : Type} (r : _root_.IntRange) (init : β)
    (f : Int → β → SailME ε (ForInStep β))
    (hf : ∀ i b, PureCtrlRelME (f i b)) :
    PureCtrlRelME (ForIn.forIn r init f) :=
  PureCtrlRelME.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

/-! ### 3. `dirty_fd_context`, `dirty_v_context`, & `vmem_read` (Svade) -/

private theorem stateEq_csr_name_map_backwards_mstatus : StateEq (csr_name_map_backwards "mstatus") := by
  intro s a s' hrun
  unfold csr_name_map_backwards at hrun
  sail_step hrun => o, s1, ho
  have ho_pure : (pure (some 0x300#12) : SailM (Option (BitVec 12))).run s = .ok o s1 := ho
  obtain ⟨rfl, hs1⟩ := pure_ok_iff.mp ho_pure
  rw [← hs1] at hrun
  exact (pure_ok_iff.mp hrun).2.symm

private theorem updateSubrange_mstatus_ctrl_eq (old : BitVec 64) (hi lo : Nat)
    (v : BitVec (hi - lo + 1))
    (hdisj : (lo = 13 ∧ hi = 14) ∨ (lo = 9 ∧ hi = 10) ∨ (lo = 63 ∧ hi = 63)) :
    Sail.BitVec.updateSubrange old hi lo v &&& mstatusCtrlMask = old &&& mstatusCtrlMask := by
  have h1 : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
  have h2 : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
  rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h2 v with rfl | rfl | rfl | rfl <;> (unfold mstatusCtrlMask Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'; bv_decide)
  · rcases h2 v with rfl | rfl | rfl | rfl <;> (unfold mstatusCtrlMask Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'; bv_decide)
  · rcases h1 v with rfl | rfl <;> (unfold mstatusCtrlMask Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'; bv_decide)

private theorem pureCtrlRel_writeReg_mstatus_eq (htag : TagRamContract)
    (m : BitVec 64) (f : BitVec 64)
    (hmask : f &&& mstatusCtrlMask = m &&& mstatusCtrlMask)
    {s s' : State} (hget_m : s.regs.get? Register.mstatus = some m)
    (hrun : (LeanRV64D.writeReg Register.mstatus f).run s = .ok () s') :
    PureCtrlStep s s' := by
  have hnc := NonCapRel.writeReg_nonCap htag Register.mstatus rfl f s () s' hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs'] at hnc ⊢
  refine ⟨hnc, ⟨fun r' hr' => ?_, ?_⟩, ?_, ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩⟩
  · dsimp only; rw [Std.ExtDHashMap.get?_insert]
    have hne : (Register.mstatus == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
    simp [hne]
  · unfold MstatusCtrlEq; dsimp only; rw [Std.ExtDHashMap.get?_insert]
    simp only [beq_self_eq_true, hget_m, Option.map_some]
    exact congrArg some hmask.symm
  · unfold TlbEq; dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp

private theorem pureCtrlRel_dirty_mstatus_pair (htag : TagRamContract)
    (hi lo : Nat) (hlo : (lo = 13 ∧ hi = 14) ∨ (lo = 9 ∧ hi = 10))
    (c : Bool) (msg : String) (v : BitVec (hi - lo + 1)) :
    PureCtrlRel (do
      LeanRV64D.sail_assert c msg
      writeReg Register.mstatus (Sail.BitVec.updateSubrange (← readReg Register.mstatus) hi lo v)
      writeReg Register.mstatus (Sail.BitVec.updateSubrange (← readReg Register.mstatus) 63 63 1#1)
      long_csr_write_callback "mstatus" "mstatush" (← readReg Register.mstatus)) := by
  intro s _ s' hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => m1, s1, hm1
  obtain ⟨hget1, hs1⟩ := readReg_ok_elim hm1; rw [hs1] at hrun
  sail_step hrun => _, s2, hw1
  have hst1 := pureCtrlRel_writeReg_mstatus_eq htag m1 _
    (updateSubrange_mstatus_ctrl_eq m1 hi lo v (hlo.elim Or.inl (Or.inr ∘ Or.inl))) hget1 hw1
  sail_step hrun => m2, s3, hm2
  obtain ⟨hget2, hs3⟩ := readReg_ok_elim hm2; rw [hs3] at hrun
  sail_step hrun => _, s4, hw2
  have hst2 := pureCtrlRel_writeReg_mstatus_eq htag m2 _
    (updateSubrange_mstatus_ctrl_eq m2 63 63 _ (Or.inr (Or.inr ⟨rfl, rfl⟩))) hget2 hw2
  sail_step hrun => m3, s5, hm3; rw [(readReg_ok_elim hm3).2] at hrun
  unfold long_csr_write_callback csr_name_write_callback at hrun
  dsimp only at hrun
  sail_step hrun => csr, s6, hcsr
  rw [stateEq_csr_name_map_backwards_mstatus s4 csr s6 hcsr] at hrun
  rw [← (pure_ok_iff.mp hrun).2]
  exact hst1.trans hst2

theorem pureCtrlRel_dirty_fd_context (htag : TagRamContract) :
    PureCtrlRel (dirty_fd_context ()) := by
  unfold dirty_fd_context
  exact pureCtrlRel_dirty_mstatus_pair htag 14 13 (Or.inl ⟨rfl, rfl⟩) _ _ _

theorem pureCtrlRel_dirty_v_context (htag : TagRamContract) :
    PureCtrlRel (dirty_v_context ()) := by
  unfold dirty_v_context
  exact pureCtrlRel_dirty_mstatus_pair htag 10 9 (Or.inr ⟨rfl, rfl⟩) _ _ _

theorem pureCtrlRel_mmio_write (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) :
    PureCtrlRel (mmio_write paddr width data) :=
  (capState_mmio_write htag hplat paddr width data).toPureCtrlRel_of_tlbEq
    (tlbEq_mmio_write hplat paddr width data)

theorem check_CSR_priv_user_of_extractLsb_11_4 {csr : BitVec 12} {top8 : BitVec 8}
    (h1 : Sail.BitVec.extractLsb csr 11 4 = top8)
    (h2 : check_CSR_priv csr Privilege.User = true)
    (hne : Sail.BitVec.extractLsb top8 5 4 ≠ 0b00#2) : False := by
  rw [← h1] at hne
  unfold check_CSR_priv csrPriv privLevel_to_bits privLevel_bits_forwards zopz0zKzJ_u at h2
  have hle : csr.extractLsb' 8 2 = 0b00#2 := by
    have hnat : (Sail.BitVec.extractLsb csr 9 8).toNat ≤ 0 := by
      simpa [Sail.BitVec.toNatInt] using h2
    apply BitVec.eq_of_toNat_eq
    simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using Nat.eq_zero_of_le_zero hnat
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := congrArg (fun x : BitVec 2 => x.getLsbD i) hle
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb'] at hbit ⊢
  simp only [hi, decide_true, Bool.true_and, show (4 + i <b 8) = true by simp only [decide_eq_true_eq]; omega] at hbit ⊢
  simpa [Nat.add_assoc, show 4 + (4 + i) = 8 + i by omega] using hbit

theorem PureCtrlRelME.forIn_loop_terminating {ε β : Type}
    (Inv : β → Prop) (measure : β → Nat)
    (f : Unit → β → SailME ε (ForInStep β))
    (hf : ∀ b, Inv b → PureCtrlRelME (f () b))
    (hdec : ∀ b s b' s', Inv b →
      (ExceptT.run (f () b)).run s = .ok (.ok (.yield b')) s' →
      Inv b' ∧ measure b' < measure b)
    (init : β) (hinit : Inv init) :
    PureCtrlRelME (ForIn.forIn (Lean.Loop.mk) init f) :=
  fun _ _ _ h => forIn_loop_terminating_rel (R := PureCtrlStep) (fun h1 h2 => h1.trans h2) Inv measure f
    (fun b hb s r s' hr => hf b hb s r s' hr) hdec init hinit h

/-- `vmem_read` satisfies `PureCtrlRel` under Svade (`plat_enable_dirty_update = false`). -/
theorem pureCtrlRel_vmem_read (hdu : Functions.plat_enable_dirty_update = false)
    (hplat : PlatformExterns)
    (rs : regidx) (offset : BitVec 64) (width : Nat)
    (acc : AccessType ext_access_type) (aq rl res : Bool) :
    PureCtrlRel (vmem_read rs offset width acc aq rl res) := by
  unfold vmem_read
  refine PureCtrlRelME.run ?_
  refine PureCtrlRelME.bind
    (PureCtrlRelME.bind (PureCtrlRelME.lift (stateEq_ext_data_get_addr rs offset acc width).toPureCtrlRel) fun r => by
      cases r with
      | Ext_DataAddr_OK v => exact PureCtrlRelME.pure v
      | Ext_DataAddr_Error _ => exact PureCtrlRelME.throw _)
    fun vaddr => ?_
  refine PureCtrlRelME.bind
    (PureCtrlRelME.ite
      (PureCtrlRelME.ite (PureCtrlRelME.throw _) (PureCtrlRelME.pure ()))
      (PureCtrlRelME.ite (PureCtrlRelME.throw _) (PureCtrlRelME.pure ())))
    fun _ => ?_
  refine PureCtrlRelME.bind_lift_spec (split_misaligned_spec vaddr width) fun ⟨n, bytes⟩ _ => ?_
  dsimp only; unfold misaligned_order
  have hload_res : ∀ a, PureCtrlRel (load_reservation a) := fun a =>
    (hplat.load_reservation_capState a).toPureCtrlRel_of_tlbEq (hplat.load_reservation_tlbEq a)
  split
  · refine PureCtrlRelME.bind ?_ (fun _ => PureCtrlRelME.pure _)
    refine PureCtrlRelME.bind
      (PureCtrlRelME.forIn_loop_terminating
        (Inv := fun _ => True) (measure := fun st => st.2.2) _ ?_ ?_ _ trivial)
      (fun _ => PureCtrlRelME.pure _)
    · intro ⟨data, finished, i⟩ _
      refine PureCtrlRelME.bind
        (PureCtrlRelME.bind (PureCtrlRelME.lift (pureCtrlRel_translateAddr hdu _ _)) fun tr => by
          cases tr with
          | Err _ => exact PureCtrlRelME.throw _
          | Ok p =>
            refine PureCtrlRelME.bind (PureCtrlRelME.lift (stateEq_mem_read _ _ _ _ _ _ _).toPureCtrlRel) fun mr => by
              cases mr with
              | Err _ => exact PureCtrlRelME.throw _
              | Ok _ =>
                exact PureCtrlRelME.bind
                  (PureCtrlRelME.ite (PureCtrlRelME.lift (hload_res _)) (PureCtrlRelME.pure ()))
                  fun _ => PureCtrlRelME.pure _)
        fun _ => by
          dsimp only; split <;> exact PureCtrlRelME.bind (PureCtrlRelME.pure _) fun _ =>
            PureCtrlRelME.ite (PureCtrlRelME.pure _) (PureCtrlRelME.bind (PureCtrlRelME.pure _) fun _ => PureCtrlRelME.pure _)
    · intro ⟨data, finished, i⟩ st ⟨d', f', i'⟩ st' _ hstep
      sail_step hstep => r1, s1, _
      cases r1 with
      | error _ => cases (pure_ok_iff.mp hstep).1
      | ok _ =>
        simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                   EStateM.run, EStateM.pure, EStateM.bind] at hstep
        by_cases hi0 : i = 0
        · simp [hi0, EStateM.pure] at hstep
        · have hbeq : (i == (0 : Int).toNat) = false := beq_false_of_ne (by simpa using hi0)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep; dsimp only; exact ⟨trivial, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep; cases hstep
  · refine PureCtrlRelME.bind ?_ (fun _ => PureCtrlRelME.pure _)
    refine PureCtrlRelME.bind
      (PureCtrlRelME.forIn_loop_terminating
        (Inv := fun st => st.2.2 ≤ (n - 1).toNat)
        (measure := fun st => (n - 1).toNat - st.2.2) _ ?_ ?_ _ (Nat.zero_le _))
      (fun _ => PureCtrlRelME.pure _)
    · intro ⟨data, finished, i⟩ _
      refine PureCtrlRelME.bind
        (PureCtrlRelME.bind (PureCtrlRelME.lift (pureCtrlRel_translateAddr hdu _ _)) fun tr => by
          cases tr with
          | Err _ => exact PureCtrlRelME.throw _
          | Ok p =>
            refine PureCtrlRelME.bind (PureCtrlRelME.lift (stateEq_mem_read _ _ _ _ _ _ _).toPureCtrlRel) fun mr => by
              cases mr with
              | Err _ => exact PureCtrlRelME.throw _
              | Ok _ =>
                exact PureCtrlRelME.bind
                  (PureCtrlRelME.ite (PureCtrlRelME.lift (hload_res _)) (PureCtrlRelME.pure ()))
                  fun _ => PureCtrlRelME.pure _)
        fun _ => by
          dsimp only; split <;> exact PureCtrlRelME.bind (PureCtrlRelME.pure _) fun _ =>
            PureCtrlRelME.ite (PureCtrlRelME.pure _) (PureCtrlRelME.bind (PureCtrlRelME.pure _) fun _ => PureCtrlRelME.pure _)
    · intro ⟨data, finished, i⟩ st ⟨f', i', ws'⟩ st' hle hstep
      sail_step hstep => r1, s1, _
      cases r1 with
      | error _ => cases (pure_ok_iff.mp hstep).1
      | ok _ =>
        simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                   EStateM.run, EStateM.pure, EStateM.bind] at hstep
        by_cases hil : i = (n - 1).toNat
        · simp [hil, EStateM.pure] at hstep
        · have hbeq : (i == (n - 1).toNat) = false := beq_false_of_ne hil
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep; dsimp only at hle ⊢; exact ⟨by omega, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep; cases hstep

end CheriProofs
