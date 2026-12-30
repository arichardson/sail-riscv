/-
  CheriProofs.CtrlEffect
  ======================
  Relational effect predicate (`PureCtrlStep`, `PureCtrlRel`, `PureCtrlRelME`)
  for instructions and Sail helpers that simultaneously preserve:
    - `NonCapStep` (all capability registers, mode registers, and tagged RAM slots),
    - `CtrlRegsEq` (all `isCtrlReg` registers and all non-`FS`/`VS`/`SD` bits of `mstatus`),
    - `TlbEq` (the hardware `tlb` register), and
    - `MemTagsEq` (all raw RAM bytes and all tag-RAM bits).

  Also proves `PureCtrlRel` for `dirty_fd_context`, `dirty_v_context`, and `mmio_write`,
  and mode-independent (Svadu & Svade) `VmemCtrlStep` / `VmemCtrlRel` parameterized
  by `vc : VmemContract R` for `translateAddr` and `vmem_read`.
-/

import CheriProofs.NonCapEffect
import CheriProofs.VmemContract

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
structure PureCtrlStep (s s' : State) : Prop where
  nonCap : NonCapStep s s'
  ctrl : CtrlRegsEq s s'
  tlb : TlbEq s s'
  memTags : MemTagsEq s s'

theorem PureCtrlStep.refl (s : State) : PureCtrlStep s s :=
  ⟨NonCapStep.refl s, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s⟩

theorem PureCtrlStep.trans {s1 s2 s3 : State}
    (h12 : PureCtrlStep s1 s2) (h23 : PureCtrlStep s2 s3) : PureCtrlStep s1 s3 :=
  ⟨h12.nonCap.trans h23.nonCap, h12.ctrl.trans h23.ctrl, h12.tlb.trans h23.tlb, h12.memTags.trans h23.memTags⟩

/-- Every successful run of `m : SailM α` satisfies `PureCtrlStep s s'`. -/
abbrev PureCtrlRel {α : Type} (m : SailM α) : Prop := RelM PureCtrlStep m

/-- `SailME` counterpart of `PureCtrlRel`. -/
abbrev PureCtrlRelME {ε α : Type} (m : SailME ε α) : Prop := RelME PureCtrlStep m

/-! ### 2. Algebraic Combinators for `PureCtrlRel` & `PureCtrlRelME` -/

theorem StateEq.toPureCtrlRel {α : Type} {m : SailM α} (h : StateEq m) : PureCtrlRel m :=
  fun s a s' hrun => by rw [h s a s' hrun]; exact PureCtrlStep.refl s

theorem PreservesCapState.toPureCtrlRel_of_tlbEq {α : Type} {m : SailM α}
    (hc : PreservesCapState m) (ht : ∀ s a s', m.run s = .ok a s' → TlbEq s s') :
    PureCtrlRel m := fun s a s' hrun => by
  obtain ⟨hcap, hpc, hmode, hctrl, hmem, htags⟩ := hc s a s' hrun
  refine ⟨⟨fun r hr => Or.inl (hcap r hr).symm, hmode, fun addr v o _ hrt hrb =>
      ⟨(htags _ true).mp hrt, (readBytes_congr 16 addr.toNat s' s (fun _ _ => by rw [hmem]) (v, o)).mp hrb⟩,
    hpc⟩,
    hctrl, ht s a s' hrun, ⟨hmem, htags⟩⟩

theorem PureCtrlRel.pure {α : Type} (a : α) : PureCtrlRel (Pure.pure a : SailM α) :=
  RelM.pure PureCtrlStep.refl a

theorem PureCtrlRel.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : PureCtrlRel m) (hf : ∀ a, PureCtrlRel (f a)) : PureCtrlRel (m >>= f) :=
  RelM.bind (R := PureCtrlStep) (fun _ _ _ => PureCtrlStep.trans) hm hf

theorem PureCtrlRel.ite_ctx {α : Type} {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → PureCtrlRel t) (he : ¬ c → PureCtrlRel e) : PureCtrlRel (if c then t else e) :=
  RelM.ite_ctx ht he

theorem PureCtrlRel.dite {α : Type} {c : Prop} [Decidable c] {t : c → SailM α} {e : ¬ c → SailM α}
    (ht : ∀ h, PureCtrlRel (t h)) (he : ∀ h, PureCtrlRel (e h)) :
    PureCtrlRel (if h : c then t h else e h) :=
  RelM.dite ht he

theorem PureCtrlRel.cond_ctx {α : Type} {b : Bool} {t e : SailM α}
    (ht : b = true → PureCtrlRel t) (he : b = false → PureCtrlRel e) :
    PureCtrlRel (cond b t e) :=
  RelM.cond_ctx ht he

theorem PureCtrlRel.option_casesOn {α β : Type}
    (o : Option α) (n : SailM β) (s : α → SailM β)
    (hn : PureCtrlRel n) (hs : ∀ a, PureCtrlRel (s a)) :
    PureCtrlRel (Option.casesOn (motive := fun _ => SailM β) o n s) := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem PureCtrlRel.seqRight {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : PureCtrlRel m1) (h2 : PureCtrlRel m2) : PureCtrlRel (m1 *> m2) :=
  RelM.seqRight (R := PureCtrlStep) (fun _ _ _ => PureCtrlStep.trans) h1 h2

theorem PureCtrlRel.seqLeft {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : PureCtrlRel m1) (h2 : PureCtrlRel m2) : PureCtrlRel (m1 <* m2) :=
  RelM.seqLeft (R := PureCtrlStep) PureCtrlStep.refl (fun _ _ _ => PureCtrlStep.trans) h1 h2

theorem PureCtrlRel.map {α β : Type} (f : α → β) {m : SailM α} (hm : PureCtrlRel m) :
    PureCtrlRel (f <$> m) :=
  RelM.map f hm

theorem PureCtrlRel.bind_sail_assert {α : Type} {c : Bool} {msg : String} {f : Unit → SailM α}
    (hf : c = true → PureCtrlRel (f ())) : PureCtrlRel (LeanRV64D.sail_assert c msg >>= f) :=
  RelM.bind_sail_assert hf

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
  PureCtrlRel.writeReg_unprotected htag Register.nextPC rfl (convertInvalidAddrBits pc)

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
    PureCtrlRelME (liftM m : SailME ε α) :=
  RelME.lift hm

theorem PureCtrlRelME.bind {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    (hm : PureCtrlRelME m) (hf : ∀ a, PureCtrlRelME (f a)) : PureCtrlRelME (m >>= f) :=
  RelME.bind (R := PureCtrlStep) (fun _ _ _ => PureCtrlStep.trans) hm hf

theorem PureCtrlRelME.ite_ctx {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : c → PureCtrlRelME t) (he : ¬ c → PureCtrlRelME e) : PureCtrlRelME (if c then t else e) :=
  RelME.ite_ctx ht he

theorem PureCtrlRelME.ite {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : PureCtrlRelME t) (he : PureCtrlRelME e) : PureCtrlRelME (if c then t else e) :=
  RelME.ite_ctx (fun _ => ht) (fun _ => he)

theorem PureCtrlRelME.cond_ctx {ε α : Type} {b : Bool} {t e : SailME ε α}
    (ht : b = true → PureCtrlRelME t) (he : b = false → PureCtrlRelME e) :
    PureCtrlRelME (cond b t e) :=
  RelME.cond_ctx ht he

theorem PureCtrlRelME.seqRight {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : PureCtrlRelME m1) (h2 : PureCtrlRelME m2) : PureCtrlRelME (m1 *> m2) :=
  RelME.seqRight (R := PureCtrlStep) (fun _ _ _ => PureCtrlStep.trans) h1 h2

theorem PureCtrlRelME.seqLeft {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : PureCtrlRelME m1) (h2 : PureCtrlRelME m2) : PureCtrlRelME (m1 <* m2) :=
  RelME.seqLeft (R := PureCtrlStep) PureCtrlStep.refl (fun _ _ _ => PureCtrlStep.trans) h1 h2

theorem PureCtrlRelME.map {ε α β : Type} (f : α → β) {m : SailME ε α} (hm : PureCtrlRelME m) :
    PureCtrlRelME (f <$> m) :=
  RelME.map (R := PureCtrlStep) PureCtrlStep.refl (fun _ _ _ => PureCtrlStep.trans) f hm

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
    PureCtrlRelME (if h : c then t h else e h) :=
  RelME.dite ht he

theorem PureCtrlRelME.andM {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : PureCtrlRelME m1) (h2 : PureCtrlRelME m2) : PureCtrlRelME (m1 <&&> m2) :=
  RelME.andM (R := PureCtrlStep) PureCtrlStep.refl (fun _ _ _ => PureCtrlStep.trans) h1 h2

theorem PureCtrlRelME.orM {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : PureCtrlRelME m1) (h2 : PureCtrlRelME m2) : PureCtrlRelME (m1 <||> m2) :=
  RelME.orM (R := PureCtrlStep) PureCtrlStep.refl (fun _ _ _ => PureCtrlStep.trans) h1 h2

theorem PureCtrlRelME.run {α : Type} {m : SailME α α} (hm : PureCtrlRelME m) :
    PureCtrlRel (SailME.run m) :=
  RelME.run hm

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

/-! ### 3. `dirty_fd_context`, `dirty_v_context`, & `mmio_write` -/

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

/-! ### 4. Mode-Independent Vmem Control Effect (`VmemCtrlStep` / `VmemCtrlRel`) -/

/-- Mode-independent (Svadu & Svade) effect record for instructions and Sail helpers
    that preserve capability/mode/RAM-tag invariants, control CSRs, `vc.inv`,
    and every raw byte and capability-tag slot in `R.hostPAddr`. -/
structure VmemCtrlStep {R : VmemRegions} (vc : VmemContract R) (s s' : State) : Prop where
  nonCap : NonCapStep s s'
  ctrl : CtrlRegsEq s s'
  vmem : vc.inv s'
  hostMem : MemTagsEqOn R.hostPAddr s s'

/-- Conditional (invariant-preserving) form of `VmemCtrlStep` used as the relation
    parameter for `RelM` / `RelME`. -/
def VmemCtrlStepR {R : VmemRegions} (vc : VmemContract R) (s s' : State) : Prop :=
  vc.inv s → VmemCtrlStep vc s s'

theorem VmemCtrlStep.refl {R : VmemRegions} (vc : VmemContract R) {s : State}
    (hv : vc.inv s) : VmemCtrlStep vc s s :=
  ⟨NonCapStep.refl s, CtrlRegsEq.refl s, hv, MemTagsEqOn.refl R.hostPAddr s⟩

theorem VmemCtrlStep.trans {R : VmemRegions} {vc : VmemContract R} {s1 s2 s3 : State}
    (h12 : VmemCtrlStep vc s1 s2) (h23 : VmemCtrlStep vc s2 s3) : VmemCtrlStep vc s1 s3 :=
  ⟨h12.nonCap.trans h23.nonCap, h12.ctrl.trans h23.ctrl, h23.vmem,
   h12.hostMem.trans h23.hostMem⟩

theorem VmemCtrlStepR.refl {R : VmemRegions} (vc : VmemContract R) (s : State) : VmemCtrlStepR vc s s :=
  fun hv => VmemCtrlStep.refl vc hv

theorem VmemCtrlStepR.trans {R : VmemRegions} {vc : VmemContract R} {s1 s2 s3 : State}
    (h12 : VmemCtrlStepR vc s1 s2) (h23 : VmemCtrlStepR vc s2 s3) : VmemCtrlStepR vc s1 s3 :=
  fun hv => let s12 := h12 hv; s12.trans (h23 s12.vmem)

/-- Every successful run of `m : SailM α` satisfies `VmemCtrlStepR vc s s'`. -/
abbrev VmemCtrlRel {R : VmemRegions} (vc : VmemContract R) {α : Type} (m : SailM α) : Prop :=
  RelM (VmemCtrlStepR vc) m

/-- `SailME` counterpart of `VmemCtrlRel`. -/
abbrev VmemCtrlRelME {R : VmemRegions} (vc : VmemContract R) {ε α : Type} (m : SailME ε α) : Prop :=
  RelME (VmemCtrlStepR vc) m

/-! #### Lifts from `PureCtrlStep` / `PureCtrlRel` / `StateEq` -/

theorem PureCtrlStep.toVmemCtrlStep {R : VmemRegions} {vc : VmemContract R} {s s' : State}
    (h : PureCtrlStep s s')
    (hinv : vc.inv s) :
    VmemCtrlStep vc s s' :=
  ⟨h.nonCap, h.ctrl,
   vc.preserves_mem_write s s'
     h.nonCap.2.1.debugModeEq.symm
     h.nonCap.2.1.privilegeEq.symm
     h.ctrl h.tlb.toSubset
     (h.memTags.toOutside R.sandboxPAddr)
     hinv,
   h.memTags.toMemTagsEqOn⟩

theorem PureCtrlStep.toVmemCtrlStepR {R : VmemRegions} {vc : VmemContract R} {s s' : State}
    (h : PureCtrlStep s s') : VmemCtrlStepR vc s s' :=
  fun hinv => h.toVmemCtrlStep hinv

theorem PureCtrlRel.toVmemCtrlRel {R : VmemRegions} {vc : VmemContract R} {α : Type} {m : SailM α}
    (hm : PureCtrlRel m) : VmemCtrlRel vc m :=
  fun s a s' hrun => (hm s a s' hrun).toVmemCtrlStepR

theorem PureCtrlRelME.toVmemCtrlRelME {R : VmemRegions} {vc : VmemContract R} {ε α : Type} {m : SailME ε α}
    (hm : PureCtrlRelME m) : VmemCtrlRelME vc m :=
  fun s r s' hrun => (hm s r s' hrun).toVmemCtrlStepR

theorem StateEq.toVmemCtrlRel {R : VmemRegions} {vc : VmemContract R} {α : Type} {m : SailM α}
    (h : StateEq m) : VmemCtrlRel vc m :=
  h.toPureCtrlRel.toVmemCtrlRel

/-! #### `VmemCtrlRel` Combinators -/

theorem VmemCtrlRel.pure {R : VmemRegions} {vc : VmemContract R} {α : Type} (a : α) :
    VmemCtrlRel vc (Pure.pure a : SailM α) :=
  RelM.pure (VmemCtrlStepR.refl vc) a

theorem VmemCtrlRel.bind {R : VmemRegions} {vc : VmemContract R} {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : VmemCtrlRel vc m) (hf : ∀ a, VmemCtrlRel vc (f a)) : VmemCtrlRel vc (m >>= f) :=
  RelM.bind (R := VmemCtrlStepR vc) (fun _ _ _ => VmemCtrlStepR.trans) hm hf

theorem VmemCtrlRel.ite_ctx {R : VmemRegions} {vc : VmemContract R} {α : Type} {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → VmemCtrlRel vc t) (he : ¬ c → VmemCtrlRel vc e) : VmemCtrlRel vc (if c then t else e) :=
  RelM.ite_ctx ht he

theorem VmemCtrlRel.dite {R : VmemRegions} {vc : VmemContract R} {α : Type} {c : Prop} [Decidable c]
    {t : c → SailM α} {e : ¬ c → SailM α}
    (ht : ∀ h, VmemCtrlRel vc (t h)) (he : ∀ h, VmemCtrlRel vc (e h)) :
    VmemCtrlRel vc (if h : c then t h else e h) :=
  RelM.dite ht he

theorem VmemCtrlRel.cond_ctx {R : VmemRegions} {vc : VmemContract R} {α : Type} {b : Bool} {t e : SailM α}
    (ht : b = true → VmemCtrlRel vc t) (he : b = false → VmemCtrlRel vc e) :
    VmemCtrlRel vc (cond b t e) :=
  RelM.cond_ctx ht he

theorem VmemCtrlRel.option_casesOn {R : VmemRegions} {vc : VmemContract R} {α β : Type}
    (o : Option α) (n : SailM β) (s : α → SailM β)
    (hn : VmemCtrlRel vc n) (hs : ∀ a, VmemCtrlRel vc (s a)) :
    VmemCtrlRel vc (Option.casesOn (motive := fun _ => SailM β) o n s) := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem VmemCtrlRel.seqRight {R : VmemRegions} {vc : VmemContract R} {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : VmemCtrlRel vc m1) (h2 : VmemCtrlRel vc m2) : VmemCtrlRel vc (m1 *> m2) :=
  RelM.seqRight (R := VmemCtrlStepR vc) (fun _ _ _ => VmemCtrlStepR.trans) h1 h2

theorem VmemCtrlRel.seqLeft {R : VmemRegions} {vc : VmemContract R} {α β : Type} {m1 : SailM α} {m2 : SailM β}
    (h1 : VmemCtrlRel vc m1) (h2 : VmemCtrlRel vc m2) : VmemCtrlRel vc (m1 <* m2) :=
  RelM.seqLeft (R := VmemCtrlStepR vc) (VmemCtrlStepR.refl vc) (fun _ _ _ => VmemCtrlStepR.trans) h1 h2

theorem VmemCtrlRel.map {R : VmemRegions} {vc : VmemContract R} {α β : Type} (f : α → β) {m : SailM α}
    (hm : VmemCtrlRel vc m) : VmemCtrlRel vc (f <$> m) :=
  RelM.map f hm

theorem VmemCtrlRel.bind_sail_assert {R : VmemRegions} {vc : VmemContract R} {α : Type} {c : Bool} {msg : String}
    {f : Unit → SailM α} (hf : c = true → VmemCtrlRel vc (f ())) :
    VmemCtrlRel vc (LeanRV64D.sail_assert c msg >>= f) :=
  RelM.bind_sail_assert hf

theorem VmemCtrlRel.bind_spec {R : VmemRegions} {vc : VmemContract R} {α β : Type} {P : α → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : ∀ s a s', m.run s = .ok a s' → s' = s ∧ P a)
    (hf : ∀ a, P a → VmemCtrlRel vc (f a)) : VmemCtrlRel vc (m >>= f) := fun s b s' h => by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok_elim h
  obtain ⟨rfl, hpa⟩ := hm s a s1 h1
  exact hf a hpa _ b s' h2

theorem VmemCtrlRel.andM {R : VmemRegions} {vc : VmemContract R} {m1 m2 : SailM Bool}
    (h1 : VmemCtrlRel vc m1) (h2 : VmemCtrlRel vc m2) : VmemCtrlRel vc (m1 <&&> m2) :=
  VmemCtrlRel.bind h1 fun b => by cases b; exact VmemCtrlRel.pure false; exact h2

theorem VmemCtrlRel.orM {R : VmemRegions} {vc : VmemContract R} {m1 m2 : SailM Bool}
    (h1 : VmemCtrlRel vc m1) (h2 : VmemCtrlRel vc m2) : VmemCtrlRel vc (m1 <||> m2) :=
  VmemCtrlRel.bind h1 fun b => by cases b; exact h2; exact VmemCtrlRel.pure true

theorem VmemCtrlRel.readReg {R : VmemRegions} {vc : VmemContract R} (r : Register) :
    VmemCtrlRel vc (LeanRV64D.readReg r) := (PureCtrlRel.readReg r).toVmemCtrlRel
theorem VmemCtrlRel.sail_assert {R : VmemRegions} {vc : VmemContract R} (b : Bool) (msg : String) :
    VmemCtrlRel vc (LeanRV64D.sail_assert b msg) := (PureCtrlRel.sail_assert b msg).toVmemCtrlRel
theorem VmemCtrlRel.internal_error {R : VmemRegions} {vc : VmemContract R} {α : Type} (f : String) (l : Int) (msg : String) :
    VmemCtrlRel vc (internal_error f l msg : SailM α) := (PureCtrlRel.internal_error f l msg).toVmemCtrlRel
theorem VmemCtrlRel.sailThrow {R : VmemRegions} {vc : VmemContract R} {α : Type} (e : exception) :
    VmemCtrlRel vc (LeanRV64D.sailThrow e : SailM α) := (PureCtrlRel.sailThrow e).toVmemCtrlRel
theorem VmemCtrlRel.throw_error {R : VmemRegions} {vc : VmemContract R} {α : Type} (e : Sail.Error exception) :
    VmemCtrlRel vc (EStateM.throw e : SailM α) := (PureCtrlRel.throw_error e).toVmemCtrlRel
theorem VmemCtrlRel.monadExcept_throw {R : VmemRegions} {vc : VmemContract R} {α : Type} (e : Sail.Error exception) :
    VmemCtrlRel vc (MonadExcept.throw e : SailM α) := (PureCtrlRel.monadExcept_throw e).toVmemCtrlRel
theorem VmemCtrlRel.throwThe_error {R : VmemRegions} {vc : VmemContract R} {α : Type} (e : Sail.Error exception) :
    VmemCtrlRel vc (throwThe (Sail.Error exception) e : SailM α) := (PureCtrlRel.throwThe_error e).toVmemCtrlRel
theorem VmemCtrlRel.choose {R : VmemRegions} {vc : VmemContract R} (p : Sail.Primitive) :
    VmemCtrlRel vc (PreSail.choose (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) p) :=
  (PureCtrlRel.choose p).toVmemCtrlRel
theorem VmemCtrlRel.undefined_unit {R : VmemRegions} {vc : VmemContract R} (u : Unit) :
    VmemCtrlRel vc (LeanRV64D.undefined_unit u) := (PureCtrlRel.undefined_unit u).toVmemCtrlRel
theorem VmemCtrlRel.undefined_bit {R : VmemRegions} {vc : VmemContract R} (u : Unit) :
    VmemCtrlRel vc (LeanRV64D.undefined_bit u) := (PureCtrlRel.undefined_bit u).toVmemCtrlRel
theorem VmemCtrlRel.undefined_bool {R : VmemRegions} {vc : VmemContract R} (u : Unit) :
    VmemCtrlRel vc (LeanRV64D.undefined_bool u) := (PureCtrlRel.undefined_bool u).toVmemCtrlRel
theorem VmemCtrlRel.undefined_int {R : VmemRegions} {vc : VmemContract R} (u : Unit) :
    VmemCtrlRel vc (LeanRV64D.undefined_int u) := (PureCtrlRel.undefined_int u).toVmemCtrlRel
theorem VmemCtrlRel.undefined_nat {R : VmemRegions} {vc : VmemContract R} (u : Unit) :
    VmemCtrlRel vc (LeanRV64D.undefined_nat u) := (PureCtrlRel.undefined_nat u).toVmemCtrlRel
theorem VmemCtrlRel.undefined_string {R : VmemRegions} {vc : VmemContract R} (u : Unit) :
    VmemCtrlRel vc (LeanRV64D.undefined_string u) := (PureCtrlRel.undefined_string u).toVmemCtrlRel
theorem VmemCtrlRel.undefined_bitvector {R : VmemRegions} {vc : VmemContract R} (n : Nat) :
    VmemCtrlRel vc (LeanRV64D.undefined_bitvector n) := (PureCtrlRel.undefined_bitvector n).toVmemCtrlRel
theorem VmemCtrlRel.undefined_range {R : VmemRegions} {vc : VmemContract R} (lo hi : Int) :
    VmemCtrlRel vc (LeanRV64D.undefined_range lo hi) := (PureCtrlRel.undefined_range lo hi).toVmemCtrlRel
theorem VmemCtrlRel.undefined_vector {R : VmemRegions} {vc : VmemContract R} {α : Type} (n : Nat) (a : α) :
    VmemCtrlRel vc (LeanRV64D.undefined_vector n a) := (PureCtrlRel.undefined_vector n a).toVmemCtrlRel
theorem VmemCtrlRel.internal_pick {R : VmemRegions} {vc : VmemContract R} {α : Type} (l : List α) :
    VmemCtrlRel vc (LeanRV64D.internal_pick l) := (PureCtrlRel.internal_pick l).toVmemCtrlRel
theorem VmemCtrlRel.sail_barrier {R : VmemRegions} {vc : VmemContract R} {α : Type} (x : α) :
    VmemCtrlRel vc (PreSail.sail_barrier (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) x) :=
  (PureCtrlRel.sail_barrier x).toVmemCtrlRel
theorem VmemCtrlRel.sail_cache_op {R : VmemRegions} {vc : VmemContract R} (x : Unit) :
    VmemCtrlRel vc (LeanRV64D.ConcurrencyInterfaceV1.sail_cache_op x) := (PureCtrlRel.sail_cache_op x).toVmemCtrlRel
theorem VmemCtrlRel.sail_tlbi {R : VmemRegions} {vc : VmemContract R} (x : Unit) :
    VmemCtrlRel vc (LeanRV64D.ConcurrencyInterfaceV1.sail_tlbi x) := (PureCtrlRel.sail_tlbi x).toVmemCtrlRel
theorem VmemCtrlRel.readRegRef {R : VmemRegions} {vc : VmemContract R} {α : Type} (r : @RegisterRef Register RegisterType α) :
    VmemCtrlRel vc (PreSail.readRegRef (c := trivialChoiceSource) (ue := exception) r) :=
  (PureCtrlRel.readRegRef r).toVmemCtrlRel
theorem VmemCtrlRel.reg_deref {R : VmemRegions} {vc : VmemContract R} {α : Type} (r : @RegisterRef Register RegisterType α) :
    VmemCtrlRel vc (PreSail.reg_deref (c := trivialChoiceSource) (ue := exception) r) :=
  (PureCtrlRel.reg_deref r).toVmemCtrlRel
theorem VmemCtrlRel.get_cycle_count {R : VmemRegions} {vc : VmemContract R} (u : Unit) :
    VmemCtrlRel vc (PreSail.get_cycle_count (RegisterType := RegisterType) (c := trivialChoiceSource) (ue := exception) u) :=
  (PureCtrlRel.get_cycle_count u).toVmemCtrlRel
theorem VmemCtrlRel.writeReg_unprotected {R : VmemRegions} {vc : VmemContract R} (htag : TagRamContract) (r : Register)
    (hnc : isProtectedReg r = false) (v : RegisterType r) :
    VmemCtrlRel vc (LeanRV64D.writeReg r v) :=
  (PureCtrlRel.writeReg_unprotected htag r hnc v).toVmemCtrlRel
theorem VmemCtrlRel.writeReg_untagged {R : VmemRegions} {vc : VmemContract R} (htag : TagRamContract) (r : Register)
    (v : RegisterType r) (huc : RegValUntaggedCanon r v) :
    VmemCtrlRel vc (LeanRV64D.writeReg r v) :=
  (PureCtrlRel.writeReg_untagged htag r v huc).toVmemCtrlRel
theorem VmemCtrlRel.wX_full_untagged {R : VmemRegions} {vc : VmemContract R} (htag : TagRamContract) (r : regno)
    (v : Capability) (ht : v.tag = false) (hcan : CapCanonical v) :
    VmemCtrlRel vc (LeanRV64D.Functions.wX_full r v) :=
  (PureCtrlRel.wX_full_untagged htag r v ht hcan).toVmemCtrlRel
theorem VmemCtrlRel.wX {R : VmemRegions} {vc : VmemContract R} (htag : TagRamContract) (r : regno) (v : BitVec 64) :
    VmemCtrlRel vc (LeanRV64D.Functions.wX r v) :=
  (PureCtrlRel.wX htag r v).toVmemCtrlRel
theorem VmemCtrlRel.wX_bits {R : VmemRegions} {vc : VmemContract R} (htag : TagRamContract) (r : regidx) (v : BitVec 64) :
    VmemCtrlRel vc (LeanRV64D.Functions.wX_bits r v) :=
  (PureCtrlRel.wX_bits htag r v).toVmemCtrlRel
theorem VmemCtrlRel.set_next_pc {R : VmemRegions} {vc : VmemContract R} (htag : TagRamContract) (pc : BitVec 64) :
    VmemCtrlRel vc (LeanRV64D.Functions.set_next_pc pc) :=
  (PureCtrlRel.set_next_pc htag pc).toVmemCtrlRel

theorem VmemCtrlRel.forIn'_intRange {R : VmemRegions} {vc : VmemContract R} {β : Type} (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailM (ForInStep β))
    (hf : ∀ i hi b, VmemCtrlRel vc (f i hi b)) :
    VmemCtrlRel vc (ForIn'.forIn' r init f) :=
  fun _ _ _ h => intRange_forIn'_rel (VmemCtrlStepR.refl vc) VmemCtrlStepR.trans r init f
    (fun i hi b s step s' hr => hf i hi b s step s' hr) h

theorem VmemCtrlRel.forIn_intRange {R : VmemRegions} {vc : VmemContract R} {β : Type} (r : _root_.IntRange) (init : β)
    (f : Int → β → SailM (ForInStep β))
    (hf : ∀ i b, VmemCtrlRel vc (f i b)) :
    VmemCtrlRel vc (ForIn.forIn r init f) :=
  VmemCtrlRel.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

/-! #### `VmemCtrlRelME` Combinators -/

theorem VmemCtrlRelME.pure {R : VmemRegions} {vc : VmemContract R} {ε α : Type} (a : α) :
    VmemCtrlRelME vc (Pure.pure a : SailME ε α) :=
  (PureCtrlRelME.pure a).toVmemCtrlRelME
theorem VmemCtrlRelME.throw {R : VmemRegions} {vc : VmemContract R} {ε α : Type} (e : ε) :
    VmemCtrlRelME vc (SailME.throw e : SailME ε α) :=
  (PureCtrlRelME.throw e).toVmemCtrlRelME
theorem VmemCtrlRelME.throw_error {R : VmemRegions} {vc : VmemContract R} {ε α : Type} (e : Sail.Error exception) :
    VmemCtrlRelME vc (MonadExceptOf.throw e : SailME ε α) :=
  (PureCtrlRelME.throw_error e).toVmemCtrlRelME
theorem VmemCtrlRelME.monadExcept_throw {R : VmemRegions} {vc : VmemContract R} {ε α : Type} (e : Sail.Error exception ⊕ ε) :
    VmemCtrlRelME vc (MonadExceptOf.throw (ε := Sail.Error exception ⊕ ε) e : SailME ε α) :=
  (PureCtrlRelME.monadExcept_throw e).toVmemCtrlRelME
theorem VmemCtrlRelME.throw_top {R : VmemRegions} {vc : VmemContract R} {ε α : Type} (e : Sail.Error exception) :
    VmemCtrlRelME vc (MonadExcept.throw e : SailME ε α) :=
  (PureCtrlRelME.throw_top e).toVmemCtrlRelME
theorem VmemCtrlRelME.internal_error {R : VmemRegions} {vc : VmemContract R} {ε α : Type} (f : String) (l : Int) (msg : String) :
    VmemCtrlRelME vc (internal_error f l msg : SailME ε α) :=
  (PureCtrlRelME.internal_error f l msg).toVmemCtrlRelME
theorem VmemCtrlRelME.lift {R : VmemRegions} {vc : VmemContract R} {ε α : Type} {m : SailM α} (hm : VmemCtrlRel vc m) :
    VmemCtrlRelME vc (liftM m : SailME ε α) :=
  RelME.lift hm
theorem VmemCtrlRelME.bind {R : VmemRegions} {vc : VmemContract R} {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    (hm : VmemCtrlRelME vc m) (hf : ∀ a, VmemCtrlRelME vc (f a)) : VmemCtrlRelME vc (m >>= f) :=
  RelME.bind (R := VmemCtrlStepR vc) (fun _ _ _ => VmemCtrlStepR.trans) hm hf
theorem VmemCtrlRelME.ite_ctx {R : VmemRegions} {vc : VmemContract R} {ε α : Type} {c : Prop} [Decidable c]
    {t e : SailME ε α} (ht : c → VmemCtrlRelME vc t) (he : ¬ c → VmemCtrlRelME vc e) :
    VmemCtrlRelME vc (if c then t else e) :=
  RelME.ite_ctx ht he
theorem VmemCtrlRelME.ite {R : VmemRegions} {vc : VmemContract R} {ε α : Type} {c : Prop} [Decidable c]
    {t e : SailME ε α} (ht : VmemCtrlRelME vc t) (he : VmemCtrlRelME vc e) :
    VmemCtrlRelME vc (if c then t else e) :=
  RelME.ite_ctx (fun _ => ht) (fun _ => he)
theorem VmemCtrlRelME.cond_ctx {R : VmemRegions} {vc : VmemContract R} {ε α : Type} {b : Bool} {t e : SailME ε α}
    (ht : b = true → VmemCtrlRelME vc t) (he : b = false → VmemCtrlRelME vc e) :
    VmemCtrlRelME vc (cond b t e) :=
  RelME.cond_ctx ht he
theorem VmemCtrlRelME.seqRight {R : VmemRegions} {vc : VmemContract R} {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : VmemCtrlRelME vc m1) (h2 : VmemCtrlRelME vc m2) : VmemCtrlRelME vc (m1 *> m2) :=
  RelME.seqRight (R := VmemCtrlStepR vc) (fun _ _ _ => VmemCtrlStepR.trans) h1 h2
theorem VmemCtrlRelME.seqLeft {R : VmemRegions} {vc : VmemContract R} {ε α β : Type} {m1 : SailME ε α} {m2 : SailME ε β}
    (h1 : VmemCtrlRelME vc m1) (h2 : VmemCtrlRelME vc m2) : VmemCtrlRelME vc (m1 <* m2) :=
  RelME.seqLeft (R := VmemCtrlStepR vc) (VmemCtrlStepR.refl vc) (fun _ _ _ => VmemCtrlStepR.trans) h1 h2
theorem VmemCtrlRelME.map {R : VmemRegions} {vc : VmemContract R} {ε α β : Type} (f : α → β) {m : SailME ε α}
    (hm : VmemCtrlRelME vc m) : VmemCtrlRelME vc (f <$> m) :=
  RelME.map (R := VmemCtrlStepR vc) (VmemCtrlStepR.refl vc) (fun _ _ _ => VmemCtrlStepR.trans) f hm
theorem VmemCtrlRelME.map_error {R : VmemRegions} {vc : VmemContract R} {ε ε' α : Type}
    (f : (Sail.Error exception ⊕ ε) → (Sail.Error exception ⊕ ε'))
    {m : SailME ε α} (hm : VmemCtrlRelME vc m) : VmemCtrlRelME vc (ExceptT.map_error m f) := by
  intro s r s' h
  unfold ExceptT.map_error ExceptT.run at h
  obtain ⟨r1, s1, h1, h2⟩ := bind_ok_elim h
  have hs := hm s r1 s1 h1
  cases r1 <;> (obtain ⟨_, hs'⟩ := pure_ok_iff.mp h2; rw [← hs']; exact hs)
theorem VmemCtrlRelME.dite {R : VmemRegions} {vc : VmemContract R} {ε α : Type} {c : Prop} [Decidable c]
    {t : c → SailME ε α} {e : ¬ c → SailME ε α}
    (ht : ∀ h, VmemCtrlRelME vc (t h)) (he : ∀ h, VmemCtrlRelME vc (e h)) :
    VmemCtrlRelME vc (if h : c then t h else e h) :=
  RelME.dite ht he
theorem VmemCtrlRelME.andM {R : VmemRegions} {vc : VmemContract R} {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : VmemCtrlRelME vc m1) (h2 : VmemCtrlRelME vc m2) : VmemCtrlRelME vc (m1 <&&> m2) :=
  RelME.andM (R := VmemCtrlStepR vc) (VmemCtrlStepR.refl vc) (fun _ _ _ => VmemCtrlStepR.trans) h1 h2
theorem VmemCtrlRelME.orM {R : VmemRegions} {vc : VmemContract R} {ε : Type} {m1 m2 : SailME ε Bool}
    (h1 : VmemCtrlRelME vc m1) (h2 : VmemCtrlRelME vc m2) : VmemCtrlRelME vc (m1 <||> m2) :=
  RelME.orM (R := VmemCtrlStepR vc) (VmemCtrlStepR.refl vc) (fun _ _ _ => VmemCtrlStepR.trans) h1 h2
theorem VmemCtrlRelME.run {R : VmemRegions} {vc : VmemContract R} {α : Type} {m : SailME α α}
    (hm : VmemCtrlRelME vc m) : VmemCtrlRel vc (SailME.run m) :=
  RelME.run hm
theorem VmemCtrlRelME.bind_lift_spec {R : VmemRegions} {vc : VmemContract R} {ε α β : Type} {P : α → Prop}
    {m : SailM α} {f : α → SailME ε β}
    (hm : ∀ s a s', m.run s = .ok a s' → s' = s ∧ P a)
    (hf : ∀ a, P a → VmemCtrlRelME vc (f a)) :
    VmemCtrlRelME vc ((liftM m : SailME ε α) >>= f) := fun s r s' h => by
  change (EStateM.bind (EStateM.bind m (fun a => EStateM.pure (Except.ok a)))
    (ExceptT.bindCont f)).run s = .ok r s' at h
  unfold EStateM.run EStateM.bind EStateM.pure at h
  cases hma : m s with
  | error _ _ => rw [hma] at h; cases h
  | ok a s2 =>
    obtain ⟨rfl, hpa⟩ := hm s a s2 hma
    rw [hma] at h
    exact hf a hpa _ r s' h
theorem VmemCtrlRelME.bind_lift_sail_assert {R : VmemRegions} {vc : VmemContract R} {ε α : Type} {c : Bool}
    {msg : String} {f : Unit → SailME ε α} (hf : c = true → VmemCtrlRelME vc (f ())) :
    VmemCtrlRelME vc ((liftM (LeanRV64D.sail_assert c msg) : SailME ε Unit) >>= f) :=
  VmemCtrlRelME.bind_lift_spec
    (fun _ _ _ h => let ⟨hc, hs'⟩ := sail_assert_ok_elim h; ⟨hs', hc⟩)
    (fun _ hc => hf hc)
theorem VmemCtrlRelME.forIn'_intRange {R : VmemRegions} {vc : VmemContract R} {ε β : Type} (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b, VmemCtrlRelME vc (f i hi b)) :
    VmemCtrlRelME vc (ForIn'.forIn' r init f) :=
  fun _ _ _ h => intRange_forIn'_rel_ME (VmemCtrlStepR.refl vc) VmemCtrlStepR.trans r init f
    (fun i hi b s res s' hr => hf i hi b s res s' hr) h
theorem VmemCtrlRelME.forIn_intRange {R : VmemRegions} {vc : VmemContract R} {ε β : Type} (r : _root_.IntRange) (init : β)
    (f : Int → β → SailME ε (ForInStep β))
    (hf : ∀ i b, VmemCtrlRelME vc (f i b)) :
    VmemCtrlRelME vc (ForIn.forIn r init f) :=
  VmemCtrlRelME.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)
theorem VmemCtrlRelME.forIn_loop_terminating {R : VmemRegions} {vc : VmemContract R} {ε β : Type}
    (Inv : β → Prop) (measure : β → Nat)
    (f : Unit → β → SailME ε (ForInStep β))
    (hf : ∀ b, Inv b → VmemCtrlRelME vc (f () b))
    (hdec : ∀ b s b' s', Inv b →
      (ExceptT.run (f () b)).run s = .ok (.ok (.yield b')) s' →
      Inv b' ∧ measure b' < measure b)
    (init : β) (hinit : Inv init) :
    VmemCtrlRelME vc (ForIn.forIn (Lean.Loop.mk) init f) :=
  fun _ _ _ h => forIn_loop_terminating_rel (R := VmemCtrlStepR vc) (fun h1 h2 => h1.trans h2) Inv measure f
    (fun b hb s r s' hr => hf b hb s r s' hr) hdec init hinit h

/-! #### Mode-Independent Built-Ins for `VmemCtrlRel` -/

theorem vmemCtrlRel_dirty_fd_context {R : VmemRegions} (vc : VmemContract R) (htag : TagRamContract) :
    VmemCtrlRel vc (dirty_fd_context ()) :=
  (pureCtrlRel_dirty_fd_context htag).toVmemCtrlRel

theorem vmemCtrlRel_dirty_v_context {R : VmemRegions} (vc : VmemContract R) (htag : TagRamContract) :
    VmemCtrlRel vc (dirty_v_context ()) :=
  (pureCtrlRel_dirty_v_context htag).toVmemCtrlRel

theorem vmemCtrlRel_mmio_write {R : VmemRegions} (vc : VmemContract R) (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) :
    VmemCtrlRel vc (mmio_write paddr width data) :=
  (pureCtrlRel_mmio_write htag hplat paddr width data).toVmemCtrlRel

/-- Mode-independent (Svadu & Svade) `VmemCtrlRel` for `translateAddr`. -/
theorem vmemCtrlRel_translateAddr {R : VmemRegions} (vc : VmemContract R)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) :
    VmemCtrlRel vc (translateAddr vAddr ac) :=
  fun s res s' hrun hinv => by
    obtain ⟨hnc, hctrl, hvmem', hhost⟩ := vc.translate_step vAddr ac s res s' hinv hrun
    exact ⟨hnc, hctrl, hvmem', hhost⟩

/-- Mode-independent (Svadu & Svade) `VmemCtrlRel` for `vmem_read`. -/
theorem vmemCtrlRel_vmem_read {R : VmemRegions} (vc : VmemContract R)
    (hplat : PlatformExterns)
    (rs : regidx) (offset : BitVec 64) (width : Nat)
    (acc : AccessType ext_access_type) (aq rl res : Bool) :
    VmemCtrlRel vc (vmem_read rs offset width acc aq rl res) := by
  unfold vmem_read
  refine VmemCtrlRelME.run ?_
  refine VmemCtrlRelME.bind
    (VmemCtrlRelME.bind (VmemCtrlRelME.lift (stateEq_ext_data_get_addr rs offset acc width).toVmemCtrlRel) fun r => by
      cases r with
      | Ext_DataAddr_OK v => exact VmemCtrlRelME.pure v
      | Ext_DataAddr_Error _ => exact VmemCtrlRelME.throw _)
    fun vaddr => ?_
  refine VmemCtrlRelME.bind
    (VmemCtrlRelME.ite
      (VmemCtrlRelME.ite (VmemCtrlRelME.throw _) (VmemCtrlRelME.pure ()))
      (VmemCtrlRelME.ite (VmemCtrlRelME.throw _) (VmemCtrlRelME.pure ())))
    fun _ => ?_
  refine VmemCtrlRelME.bind_lift_spec (split_misaligned_spec vaddr width) fun ⟨n, bytes⟩ _ => ?_
  dsimp only; unfold misaligned_order
  have hload_res : ∀ a, VmemCtrlRel vc (load_reservation a) := fun a =>
    ((hplat.load_reservation_capState a).toPureCtrlRel_of_tlbEq (hplat.load_reservation_tlbEq a)).toVmemCtrlRel
  split
  · refine VmemCtrlRelME.bind ?_ (fun _ => VmemCtrlRelME.pure _)
    refine VmemCtrlRelME.bind
      (VmemCtrlRelME.forIn_loop_terminating
        (Inv := fun _ => True) (measure := fun st => st.2.2) _ ?_ ?_ _ trivial)
      (fun _ => VmemCtrlRelME.pure _)
    · intro ⟨data, finished, i⟩ _
      refine VmemCtrlRelME.bind
        (VmemCtrlRelME.bind (VmemCtrlRelME.lift (vmemCtrlRel_translateAddr vc _ _)) fun tr => by
          cases tr with
          | Err _ => exact VmemCtrlRelME.throw _
          | Ok p =>
            refine VmemCtrlRelME.bind (VmemCtrlRelME.lift (stateEq_mem_read _ _ _ _ _ _ _).toVmemCtrlRel) fun mr => by
              cases mr with
              | Err _ => exact VmemCtrlRelME.throw _
              | Ok _ =>
                exact VmemCtrlRelME.bind
                  (VmemCtrlRelME.ite (VmemCtrlRelME.lift (hload_res _)) (VmemCtrlRelME.pure ()))
                  fun _ => VmemCtrlRelME.pure _)
        fun _ => by
          dsimp only; split <;> exact VmemCtrlRelME.bind (VmemCtrlRelME.pure _) fun _ =>
            VmemCtrlRelME.ite (VmemCtrlRelME.pure _) (VmemCtrlRelME.bind (VmemCtrlRelME.pure _) fun _ => VmemCtrlRelME.pure _)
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
  · refine VmemCtrlRelME.bind ?_ (fun _ => VmemCtrlRelME.pure _)
    refine VmemCtrlRelME.bind
      (VmemCtrlRelME.forIn_loop_terminating
        (Inv := fun st => st.2.2 ≤ (n - 1).toNat)
        (measure := fun st => (n - 1).toNat - st.2.2) _ ?_ ?_ _ (Nat.zero_le _))
      (fun _ => VmemCtrlRelME.pure _)
    · intro ⟨data, finished, i⟩ _
      refine VmemCtrlRelME.bind
        (VmemCtrlRelME.bind (VmemCtrlRelME.lift (vmemCtrlRel_translateAddr vc _ _)) fun tr => by
          cases tr with
          | Err _ => exact VmemCtrlRelME.throw _
          | Ok p =>
            refine VmemCtrlRelME.bind (VmemCtrlRelME.lift (stateEq_mem_read _ _ _ _ _ _ _).toVmemCtrlRel) fun mr => by
              cases mr with
              | Err _ => exact VmemCtrlRelME.throw _
              | Ok _ =>
                exact VmemCtrlRelME.bind
                  (VmemCtrlRelME.ite (VmemCtrlRelME.lift (hload_res _)) (VmemCtrlRelME.pure ()))
                  fun _ => VmemCtrlRelME.pure _)
        fun _ => by
          dsimp only; split <;> exact VmemCtrlRelME.bind (VmemCtrlRelME.pure _) fun _ =>
            VmemCtrlRelME.ite (VmemCtrlRelME.pure _) (VmemCtrlRelME.bind (VmemCtrlRelME.pure _) fun _ => VmemCtrlRelME.pure _)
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
