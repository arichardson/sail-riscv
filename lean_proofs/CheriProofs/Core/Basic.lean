/-
  CheriProofs.Core.Basic
  =================
  Foundational definitions, Hoare-triple combinators (`PreservesInv`, `PreservesRegs`,
  `PureSail`, `Hoare`), weakest-precondition and totality calculi (`wpPartial`, `wpTotal`,
  `TotalHoare`, `NoError`), CSR address constants (`CsrAddr`), register-invariant helpers,
  and monadic stepping tactics for the Sail-generated RV64D CHERI-Alliance RISC-V model (`LeanRV64D`).
-/

import Init.Internal.Order.While
import LeanRV64D.CheriCapCommon
import LeanRV64D.CheriRegs
import LeanRV64D.CheriMem

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Machine State, Capability Well-Formedness & Register Invariants -/

/-- The sequential machine state used by Sail's `SailM` monad. -/
abbrev State := SequentialState RegisterType trivialChoiceSource

/-- A capability is **well-formed** if, whenever `tag = true`, `capIsMalformed c = false`. -/
def capWellFormed (c : Capability) : Prop :=
  c.tag = true → capIsMalformed c = false

/-- Explicit decomposition of `capWellFormed`: a tagged capability has zero reserved bits
    (`reserved_0 = 0`, `reserved_1 = 0`), valid permissions and bounds encodings, and
    `g = 0` when `Zylg` is disabled (`sys_cheri_zylg = false`). -/
theorem capWellFormed_iff (c : Capability) :
    capWellFormed c ↔
      (c.tag = true →
        c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 ∧
        permsMalformed c = false ∧ boundsMalformed c = false ∧
        (sys_cheri_zylg = false → c.g = 0#1)) := by
  unfold capWellFormed capIsMalformed capReservedValid
  simp only [Functions.not, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, zeros, BitVec.zero_eq]
  exact ⟨fun h ht =>
    let ⟨⟨h0, h1, hg⟩, hp, hb⟩ := h ht
    ⟨h0, h1, hp, hb, fun hz => hg.resolve_left (by simp [hz])⟩,
   fun h ht =>
    let ⟨h0, h1, hp, hb, hg⟩ := h ht
    ⟨⟨h0, h1, match hz : sys_cheri_zylg with
              | false => Or.inr (hg hz)
              | true => Or.inl rfl⟩, hp, hb⟩⟩

/-- A `Capability` struct is **canonical** when its internal bounds fields `(internal_exponent, E, B, T)`
    satisfy the CHERI Concentrate normalization invariant (proved in `CheriProofs.Core.Compression` to be
    equivalent to lying in the image of 129-bit hardware decoding `bitsToCap`). -/
def CapCanonical (c : Capability) : Prop :=
  match c.internal_exponent with
  | false =>
      c.E = 0 ∧ Sail.BitVec.extractLsb (c.T - c.B) 13 12 = 0#2
  | true =>
      (-11 : Int) ≤ c.E ∧ c.E ≤ 52 ∧
      Sail.BitVec.extractLsb c.B 2 0 = 0#3 ∧
      Sail.BitVec.extractLsb c.T 2 0 = 0#3 ∧
      Sail.BitVec.extractLsb (c.T - c.B) 13 12 = 1#2

theorem capCanonical_null_cap : CapCanonical null_cap := by
  unfold CapCanonical null_cap Functions.cap_max_E Functions.cap_mantissa_width zeros Sail.BitVec.extractLsb
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem capCanonical_root_cap : CapCanonical root_cap := capCanonical_null_cap

/- Named 12-bit architectural CSR addresses used across CHERI security proofs. -/
namespace CsrAddr
def mtvec    : BitVec 12 := 0x305#12
def mscratch : BitVec 12 := 0x340#12
def mepc     : BitVec 12 := 0x341#12
def stvec    : BitVec 12 := 0x105#12
def sscratch : BitVec 12 := 0x140#12
def sepc     : BitVec 12 := 0x141#12
def ddc      : BitVec 12 := 0x03F#12
def mtidc    : BitVec 12 := 0x37F#12
def stidc    : BitVec 12 := 0x17F#12
def utidc    : BitVec 12 := 0x07F#12
def medeleg  : BitVec 12 := 0x302#12

/-- True for the 10 implemented YLEN-wide capability CSRs. -/
def isImplementedYlenCsr (csr : BitVec 12) : Prop :=
  csr = mtvec ∨ csr = mscratch ∨ csr = mepc ∨
  csr = stvec ∨ csr = sscratch ∨ csr = sepc ∨
  csr = ddc ∨ csr = mtidc ∨ csr = stidc ∨ csr = utidc
end CsrAddr

/-- True for all 43 `Capability`-typed architectural registers in RV64D. -/
def isCapReg : Register → Bool
  | .x1 | .x2 | .x3 | .x4 | .x5 | .x6 | .x7 | .x8
  | .x9 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16
  | .x17 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24
  | .x25 | .x26 | .x27 | .x28 | .x29 | .x30 | .x31
  | .PCC | .nextPCC | .ddc | .utidc
  | .mtvec_y | .stvec_y | .mepc_y | .sepc_y
  | .mscratch_y | .sscratch_y | .mtidc | .stidc => true
  | _ => false

/-- Parameterized predicate over all 43 `Capability`-typed architectural registers:
    `P_unpriv` applies to the 35 U-mode-readable capability registers (`x1`–`x31`, `PCC`,
    `nextPCC`, `ddc`, `utidc`), `P_priv` applies to the 8 M/S-mode privileged capability CSRs,
    and non-capability registers are `True`. -/
def RegCapProp (P_unpriv P_priv : Capability → Prop) : (r : Register) → RegisterType r → Prop
  | .x1, c | .x2, c | .x3, c | .x4, c | .x5, c | .x6, c | .x7, c | .x8, c
  | .x9, c | .x10, c | .x11, c | .x12, c | .x13, c | .x14, c | .x15, c | .x16, c
  | .x17, c | .x18, c | .x19, c | .x20, c | .x21, c | .x22, c | .x23, c | .x24, c
  | .x25, c | .x26, c | .x27, c | .x28, c | .x29, c | .x30, c | .x31, c
  | .PCC, c | .nextPCC, c | .ddc, c | .utidc, c => P_unpriv c
  | .mtvec_y, c | .stvec_y, c | .mepc_y, c | .sepc_y, c
  | .mscratch_y, c | .sscratch_y, c | .mtidc, c | .stidc, c => P_priv c
  | _, _ => True

/-- Every stored architectural register satisfies `P r v`. -/
def RegPredInv (P : (r : Register) → RegisterType r → Prop) (s : State) : Prop :=
  ∀ (r : Register) (v : RegisterType r), s.regs.get? r = some v → P r v

abbrev RegValWellFormed : (r : Register) → RegisterType r → Prop :=
  RegCapProp capWellFormed capWellFormed

abbrev StateWellFormed : State → Prop := RegPredInv RegValWellFormed

/-- Every stored capability register in `s` (tagged or untagged) is 129-bit `CapCanonical`. -/
abbrev StateCanonical : State → Prop :=
  RegPredInv (RegCapProp CapCanonical CapCanonical)

/-- Two machine states agree on all 43 `Capability`-typed registers (allowing non-capability
    registers such as `tlb`, `mip`, `mtime`, `mtimecmp`, or `htif_*` to differ). -/
def CapRegsEq (s1 s2 : State) : Prop :=
  ∀ r, isCapReg r = true → s1.regs.get? r = s2.regs.get? r

/-- Two machine states agree on the privilege, debug-mode, and hart-activity registers
    (`debug_mode_active`, `true_cur_privilege`, `hart_state`). -/
structure ModeRegsEq (s1 s2 : State) : Prop where
  debugModeEq : s1.regs.get? Register.debug_mode_active = s2.regs.get? Register.debug_mode_active
  privilegeEq : s1.regs.get? Register.true_cur_privilege = s2.regs.get? Register.true_cur_privilege
  hartStateEq : s1.regs.get? Register.hart_state = s2.regs.get? Register.hart_state

theorem ModeRegsEq.refl (s : State) : ModeRegsEq s s := ⟨rfl, rfl, rfl⟩

theorem ModeRegsEq.symm {s1 s2 : State} (h : ModeRegsEq s1 s2) : ModeRegsEq s2 s1 :=
  ⟨h.debugModeEq.symm, h.privilegeEq.symm, h.hartStateEq.symm⟩

theorem ModeRegsEq.trans {s1 s2 s3 : State} (h12 : ModeRegsEq s1 s2) (h23 : ModeRegsEq s2 s3) :
    ModeRegsEq s1 s3 :=
  ⟨h12.debugModeEq.trans h23.debugModeEq, h12.privilegeEq.trans h23.privilegeEq,
   h12.hartStateEq.trans h23.hartStateEq⟩

theorem ModeRegsEq.of_regs_eq {s1 s2 : State} (h : s1.regs = s2.regs) : ModeRegsEq s1 s2 :=
  ⟨h ▸ rfl, h ▸ rfl, h ▸ rfl⟩

/-! ### 2. `SailM` Stepping Lemmas & Tactics -/

theorem esm_bind_ok {α β : Type} {m : SailM α} {f : α → SailM β} {s s1 : State} {a : α}
    (h : m.run s = EStateM.Result.ok a s1) : (m >>= f).run s = (f a).run s1 := by
  simp only [Bind.bind, EStateM.run, EStateM.bind] at h ⊢; rw [h]

theorem bind_ok_elim {α β : Type} {m : SailM α} {f : α → SailM β} {s s' : State} {b : β}
    (h : (m >>= f).run s = EStateM.Result.ok b s') :
    ∃ a s1, m.run s = EStateM.Result.ok a s1 ∧ (f a).run s1 = EStateM.Result.ok b s' := by
  simp only [Bind.bind, EStateM.run, EStateM.bind] at h
  cases hm : m s with
  | error e s1 => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, hm, h⟩

theorem pure_ok_iff {α : Type} {a b : α} {s s' : State} :
    (Pure.pure a : SailM α).run s = EStateM.Result.ok b s' ↔ a = b ∧ s = s' := by
  simp [Pure.pure, EStateM.run, EStateM.pure]

theorem andM_pure_true {m : SailM Bool} {s : State} :
    ((Pure.pure true : SailM Bool) <&&> m).run s = m.run s := rfl

theorem andM_pure_false {m : SailM Bool} {s : State} :
    ((Pure.pure false : SailM Bool) <&&> m).run s = EStateM.Result.ok false s := rfl

theorem orM_pure_true {m : SailM Bool} {s : State} :
    ((Pure.pure true : SailM Bool) <||> m).run s = EStateM.Result.ok true s := rfl

theorem orM_pure_false {m : SailM Bool} {s : State} :
    ((Pure.pure false : SailM Bool) <||> m).run s = m.run s := rfl

theorem andM_run_true {m1 m2 : SailM Bool} {s s1 : State}
    (h : m1.run s = EStateM.Result.ok true s1) : (m1 <&&> m2).run s = m2.run s1 := by
  unfold _root_.andM; rw [esm_bind_ok h]; rfl

theorem andM_run_false {m1 m2 : SailM Bool} {s s1 : State}
    (h : m1.run s = EStateM.Result.ok false s1) : (m1 <&&> m2).run s = EStateM.Result.ok false s1 := by
  unfold _root_.andM; rw [esm_bind_ok h]; rfl

theorem orM_run_true {m1 m2 : SailM Bool} {s s1 : State}
    (h : m1.run s = EStateM.Result.ok true s1) : (m1 <||> m2).run s = EStateM.Result.ok true s1 := by
  unfold _root_.orM; rw [esm_bind_ok h]; rfl

theorem orM_run_false {m1 m2 : SailM Bool} {s s1 : State}
    (h : m1.run s = EStateM.Result.ok false s1) : (m1 <||> m2).run s = m2.run s1 := by
  unfold _root_.orM; rw [esm_bind_ok h]; rfl

theorem internal_error_not_ok {α : Type} {file : String} {line : Int} {msg : String}
    {s s' : State} {a : α}
    (h : (internal_error file line msg : SailM α).run s = EStateM.Result.ok a s') : False := by
  unfold internal_error at h
  simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
        MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h

theorem sail_assert_true_ok (msg : String) (s : State) :
    (LeanRV64D.sail_assert true msg).run s = EStateM.Result.ok () s := rfl

theorem sail_assert_ok_elim {b : Bool} {msg : String} {s s' : State} {u : Unit}
    (h : (LeanRV64D.sail_assert b msg).run s = EStateM.Result.ok u s') : b = true ∧ s' = s := by
  simp only [LeanRV64D.sail_assert, PreSail.sail_assert, EStateM.run] at h
  cases b
  · simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  · simp [Pure.pure, EStateM.pure] at h; exact ⟨rfl, h.symm⟩

theorem readReg_eval {r : Register} {s : State} {v : RegisterType r}
    (h : s.regs.get? r = some v) : (LeanRV64D.readReg r).run s = EStateM.Result.ok v s := by
  simp only [LeanRV64D.readReg, PreSail.readReg, EStateM.run, Bind.bind, EStateM.bind,
             get, getThe, MonadStateOf.get, EStateM.get, h, Pure.pure, EStateM.pure]

theorem readReg_ok_elim {r : Register} {s s' : State} {v : RegisterType r}
    (h : (LeanRV64D.readReg r).run s = EStateM.Result.ok v s') :
    s.regs.get? r = some v ∧ s' = s := by
  simp only [LeanRV64D.readReg, PreSail.readReg, EStateM.run, Bind.bind, EStateM.bind,
             get, getThe, MonadStateOf.get, EStateM.get] at h
  cases hget : s.regs.get? r with
  | none => rw [hget] at h; simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  | some v0 => rw [hget] at h; simp [Pure.pure, EStateM.pure] at h; exact ⟨h.1 ▸ rfl, h.2.symm⟩

theorem writeReg_ok_elim {r : Register} {v : RegisterType r} {s s' : State} {u : Unit}
    (h : (LeanRV64D.writeReg r v).run s = EStateM.Result.ok u s') :
    s' = { s with regs := s.regs.insert r v } := by
  simp only [LeanRV64D.writeReg, PreSail.writeReg, EStateM.run, modify, modifyGet,
             MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  exact (EStateM.Result.ok.inj h).2.symm

theorem andM_ok_elim {m1 m2 : SailM Bool} {b : Bool} {s s' : State}
    (h : (m1 <&&> m2).run s = EStateM.Result.ok b s') :
    (m1.run s = EStateM.Result.ok false s' ∧ b = false) ∨
    (∃ s1, m1.run s = EStateM.Result.ok true s1 ∧ m2.run s1 = EStateM.Result.ok b s') := by
  unfold _root_.andM at h
  obtain ⟨b1, s1, h1, h2⟩ := bind_ok_elim h
  cases b1
  · obtain ⟨hb, hs⟩ := pure_ok_iff.mp h2; rw [hs] at h1; exact Or.inl ⟨h1, hb.symm⟩
  · exact Or.inr ⟨s1, h1, h2⟩

theorem orM_ok_elim {m1 m2 : SailM Bool} {b : Bool} {s s' : State}
    (h : (m1 <||> m2).run s = EStateM.Result.ok b s') :
    (m1.run s = EStateM.Result.ok true s' ∧ b = true) ∨
    (∃ s1, m1.run s = EStateM.Result.ok false s1 ∧ m2.run s1 = EStateM.Result.ok b s') := by
  unfold _root_.orM at h
  obtain ⟨b1, s1, h1, h2⟩ := bind_ok_elim h
  cases b1
  · exact Or.inr ⟨s1, h1, h2⟩
  · obtain ⟨hb, hs⟩ := pure_ok_iff.mp h2; rw [hs] at h1; exact Or.inl ⟨h1, hb.symm⟩

theorem andM_ok_true {m1 m2 : SailM Bool} {s s' : State}
    (h : (m1 <&&> m2).run s = EStateM.Result.ok true s') :
    ∃ s1, m1.run s = EStateM.Result.ok true s1 ∧ m2.run s1 = EStateM.Result.ok true s' := by
  rcases andM_ok_elim h with ⟨_, hf⟩ | h2
  · cases hf
  · exact h2

theorem andM_pure_ok_true {b : Bool} {m : SailM Bool} {s s' : State}
    (h : ((Pure.pure b : SailM Bool) <&&> m).run s = EStateM.Result.ok true s') :
    b = true ∧ m.run s = EStateM.Result.ok true s' := by
  obtain ⟨s1, hb, hm⟩ := andM_ok_true h
  obtain ⟨hb', rfl⟩ := pure_ok_iff.mp hb
  exact ⟨hb', hm⟩

theorem orM_ok_true {m1 m2 : SailM Bool} {s s' : State}
    (h : (m1 <||> m2).run s = EStateM.Result.ok true s') :
    m1.run s = EStateM.Result.ok true s' ∨
    ∃ s1, m1.run s = EStateM.Result.ok false s1 ∧ m2.run s1 = EStateM.Result.ok true s' := by
  rcases orM_ok_elim h with ⟨h1, _⟩ | h2
  · exact Or.inl h1
  · exact Or.inr h2

theorem clearTagIf_tag_eq_true {c : Capability} {cond : Bool}
    (h : (clearTagIf c cond).tag = true) : c.tag = true ∧ cond = false := by
  unfold clearTagIf at h
  simpa [Functions.not] using h

/-- Step forward through one `>>=` in a `SailM` hypothesis `h : (m >>= f).run s = ok b s'`. -/
macro "sail_step " h:ident " => " a:rcasesPat ", " s:rcasesPat ", " ha:rcasesPat : tactic =>
  `(tactic| obtain ⟨$a, $s, $ha, $h⟩ := bind_ok_elim $h)

/-- Unfold standard `SailM`/`EStateM` boilerplate in a goal or hypothesis. -/
macro "sail_run_simp" : tactic =>
  `(tactic| simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
    LeanRV64D.readReg, PreSail.readReg, LeanRV64D.writeReg, PreSail.writeReg,
    get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
    modify, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    LeanRV64D.sail_assert, PreSail.sail_assert, andM, orM, toBool])

/-! ### 3. Hoare-Triple Judgments (`PreservesInv`, `PreservesRegs`, `StateEq`, `PureSail`, `Hoare`)

Judgment hierarchy (from strongest to most general):
- `PureSail m Q`: leaves `State` untouched AND produces the exact same result from every state.
- `StateEq m`: read-only (`s' = s`), may depend on the current state (e.g. `readReg`, `cur_privilege`).
- `PreservesRegs m Q`: leaves `s.regs` unchanged, may touch non-register fields (e.g. RAM/tags).
- `PreservesInv I m Q`: preserves a state invariant `I` and establishes return predicate `Q`.
- `Hoare P m R`: general `{ P } m { R }` when postcondition differs from `P` (e.g. `JALR_capmode`). -/

/-- Generic invariant-preservation triple `{ I } m { I ∧ Q }`. -/
def PreservesInv (I : State → Prop) {α : Type} (m : SailM α) (Q : α → Prop := fun _ => True) : Prop :=
  ∀ s a s', I s → m.run s = EStateM.Result.ok a s' → I s' ∧ Q a

abbrev PreservesWellFormed {α : Type} (m : SailM α) (Q : α → Prop := fun _ => True) : Prop :=
  PreservesInv StateWellFormed m Q

/-- Computations that never modify any CPU register (`s'.regs = s.regs`). -/
def PreservesRegs {α : Type} (m : SailM α) (Q : α → Prop := fun _ => True) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' → s'.regs = s.regs ∧ Q a

/-- Read-only computations that leave the entire machine state unchanged (`s' = s`). -/
def StateEq {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' → s' = s

theorem StateEq.pure {α : Type} (a : α) : StateEq (Pure.pure a : SailM α) :=
  fun _ _ _ h => (pure_ok_iff.mp h).2.symm

theorem StateEq.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : StateEq m) (hf : ∀ a, StateEq (f a)) : StateEq (m >>= f) := fun s b s' h => by
  sail_step h => a, s1, h1; rw [hm s a s1 h1] at h; exact hf a s b s' h

theorem StateEq.readReg (r : Register) : StateEq (LeanRV64D.readReg r) :=
  fun _ _ _ h => (readReg_ok_elim h).2

theorem StateEq.sail_assert (p : Bool) (msg : String) : StateEq (LeanRV64D.sail_assert p msg) :=
  fun _ _ _ h => (sail_assert_ok_elim h).2

theorem StateEq.internal_error {α : Type} (f : String) (l : Int) (msg : String) :
    StateEq (internal_error f l msg : SailM α) :=
  fun _ _ _ h => absurd h internal_error_not_ok

theorem StateEq.andM {m1 m2 : SailM Bool} (h1 : StateEq m1) (h2 : StateEq m2) :
    StateEq (m1 <&&> m2) :=
  StateEq.bind h1 fun b => by cases b; exact StateEq.pure false; exact h2

theorem StateEq.orM {m1 m2 : SailM Bool} (h1 : StateEq m1) (h2 : StateEq m2) :
    StateEq (m1 <||> m2) :=
  StateEq.bind h1 fun b => by cases b; exact h2; exact StateEq.pure true

theorem StateEq.ite {α : Type} {c : Bool} {t e : SailM α}
    (ht : StateEq t) (he : StateEq e) : StateEq (if c = true then t else e) := by
  cases c; exact he; exact ht

theorem StateEq.toPreservesRegs {α : Type} {m : SailM α} (h : StateEq m) :
    PreservesRegs m (fun _ => True) :=
  fun s a s' hrun => ⟨congrArg SequentialState.regs (h s a s' hrun), trivial⟩

theorem StateEq.toPreservesInv {I : State → Prop} {α : Type} {m : SailM α} (h : StateEq m) :
    PreservesInv I m (fun _ => True) :=
  fun s a s' hs hrun => ⟨h s a s' hrun ▸ hs, trivial⟩

theorem PreservesInv.ofStateEq {I : State → Prop} {α : Type} {m : SailM α} {Q : α → Prop}
    (hse : StateEq m) (hpr : PreservesRegs m Q) : PreservesInv I m Q :=
  fun s a s' hs hrun => ⟨hse s a s' hrun ▸ hs, (hpr s a s' hrun).2⟩

/-- State-independent pure Sail helpers: leave the entire state untouched and produce
    the exact same result from ANY state `s2`. -/
def PureSail {α : Type} (m : SailM α) (Q : α → Prop := fun _ => True) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' → s' = s ∧ Q a ∧ ∀ s2, m.run s2 = EStateM.Result.ok a s2

/-- General Hoare triple `{ P } m { R }` (for instructions whose postcondition differs from `P`). -/
def Hoare (P : State → Prop) {α : Type} (m : SailM α) (R : α → State → Prop) : Prop :=
  ∀ s a s', P s → m.run s = EStateM.Result.ok a s' → R a s'

/-- A state predicate depends only on CPU registers. -/
def RegOnlyInv (I : State → Prop) : Prop :=
  ∀ s1 s2, s1.regs = s2.regs → I s1 → I s2

theorem regOnly_regPred (P : (r : Register) → RegisterType r → Prop) : RegOnlyInv (RegPredInv P) :=
  fun _ _ hregs h1 r v hget => h1 r v (hregs ▸ hget)

theorem regOnly_stateWellFormed : RegOnlyInv StateWellFormed := regOnly_regPred RegValWellFormed

theorem regPredInv_insert {P : (r : Register) → RegisterType r → Prop} {s : State}
    (h : RegPredInv P s) (r : Register) (v : RegisterType r) (hv : P r v) :
    RegPredInv P { s with regs := s.regs.insert r v } := by
  intro r' v' hget
  dsimp only at hget
  rw [Std.ExtDHashMap.get?_insert] at hget
  split at hget
  · next heq =>
    have hrr : r = r' := by simpa [beq_iff_eq] using heq
    subst hrr; simp only [cast_eq, Option.some.injEq] at hget; subst hget; exact hv
  · exact h r' v' hget

/-- A state predicate depends only on the 43 `Capability`-typed registers (insensitive to
    updates of non-capability registers like `tlb`, `mip`, `mtime`, `mtimecmp`, `htif_*`). -/
def CapRegOnlyInv (I : State → Prop) : Prop :=
  ∀ s1 s2, CapRegsEq s1 s2 → I s1 → I s2

theorem capRegOnly_regCapProp (P_u P_p : Capability → Prop) :
    CapRegOnlyInv (RegPredInv (RegCapProp P_u P_p)) := by
  intro s1 s2 heq h1 r v hget
  cases r
  all_goals
    first
    | trivial
    | exact h1 _ v ((heq _ rfl).trans hget)

theorem capRegOnly_stateWellFormed : CapRegOnlyInv StateWellFormed :=
  capRegOnly_regCapProp capWellFormed capWellFormed

theorem capRegOnly_stateCanonical : CapRegOnlyInv StateCanonical :=
  capRegOnly_regCapProp CapCanonical CapCanonical

/-- A state predicate depends only on the 43 `Capability`-typed registers and the 3 mode
    registers (`debug_mode_active`, `true_cur_privilege`, `hart_state`). -/
def CapModeRegOnlyInv (I : State → Prop) : Prop :=
  ∀ s1 s2, CapRegsEq s1 s2 → ModeRegsEq s1 s2 → I s1 → I s2

theorem CapRegOnlyInv.toCapMode {I : State → Prop} (h : CapRegOnlyInv I) :
    CapModeRegOnlyInv I :=
  fun s1 s2 hc _ => h s1 s2 hc

theorem PreservesRegs.toPreservesInv {I : State → Prop} (hI : RegOnlyInv I)
    {α : Type} {m : SailM α} {Q : α → Prop} (h : PreservesRegs m Q) : PreservesInv I m Q := by
  intro s a s' hs hrun
  obtain ⟨hregs, hq⟩ := h s a s' hrun
  exact ⟨hI s s' hregs.symm hs, hq⟩

/-! ### 4. Combinators -/

theorem PreservesInv.pure {I : State → Prop} {α : Type} {a : α} {Q : α → Prop}
    (ha : Q a) : PreservesInv I (Pure.pure a : SailM α) Q := by
  intro s a' s' hs hrun; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨hs, ha⟩

theorem PreservesRegs.pure {α : Type} {a : α} {Q : α → Prop}
    (ha : Q a) : PreservesRegs (Pure.pure a : SailM α) Q := by
  intro s a' s' hrun; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, ha⟩

theorem PureSail.pure {α : Type} {a : α} {Q : α → Prop}
    (ha : Q a) : PureSail (Pure.pure a : SailM α) Q := by
  intro s a' s' hrun; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, ha, fun _ => rfl⟩

theorem PreservesInv.bind {I : State → Prop} {α β : Type} {m : SailM α} {f : α → SailM β}
    {P : α → Prop} {Q : β → Prop}
    (hm : PreservesInv I m P) (hf : ∀ a, P a → PreservesInv I (f a) Q) :
    PreservesInv I (m >>= f) Q := by
  intro s b s'' hs hrun
  sail_step hrun => a, s1, h1
  obtain ⟨hs1, hpa⟩ := hm s a s1 hs h1
  exact hf a hpa s1 b s'' hs1 hrun

theorem PreservesRegs.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    {P : α → Prop} {Q : β → Prop}
    (hm : PreservesRegs m P) (hf : ∀ a, P a → PreservesRegs (f a) Q) :
    PreservesRegs (m >>= f) Q := by
  intro s b s'' hrun
  sail_step hrun => a, s1, h1
  obtain ⟨hr1, hpa⟩ := hm s a s1 h1
  obtain ⟨hr2, hqb⟩ := hf a hpa s1 b s'' hrun
  exact ⟨hr2.trans hr1, hqb⟩

theorem PureSail.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    {P : α → Prop} {Q : β → Prop}
    (hm : PureSail m P) (hf : ∀ a, P a → PureSail (f a) Q) :
    PureSail (m >>= f) Q := by
  intro s b s'' hrun
  sail_step hrun => a, s1, h1
  obtain ⟨hs1, hpa, hm_all⟩ := hm s a s1 h1
  rw [hs1] at hrun
  obtain ⟨hs2, hqb, hf_all⟩ := hf a hpa s b s'' hrun
  exact ⟨hs2, hqb, fun s2 => (esm_bind_ok (hm_all s2)).trans (hf_all s2)⟩

theorem PreservesInv.weaken {I : State → Prop} {α : Type} {m : SailM α} {P Q : α → Prop}
    (hm : PreservesInv I m P) (himp : ∀ a, P a → Q a) : PreservesInv I m Q :=
  fun s a s' hs hrun => let ⟨hs', hp⟩ := hm s a s' hs hrun; ⟨hs', himp a hp⟩

theorem PreservesInv.ofEquiv {I J : State → Prop} {α : Type} {m : SailM α} {Q : α → Prop}
    (hiff : ∀ s, I s ↔ J s) (hm : PreservesInv J m Q) : PreservesInv I m Q :=
  fun s a s' hi hr => let ⟨hj', hq⟩ := hm s a s' ((hiff s).mp hi) hr; ⟨(hiff s').mpr hj', hq⟩

theorem PreservesRegs.weaken {α : Type} {m : SailM α} {P Q : α → Prop}
    (hm : PreservesRegs m P) (himp : ∀ a, P a → Q a) : PreservesRegs m Q :=
  fun s a s' hrun => let ⟨hr, hp⟩ := hm s a s' hrun; ⟨hr, himp a hp⟩

theorem PureSail.weaken {α : Type} {m : SailM α} {P Q : α → Prop}
    (hm : PureSail m P) (himp : ∀ a, P a → Q a) : PureSail m Q :=
  fun s a s' hrun => let ⟨hs, hp, hall⟩ := hm s a s' hrun; ⟨hs, himp a hp, hall⟩

theorem PureSail.toPreservesRegs {α : Type} {m : SailM α} {Q : α → Prop}
    (h : PureSail m Q) : PreservesRegs m Q :=
  fun s a s' hrun => let ⟨hs, hq, _⟩ := h s a s' hrun; ⟨congrArg SequentialState.regs hs, hq⟩

theorem PureSail.toPreservesInvAny {I : State → Prop} {α : Type} {m : SailM α} {Q : α → Prop}
    (h : PureSail m Q) : PreservesInv I m Q :=
  fun s a s' hs hrun => let ⟨hs', hq, _⟩ := h s a s' hrun; ⟨hs' ▸ hs, hq⟩

theorem PureSail.toStateEq {α : Type} {m : SailM α} {Q : α → Prop} (h : PureSail m Q) :
    StateEq m :=
  fun s a s' hrun => (h s a s' hrun).1

theorem PureSail.stateEq {α : Type} {m : SailM α} {Q : α → Prop} (h : PureSail m Q)
    {s s' : State} {a : α} (hrun : m.run s = EStateM.Result.ok a s') : s' = s :=
  h.toStateEq s a s' hrun

theorem PureSail.post {α : Type} {m : SailM α} {P : α → Prop} (h : PureSail m P)
    {s s' : State} {a : α} (hrun : m.run s = EStateM.Result.ok a s') : P a :=
  (h s a s' hrun).2.1

theorem PureSail.transfer {α : Type} {m : SailM α} {Q : α → Prop} (h : PureSail m Q)
    {s s' : State} {a : α} (hrun : m.run s = EStateM.Result.ok a s') (s2 : State) :
    m.run s2 = EStateM.Result.ok a s2 :=
  (h s a s' hrun).2.2 s2

theorem PureSail.onDefault {α : Type} {m : SailM α} {Q : α → Prop} (h : PureSail m Q)
    {s s' : State} {a : α} (hrun : m.run s = EStateM.Result.ok a s') :
    m.run default = EStateM.Result.ok a default :=
  h.transfer hrun default

theorem PureSail.assert (p : Bool) (msg : String) :
    PureSail (LeanRV64D.sail_assert p msg) (fun _ => p = true) := by
  intro s a s' hrun
  obtain ⟨rfl, rfl⟩ := sail_assert_ok_elim hrun
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem PreservesInv.assertAny {I : State → Prop} (p : Bool) (msg : String) :
    PreservesInv I (LeanRV64D.sail_assert p msg) (fun _ => p = true) :=
  (PureSail.assert p msg).toPreservesInvAny

theorem preservesRegs_internal_error {α : Type} (f : String) (l : Int) (msg : String) (P : α → Prop) :
    PreservesRegs (internal_error f l msg : SailM α) P :=
  fun _ _ _ h => False.elim (internal_error_not_ok h)

theorem preservesInv_internal_error {I : State → Prop} {α : Type} (f : String) (l : Int) (msg : String)
    (P : α → Prop) : PreservesInv I (internal_error f l msg : SailM α) P :=
  fun _ _ _ _ h => False.elim (internal_error_not_ok h)

theorem PreservesRegs.readReg (r : Register) : PreservesRegs (LeanRV64D.readReg r) (fun _ => True) :=
  fun _ _ _ hrun => ⟨congrArg SequentialState.regs (readReg_ok_elim hrun).2, trivial⟩

theorem readReg_regPred (P : (r : Register) → RegisterType r → Prop) (r : Register) :
    PreservesInv (RegPredInv P) (LeanRV64D.readReg r) (P r) := by
  intro s a s' hinv hrun
  obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
  exact ⟨hinv, hinv r a hget⟩

theorem writeReg_regPred (P : (r : Register) → RegisterType r → Prop)
    (r : Register) (v : RegisterType r) (hv : P r v) :
    PreservesInv (RegPredInv P) (LeanRV64D.writeReg r v) (fun _ => True) := fun s _ s' hinv hrun => by
  rw [writeReg_ok_elim hrun]
  exact ⟨regPredInv_insert hinv r v hv, trivial⟩

theorem PreservesWellFormed.readReg (r : Register) :
    PreservesWellFormed (LeanRV64D.readReg r) (RegValWellFormed r) :=
  readReg_regPred RegValWellFormed r

theorem PreservesWellFormed.writeReg (r : Register) (v : RegisterType r) (hv : RegValWellFormed r v) :
    PreservesWellFormed (LeanRV64D.writeReg r v) (fun _ => True) :=
  writeReg_regPred RegValWellFormed r v hv

theorem PreservesRegs.andM {m1 m2 : SailM Bool}
    (h1 : PreservesRegs m1 (fun _ => True)) (h2 : PreservesRegs m2 (fun _ => True)) :
    PreservesRegs (m1 <&&> m2) (fun _ => True) :=
  PreservesRegs.bind h1 fun b _ => by cases b; exact PreservesRegs.pure trivial; exact h2

theorem PreservesRegs.orM {m1 m2 : SailM Bool}
    (h1 : PreservesRegs m1 (fun _ => True)) (h2 : PreservesRegs m2 (fun _ => True)) :
    PreservesRegs (m1 <||> m2) (fun _ => True) :=
  PreservesRegs.bind h1 fun b _ => by cases b; exact h2; exact PreservesRegs.pure trivial

theorem PureSail.andM {m1 m2 : SailM Bool}
    (h1 : PureSail m1 (fun _ => True)) (h2 : PureSail m2 (fun _ => True)) :
    PureSail (m1 <&&> m2) (fun _ => True) :=
  PureSail.bind h1 fun b _ => by cases b; exact PureSail.pure trivial; exact h2

theorem PureSail.orM {m1 m2 : SailM Bool}
    (h1 : PureSail m1 (fun _ => True)) (h2 : PureSail m2 (fun _ => True)) :
    PureSail (m1 <||> m2) (fun _ => True) :=
  PureSail.bind h1 fun b _ => by cases b; exact h2; exact PureSail.pure trivial

theorem PureSail.andM_both {m1 m2 : SailM Bool} {P1 P2 : Prop}
    (h1 : PureSail m1 (fun b => b = true → P1))
    (h2 : P1 → PureSail m2 (fun b => b = true → P2)) :
    PureSail (m1 <&&> m2) (fun b => b = true → P1 ∧ P2) :=
  PureSail.bind h1 fun b hb => by
    cases b
    · exact PureSail.pure (fun h => by cases h)
    · exact (h2 (hb rfl)).weaken (fun _ hb2 h => ⟨hb rfl, hb2 h⟩)

theorem Hoare.pure {P : State → Prop} {α : Type} {a : α} {R : α → State → Prop}
    (h : ∀ s, P s → R a s) : Hoare P (Pure.pure a : SailM α) R := by
  intro s a' s' hp hrun; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact h s hp

theorem Hoare.bind {P : State → Prop} {α β : Type} {m : SailM α} {f : α → SailM β}
    {M : α → State → Prop} {R : β → State → Prop}
    (hm : Hoare P m M) (hf : ∀ a, Hoare (M a) (f a) R) : Hoare P (m >>= f) R := by
  intro s b s'' hp hrun
  sail_step hrun => a, s1, h1
  exact hf a s1 b s'' (hm s a s1 hp h1) hrun

theorem Hoare.ofPreservesInv {P : State → Prop} {α : Type} {m : SailM α} {Q : α → Prop}
    (h : PreservesInv P m Q) : Hoare P m (fun a s' => P s' ∧ Q a) := h

/-! ### 5. Shared Loop Induction & Order-Theoretic `MonadTail` Helpers -/

private theorem intRange_measure_lt (r : _root_.IntRange) {i : Int} (hmem : i ∈ r) :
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

theorem intRange_forIn'_rel {R : State → State → Prop} {β : Type}
    (hrefl : ∀ s, R s s) (htrans : ∀ {s1 s2 s3}, R s1 s2 → R s2 s3 → R s1 s3)
    (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailM (ForInStep β))
    (hf : ∀ i hi b s step s', (f i hi b).run s = .ok step s' → R s s')
    {s s' : State} {res : β}
    (hrun : (ForIn'.forIn' r init f).run s = .ok res s') : R s s' := by
  have go : ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      ∀ s1 s2 out, (_root_.IntRange.forIn'.loop r f b i hs).run s1 = .ok out s2 → R s1 s2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b i hs hk s1 s2 out hl
      unfold _root_.IntRange.forIn'.loop at hl
      by_cases hmem : i ∈ r
      · simp only [hmem, ↓reduceDIte] at hl
        sail_step hl => step, sm, hsm
        have h1 := hf i hmem b s1 step sm hsm
        cases step with
        | done b' => rw [← (pure_ok_iff.mp hl).2]; exact h1
        | yield b' =>
          have hlt := hk ▸ intRange_measure_lt r hmem
          exact htrans h1 (ih _ hlt b' (i + r.step) _ rfl sm s2 out hl)
      · simp only [hmem, ↓reduceDIte] at hl
        rw [← (pure_ok_iff.mp hl).2]; exact hrefl s1
  exact go _ init r.start (by simp) rfl s s' res hrun

theorem intRange_forIn'_rel_ME {R : State → State → Prop} {ε β : Type}
    (hrefl : ∀ s, R s s) (htrans : ∀ {s1 s2 s3}, R s1 s2 → R s2 s3 → R s1 s3)
    (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b s res s', (ExceptT.run (f i hi b)).run s = .ok res s' → R s s')
    {s s' : State} {res : Except (Sail.Error exception ⊕ ε) β}
    (hrun : (ExceptT.run (ForIn'.forIn' r init f)).run s = .ok res s') : R s s' := by
  have go : ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      ∀ s1 s2 out, (ExceptT.run (_root_.IntRange.forIn'.loop r f b i hs)).run s1 = .ok out s2 → R s1 s2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b i hs hk s1 s2 out hl
      unfold _root_.IntRange.forIn'.loop at hl
      by_cases hmem : i ∈ r
      · simp only [hmem, ↓reduceDIte] at hl
        sail_step hl => e1, sm, hsm
        have h1 := hf i hmem b s1 e1 sm hsm
        cases e1 with
        | error e =>
          obtain ⟨_, hs2⟩ := pure_ok_iff.mp hl; rw [← hs2]; exact h1
        | ok step =>
          cases step with
          | done b' => obtain ⟨_, hs2⟩ := pure_ok_iff.mp hl; rw [← hs2]; exact h1
          | yield b' =>
            have hlt := hk ▸ intRange_measure_lt r hmem
            exact htrans h1 (ih _ hlt b' (i + r.step) _ rfl sm s2 out hl)
      · simp only [hmem, ↓reduceDIte] at hl
        obtain ⟨_, hs2⟩ := pure_ok_iff.mp hl; rw [← hs2]; exact hrefl s1
  exact go _ init r.start (by simp) rfl s s' res hrun

theorem intRange_forIn'_preserves {P : State → Prop} {β : Type}
    (r : _root_.IntRange) (init : β) (f : (i : Int) → i ∈ r → β → SailM (ForInStep β))
    (hf : ∀ i hi b sa step sb, P sa → (f i hi b).run sa = .ok step sb → P sb)
    {sa sb : State} {res : β}
    (hP : P sa) (hrun : (ForIn'.forIn' r init f).run sa = .ok res sb) : P sb :=
  intRange_forIn'_rel (R := fun s1 s2 => P s1 → P s2) (fun _ h => h)
    (fun h1 h2 h => h2 (h1 h)) r init f (fun i hi b s step s' hr hp => hf i hi b s step s' hp hr) hrun hP

noncomputable instance instMonadTailEStateM {ε σ : Type} [Nonempty ε] [Nonempty σ] :
    Lean.Order.MonadTail (EStateM ε σ) where
  instCCPO α :=
    letI : Lean.Order.CCPO (∀ _ : σ, EStateM.Result ε σ α) :=
      @Lean.Order.instCCPOPi σ (fun _ => EStateM.Result ε σ α) fun _ =>
        Lean.Order.FlatOrder.instCCPO
          (b := EStateM.Result.error (Classical.choice ‹Nonempty ε›) (Classical.choice ‹Nonempty σ›))
    inferInstanceAs (Lean.Order.CCPO (σ → EStateM.Result ε σ α))
  bind_mono_right {_ _ a f₁ f₂} _ h := by
    intro s
    show Lean.Order.FlatOrder.rel
      (b := EStateM.Result.error (Classical.choice ‹Nonempty ε›) (Classical.choice ‹Nonempty σ›))
      (EStateM.bind a f₁ s) (EStateM.bind a f₂ s)
    simp only [EStateM.bind]
    cases a s with
    | error _ _ => exact Lean.Order.FlatOrder.rel.refl
    | ok x s1 => exact h x s1

instance instNonemptySailErrorException : Nonempty (Sail.Error exception) := ⟨.Assertion ""⟩
instance instNonemptyState : Nonempty State := ⟨default⟩

theorem forIn_loop_terminating_rel {R : State → State → Prop} {ε β : Type}
    (htrans : ∀ {s1 s2 s3}, R s1 s2 → R s2 s3 → R s1 s3)
    (Inv : β → Prop) (measure : β → Nat)
    (f : Unit → β → SailME ε (ForInStep β))
    (hf : ∀ b, Inv b → ∀ s r s', (ExceptT.run (f () b)).run s = .ok r s' → R s s')
    (hdec : ∀ b s b' s', Inv b →
      (ExceptT.run (f () b)).run s = .ok (.ok (.yield b')) s' →
      Inv b' ∧ measure b' < measure b)
    (init : β) (hinit : Inv init)
    {s s' : State} {res : Except (Sail.Error exception ⊕ ε) β}
    (hrun : (ExceptT.run (ForIn.forIn Lean.Loop.mk init f)).run s = .ok res s') : R s s' := by
  have go : ∀ k b, Inv b → measure b = k → ∀ s0 r0 s1,
      (ExceptT.run (Lean.Loop.forIn Lean.Loop.mk b f)).run s0 = .ok r0 s1 → R s0 s1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b hinv hk s0 r0 s1 hl
      rw [Lean.Loop.forIn_eq_of_monadTail] at hl
      sail_step hl => e1, sm, hsm
      have h1 := hf b hinv s0 e1 sm hsm
      cases e1 with
      | error _ => obtain ⟨_, hs1⟩ := pure_ok_iff.mp hl; rw [← hs1]; exact h1
      | ok step =>
        cases step with
        | done _ => obtain ⟨_, hs1⟩ := pure_ok_iff.mp hl; rw [← hs1]; exact h1
        | yield val =>
          obtain ⟨hinv', hlt⟩ := hdec b s0 val sm hinv hsm
          exact htrans h1 (ih (measure val) (hk ▸ hlt) val hinv' rfl sm r0 s1 hl)
  exact go (measure init) init hinit rfl s res s' hrun

/-- Postcondition induction for terminating `SailME` `repeat` (`Lean.Loop.forIn`) loops,
    using `Lean.Loop.forIn_eq_of_monadTail`. -/
theorem sailME_forIn_loop_post {ε β : Type} (Q : ε → Prop) (P : β → Prop)
    (Inv : β → Prop) (measure : β → Nat)
    (f : Unit → β → SailME ε (ForInStep β))
    (hf : ∀ b, Inv b → ∀ s r s', (ExceptT.run (f () b)).run s = .ok r s' →
      match r with
      | .ok (.done b') => P b'
      | .ok (.yield b') => Inv b' ∧ measure b' < measure b
      | .error (.inl _) => True
      | .error (.inr e) => Q e)
    (init : β) (hinit : Inv init) :
    ∀ s r s', (ExceptT.run (ForIn.forIn Lean.Loop.mk init f)).run s = .ok r s' →
      match r with
      | .ok b' => P b'
      | .error (.inl _) => True
      | .error (.inr e) => Q e := by
  have go : ∀ k b, Inv b → measure b = k →
      ∀ s r s', (ExceptT.run (Lean.Loop.forIn Lean.Loop.mk b f)).run s = .ok r s' →
        match r with
        | .ok b' => P b'
        | .error (.inl _) => True
        | .error (.inr e) => Q e := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b hinv hk s r s' hrun
      rw [Lean.Loop.forIn_eq_of_monadTail] at hrun
      sail_step hrun => e1, s1, h1
      have hpost := hf b hinv s e1 s1 h1
      cases e1 with
      | error e =>
        obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun
        subst hr; cases e <;> exact hpost
      | ok step =>
        cases step with
        | done val =>
          obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun
          subst hr; exact hpost
        | yield val =>
          exact ih (measure val) (hk ▸ hpost.2) val hpost.1 rfl s1 r s' hrun
  exact go (measure init) init hinit rfl

/-! ### 6. Sail Weakest-Precondition Calculus (`wpPartial` / `wpTotal`) & Totality (`TotalHoare` / `NoError`) -/

/-- Partial weakest precondition for `SailM`: every `.ok` outcome from `s` satisfies `Q`. -/
def wpPartial {α : Type} (m : SailM α) (Q : α → State → Prop) (s : State) : Prop :=
  ∀ a s', m.run s = EStateM.Result.ok a s' → Q a s'

/-- Total weakest precondition for `SailM`: `m` succeeds (no `internal_error`, failed
    `sail_assert`, `sailThrow`, or missing-register error) and its outcome satisfies `Q`. -/
def wpTotal {α : Type} (m : SailM α) (Q : α → State → Prop) (s : State) : Prop :=
  ∃ a s', m.run s = EStateM.Result.ok a s' ∧ Q a s'

/-- Total-correctness Hoare triple: whenever `P s`, `m` succeeds without error and satisfies `Q`. -/
def TotalHoare (P : State → Prop) {α : Type} (m : SailM α) (Q : α → State → Prop) : Prop :=
  ∀ s, P s → wpTotal m Q s

/-- Absence of errors (`internal_error`, `sail_assert false`, `sailThrow`, missing register). -/
def NoError (P : State → Prop) {α : Type} (m : SailM α) : Prop :=
  TotalHoare P m (fun _ _ => True)

/-- Every architectural register is initialized in `s.regs`. -/
def AllRegsPresent (s : State) : Prop :=
  ∀ r : Register, (s.regs.get? r).isSome = true

theorem AllRegsPresent.get? {s : State} (h : AllRegsPresent s) (r : Register) :
    ∃ v : RegisterType r, s.regs.get? r = some v := by
  cases hg : s.regs.get? r with
  | none => have := h r; simp [hg] at this
  | some v => exact ⟨v, rfl⟩

theorem AllRegsPresent.insert {s : State} (h : AllRegsPresent s) (r : Register) (v : RegisterType r) :
    AllRegsPresent { s with regs := s.regs.insert r v } := fun r' => by
  dsimp only
  rw [Std.ExtDHashMap.get?_insert]
  split
  · rfl
  · exact h r'

theorem wpPartial_mono {α : Type} {m : SailM α} {P Q : α → State → Prop} {s : State}
    (h : wpPartial m P s) (himp : ∀ a s', P a s' → Q a s') : wpPartial m Q s :=
  fun a s' hr => himp a s' (h a s' hr)

theorem wpPartial_pure {α : Type} (a : α) (Q : α → State → Prop) (s : State) :
    wpPartial (Pure.pure a : SailM α) Q s ↔ Q a s := by
  simp only [wpPartial, pure_ok_iff]
  exact ⟨fun h => h a s ⟨rfl, rfl⟩, fun h _ _ ⟨ha, hs⟩ => ha ▸ hs ▸ h⟩

theorem wpPartial_bind {α β : Type} (m : SailM α) (f : α → SailM β) (Q : β → State → Prop) (s : State) :
    wpPartial (m >>= f) Q s ↔ wpPartial m (fun a s1 => wpPartial (f a) Q s1) s := by
  constructor
  · intro h a s1 hm b s2 hf
    exact h b s2 (by rw [esm_bind_ok hm]; exact hf)
  · intro h b s2 hrun
    sail_step hrun => a, s1, hm
    exact h a s1 hm b s2 hrun

theorem wpPartial_seqRight {α β : Type} (m1 : SailM α) (m2 : SailM β) (Q : β → State → Prop) (s : State) :
    wpPartial (m1 *> m2) Q s ↔ wpPartial m1 (fun _ s1 => wpPartial m2 Q s1) s :=
  wpPartial_bind m1 (fun _ => m2) Q s

theorem wpPartial_map {α β : Type} (f : α → β) (m : SailM α) (Q : β → State → Prop) (s : State) :
    wpPartial (f <$> m) Q s ↔ wpPartial m (fun a s1 => Q (f a) s1) s := by
  constructor
  · intro h a s1 hm
    exact h (f a) s1 (by
      show (m >>= fun x => Pure.pure (f x)).run s = EStateM.Result.ok (f a) s1
      rw [esm_bind_ok hm]; rfl)
  · intro h b s1 hrun
    change (EStateM.bind m (fun x => EStateM.pure (f x))).run s = EStateM.Result.ok b s1 at hrun
    sail_step hrun => a, s2, hm
    obtain ⟨hb, hs⟩ := pure_ok_iff.mp hrun
    rw [← hb, ← hs]; exact h a s2 hm

theorem wpPartial_ite {α : Type} (c : Prop) [Decidable c] (t e : SailM α) (Q : α → State → Prop) (s : State) :
    wpPartial (if c then t else e) Q s ↔ (c → wpPartial t Q s) ∧ (¬ c → wpPartial e Q s) := by
  by_cases hc : c <;> simp [hc]

theorem wpPartial_dite {α : Type} (c : Prop) [Decidable c] (t : c → SailM α) (e : ¬ c → SailM α)
    (Q : α → State → Prop) (s : State) :
    wpPartial (if h : c then t h else e h) Q s ↔ (∀ h : c, wpPartial (t h) Q s) ∧ (∀ h : ¬ c, wpPartial (e h) Q s) := by
  by_cases hc : c <;> simp [hc]

theorem wpPartial_cond {α : Type} (b : Bool) (t e : SailM α) (Q : α → State → Prop) (s : State) :
    wpPartial (cond b t e) Q s ↔ (b = true → wpPartial t Q s) ∧ (b = false → wpPartial e Q s) := by
  cases b <;> simp

theorem wpPartial_andM (m1 m2 : SailM Bool) (Q : Bool → State → Prop) (s : State) :
    wpPartial (m1 <&&> m2) Q s ↔ wpPartial m1 (fun b s1 => if b then wpPartial m2 Q s1 else Q false s1) s := by
  unfold _root_.andM
  rw [wpPartial_bind]
  constructor <;> intro h a s1 hm
  · have := h a s1 hm; cases a <;> simpa [toBool, wpPartial_pure] using this
  · have := h a s1 hm; cases a <;> simpa [toBool, wpPartial_pure] using this

theorem wpPartial_orM (m1 m2 : SailM Bool) (Q : Bool → State → Prop) (s : State) :
    wpPartial (m1 <||> m2) Q s ↔ wpPartial m1 (fun b s1 => if b then Q true s1 else wpPartial m2 Q s1) s := by
  unfold _root_.orM
  rw [wpPartial_bind]
  constructor <;> intro h a s1 hm
  · have := h a s1 hm; cases a <;> simpa [toBool, wpPartial_pure] using this
  · have := h a s1 hm; cases a <;> simpa [toBool, wpPartial_pure] using this

theorem wpPartial_readReg (r : Register) (Q : RegisterType r → State → Prop) (s : State) :
    wpPartial (LeanRV64D.readReg r) Q s ↔ ∀ v, s.regs.get? r = some v → Q v s := by
  constructor
  · intro h v hv; exact h v s (readReg_eval hv)
  · intro h v s' hrun
    obtain ⟨hv, rfl⟩ := readReg_ok_elim hrun
    exact h v hv

theorem wpPartial_writeReg (r : Register) (v : RegisterType r) (Q : Unit → State → Prop) (s : State) :
    wpPartial (LeanRV64D.writeReg r v) Q s ↔ Q () { s with regs := s.regs.insert r v } := by
  constructor
  · intro h; exact h () { s with regs := s.regs.insert r v } rfl
  · intro h u s' hrun
    cases u; rw [writeReg_ok_elim hrun]; exact h

theorem wpPartial_sail_assert (b : Bool) (msg : String) (Q : Unit → State → Prop) (s : State) :
    wpPartial (LeanRV64D.sail_assert b msg) Q s ↔ (b = true → Q () s) := by
  constructor
  · intro h hb; subst hb; exact h () s rfl
  · intro h u s' hrun
    obtain ⟨hb, rfl⟩ := sail_assert_ok_elim hrun
    cases u; exact h hb

theorem wpPartial_internal_error {α : Type} (file : String) (line : Int) (msg : String)
    (Q : α → State → Prop) (s : State) :
    wpPartial (internal_error file line msg : SailM α) Q s ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => absurd h internal_error_not_ok⟩

theorem wpTotal_mono {α : Type} {m : SailM α} {P Q : α → State → Prop} {s : State}
    (h : wpTotal m P s) (himp : ∀ a s', P a s' → Q a s') : wpTotal m Q s :=
  let ⟨a, s', hr, hp⟩ := h; ⟨a, s', hr, himp a s' hp⟩

theorem wpTotal_pure {α : Type} (a : α) (Q : α → State → Prop) (s : State) :
    wpTotal (Pure.pure a : SailM α) Q s ↔ Q a s := by
  simp only [wpTotal, pure_ok_iff]
  exact ⟨fun ⟨_, _, ⟨ha, hs⟩, hq⟩ => ha ▸ hs ▸ hq, fun hq => ⟨a, s, ⟨rfl, rfl⟩, hq⟩⟩

theorem wpTotal_bind {α β : Type} (m : SailM α) (f : α → SailM β) (Q : β → State → Prop) (s : State) :
    wpTotal (m >>= f) Q s ↔ wpTotal m (fun a s1 => wpTotal (f a) Q s1) s := by
  constructor
  · rintro ⟨b, s2, hrun, hq⟩
    sail_step hrun => a, s1, hm
    exact ⟨a, s1, hm, b, s2, hrun, hq⟩
  · rintro ⟨a, s1, hm, b, s2, hf, hq⟩
    exact ⟨b, s2, by rw [esm_bind_ok hm]; exact hf, hq⟩

theorem wpTotal_seqRight {α β : Type} (m1 : SailM α) (m2 : SailM β) (Q : β → State → Prop) (s : State) :
    wpTotal (m1 *> m2) Q s ↔ wpTotal m1 (fun _ s1 => wpTotal m2 Q s1) s :=
  wpTotal_bind m1 (fun _ => m2) Q s

theorem wpTotal_map {α β : Type} (f : α → β) (m : SailM α) (Q : β → State → Prop) (s : State) :
    wpTotal (f <$> m) Q s ↔ wpTotal m (fun a s1 => Q (f a) s1) s := by
  constructor
  · rintro ⟨b, s1, hrun, hq⟩
    change (EStateM.bind m (fun x => EStateM.pure (f x))).run s = EStateM.Result.ok b s1 at hrun
    sail_step hrun => a, s2, hm
    obtain ⟨hb, hs⟩ := pure_ok_iff.mp hrun
    rw [← hb, ← hs] at hq
    exact ⟨a, s2, hm, hq⟩
  · rintro ⟨a, s1, hm, hq⟩
    exact ⟨f a, s1, by
      show (m >>= fun x => Pure.pure (f x)).run s = EStateM.Result.ok (f a) s1
      rw [esm_bind_ok hm]; rfl, hq⟩

theorem wpTotal_ite {α : Type} (c : Prop) [Decidable c] (t e : SailM α) (Q : α → State → Prop) (s : State) :
    wpTotal (if c then t else e) Q s ↔ (c ∧ wpTotal t Q s) ∨ (¬ c ∧ wpTotal e Q s) := by
  by_cases hc : c <;> simp [hc]

theorem wpTotal_dite {α : Type} (c : Prop) [Decidable c] (t : c → SailM α) (e : ¬ c → SailM α)
    (Q : α → State → Prop) (s : State) :
    wpTotal (if h : c then t h else e h) Q s ↔ (∃ h : c, wpTotal (t h) Q s) ∨ (∃ h : ¬ c, wpTotal (e h) Q s) := by
  by_cases hc : c <;> simp [hc]

theorem wpTotal_cond {α : Type} (b : Bool) (t e : SailM α) (Q : α → State → Prop) (s : State) :
    wpTotal (cond b t e) Q s ↔ (b = true ∧ wpTotal t Q s) ∨ (b = false ∧ wpTotal e Q s) := by
  cases b <;> simp

theorem wpTotal_andM (m1 m2 : SailM Bool) (Q : Bool → State → Prop) (s : State) :
    wpTotal (m1 <&&> m2) Q s ↔ wpTotal m1 (fun b s1 => if b then wpTotal m2 Q s1 else Q false s1) s := by
  unfold _root_.andM
  rw [wpTotal_bind]
  constructor <;> rintro ⟨a, s1, hm, h⟩
  · exact ⟨a, s1, hm, by cases a <;> simpa [toBool, wpTotal_pure] using h⟩
  · exact ⟨a, s1, hm, by cases a <;> simpa [toBool, wpTotal_pure] using h⟩

theorem wpTotal_orM (m1 m2 : SailM Bool) (Q : Bool → State → Prop) (s : State) :
    wpTotal (m1 <||> m2) Q s ↔ wpTotal m1 (fun b s1 => if b then Q true s1 else wpTotal m2 Q s1) s := by
  unfold _root_.orM
  rw [wpTotal_bind]
  constructor <;> rintro ⟨a, s1, hm, h⟩
  · exact ⟨a, s1, hm, by cases a <;> simpa [toBool, wpTotal_pure] using h⟩
  · exact ⟨a, s1, hm, by cases a <;> simpa [toBool, wpTotal_pure] using h⟩

theorem wpTotal_readReg (r : Register) (Q : RegisterType r → State → Prop) (s : State) :
    wpTotal (LeanRV64D.readReg r) Q s ↔ ∃ v, s.regs.get? r = some v ∧ Q v s := by
  constructor
  · rintro ⟨v, s', hrun, hq⟩
    obtain ⟨hv, rfl⟩ := readReg_ok_elim hrun
    exact ⟨v, hv, hq⟩
  · rintro ⟨v, hv, hq⟩
    exact ⟨v, s, readReg_eval hv, hq⟩

theorem wpTotal_writeReg (r : Register) (v : RegisterType r) (Q : Unit → State → Prop) (s : State) :
    wpTotal (LeanRV64D.writeReg r v) Q s ↔ Q () { s with regs := s.regs.insert r v } := by
  constructor
  · rintro ⟨u, s', hrun, hq⟩
    cases u; rw [writeReg_ok_elim hrun] at hq; exact hq
  · intro hq
    exact ⟨(), { s with regs := s.regs.insert r v }, rfl, hq⟩

theorem wpTotal_sail_assert (b : Bool) (msg : String) (Q : Unit → State → Prop) (s : State) :
    wpTotal (LeanRV64D.sail_assert b msg) Q s ↔ b = true ∧ Q () s := by
  constructor
  · rintro ⟨u, s', hrun, hq⟩
    obtain ⟨hb, rfl⟩ := sail_assert_ok_elim hrun
    cases u; exact ⟨hb, hq⟩
  · rintro ⟨hb, hq⟩
    subst hb; exact ⟨(), s, rfl, hq⟩

theorem wpTotal_of_eval {α : Type} {m : SailM α} {Q : α → State → Prop} {s s' : State} {a : α}
    (hr : m.run s = EStateM.Result.ok a s') (hq : Q a s') : wpTotal m Q s :=
  ⟨a, s', hr, hq⟩

theorem wpTotal_to_wpPartial {α : Type} {m : SailM α} {Q : α → State → Prop} {s : State}
    (h : wpTotal m Q s) : wpPartial m Q s := by
  obtain ⟨a, s', hr, hq⟩ := h
  intro a2 s2 hr2
  have heq : EStateM.Result.ok a2 s2 = EStateM.Result.ok a s' := hr2.symm.trans hr
  cases heq; exact hq

theorem Hoare.iff_wpPartial {P : State → Prop} {α : Type} {m : SailM α} {R : α → State → Prop} :
    Hoare P m R ↔ ∀ s, P s → wpPartial m R s :=
  ⟨fun h s hp a s' hr => h s a s' hp hr, fun h s a s' hp hr => h s hp a s' hr⟩

theorem PreservesInv.iff_wpPartial {I : State → Prop} {α : Type} {m : SailM α} {Q : α → Prop} :
    PreservesInv I m Q ↔ ∀ s, I s → wpPartial m (fun a s' => I s' ∧ Q a) s :=
  Hoare.iff_wpPartial

theorem StateEq.wpPartial {α : Type} {m : SailM α} (h : StateEq m) (Q : α → State → Prop) (s : State) :
    wpPartial m (fun a _ => Q a s) s → wpPartial m Q s :=
  fun hw a s' hr => h s a s' hr ▸ hw a s' hr

theorem PureSail.wpPartial {α : Type} {m : SailM α} {P : α → Prop} (h : PureSail m P)
    (Q : α → State → Prop) (s : State) :
    wpPartial m (fun a _ => P a → Q a s) s → wpPartial m Q s :=
  fun hw a s' hr => let ⟨hs', hp, _⟩ := h s a s' hr; hs' ▸ hw a s' hr hp

theorem TotalHoare.toHoare {P : State → Prop} {α : Type} {m : SailM α} {Q : α → State → Prop}
    (h : TotalHoare P m Q) : Hoare P m Q :=
  fun s a s' hp hr => wpTotal_to_wpPartial (h s hp) a s' hr

theorem TotalHoare.noError {P : State → Prop} {α : Type} {m : SailM α} {Q : α → State → Prop}
    (h : TotalHoare P m Q) : NoError P m :=
  fun s hp => wpTotal_mono (h s hp) fun _ _ _ => trivial

theorem TotalHoare.pure {P : State → Prop} {α : Type} {a : α} {Q : α → State → Prop}
    (h : ∀ s, P s → Q a s) : TotalHoare P (Pure.pure a : SailM α) Q :=
  fun s hp => (wpTotal_pure a Q s).mpr (h s hp)

theorem TotalHoare.bind {P : State → Prop} {α β : Type} {m : SailM α} {f : α → SailM β}
    {M : α → State → Prop} {Q : β → State → Prop}
    (hm : TotalHoare P m M) (hf : ∀ a, TotalHoare (M a) (f a) Q) : TotalHoare P (m >>= f) Q :=
  fun s hp => (wpTotal_bind m f Q s).mpr (wpTotal_mono (hm s hp) fun a s1 hm' => hf a s1 hm')

theorem TotalHoare.conseq {P P' : State → Prop} {α : Type} {m : SailM α} {Q Q' : α → State → Prop}
    (hpre : ∀ s, P s → P' s) (hpost : ∀ a s', Q' a s' → Q a s')
    (hm : TotalHoare P' m Q') : TotalHoare P m Q :=
  fun s hp => wpTotal_mono (hm s (hpre s hp)) hpost

theorem TotalHoare.of_eval {P : State → Prop} {α : Type} {m : SailM α} {Q : α → State → Prop}
    (h : ∀ s, P s → ∃ a s', m.run s = EStateM.Result.ok a s' ∧ Q a s') : TotalHoare P m Q := h

/-- Simplify Sail `wpPartial` / `wpTotal` verification conditions cleanly without unfolding pure arithmetic. -/
macro "sail_wp" : tactic =>
  `(tactic| simp only [wpPartial_pure, wpPartial_bind, wpPartial_seqRight, wpPartial_map, wpPartial_ite, wpPartial_dite, wpPartial_cond,
    wpPartial_andM, wpPartial_orM, wpPartial_readReg, wpPartial_writeReg, wpPartial_sail_assert, wpPartial_internal_error,
    wpTotal_pure, wpTotal_bind, wpTotal_seqRight, wpTotal_map, wpTotal_ite, wpTotal_dite, wpTotal_cond,
    wpTotal_andM, wpTotal_orM, wpTotal_readReg, wpTotal_writeReg, wpTotal_sail_assert,
    Std.ExtDHashMap.get?_insert])

end CheriProofs
