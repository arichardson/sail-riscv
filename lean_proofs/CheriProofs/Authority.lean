/-
  CheriProofs.Authority
  =====================
  The CHERI capability authority lattice (`capLeq`), `AuthoritySet`,
  unprivileged state bounding (`StateBoundedBy`), and privileged CSR isolation
  (`PrivCsrsEq`), reproducing the core formalization of:
  - Nienhuis et al., "Rigorous engineering for hardware security" (IEEE S&P 2020)
  - Bauereiss et al., "Verified Security for the Morello Capability-enhanced
    Prototype Arm Architecture" (ESOP 2022)

  Plain-English summary:
  - A capability `c_new` has **no more authority** than `c_src` (`capLeq c_new c_src`) if:
      1. Either `c_new` is untagged (`c_new.tag = false`, so it conveys zero authority), OR
      2. Both are tagged and well-formed, `c_new`'s `[base, top]` bounds lie inside
         `c_src`'s `[base, top]` bounds, `c_new`'s permission bits (including `G` and
         software-defined permissions) are a subset of `c_src`'s, and if `c_src` is
         sealed then `c_new` is also sealed with the exact same address.
  - An `AuthoritySet` is any set of capabilities closed downward under `capLeq`
    (for instance, `derivableFrom S`, the set of all capabilities derivable from
    an initial set `S` of reachable capabilities).
  - `StateBoundedBy Auth s` asserts that every unprivileged capability register
    (`x1`–`x31`, `PCC`, `nextPCC`, `ddc`) lies in `Auth`.
  - `PrivCsrsEq s0 s` asserts that every privileged capability CSR (`mtvec_y`,
    `stvec_y`, `mepc_y`, `sepc_y`, `mscratch_y`, `sscratch_y`, `mtidc`, `stidc`,
    `utidc`) is strictly unchanged from `s0`.
-/

import CheriProofs.Basic

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Pure Capability Bounds & Permissions Extractors -/

/-- Exact decoded bounds `(base, top)` of a capability, evaluated via Sail's `getCapBounds`
    on the default state (since `getCapBounds` never accesses registers or memory). -/
def capBounds (c : Capability) : Option (Nat × Nat) :=
  match (getCapBounds c).run default with
  | EStateM.Result.ok res _ => res
  | EStateM.Result.error _ _ => none

/-- Packed 64-bit permission word (`ArchPerms`, global bit `g`, and `sd_perms`) of a
    capability, evaluated via Sail's `getArchPerms` on the default state. -/
def capPackedPerms (c : Capability) : Option (BitVec 64) :=
  match (getArchPerms c).run default with
  | EStateM.Result.ok (some p) _ => some (packPerms p c.g c.sd_perms)
  | _ => none

/-- Bitwise subset on 64-bit permission words: every 1-bit in `p1` is also 1 in `p2`. -/
def permsLeq (p1 p2 : BitVec 64) : Prop :=
  (p1 &&& p2) = p1

theorem permsLeq_refl (p : BitVec 64) : permsLeq p p := by
  unfold permsLeq
  exact BitVec.and_self

theorem permsLeq_trans {p1 p2 p3 : BitVec 64}
    (h12 : permsLeq p1 p2) (h23 : permsLeq p2 p3) : permsLeq p1 p3 := by
  unfold permsLeq at *
  calc
    p1 &&& p3 = (p1 &&& p2) &&& p3 := by rw [h12]
    _ = p1 &&& (p2 &&& p3) := by rw [BitVec.and_assoc]
    _ = p1 &&& p2 := by rw [h23]
    _ = p1 := h12

theorem permsLeq_and_left (p mask : BitVec 64) : permsLeq (p &&& mask) p := by
  unfold permsLeq
  rw [BitVec.and_comm (p &&& mask) p, ← BitVec.and_assoc, BitVec.and_self]

/-! ### 2. The Capability Authority Partial Preorder (`capLeq`) -/

/-- `capLeq c_new c_src` means `c_new` conveys **no more authority** than `c_src`:
    - Untagged capabilities carry zero authority (`c_new.tag = false` is always `≤ c_src`).
    - Tagged capabilities must come from a tagged `c_src`, be well-formed, have
      contained bounds, subset permissions (including `G` ≤ `c_src.g`), and preserve
      sealing + address if `c_src` is sealed. -/
def capLeq (c_new c_src : Capability) : Prop :=
  c_new.tag = true →
    c_src.tag = true ∧
    capWellFormed c_new ∧
    capWellFormed c_src ∧
    (∃ b1 t1 b2 t2,
      capBounds c_new = some (b1, t1) ∧
      capBounds c_src = some (b2, t2) ∧
      b2 ≤ b1 ∧ t1 ≤ t2) ∧
    (∃ p1 p2,
      capPackedPerms c_new = some p1 ∧
      capPackedPerms c_src = some p2 ∧
      permsLeq p1 p2) ∧
    c_new.g.toNat ≤ c_src.g.toNat ∧
    (c_src.sealed = true → c_new.sealed = true ∧ c_new.address = c_src.address)

/-- An untagged capability is bounded by any capability (zero authority). -/
theorem capLeq_of_untagged {c_new : Capability} (h : c_new.tag = false) (c_src : Capability) :
    capLeq c_new c_src := by
  intro htag
  rw [h] at htag
  cases htag

/-- `capLeq` is transitive: chaining authority-reducing operations never escalates authority. -/
theorem capLeq_trans {c1 c2 c3 : Capability}
    (h12 : capLeq c1 c2) (h23 : capLeq c2 c3) : capLeq c1 c3 := by
  intro ht1
  obtain ⟨ht2, hwf1, _, ⟨b1, t1, b2, t2, hb1, hb2, hbl12, htu12⟩,
          ⟨p1, p2, hp1, hp2, hpl12⟩, hg12, hseal12⟩ := h12 ht1
  obtain ⟨ht3, _, hwf3, ⟨b2', t2', b3, t3, hb2', hb3, hbl23, htu23⟩,
          ⟨p2', p3, hp2', hp3, hpl23⟩, hg23, hseal23⟩ := h23 ht2
  rw [hb2] at hb2'; cases hb2'
  rw [hp2] at hp2'; cases hp2'
  refine ⟨ht3, hwf1, hwf3,
          ⟨b1, t1, b3, t3, hb1, hb3, Nat.le_trans hbl23 hbl12, Nat.le_trans htu12 htu23⟩,
          ⟨p1, p3, hp1, hp3, permsLeq_trans hpl12 hpl23⟩,
          Nat.le_trans hg12 hg23, ?_⟩
  intro hs3
  obtain ⟨hs2, ha23⟩ := hseal23 hs3
  obtain ⟨hs1, ha12⟩ := hseal12 hs2
  exact ⟨hs1, ha12.trans ha23⟩

/-- Clearing the tag of `c` yields a capability with `capLeq (clearTag c) c`. -/
theorem capLeq_clearTag (c : Capability) : capLeq (clearTag c) c :=
  capLeq_of_untagged rfl c

/-! ### 3. Authority Sets & Reachable Closure -/

/-- A downward-closed set of allowed capabilities (representing the authority
    available to an unprivileged compartment / execution domain). -/
structure AuthoritySet where
  holds : Capability → Prop
  untagged : ∀ c, c.tag = false → holds c
  wellFormed : ∀ c, holds c → capWellFormed c
  hasBounds : ∀ c, holds c → c.tag = true → ∃ b t, capBounds c = some (b, t)
  downward : ∀ c1 c2, holds c2 → capLeq c1 c2 → holds c1

/-- Given any initial set `S` of well-formed capabilities (e.g., those initially in
    registers and reachable memory), `derivableFrom S` is the smallest `AuthoritySet`
    containing `S`: every untagged capability, plus every capability with `capLeq c s`
    for some `s ∈ S`. -/
def derivableFrom (S : Capability → Prop) : AuthoritySet where
  holds c := c.tag = false ∨ ∃ s, S s ∧ capLeq c s
  untagged c h := Or.inl h
  wellFormed c h := by
    rcases h with huntag | ⟨s, _, hleq⟩
    · intro ht; rw [huntag] at ht; cases ht
    · intro ht; exact (hleq ht).2.1 ht
  hasBounds c h ht := by
    rcases h with huntag | ⟨_, _, hleq⟩
    · rw [huntag] at ht; cases ht
    · obtain ⟨_, _, _, ⟨b, t, _, _, hb, _, _, _⟩, _⟩ := hleq ht
      exact ⟨b, t, hb⟩
  downward c1 c2 hc2 h12 := by
    by_cases ht1 : c1.tag = true
    · rcases hc2 with huntag2 | ⟨s, hs, h2s⟩
      · have ht2 := (h12 ht1).1
        rw [huntag2] at ht2; cases ht2
      · exact Or.inr ⟨s, hs, capLeq_trans h12 h2s⟩
    · exact Or.inl (Bool.eq_false_iff.mpr ht1)

/-! ### 4. Unprivileged State Bounding & Privileged CSR Isolation -/

/-- The 9 privileged capability CSRs in RV64D. Unprivileged execution (without traps,
    `xret`, or privileged CSR writes) must leave every one of these strictly unchanged. -/
def isPrivCapCsr : Register → Bool
  | .mtvec_y | .stvec_y | .mepc_y | .sepc_y
  | .mscratch_y | .sscratch_y | .mtidc | .stidc | .utidc => true
  | _ => false

/-- The 34 unprivileged capability registers (`x1`–`x31`, `PCC`, `nextPCC`, `ddc`). -/
def RegBoundedBy (Auth : AuthoritySet) : (r : Register) → RegisterType r → Prop
  | .x1, c | .x2, c | .x3, c | .x4, c | .x5, c | .x6, c | .x7, c | .x8, c
  | .x9, c | .x10, c | .x11, c | .x12, c | .x13, c | .x14, c | .x15, c | .x16, c
  | .x17, c | .x18, c | .x19, c | .x20, c | .x21, c | .x22, c | .x23, c | .x24, c
  | .x25, c | .x26, c | .x27, c | .x28, c | .x29, c | .x30, c | .x31, c
  | .PCC, c | .nextPCC, c | .ddc, c => Auth.holds c
  | r, v => RegValWellFormed r v

/-- Architectural state invariant for **Reachable Capability Monotonicity**:
    - Every unprivileged capability register (`x1`–`x31`, `PCC`, `nextPCC`, `ddc`)
      lies inside `Auth` (and is therefore also `capWellFormed`).
    - Every privileged capability CSR satisfies `capWellFormed`. -/
def StateBoundedBy (Auth : AuthoritySet) (s : State) : Prop :=
  ∀ (r : Register) (v : RegisterType r), s.regs.get? r = some v → RegBoundedBy Auth r v

/-- `StateBoundedBy Auth s` automatically implies `StateWellFormed s`! -/
theorem StateBoundedBy.toWellFormed {Auth : AuthoritySet} {s : State}
    (hb : StateBoundedBy Auth s) : StateWellFormed s := by
  intro r v hget
  have h := hb r v hget
  cases r <;> first | exact Auth.wellFormed _ h | exact h

theorem regOnly_stateBoundedBy (Auth : AuthoritySet) : RegOnlyInv (StateBoundedBy Auth) := by
  intro s1 s2 hregs h1 r v hget
  rw [← hregs] at hget
  exact h1 r v hget

/-- **System Register Isolation** invariant (CHERI-MIPS S&P 2020, Property 3):
    every privileged capability CSR in `s` has the exact same value as in `s0`. -/
def PrivCsrsEq (s0 s : State) : Prop :=
  ∀ r, isPrivCapCsr r = true → s.regs.get? r = s0.regs.get? r

theorem regOnly_privCsrsEq (s0 : State) : RegOnlyInv (PrivCsrsEq s0) := by
  intro s1 s2 hregs h1 r hpriv
  rw [← hregs]
  exact h1 r hpriv

/-- Combined unprivileged execution invariant: both `StateBoundedBy Auth` AND `PrivCsrsEq s0`. -/
def UnprivInv (Auth : AuthoritySet) (s0 : State) (s : State) : Prop :=
  StateBoundedBy Auth s ∧ PrivCsrsEq s0 s

theorem regOnly_unprivInv (Auth : AuthoritySet) (s0 : State) :
    RegOnlyInv (UnprivInv Auth s0) := by
  intro s1 s2 hregs ⟨hb, hp⟩
  exact ⟨regOnly_stateBoundedBy Auth s1 s2 hregs hb, regOnly_privCsrsEq s0 s1 s2 hregs hp⟩

/-- Reading a register under `UnprivInv Auth s0` yields a value satisfying `RegBoundedBy Auth`. -/
theorem PreservesInv.readReg_unpriv (Auth : AuthoritySet) (s0 : State) (r : Register) :
    PreservesInv (UnprivInv Auth s0) (LeanRV64D.readReg r) (RegBoundedBy Auth r) := by
  intro s a s' ⟨hb, hp⟩ hrun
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
    exact ⟨⟨hb, hp⟩, hb r v hget⟩

/-- Writing any NON-privileged register with a value satisfying `RegBoundedBy Auth r v`
    preserves BOTH `StateBoundedBy Auth` AND `PrivCsrsEq s0`! -/
theorem PreservesInv.writeReg_unpriv (Auth : AuthoritySet) (s0 : State)
    (r : Register) (hnotpriv : isPrivCapCsr r = false)
    (v : RegisterType r) (hv : RegBoundedBy Auth r v) :
    PreservesInv (UnprivInv Auth s0) (LeanRV64D.writeReg r v) (fun _ => True) := by
  intro s a s' ⟨hb, hp⟩ hrun
  simp only [LeanRV64D.writeReg, PreSail.writeReg, EStateM.run, modify, modifyGet,
             MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hrun
  obtain ⟨_, rfl⟩ := hrun
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · intro r' v' hget
    dsimp only at hget
    rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i heq
      have hrr : r = r' := by simpa [beq_iff_eq] using heq
      subst hrr
      simp only [cast_eq, Option.some.injEq] at hget
      subst hget
      exact hv
    · exact hb r' v' hget
  · intro r' hpriv
    dsimp only
    rw [Std.ExtDHashMap.get?_insert]
    have hne : (r == r') = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      subst heq
      rw [hnotpriv] at hpriv
      cases hpriv
    simp [hne]
    exact hp r' hpriv

end CheriProofs
