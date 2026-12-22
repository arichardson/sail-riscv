/-
  CheriProofs.Authority
  =====================
  The CHERI capability authority preorder (`capLeq`), `AuthoritySet`,
  unprivileged state bounding (`StateBoundedBy`), and privileged CSR isolation
  (`PrivCsrsEq`), reproducing the core formalization of CHERI-MIPS (IEEE S&P 2020)
  and Morello (ESOP 2022).
-/

import CheriProofs.Basic

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Pure Capability Bounds & Permissions Extractors

`getCapBounds` and `getArchPerms` are generated inside `SailM`, so we evaluate them
on `default : State` to obtain pure functions. `CapOps.pureSail_getCapBounds` and
`CapOps.pureSail_getArchPerms` prove both are `PureSail` (completely independent of
machine state), so their `.run default` value equals their `.run s` value in every state `s`. -/

def capBounds (c : Capability) : Option (Nat × Nat) :=
  match (getCapBounds c).run default with
  | EStateM.Result.ok res _ => res
  | EStateM.Result.error _ _ => none

def capPackedPerms (c : Capability) : Option (BitVec 64) :=
  match (getArchPerms c).run default with
  | EStateM.Result.ok (some p) _ => some (packPerms p c.g c.sd_perms)
  | _ => none

/-- Bitwise subset on 64-bit permission words: every 1-bit in `p1` is also 1 in `p2`. -/
def permsLeq (p1 p2 : BitVec 64) : Prop :=
  (p1 &&& p2) = p1

theorem permsLeq_refl (p : BitVec 64) : permsLeq p p := BitVec.and_self

theorem permsLeq_trans {p1 p2 p3 : BitVec 64}
    (h12 : permsLeq p1 p2) (h23 : permsLeq p2 p3) : permsLeq p1 p3 := by
  unfold permsLeq at *; bv_decide

/-! ### 2. The Capability Authority Preorder (`capLeq`) -/

/-- `capLeq c_new c_src` means `c_new` conveys **no more authority** than `c_src`:
    untagged capabilities carry zero authority; tagged ones must come from a tagged
    source, be well-formed, have contained bounds, subset permissions (including `G`),
    and — if `c_src` is sealed — preserve sealing, address, encoded permissions + pointer mode
    (`ap_p`), software-defined permissions (`sd_perms`), and bounds (only `G` may be cleared). -/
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
    (c_src.sealed = true →
      c_new.sealed = true ∧
      c_new.address = c_src.address ∧
      c_new.ap_p = c_src.ap_p ∧
      c_new.sd_perms = c_src.sd_perms ∧
      capBounds c_new = capBounds c_src)

theorem capLeq_of_untagged {c_new : Capability} (h : c_new.tag = false) (c_src : Capability) :
    capLeq c_new c_src := fun ht => by rw [h] at ht; cases ht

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
          Nat.le_trans hg12 hg23, fun hs3 => ?_⟩
  obtain ⟨hs2, ha23, hap23, hsd23, hbd23⟩ := hseal23 hs3
  obtain ⟨hs1, ha12, hap12, hsd12, hbd12⟩ := hseal12 hs2
  exact ⟨hs1, ha12.trans ha23, hap12.trans hap23, hsd12.trans hsd23, hbd12.trans hbd23⟩

/-! ### 3. Authority Sets & Reachable Closure -/

/-- A downward-closed set of allowed capabilities. -/
structure AuthoritySet where
  holds : Capability → Prop
  untagged : ∀ c, c.tag = false → holds c
  wellFormed : ∀ c, holds c → capWellFormed c
  hasBounds : ∀ c, holds c → c.tag = true → ∃ b t, capBounds c = some (b, t)
  downward : ∀ c1 c2, holds c2 → capLeq c1 c2 → holds c1

/-- Smallest `AuthoritySet` containing `S`: all untagged caps plus all caps `≤ s` for `s ∈ S`. -/
def derivableFrom (S : Capability → Prop) : AuthoritySet where
  holds c := c.tag = false ∨ ∃ s, S s ∧ capLeq c s
  untagged _ := Or.inl
  wellFormed c h ht := by
    rcases h with h0 | ⟨_, _, hle⟩
    · rw [h0] at ht; cases ht
    · exact (hle ht).2.1 ht
  hasBounds c h ht := by
    rcases h with h0 | ⟨_, _, hle⟩
    · rw [h0] at ht; cases ht
    · obtain ⟨_, _, _, ⟨b, t, _, _, hb, _⟩, _⟩ := hle ht; exact ⟨b, t, hb⟩
  downward c1 c2 hc2 h12 := by
    by_cases ht1 : c1.tag = true
    · rcases hc2 with h0 | ⟨s, hs, h2s⟩
      · have := (h12 ht1).1; rw [h0] at this; cases this
      · exact Or.inr ⟨s, hs, capLeq_trans h12 h2s⟩
    · exact Or.inl (Bool.eq_false_iff.mpr ht1)

/-! ### 4. Unprivileged State Bounding & Privileged CSR Isolation -/

/-- The 8 M/S-mode privileged capability CSRs in RV64D (`utidc` is U-mode readable, so it
    is bounded by `Auth.holds` alongside GPRs and `ddc`). -/
def isPrivCapCsr : Register → Bool
  | .mtvec_y | .stvec_y | .mepc_y | .sepc_y
  | .mscratch_y | .sscratch_y | .mtidc | .stidc => true
  | _ => false

/-- Architectural executing-`PCC` invariant: any tagged `PCC` is unsealed (enforced on
    instruction fetch by `ext_fetch_check_pc` and preserved by `tick_pc` / `force_pc`). -/
def PccNotSealed (c : Capability) : Prop :=
  c.tag = true → c.sealed = false

/-- Per-register authority bound:
    - `PCC`: bounded by `Auth.holds` AND unsealed when tagged (`PccNotSealed`),
    - all other 34 U-mode-readable capability registers (`x1`–`x31`, `nextPCC`, `ddc`, `utidc`):
      bounded by `Auth.holds`,
    - the 8 M/S-mode privileged capability CSRs: `capWellFormed`. -/
def RegBoundedBy (Auth : AuthoritySet) : (r : Register) → RegisterType r → Prop
  | .PCC, c => Auth.holds c ∧ PccNotSealed c
  | r, v => RegCapProp Auth.holds capWellFormed r v

abbrev StateBoundedBy (Auth : AuthoritySet) : State → Prop :=
  RegPredInv (RegBoundedBy Auth)

theorem StateBoundedBy.toWellFormed {Auth : AuthoritySet} {s : State}
    (hb : StateBoundedBy Auth s) : StateWellFormed s := fun r v hget => by
  have h := hb r v hget
  cases r <;> first | exact Auth.wellFormed _ h.1 | exact Auth.wellFormed _ h | exact h

theorem regOnly_stateBoundedBy (Auth : AuthoritySet) : RegOnlyInv (StateBoundedBy Auth) :=
  regOnly_regPred (RegBoundedBy Auth)

theorem capRegOnly_stateBoundedBy (Auth : AuthoritySet) : CapRegOnlyInv (StateBoundedBy Auth) := by
  intro s1 s2 heq h1 r v hget
  cases r
  all_goals
    first
    | trivial
    | exact h1 _ v ((heq _ rfl).trans hget)

/-- System Register Isolation: every M/S-mode privileged capability CSR in `s` equals its value in `s0`. -/
def PrivCsrsEq (s0 s : State) : Prop :=
  ∀ r, isPrivCapCsr r = true → s.regs.get? r = s0.regs.get? r

theorem regOnly_privCsrsEq (s0 : State) : RegOnlyInv (PrivCsrsEq s0) :=
  fun _ _ hregs h1 r hpriv => hregs ▸ h1 r hpriv

theorem capRegOnly_privCsrsEq (s0 : State) : CapRegOnlyInv (PrivCsrsEq s0) := by
  intro s1 s2 heq h1 r hpriv
  have hcap : isCapReg r = true := by cases r <;> simp [isPrivCapCsr, isCapReg] at hpriv ⊢
  rw [← heq r hcap]; exact h1 r hpriv

/-- Combined mask for the 8 M/S-mode privileged capability CSRs plus the 3 mode registers
    (`debug_mode_active`, `true_cur_privilege`, `hart_state`). -/
def isPrivOrModeReg (r : Register) : Bool :=
  isPrivCapCsr r || (r == Register.debug_mode_active) ||
    (r == Register.true_cur_privilege) || (r == Register.hart_state)

/-- Combined unprivileged register invariant:
    `StateBoundedBy Auth s` ∧ `StateCanonical s` ∧ `PrivCsrsEq s0 s` ∧ `ModeRegsEq s0 s`.
    Tracking `StateCanonical s` independently of `AuthoritySet.downward` guarantees all
    43 capability registers remain 129-bit hardware-representable without imposing any
    vacuous constraint on `Auth`, and `ModeRegsEq s0 s` tracks privilege/debug/hart mode. -/
def UnprivInv (Auth : AuthoritySet) (s0 : State) (s : State) : Prop :=
  StateBoundedBy Auth s ∧ StateCanonical s ∧ PrivCsrsEq s0 s ∧ ModeRegsEq s0 s

theorem regOnly_unprivInv (Auth : AuthoritySet) (s0 : State) : RegOnlyInv (UnprivInv Auth s0) :=
  fun s1 s2 hregs ⟨hb, hc, hp, hm⟩ =>
    ⟨regOnly_stateBoundedBy Auth s1 s2 hregs hb,
     regOnly_regPred _ s1 s2 hregs hc,
     regOnly_privCsrsEq s0 s1 s2 hregs hp,
     hm.trans (ModeRegsEq.of_regs_eq hregs)⟩

theorem capModeRegOnly_unprivInv (Auth : AuthoritySet) (s0 : State) :
    CapModeRegOnlyInv (UnprivInv Auth s0) :=
  fun s1 s2 heq hm ⟨hb, hc, hp, hm0⟩ =>
    ⟨capRegOnly_stateBoundedBy Auth s1 s2 heq hb,
     capRegOnly_stateCanonical s1 s2 heq hc,
     capRegOnly_privCsrsEq s0 s1 s2 heq hp,
     hm0.trans hm⟩

theorem PreservesInv.readReg_unpriv (Auth : AuthoritySet) (s0 : State) (r : Register) :
    PreservesInv (UnprivInv Auth s0) (LeanRV64D.readReg r)
      (fun v => RegBoundedBy Auth r v ∧ RegCapProp CapCanonical CapCanonical r v) := by
  intro s a s' ⟨hb, hc, hp, hm⟩ hrun
  obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
  exact ⟨⟨hb, hc, hp, hm⟩, hb r a hget, hc r a hget⟩

theorem PreservesInv.writeReg_unpriv (Auth : AuthoritySet) (s0 : State)
    (r : Register) (hnotpriv : isPrivOrModeReg r = false)
    (v : RegisterType r) (hv : RegBoundedBy Auth r v)
    (hcan : RegCapProp CapCanonical CapCanonical r v) :
    PreservesInv (UnprivInv Auth s0) (LeanRV64D.writeReg r v) (fun _ => True) := by
  intro s a s' ⟨hb, hc, hp, hm⟩ hrun
  have hne_priv : ∀ r', isPrivCapCsr r' = true → (r == r') = false := fun r' hr' =>
    beq_eq_false_iff_ne.mpr fun h => by
      subst h; simp [isPrivOrModeReg, hr'] at hnotpriv
  have hne_dbg : (r == Register.debug_mode_active) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isPrivOrModeReg] at hnotpriv
  have hne_tr : (r == Register.true_cur_privilege) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isPrivOrModeReg] at hnotpriv
  have hne_hs : (r == Register.hart_state) = false :=
    beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isPrivOrModeReg] at hnotpriv
  refine ⟨⟨(writeReg_regPred (RegBoundedBy Auth) r v hv s a s' hb hrun).1,
           (writeReg_regPred (RegCapProp CapCanonical CapCanonical) r v hcan s a s' hc hrun).1,
           ?_, ?_⟩, trivial⟩
  · rw [writeReg_ok_elim hrun]
    intro r' hpriv
    dsimp only
    rw [Std.ExtDHashMap.get?_insert]
    simpa [hne_priv r' hpriv] using hp r' hpriv
  · rw [writeReg_ok_elim hrun]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> rw [Std.ExtDHashMap.get?_insert]
    · simpa [hne_dbg] using hm.1
    · simpa [hne_tr] using hm.2.1
    · simpa [hne_hs] using hm.2.2

end CheriProofs
