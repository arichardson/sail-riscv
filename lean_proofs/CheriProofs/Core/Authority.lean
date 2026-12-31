/-
  CheriProofs.Core.Authority
  =====================
  The CHERI capability authority preorders (`capLeq`, `capLeqStrict`),
  `AuthoritySet`, `StrictAuthoritySet`, unprivileged state bounding (`StateBoundedBy`),
  privileged capability CSR isolation (`PrivCapCsrsEq`), and `UnprivInv`, reproducing
  the core formalization of CHERI-MIPS (IEEE S&P 2020) and Morello (ESOP 2022).
-/

import CheriProofs.Core.Basic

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

/-- Returns `some` 64-bit packed `(ArchPerms, G, SD)` word for a capability whose `ap_p` encoding is valid. -/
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
    and — if `c_src` is sealed — be bit-for-bit identical to `c_src`, or (only when
    `sys_cheri_zylg = true`) clear `g` from `1#1` to `0#1` with all other fields unchanged. -/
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
      c_new = c_src ∨
      (sys_cheri_zylg = true ∧ c_src.g = 1#1 ∧ c_new = { c_src with g := 0#1 }))

theorem capLeq_srcTagged {c_new c_src : Capability} (h : capLeq c_new c_src)
    (ht : c_new.tag = true) : c_src.tag = true := (h ht).1

theorem capLeq_newWellFormed {c_new c_src : Capability} (h : capLeq c_new c_src)
    (ht : c_new.tag = true) : capWellFormed c_new := (h ht).2.1

theorem capLeq_bounds {c_new c_src : Capability} (h : capLeq c_new c_src)
    (ht : c_new.tag = true) :
    ∃ b1 t1 b2 t2, capBounds c_new = some (b1, t1) ∧ capBounds c_src = some (b2, t2) ∧
      b2 ≤ b1 ∧ t1 ≤ t2 := (h ht).2.2.2.1

theorem capLeq_perms {c_new c_src : Capability} (h : capLeq c_new c_src)
    (ht : c_new.tag = true) :
    ∃ p1 p2, capPackedPerms c_new = some p1 ∧ capPackedPerms c_src = some p2 ∧
      permsLeq p1 p2 := (h ht).2.2.2.2.1

theorem capLeq_sealed {c_new c_src : Capability} (h : capLeq c_new c_src)
    (ht : c_new.tag = true) (hs : c_src.sealed = true) :
    c_new = c_src ∨
    (sys_cheri_zylg = true ∧ c_src.g = 1#1 ∧ c_new = { c_src with g := 0#1 }) :=
  (h ht).2.2.2.2.2.2 hs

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
  rcases hseal23 hs3 with rfl | ⟨hz, hg3, rfl⟩
  · exact hseal12 hs3
  · rcases hseal12 hs3 with rfl | ⟨_, hg2, _⟩
    · exact Or.inr ⟨hz, hg3, rfl⟩
    · simp at hg2

/-- Strict authority preorder: identical to `capLeq`, except sealed capabilities are
    completely immutable (even clearing `G` is forbidden). -/
def capLeqStrict (c_new c_src : Capability) : Prop :=
  capLeq c_new c_src ∧ (c_new.tag = true → c_src.sealed = true → c_new = c_src)

theorem capLeqStrict.toCapLeq {c_new c_src : Capability} (h : capLeqStrict c_new c_src) :
    capLeq c_new c_src := h.1

theorem capLeqStrict_of_untagged {c_new : Capability} (h : c_new.tag = false) (c_src : Capability) :
    capLeqStrict c_new c_src :=
  ⟨capLeq_of_untagged h c_src, fun ht => by rw [h] at ht; cases ht⟩

theorem capLeqStrict_trans {c1 c2 c3 : Capability}
    (h12 : capLeqStrict c1 c2) (h23 : capLeqStrict c2 c3) : capLeqStrict c1 c3 :=
  ⟨capLeq_trans h12.1 h23.1, fun ht1 hs3 => by
    have ht2 := capLeq_srcTagged h12.1 ht1
    have h23_eq := h23.2 ht2 hs3
    have h12_eq := h12.2 ht1 (h23_eq ▸ hs3)
    exact h12_eq.trans h23_eq⟩

theorem capLeqStrict_of_no_zylg (hz : sys_cheri_zylg = false) {c1 c2 : Capability}
    (h : capLeq c1 c2) : capLeqStrict c1 c2 :=
  ⟨h, fun ht1 hs2 => by
    rcases capLeq_sealed h ht1 hs2 with heq | ⟨hz', _, _⟩
    · exact heq
    · rw [hz] at hz'; cases hz'⟩

theorem capLeq_of_eq_sealed {c_new c_src : Capability} (h : c_new = c_src)
    (hwf : capWellFormed c_src) (hb : c_src.tag = true → ∃ b t, capBounds c_src = some (b, t))
    (hp : c_src.tag = true → ∃ p, capPackedPerms c_src = some p) : capLeqStrict c_new c_src := by
  subst h
  refine ⟨fun ht => ?_, fun _ _ => rfl⟩
  obtain ⟨b, t, hbt⟩ := hb ht
  obtain ⟨p, hpt⟩ := hp ht
  exact ⟨ht, hwf, hwf, ⟨b, t, b, t, hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
         ⟨p, p, hpt, hpt, permsLeq_refl p⟩, Nat.le_refl _, fun _ => Or.inl rfl⟩

/-! ### 3. Authority Sets & Reachable Closure -/

/-- A downward-closed set of allowed capabilities under `capLeq`. -/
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
    · exact capLeq_newWellFormed hle ht ht
  hasBounds c h ht := by
    rcases h with h0 | ⟨_, _, hle⟩
    · rw [h0] at ht; cases ht
    · obtain ⟨b, t, _, _, hb, _⟩ := capLeq_bounds hle ht; exact ⟨b, t, hb⟩
  downward c1 c2 hc2 h12 := by
    by_cases ht1 : c1.tag = true
    · rcases hc2 with h0 | ⟨s, hs, h2s⟩
      · have := capLeq_srcTagged h12 ht1; rw [h0] at this; cases this
      · exact Or.inr ⟨s, hs, capLeq_trans h12 h2s⟩
    · exact Or.inl (Bool.eq_false_iff.mpr ht1)

/-- A downward-closed set of allowed capabilities under `capLeqStrict`
    (forbids even clearing `G` on sealed capabilities). -/
structure StrictAuthoritySet where
  holds : Capability → Prop
  untagged : ∀ c, c.tag = false → holds c
  wellFormed : ∀ c, holds c → capWellFormed c
  hasBounds : ∀ c, holds c → c.tag = true → ∃ b t, capBounds c = some (b, t)
  downward : ∀ c1 c2, holds c2 → capLeqStrict c1 c2 → holds c1

/-- Smallest `StrictAuthoritySet` containing `S`. -/
def derivableFromStrict (S : Capability → Prop) : StrictAuthoritySet where
  holds c := c.tag = false ∨ ∃ s, S s ∧ capLeqStrict c s
  untagged _ := Or.inl
  wellFormed c h ht := by
    rcases h with h0 | ⟨_, _, hle⟩
    · rw [h0] at ht; cases ht
    · exact capLeq_newWellFormed hle.1 ht ht
  hasBounds c h ht := by
    rcases h with h0 | ⟨_, _, hle⟩
    · rw [h0] at ht; cases ht
    · obtain ⟨b, t, _, _, hb, _⟩ := capLeq_bounds hle.1 ht; exact ⟨b, t, hb⟩
  downward c1 c2 hc2 h12 := by
    by_cases ht1 : c1.tag = true
    · rcases hc2 with h0 | ⟨s, hs, h2s⟩
      · have := capLeq_srcTagged h12.1 ht1; rw [h0] at this; cases this
      · exact Or.inr ⟨s, hs, capLeqStrict_trans h12 h2s⟩
    · exact Or.inl (Bool.eq_false_iff.mpr ht1)

/-- Every `AuthoritySet` is automatically a `StrictAuthoritySet`. -/
def AuthoritySet.toStrict (Auth : AuthoritySet) : StrictAuthoritySet where
  holds := Auth.holds
  untagged := Auth.untagged
  wellFormed := Auth.wellFormed
  hasBounds := Auth.hasBounds
  downward c1 c2 hc2 h12 := Auth.downward c1 c2 hc2 h12.1

/-- When `Zylg` is disabled, `capLeq` coincides with `capLeqStrict`, so every
    `StrictAuthoritySet` is already an `AuthoritySet`. -/
def StrictAuthoritySet.toAuthoritySet (hz : sys_cheri_zylg = false)
    (strictAuth : StrictAuthoritySet) : AuthoritySet where
  holds := strictAuth.holds
  untagged := strictAuth.untagged
  wellFormed := strictAuth.wellFormed
  hasBounds := strictAuth.hasBounds
  downward c1 c2 hc2 h12 := strictAuth.downward c1 c2 hc2 (capLeqStrict_of_no_zylg hz h12)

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

/-- Privileged Capability CSR Isolation: every M/S-mode privileged capability CSR in `s` equals its value in `s0`. -/
def PrivCapCsrsEq (s0 s : State) : Prop :=
  ∀ r, isPrivCapCsr r = true → s.regs.get? r = s0.regs.get? r

theorem regOnly_privCapCsrsEq (s0 : State) : RegOnlyInv (PrivCapCsrsEq s0) :=
  fun _ _ hregs h1 r hpriv => hregs ▸ h1 r hpriv

theorem capRegOnly_privCapCsrsEq (s0 : State) : CapRegOnlyInv (PrivCapCsrsEq s0) := by
  intro s1 s2 heq h1 r hpriv
  have hcap : isCapReg r = true := by cases r <;> simp [isPrivCapCsr, isCapReg] at hpriv ⊢
  rw [← heq r hcap]; exact h1 r hpriv

/-- Combined mask for the 8 M/S-mode privileged capability CSRs plus the 3 mode registers
    (`debug_mode_active`, `true_cur_privilege`, `hart_state`). -/
def isPrivOrModeReg (r : Register) : Bool :=
  isPrivCapCsr r || (r == Register.debug_mode_active) ||
    (r == Register.true_cur_privilege) || (r == Register.hart_state)

/-- Combined unprivileged register invariant:
    `StateBoundedBy Auth s` ∧ `StateCanonical s` ∧ `PrivCapCsrsEq s0 s` ∧ `ModeRegsEq s0 s`.
    Tracking `StateCanonical s` independently of `AuthoritySet.downward` guarantees all
    43 capability registers remain 129-bit hardware-representable without imposing any
    vacuous constraint on `Auth`, and `ModeRegsEq s0 s` tracks privilege/debug/hart mode. -/
structure UnprivInv (Auth : AuthoritySet) (s0 : State) (s : State) : Prop where
  bounded : StateBoundedBy Auth s
  canonical : StateCanonical s
  privCapCsrs : PrivCapCsrsEq s0 s
  mode : ModeRegsEq s0 s

theorem regOnly_unprivInv (Auth : AuthoritySet) (s0 : State) : RegOnlyInv (UnprivInv Auth s0) :=
  fun s1 s2 hregs ⟨hb, hc, hp, hm⟩ =>
    ⟨regOnly_stateBoundedBy Auth s1 s2 hregs hb,
     regOnly_regPred _ s1 s2 hregs hc,
     regOnly_privCapCsrsEq s0 s1 s2 hregs hp,
     hm.trans (ModeRegsEq.of_regs_eq hregs)⟩

theorem capModeRegOnly_unprivInv (Auth : AuthoritySet) (s0 : State) :
    CapModeRegOnlyInv (UnprivInv Auth s0) :=
  fun s1 s2 heq hm ⟨hb, hc, hp, hm0⟩ =>
    ⟨capRegOnly_stateBoundedBy Auth s1 s2 heq hb,
     capRegOnly_stateCanonical s1 s2 heq hc,
     capRegOnly_privCapCsrsEq s0 s1 s2 heq hp,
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
    · simpa [hne_dbg] using hm.debugModeEq
    · simpa [hne_tr] using hm.privilegeEq
    · simpa [hne_hs] using hm.hartStateEq

/-- Field-by-field permission implication on `ArchPerms`. -/
def archPermsSubset (p0 p1 : ArchPerms) : Prop :=
  (p0.R = true → p1.R = true) ∧
  (p0.W = true → p1.W = true) ∧
  (p0.C = true → p1.C = true) ∧
  (p0.X = true → p1.X = true) ∧
  (p0.LM = true → p1.LM = true) ∧
  (p0.SL = true → p1.SL = true) ∧
  (p0.LG = true → p1.LG = true) ∧
  (p0.ASR = true → p1.ASR = true)

private theorem bool_to_bits_eq (b : Bool) : bool_bits_forwards b = if b then 1#1 else 0#1 := by
  cases b <;> rfl

private theorem packPerms_eq_concat (p : ArchPerms) (g : BitVec 1) (sd : BitVec 4)
    (hz : sys_cheri_zylg = true) :
    packPerms p g sd =
      0#40 +++ 31#5 +++ BitVec.ofBool p.R +++ BitVec.ofBool p.X +++ BitVec.ofBool p.ASR +++
      63#6 +++ sd +++ BitVec.ofBool p.C +++ g +++ BitVec.ofBool p.SL +++
      BitVec.ofBool p.LG +++ BitVec.ofBool p.LM +++ BitVec.ofBool p.W := by
  cases p with | mk r w c x lm sl lg asr =>
  unfold packPerms
  simp [_update_BitPerms_G, _update_BitPerms_LG, _update_BitPerms_SL,
    _update_BitPerms_LM, _update_BitPerms_C, _update_BitPerms_W, _update_BitPerms_R,
    _update_BitPerms_X, _update_BitPerms_ASR, _update_BitPerms_SDP,
    _update_BitPerms_reserved_1_0, _update_BitPerms_reserved_1_1, Mk_BitPerms,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', bool_to_bits_eq,
    zeros, ones, sail_ones]
  have h1 : ∀ b : Bool, (if b then 1#1 else 0#1) = BitVec.ofBool b := fun b => by cases b <;> rfl
  simp only [h1]
  generalize BitVec.ofBool r = br; generalize BitVec.ofBool w = bw
  generalize BitVec.ofBool c = bc; generalize BitVec.ofBool x = bx
  generalize BitVec.ofBool lm = blm; generalize BitVec.ofBool sl = bsl
  generalize BitVec.ofBool lg = blg; generalize BitVec.ofBool asr = basr
  rw [hz]
  simp only [↓reduceIte]
  bv_decide

private theorem packPerms_concat_subset_iff
    (r0 r1 w0 w1 c0 c1 x0 x1 lm0 lm1 sl0 sl1 lg0 lg1 asr0 asr1 g0 g1 : BitVec 1)
    (sd0 sd1 : BitVec 4) :
    let w (r w c x lm sl lg asr g : BitVec 1) (sd : BitVec 4) : BitVec 64 :=
      0#40 +++ 31#5 +++ r +++ x +++ asr +++ 63#6 +++ sd +++ c +++ g +++ sl +++ lg +++ lm +++ w
    ((w r0 w0 c0 x0 lm0 sl0 lg0 asr0 g0 sd0 &&& w r1 w1 c1 x1 lm1 sl1 lg1 asr1 g1 sd1) ==
      w r0 w0 c0 x0 lm0 sl0 lg0 asr0 g0 sd0) =
      (((r0 &&& r1) == r0) && ((w0 &&& w1) == w0) && ((c0 &&& c1) == c0) && ((x0 &&& x1) == x0) &&
       ((lm0 &&& lm1) == lm0) && ((sl0 &&& sl1) == sl0) && ((lg0 &&& lg1) == lg0) &&
       ((asr0 &&& asr1) == asr0) && ((g0 &&& g1) == g0) && ((sd0 &&& sd1) == sd0)) := by
  dsimp only
  bv_decide

/-- **Exact `packPerms` Subset Equivalence**:
    `(packPerms p0 g0 sd0 &&& packPerms p1 g1 sd1) = packPerms p0 g0 sd0`
    if and only if every architectural permission bit in `p0` is present in `p1`,
    `g0 = 1 → g1 = 1`, and `(sd0 &&& sd1) = sd0`. -/
theorem packPerms_subset_iff (p0 p1 : ArchPerms) (g0 g1 : BitVec 1) (sd0 sd1 : BitVec 4)
    (hz : sys_cheri_zylg = true := by rfl) :
    (packPerms p0 g0 sd0 &&& packPerms p1 g1 sd1) = packPerms p0 g0 sd0 ↔
      archPermsSubset p0 p1 ∧ (g0 = 1#1 → g1 = 1#1) ∧ (sd0 &&& sd1) = sd0 := by
  rw [packPerms_eq_concat p0 g0 sd0 hz, packPerms_eq_concat p1 g1 sd1 hz, ← beq_iff_eq]
  rw [packPerms_concat_subset_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, archPermsSubset]
  have hbit : ∀ a b : Bool, (BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool a) ↔ (a = true → b = true) := by
    decide
  have hbv1 : (g0 &&& g1) = g0 ↔ (g0 = 1#1 → g1 = 1#1) := by revert g0 g1; decide
  simp only [hbit, hbv1]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hw⟩, hc⟩, hx⟩, hlm⟩, hsl⟩, hlg⟩, hasr⟩, hg⟩, hsd⟩
    exact ⟨⟨hr, hw, hc, hx, hlm, hsl, hlg, hasr⟩, hg, hsd⟩
  · intro ⟨⟨hr, hw, hc, hx, hlm, hsl, hlg, hasr⟩, hg, hsd⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hw⟩, hc⟩, hx⟩, hlm⟩, hsl⟩, hlg⟩, hasr⟩, hg⟩, hsd⟩

end CheriProofs
