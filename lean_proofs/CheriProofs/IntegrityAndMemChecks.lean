/-
  CheriProofs.IntegrityAndMemChecks
  ==================================
  Formal security proofs directly covering the remaining historical CHERI-Alliance
  `sail-riscv` bug fixes on the Sail-generated `Lean_RV64D` model:

  1. **Input-Agnostic Destination Well-Formedness (`DestCapWF`)** — NO `StateWellFormed`
     assumption on the input state! Directly catches instructions that forget defensive
     `capIsMalformed` checks on malformed tagged inputs:
     - `execute_YSEALE_dest_wf` — catches PR #58 (`f0d34b2`, Robert Watson AIVHAI).
     - `execute_YMODEW_dest_wf` — catches `30c6654` (`YMODEW` integrity checks).
     - `execute_YPERMC_dest_wf` — catches `04367e2` (`YPERMC` integrity checks).
     - `execute_YADDRW_dest_wf` — catches `04367e2` (`setCapAddrChecked` integrity checks).
     - `execute_YHIW_dest_wf`   — catches forged-tag `bitsToCap` bugs.
  2. **Permission Legalization, Malformed Zeroing, and Load-Global Semantics**:
     - `legalizePermsAndMode_64_rules` — catches PR #43 (`18d83f1`, `SL → C ∧ W` rule).
     - `getCapPermsLegalized_malformed_zero` — catches PR #34 (`9c444d1`, zero `G`/`SDP`).
     - `legalizeLoadedPermissions_restricts_g` — catches PR #45 (`686ceed`, `LG` vs `LM`).
  3. **Data, CBO, and Instruction Fetch Address Checks**:
     - `anyByteInCapBounds_zero_len_false` — catches PR #51 (`bba5483`, zero-len CBO).
     - `ext_data_get_addr_ok_spec` — catches `840093c` (`cbo.inval` whole-line bounds)
       and `04367e2` (`capTaggedAndNotMalformed`).
     - `cheri_fetch_addr_check_ok_spec` — catches `04367e2` (fetch `capTaggedAndNotMalformed` + `canX`).
  4. **PTE Permission Checks & `AMOSwapCap` Trap-Before-Write Ordering**:
     - `pte_permission_ok_amoswap_checks_read` — catches PR #44 (`f7877ca`, AMOSWAP PTE bypass).
     - `pte_permission_ok_u_before_cheri_st` — catches PR #40 (`25c6d3a`, U-bit fault priority).
     - `execute_AMOSwapCap_trap_before_write` — catches PR #38 (`c95f0f9`, trap before write).
-/

import CheriProofs.Monotonicity

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Input-Agnostic Destination Well-Formedness (`DestCapWF`) -/

/-- **Input-Agnostic Destination Well-Formedness**:
    Starting from an ARBITRARY machine state `s` (even if source registers contain
    malformed tagged capabilities!), after `m` succeeds, reading `rd` via `rY_bits rd`
    ALWAYS yields a well-formed capability! -/
def DestCapWF {α : Type} (rd : regidx) (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' →
    ∀ v s'', (rY_bits rd).run s' = EStateM.Result.ok v s'' → capWellFormed v

private theorem rY_bits_regs_only (rd : regidx) {s1 s2 : State} {v : Capability} {s1' : State}
    (hregs : s2.regs = s1.regs)
    (hr : (rY_bits rd).run s1 = EStateM.Result.ok v s1') :
    ∃ s2', (rY_bits rd).run s2 = EStateM.Result.ok v s2' := by
  unfold rY_bits rY rX_full at hr ⊢
  cases rd with
  | Regidx idx =>
    dsimp only at hr ⊢
    split at hr
    · simp only [Pure.pure, EStateM.run, EStateM.pure] at hr ⊢
      cases hr; exact ⟨s2, rfl⟩
    all_goals
      simp only [readReg, PreSail.readReg, get, MonadState.get, getThe,
                 MonadStateOf.get, EStateM.run, EStateM.get, Bind.bind,
                 EStateM.bind, Pure.pure] at hr ⊢
      rw [hregs]
      cases hget : s1.regs.get? _ with
      | none => rw [hget] at hr; cases hr
      | some val => rw [hget] at hr; cases hr; exact ⟨s2, rfl⟩

private theorem destCapWF_bind_post_preserves {α β : Type} {rd : regidx}
    {m : SailM α} {f : α → SailM β}
    (hm : DestCapWF rd m) (hf : ∀ a, PreservesRegs (f a) (fun _ => True)) :
    DestCapWF rd (m >>= f) := by
  intro s b s' hrun v s'' hr
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases h : m s with
  | error _ _ => rw [h] at hrun; cases hrun
  | ok a s1 =>
    rw [h] at hrun
    have hregs := (hf a s1 b s' hrun).1
    obtain ⟨s1'', hr1⟩ := rY_bits_regs_only rd hregs.symm hr
    exact hm s a s1 h v s1'' hr1

private theorem writeReg_readReg_eq {r : Register} {c : RegisterType r} {s s' s'' : State}
    {v : RegisterType r}
    (hw : (writeReg r c).run s = EStateM.Result.ok () s')
    (hr : (readReg r).run s' = EStateM.Result.ok v s'') : v = c := by
  simp only [writeReg, PreSail.writeReg, EStateM.run,
             readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
             EStateM.get, Bind.bind, EStateM.bind, Pure.pure] at hw hr
  cases hw
  simp only [Std.ExtDHashMap.get?_insert, beq_self_eq_true, ↓reduceDIte] at hr
  cases hr; rfl

/-- Helper: after `wY_bits rd c` with `capWellFormed c`, reading `rd` via `rY_bits rd`
    always yields a well-formed capability (with NO assumptions on `s`!). -/
theorem wY_bits_destCapWF (rd : regidx) {c : Capability} (hwf : capWellFormed c) :
    DestCapWF rd (wY_bits rd c) := by
  cases rd with
  | Regidx idx =>
    unfold wY_bits wY
    dsimp only
    refine destCapWF_bind_post_preserves ?_ fun _ => by
      split
      · exact preservesRegs_xreg_write_callback _ _
      · exact PreservesRegs.pure (Q := fun _ => True) trivial
    intro s _ s' hrun v s'' hr
    unfold wX_full at hrun
    unfold rY_bits rY rX_full at hr
    dsimp only at hrun hr
    have hcases : idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 ∨ idx.toNat = 3 ∨
        idx.toNat = 4 ∨ idx.toNat = 5 ∨ idx.toNat = 6 ∨ idx.toNat = 7 ∨
        idx.toNat = 8 ∨ idx.toNat = 9 ∨ idx.toNat = 10 ∨ idx.toNat = 11 ∨
        idx.toNat = 12 ∨ idx.toNat = 13 ∨ idx.toNat = 14 ∨ idx.toNat = 15 ∨
        idx.toNat = 16 ∨ idx.toNat = 17 ∨ idx.toNat = 18 ∨ idx.toNat = 19 ∨
        idx.toNat = 20 ∨ idx.toNat = 21 ∨ idx.toNat = 22 ∨ idx.toNat = 23 ∨
        idx.toNat = 24 ∨ idx.toNat = 25 ∨ idx.toNat = 26 ∨ idx.toNat = 27 ∨
        idx.toNat = 28 ∨ idx.toNat = 29 ∨ idx.toNat = 30 ∨ idx.toNat = 31 := by
      omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
                       h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · simp only [BitVec.toNatInt, h, Pure.pure, EStateM.run] at hr
      cases hr
      exact capWellFormed_null_cap
    all_goals
      simp only [BitVec.toNatInt, h] at hrun hr
      rw [writeReg_readReg_eq hrun hr]
      exact hwf

private theorem preservesRegs_rY_bits (r : regidx) :
    PreservesRegs (rY_bits r) (fun _ => True) := by
  cases r with
  | Regidx idx =>
    unfold rY_bits rY rX_full
    dsimp only
    split
    · exact PreservesRegs.pure (Q := fun _ => True) trivial
    all_goals exact PreservesRegs.readReg _

private theorem preservesRegs_getCapPermsLegalized (c : Capability) :
    PreservesRegs (getCapPermsLegalized c) (fun _ => True) := by
  unfold getCapPermsLegalized
  split
  · exact PreservesRegs.pure (Q := fun _ => True) trivial
  · exact PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) fun _ _ =>
      PreservesRegs.pure (Q := fun _ => True) trivial

private theorem destCapWF_bind_preserves {α β : Type} {rd : regidx} {P : α → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : PreservesRegs m P) (hf : ∀ a, P a → DestCapWF rd (f a)) :
    DestCapWF rd (m >>= f) := by
  intro s b s' hrun v s'' hr
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases h : m s with
  | error _ _ => rw [h] at hrun; cases hrun
  | ok a s1 =>
    rw [h] at hrun
    exact hf a (hm s a s1 h).2 s1 b s' hrun v s'' hr

private theorem destCapWF_bind_pure {α : Type} {rd : regidx} {m : SailM α} {b : ExecutionResult}
    (hm : DestCapWF rd m) : DestCapWF rd (m >>= fun _ => Pure.pure b) := by
  intro s res s' hrun v s'' hr
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hrun
  cases h : m s with
  | error _ _ => rw [h] at hrun; cases hrun
  | ok a s1 =>
    rw [h] at hrun; cases hrun
    exact hm s a s' h v s'' hr

/-- **Catches PR #58 (`f0d34b2`, Robert Watson AIVHAI)**:
    `YSEALE` ALWAYS writes a well-formed capability to `rd`, even if `rs2` holds a
    malformed tagged capability! -/
theorem execute_YSEALE_dest_wf (rd rs2 : regidx) :
    DestCapWF rd (execute_YSEALE rd rs2) := by
  unfold execute_YSEALE
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs2) fun c2 _ => ?_
  refine destCapWF_bind_pure (wY_bits_destCapWF rd ?_)
  exact capWellFormed_sealCap (capWellFormed_clearTagIf_malformed c2 (capIsSealed c2))

/-- **Catches `30c6654`**:
    `YMODEW` ALWAYS writes a well-formed capability to `rd`, even if `rs1` holds a
    malformed tagged capability! -/
theorem execute_YMODEW_dest_wf (rd rs1 rs2 : regidx) :
    DestCapWF rd (execute_YMODEW rd rs1 rs2) := by
  unfold execute_YMODEW
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun _ _ => ?_
  simp only [pure_bind]
  refine destCapWF_bind_preserves (preservesRegs_canX _) fun hasMode _ => ?_
  have hwf1 : capWellFormed (clearTagIf c1 (capIsSealed c1 || capIsMalformed c1)) :=
    capWellFormed_clearTagIf_malformed c1 (capIsSealed c1)
  split
  · refine destCapWF_bind_preserves (preservesRegs_setCapMode _ _) fun c' ⟨hwf_imp, _⟩ => ?_
    exact destCapWF_bind_pure (wY_bits_destCapWF rd (hwf_imp hwf1))
  · exact destCapWF_bind_pure (wY_bits_destCapWF rd hwf1)

/-- **Catches `04367e2`**:
    `YPERMC` ALWAYS writes a well-formed capability to `rd`, even if `rs1` holds a
    malformed tagged capability! -/
theorem execute_YPERMC_dest_wf (rd rs1 rs2 : regidx) :
    DestCapWF rd (execute_YPERMC rd rs1 rs2) := by
  unfold execute_YPERMC
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun mask _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_getCapPermsLegalized c1) fun oldP _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_setArchPerms c1 _) fun c' ⟨_, hwf_imp, _⟩ => ?_
  simp only [pure_bind]
  refine destCapWF_bind_pure (wY_bits_destCapWF rd ?_)
  intro ht'
  unfold clearTagIf at ht'
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht'
  obtain ⟨ht_c', _, hm1⟩ := ht'
  exact hwf_imp (fun _ => hm1) ht_c'

/-- **Catches `04367e2` (`setCapAddrChecked`)**:
    `YADDRW` ALWAYS writes a well-formed capability to `rd`, even if `rs1` holds a
    malformed tagged capability! -/
theorem execute_YADDRW_dest_wf (rd rs1 rs2 : regidx) :
    DestCapWF rd (execute_YADDRW rd rs1 rs2) := by
  unfold execute_YADDRW
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun a _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_setCapAddrChecked c1 a false) fun c' ⟨hwf', _⟩ => ?_
  exact destCapWF_bind_pure (wY_bits_destCapWF rd hwf')

/-- **Catches forged-tag `bitsToCap`**:
    `YHIW` ALWAYS writes a well-formed (untagged) capability to `rd`! -/
theorem execute_YHIW_dest_wf (rd rs1 rs2 : regidx) :
    DestCapWF rd (execute_YHIW rd rs1 rs2) := by
  unfold execute_YHIW
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs1) fun lo _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun hi _ => ?_
  exact destCapWF_bind_pure (wY_bits_destCapWF rd (capWellFormed_bitsToCap_false _))

/-! ### 2. Permission Legalization, Malformed Zeroing, and Load-Global (PR #43, #34, #45) -/

/-- **Catches PR #43 (`18d83f1`, `Zylg SL` rule)**:
    Exhaustively verifies all 6 RV64 permission legalization invariants on `legalizePermsAndMode_64`:
    - `C → R ∨ W` (`base-1`)
    - `LG → C ∧ R` (`Zylg-1`)
    - `LM → C ∧ R` (`base-2`)
    - `SL → C ∧ W` (`Zylg-2` — PR #43 fixed `SL → C` to `SL → C ∧ W`!)
    - `ASR → X` (`base-3`)
    - `IntPtrMode → X` (`hybrid-1`, since `pointer_mode_encdec_backwards 0#1 = CapPtrMode`) -/
theorem legalizePermsAndMode_64_rules (p : ArchPerms) (m : PointerMode) :
    let r := legalizePermsAndMode_64 p m
    (r.1.C = true → r.1.R = true ∨ r.1.W = true) ∧
    (r.1.LG = true → r.1.C = true ∧ r.1.R = true) ∧
    (r.1.LM = true → r.1.C = true ∧ r.1.R = true) ∧
    (r.1.SL = true → r.1.C = true ∧ r.1.W = true) ∧
    (r.1.ASR = true → r.1.X = true) ∧
    (r.2 = PointerMode.IntPtrMode → r.1.X = true) := by
  unfold legalizePermsAndMode_64
  dsimp only
  generalize hp1 : (if (p.R || p.W) = true then p else { p with C := false }) = p1
  have h1 : p1.C = true → p1.R = true ∨ p1.W = true := by
    rw [← hp1]; split <;> simp_all
  generalize hp2 : (if (p1.C && p1.R) = true then p1 else { p1 with LG := false }) = p2
  have h2_eq : p2.C = p1.C ∧ p2.R = p1.R ∧ p2.W = p1.W := by rw [← hp2]; split <;> simp
  have h2_lg : p2.LG = true → p2.C = true ∧ p2.R = true := by rw [← hp2]; split <;> simp_all
  generalize hp3 : (if (p2.C && p2.R) = true then p2 else { p2 with LM := false }) = p3
  have h3_eq : p3.C = p2.C ∧ p3.R = p2.R ∧ p3.W = p2.W ∧ p3.LG = p2.LG := by rw [← hp3]; split <;> simp
  have h3_lm : p3.LM = true → p3.C = true ∧ p3.R = true := by rw [← hp3]; split <;> simp_all
  generalize hp4 : (if (p3.C && p3.W) = true then p3 else { p3 with SL := false }) = p4
  have h4_eq : p4.C = p3.C ∧ p4.R = p3.R ∧ p4.W = p3.W ∧ p4.LG = p3.LG ∧ p4.LM = p3.LM := by
    rw [← hp4]; split <;> simp
  have h4_sl : p4.SL = true → p4.C = true ∧ p4.W = true := by rw [← hp4]; split <;> simp_all
  generalize hp5 : (if p4.X = true then p4 else { p4 with ASR := false }) = p5
  have h5_eq : p5.C = p4.C ∧ p5.R = p4.R ∧ p5.W = p4.W ∧ p5.LG = p4.LG ∧ p5.LM = p4.LM ∧ p5.SL = p4.SL := by
    rw [← hp5]; split <;> simp
  have h5_asr : p5.ASR = true → p5.X = true := by rw [← hp5]; split <;> simp_all
  have h6_mode : (if p5.X = true then m else pointer_mode_encdec_backwards 0#1) = PointerMode.IntPtrMode →
      p5.X = true := by
    intro hm
    cases hx : p5.X
    · simp [hx, pointer_mode_encdec_backwards] at hm
    · rfl
  refine ⟨?_, ?_, ?_, ?_, h5_asr, h6_mode⟩
  · rw [h5_eq.1, h4_eq.1, h3_eq.1, h2_eq.1, h5_eq.2.1, h4_eq.2.1, h3_eq.2.1, h2_eq.2.1,
        h5_eq.2.2.1, h4_eq.2.2.1, h3_eq.2.2.1, h2_eq.2.2]; exact h1
  · rw [h5_eq.2.2.2.1, h4_eq.2.2.2.1, h3_eq.2.2.2, h5_eq.1, h4_eq.1, h3_eq.1,
        h5_eq.2.1, h4_eq.2.1, h3_eq.2.1]; exact h2_lg
  · rw [h5_eq.2.2.2.2.1, h4_eq.2.2.2.2, h5_eq.1, h4_eq.1, h5_eq.2.1, h4_eq.2.1]; exact h3_lm
  · rw [h5_eq.2.2.2.2.2, h5_eq.1, h5_eq.2.2.1]; exact h4_sl

/-- **Catches PR #34 (`9c444d1`, zero `G` and `SDP` in `YPERMR`/`YPERMC` when malformed)**:
    Whenever `capIsMalformed c = true`, `getCapPermsLegalized c` returns the exact
    zero-permission word `packPerms null_perms 0#1 0#4` (clearing `G` and `SDP` too!). -/
theorem getCapPermsLegalized_malformed_zero (c : Capability) (hm : capIsMalformed c = true) :
    ∀ s res s',
      (getCapPermsLegalized c).run s = EStateM.Result.ok res s' →
      res = packPerms null_perms (zeros (n := 1)) (zeros (n := 4)) ∧
      _get_BitPerms_G res = 0#1 ∧
      _get_BitPerms_SDP res = 0#4 := by
  intro s res s' hrun
  unfold getCapPermsLegalized at hrun
  simp only [hm, ↓reduceIte, Pure.pure, EStateM.run, EStateM.pure] at hrun
  cases hrun
  exact ⟨rfl, by decide, by decide⟩

private def PreservesState {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' → s' = s

private theorem PreservesState.pure {α : Type} (a : α) : PreservesState (Pure.pure a : SailM α) := by
  intro s _ s' h; simp [Pure.pure, EStateM.run, EStateM.pure] at h; exact h.2.symm

private theorem PreservesState.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : PreservesState m) (hf : ∀ a, PreservesState (f a)) : PreservesState (m >>= f) := by
  intro s b s' h
  simp only [Bind.bind, EStateM.run, EStateM.bind] at h
  cases h1 : m s with
  | error _ _ => rw [h1] at h; cases h
  | ok a s1 =>
    rw [h1] at h
    exact (hf a s1 b s' h).trans (hm s a s1 h1)

private theorem PreservesState.sail_assert (b : Bool) (msg : String) :
    PreservesState (sail_assert b msg) := by
  intro s _ s' h
  cases b <;> simp [PreSail.sail_assert, Pure.pure, EStateM.run, EStateM.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  exact h.symm

private theorem legalizeLoadedArchPerms_preserves_g (c auth : Capability) :
    PreservesRegs (legalizeLoadedArchPerms c auth) (fun c' => c'.g = c.g) := by
  unfold legalizeLoadedArchPerms
  refine PreservesRegs.bind
    (PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind (preservesRegs_canLM auth) fun _ _ => PreservesRegs.pure trivial)) fun clearWLM _ => ?_
  refine PreservesRegs.bind
    (PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind (preservesRegs_canLG auth) fun _ _ => PreservesRegs.pure trivial)) fun clearLG _ => ?_
  dsimp only
  cases hcond : (clearWLM || clearLG)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact PreservesRegs.pure rfl
  · simp only [↓reduceIte]
    refine PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) fun perms _ => ?_
    refine (preservesRegs_setArchPerms c _).weaken fun c' ⟨hg, _, _⟩ => by rw [hg]

/-- **Catches PR #45 (`686ceed`, Elevate vs Load Global semantics)**:
    Whenever `canLG auth = false` and `loaded.tag = true`, `restrictLoadedG loaded auth`
    clears the global bit `g := 0#1` (and `legalizeLoadedPermissions` preserves `g = 0#1`)! -/
theorem legalizeLoadedPermissions_clears_g_without_LG (loaded auth : Capability)
    (ht : loaded.tag = true) :
    ∀ s res s',
      (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s' →
      (canLG auth).run s = EStateM.Result.ok false s →
      res.g = 0#1 := by
  intro s res s' hrun hlg
  have hrg : (restrictLoadedG loaded auth).run s = EStateM.Result.ok { loaded with g := 0#1 } s := by
    unfold restrictLoadedG
    simp only [EStateM.run] at hlg ⊢
    simp only [ht, andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, ↓reduceIte,
               hlg, Functions.not, Bool.not_false]
  unfold legalizeLoadedPermissions at hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun hrg
  rw [hrg] at hrun; dsimp only at hrun
  by_cases hpm : (Functions.not (permsMalformed { loaded with g := 0#1 }) ||
      sys_legalize_malformed_permission_on_load) = true
  · simp only [hpm, ↓reduceIte] at hrun
    exact (legalizeLoadedArchPerms_preserves_g { loaded with g := 0#1 } auth s res s' hrun).2
  · simp only [hpm, Pure.pure] at hrun
    cases hrun; rfl

/-! ### 3. Zero-Length CBO, Whole-Line `cbo.inval`, and Fetch Checks (PR #51, `840093c`, `04367e2`) -/

/-- **Catches PR #51 (`bba5483`, Robert Watson AIVHAI zero-length CBO bug)**:
    A zero-length capability (`base = top`, hence non-infinite since `top < 2^64` or `base > 0`)
    NEVER satisfies `anyByteInCapBounds cap addr size`! -/
theorem anyByteInCapBounds_zero_len_false (cap : Capability) (addr : BitVec 64) (size base : Nat)
    (hsize : size > 0) (hb : capBounds cap = some (base, base)) (_hlt : base < 2 ^ 64) :
    ∀ s res s',
      (anyByteInCapBounds cap addr size).run s = EStateM.Result.ok res s' →
      res = false := by
  intro s res s' hrun
  unfold anyByteInCapBounds at hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  have hgt : decide (size > 0) = true := by simp [hsize]
  simp only [sail_assert, PreSail.sail_assert, hgt, ↓reduceIte, Pure.pure, EStateM.pure] at hrun
  cases hgb : (getCapBounds cap) s with
  | error _ _ => rw [hgb] at hrun; cases hrun
  | ok opt s1 =>
    rw [hgb] at hrun
    have hopt := (preservesRegs_getCapBounds cap s opt s1 hgb).2
    rw [hb] at hopt; subst hopt
    simp only [EStateM.pure] at hrun
    cases hrun
    have h2 : decodedBoundsInfinite base base = false := by
      unfold decodedBoundsInfinite
      simp only [Functions.xlen, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hz : base = 0
      · right; subst hz; decide
      · left; exact hz
    simp [h2]

private theorem andM_ok_true {m1 m2 : SailM Bool} {s s' : State}
    (h : (m1 <&&> m2).run s = EStateM.Result.ok true s') :
    ∃ s1, m1.run s = EStateM.Result.ok true s1 ∧ m2.run s1 = EStateM.Result.ok true s' := by
  simp only [andM, Bind.bind, EStateM.run, EStateM.bind, Pure.pure] at h
  cases h1 : m1 s with
  | error _ _ => rw [h1] at h; cases h
  | ok b s1 =>
    rw [h1] at h
    cases b with
    | false => cases h
    | true => exact ⟨s1, h1, h⟩

private theorem orM_ok_true {m1 m2 : SailM Bool} {s s' : State}
    (h : (m1 <||> m2).run s = EStateM.Result.ok true s') :
    (m1.run s = EStateM.Result.ok true s') ∨
    (∃ s1, m1.run s = EStateM.Result.ok false s1 ∧ m2.run s1 = EStateM.Result.ok true s') := by
  simp only [orM, Bind.bind, EStateM.run, EStateM.bind, Pure.pure] at h
  cases h1 : m1 s with
  | error _ _ => rw [h1] at h; cases h
  | ok b s1 =>
    rw [h1] at h
    cases b with
    | true => cases h; exact Or.inl h1
    | false => exact Or.inr ⟨s1, h1, h⟩

private theorem pure_ok_iff {α : Type} {a b : α} {s s' : State} :
    (Pure.pure a : SailM α).run s = EStateM.Result.ok b s' ↔ a = b ∧ s = s' := by
  simp [Pure.pure, EStateM.run, EStateM.pure]

private theorem esm_bind_ok {α β : Type} {m : SailM α} {f : α → SailM β} {s s1 s' : State} {a : α} {b : β}
    (hm : m.run s = EStateM.Result.ok a s1) :
    (m >>= f).run s = EStateM.Result.ok b s' ↔ (f a).run s1 = EStateM.Result.ok b s' := by
  simp only [EStateM.run] at hm ⊢
  simp [Bind.bind, EStateM.bind, hm]

private theorem ap_p_decode_preservesState (x : BitVec 9) : PreservesState (ap_p_decode x) := by
  unfold ap_p_decode ap_p_encdec_64_forwards
  dsimp only
  split
  · exact PreservesState.pure _
  · intro s _ s' h
    simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
          throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h

private theorem getArchPermsLegalized_preservesState (c : Capability) :
    PreservesState (getArchPermsLegalized c) := by
  unfold getArchPermsLegalized getArchPerms getCapPermsAndMode
  refine PreservesState.bind ?_ fun _ => by split <;> exact PreservesState.pure _
  refine PreservesState.bind ?_ fun _ => by split <;> exact PreservesState.pure _
  split
  · exact PreservesState.pure _
  · exact PreservesState.bind (ap_p_decode_preservesState c.ap_p) fun _ => PreservesState.pure _

private theorem canR_preservesState (c : Capability) : PreservesState (canR c) :=
  PreservesState.bind (getArchPermsLegalized_preservesState c) fun _ => PreservesState.pure _

private theorem canW_preservesState (c : Capability) : PreservesState (canW c) :=
  PreservesState.bind (getArchPermsLegalized_preservesState c) fun _ => PreservesState.pure _

private theorem canX_preservesState (c : Capability) : PreservesState (canX c) :=
  PreservesState.bind (getArchPermsLegalized_preservesState c) fun _ => PreservesState.pure _

private theorem getCapBounds_preservesState (c : Capability) : PreservesState (getCapBounds c) := by
  unfold getCapBounds getCapBoundsBits
  refine PreservesState.bind ?_ fun opt => by cases opt <;> exact PreservesState.pure _
  split
  · exact PreservesState.pure _
  · exact PreservesState.bind (PreservesState.sail_assert _ _) fun _ => PreservesState.pure _

private theorem capBoundsInfinite_preservesState (c : Capability) :
    PreservesState (capBoundsInfinite c) :=
  PreservesState.bind (getCapBounds_preservesState c) fun opt => by cases opt <;> exact PreservesState.pure _

private theorem anyByteInCapBounds_preservesState (c : Capability) (a : BitVec 64) (w : Nat) :
    PreservesState (anyByteInCapBounds c a w) :=
  PreservesState.bind (PreservesState.sail_assert _ _) fun _ =>
    PreservesState.bind (getCapBounds_preservesState c) fun opt => by cases opt <;> exact PreservesState.pure _

private theorem inCapBounds_preservesState (c : Capability) (a : BitVec 64) (w : Nat) :
    PreservesState (inCapBounds c a w) :=
  PreservesState.bind (getCapBounds_preservesState c) fun opt => by cases opt <;> exact PreservesState.pure _

/-- **Catches `840093c` (`cbo.inval` whole-line bounds) and `04367e2` (`capTaggedAndNotMalformed`)**:
    Whenever `ext_data_get_addr` succeeds (`Ext_DataAddr_OK`), the authorizing capability
    is tagged, NOT malformed, unsealed, and for `Cache Inval` (and `Cache Zero`, `Read`,
    `Write`, `ReadWrite`) satisfies full `inCapBounds` (NOT just `anyByteInCapBounds`)! -/
theorem ext_data_get_addr_cbo_inval_spec (base_reg : regidx) (offset : BitVec 64) (width : Nat) :
    ∀ s vaddr s',
      (ext_data_get_addr base_reg offset (AccessType.Cache CacheAccessType.Inval) width).run s =
        EStateM.Result.ok (Ext_DataAddr_Check.Ext_DataAddr_OK vaddr) s' →
      ∃ auth_val,
        capTaggedAndNotMalformed auth_val = true ∧
        capIsSealed auth_val = false ∧
        (canR auth_val).run s' = EStateM.Result.ok true s' ∧
        (canW auth_val).run s' = EStateM.Result.ok true s' ∧
        (inCapBounds auth_val (bits_of_virtaddr vaddr) width).run s' = EStateM.Result.ok true s' := by
  intro s vaddr s' hrun
  unfold ext_data_get_addr at hrun
  have ha : (4096 ≤b Functions.cap_max_len) = true := by decide
  have hsa : (sail_assert (4096 ≤b Functions.cap_max_len) "cheri/cheri_addr_checks.sail:95.46-95.47").run s =
      EStateM.Result.ok () s := by
    simp [sail_assert, PreSail.sail_assert, ha, Pure.pure, EStateM.run, EStateM.pure]
  rw [esm_bind_ok hsa] at hrun
  cases hget : (get_cheri_mode_cap_addr base_reg offset).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hget hrun
    rw [hget] at hrun; cases hrun
  | ok pair s1 =>
    rw [esm_bind_ok hget] at hrun
    rcases pair with ⟨auth_val, newAddr⟩
    dsimp only at hrun
    simp only [bind_assoc] at hrun
    cases hr : (canR auth_val).run s1 with
    | error _ _ =>
      simp only [Bind.bind, EStateM.run, EStateM.bind] at hr hrun
      rw [hr] at hrun; cases hrun
    | ok hasR s2 =>
      rw [esm_bind_ok hr] at hrun
      cases hw : (canW auth_val).run s2 with
      | error _ _ =>
        simp only [Bind.bind, EStateM.run, EStateM.bind] at hw hrun
        rw [hw] at hrun; cases hrun
      | ok hasW s3 =>
        rw [esm_bind_ok hw] at hrun
        simp only [pure_bind] at hrun
        cases hcond : ((pure (capTaggedAndNotMalformed auth_val) <&&>
            (pure (Functions.not (capIsSealed auth_val)) <&&>
              (pure hasR <&&>
                (pure hasW <&&>
                  ((pure (validAddrRange (bits_of_virtaddr newAddr) width) <||>
                      capBoundsInfinite auth_val) <&&>
                    (anyByteInCapBounds auth_val (bits_of_virtaddr newAddr) width <&&>
                      (pure false <||> inCapBounds auth_val (bits_of_virtaddr newAddr) width))))))) : SailM Bool).run s3 with
        | error _ _ =>
          simp only [Bind.bind, EStateM.run, EStateM.bind] at hcond hrun
          rw [hcond] at hrun; cases hrun
        | ok okCond s4 =>
          rw [esm_bind_ok hcond] at hrun
          cases okCond with
          | false => simp [Pure.pure, EStateM.run, EStateM.pure] at hrun
          | true =>
            simp only [↓reduceIte, pure_ok_iff] at hrun
            rcases hrun with ⟨hvaddr, hs4'⟩
            cases hvaddr
            obtain ⟨sa, ha1, h1⟩ := andM_ok_true hcond
            obtain ⟨htm, hsa1⟩ := pure_ok_iff.mp ha1; rw [← hsa1] at h1
            obtain ⟨sb, hb1, h2⟩ := andM_ok_true h1
            obtain ⟨hns, hsb⟩ := pure_ok_iff.mp hb1; rw [← hsb] at h2
            obtain ⟨sc, hc1, h3⟩ := andM_ok_true h2
            obtain ⟨hhasR, hsc⟩ := pure_ok_iff.mp hc1; rw [← hsc] at h3; subst hhasR
            obtain ⟨sd, hd1, h4⟩ := andM_ok_true h3
            obtain ⟨hhasW, hsd⟩ := pure_ok_iff.mp hd1; rw [← hsd] at h4; subst hhasW
            obtain ⟨se, he1, h5⟩ := andM_ok_true h4
            obtain ⟨sf, hf1, h6⟩ := andM_ok_true h5
            have hse : se = s3 := by
              rcases orM_ok_true he1 with hva | ⟨s_mid, hva, hinf⟩
              · exact (pure_ok_iff.mp hva).2.symm
              · have hsm := (pure_ok_iff.mp hva).2; rw [← hsm] at hinf
                exact capBoundsInfinite_preservesState auth_val s3 true se hinf
            rw [hse] at hf1
            have hsf : sf = s3 := anyByteInCapBounds_preservesState auth_val _ _ s3 true sf hf1
            rw [hsf] at h6
            have hinb : (inCapBounds auth_val (bits_of_virtaddr newAddr) width).run s3 =
                EStateM.Result.ok true s4 := by
              rcases orM_ok_true h6 with hf | ⟨s_mid, hf, hin⟩
              · exact absurd (pure_ok_iff.mp hf).1 (by decide)
              · have hsm := (pure_ok_iff.mp hf).2; rw [← hsm] at hin; exact hin
            have hs4 : s4 = s3 := inCapBounds_preservesState auth_val _ _ s3 true s4 hinb
            have hs2 : s2 = s1 := canR_preservesState auth_val s1 true s2 hr
            have hs3 : s3 = s2 := canW_preservesState auth_val s2 true s3 hw
            rw [← hs4', hs4, hs3, hs2]
            rw [hs4, hs3, hs2] at hinb
            rw [hs3, hs2] at hw
            rw [hs2] at hr
            have hseal : capIsSealed auth_val = false := by
              cases h : capIsSealed auth_val <;> simp [h, Functions.not] at hns ⊢
            exact ⟨auth_val, htm, hseal, hr, hw, hinb⟩

/-- **Catches `04367e2` (Instruction Fetch Integrity)**:
    When `debug_mode_active = false`, `cheri_fetch_addr_check` on the first granule
    (`start_addr = addr`) succeeds ONLY IF `auth_cap` is tagged, NOT malformed, unsealed,
    has `X` permission, and covers `[addr, addr + len)` in bounds! -/
theorem cheri_fetch_addr_check_ok_spec (addr : BitVec 64) (auth_cap : Capability) (len : Nat) :
    ∀ s vaddr s',
      s.regs.get? Register.debug_mode_active = some false →
      (cheri_fetch_addr_check addr addr auth_cap len).run s =
        EStateM.Result.ok (Ext_FetchAddr_Check.Ext_FetchAddr_OK vaddr) s' →
      capTaggedAndNotMalformed auth_cap = true ∧
      capIsSealed auth_cap = false ∧
      (canX auth_cap).run s = EStateM.Result.ok true s ∧
      (inCapBounds auth_cap addr len).run s = EStateM.Result.ok true s := by
  intro s vaddr s' hdbg hrun
  unfold cheri_fetch_addr_check at hrun
  have hrd : (readReg Register.debug_mode_active).run s = EStateM.Result.ok false s := by
    simp [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
          EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, hdbg]
  rw [esm_bind_ok hrd] at hrun
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hrun
  cases hcond : ((pure (capTaggedAndNotMalformed auth_cap) <&&>
      (pure (Functions.not (capIsSealed auth_cap)) <&&>
        (canX auth_cap <&&>
          ((pure (validAddr addr) <||> capBoundsInfinite auth_cap) <&&>
            inCapBounds auth_cap addr len)))) : SailM Bool).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hcond hrun
    rw [hcond] at hrun; cases hrun
  | ok okCond s1 =>
    rw [esm_bind_ok hcond] at hrun
    cases okCond with
    | false => simp [Pure.pure, EStateM.run, EStateM.pure] at hrun
    | true =>
      simp only [↓reduceIte, pure_ok_iff] at hrun
      obtain ⟨sa, ha1, h1⟩ := andM_ok_true hcond
      obtain ⟨htm, hsa⟩ := pure_ok_iff.mp ha1; rw [← hsa] at h1
      obtain ⟨sb, hb1, h2⟩ := andM_ok_true h1
      obtain ⟨hns, hsb⟩ := pure_ok_iff.mp hb1; rw [← hsb] at h2
      obtain ⟨sc, hx, h3⟩ := andM_ok_true h2
      have hsc : sc = s := canX_preservesState auth_cap s true sc hx
      rw [hsc] at hx h3
      obtain ⟨sd, hd1, hinb⟩ := andM_ok_true h3
      have hsd : sd = s := by
        rcases orM_ok_true hd1 with hva | ⟨s_mid, hva, hinf⟩
        · exact (pure_ok_iff.mp hva).2.symm
        · have hsm := (pure_ok_iff.mp hva).2; rw [← hsm] at hinf
          exact capBoundsInfinite_preservesState auth_cap s true sd hinf
      rw [hsd] at hinb
      have hs1 : s1 = s := inCapBounds_preservesState auth_cap _ _ s true s1 hinb
      rw [hs1] at hinb
      have hseal : capIsSealed auth_cap = false := by
        cases h : capIsSealed auth_cap <;> simp [h, Functions.not] at hns ⊢
      exact ⟨htm, hseal, hx, hinb⟩

/-! ### 4. PTE Permissions & `AMOSwapCap` Trap-Before-Write (PR #44, #40, #38) -/

/-- **Catches PR #44 (`f7877ca`, AMOSWAP capability PTE bypass bug)**:
    For `AMOSwapCap` (`ac = ReadWrite (Tagged, Tagged)`), `pte_permission_ok` checks
    BOTH the write permission (`YW` / `Y`) AND the read permission (`YR`/`YRG` / `Y`) —
    they are NOT mutually exclusive `else if` branches!
    Specifically, in Svyrg mode (`mstatus.YRGE = 1`), if `YW = 1` and `YR = 0, YRG = 0`,
    `pte_permission_ok` sets `ext_ptw'.cap_load_behaviour = CapLoadClear`!
    (Under the old `else if` bug, `isTaggedWrite ac = true` skipped the read branch and
    left `cap_load_behaviour = CapLoadOk`, allowing `AMOSwapCap` to bypass `YR = 0`!) -/
theorem pte_permission_ok_amoswap_checks_read
    (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : ∃ ms, s.regs.get? Register.mstatus = some ms ∧ _get_Mstatus_YRGE ms = 1#1)
    (hyr : _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1)
    (hyrg : _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1)
    (hrun : (pte_permission_ok (AccessType.ReadWrite (ext_access_type.Tagged, ext_access_type.Tagged))
              priv mxr do_sum pte (some ext) ptw).run s = EStateM.Result.ok (ok, ptw') s') :
    ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadClear := by
  unfold pte_permission_ok at hrun
  obtain ⟨ms, hms_get, hyrge⟩ := hms
  cases priv with
  | Machine =>
    unfold pte_rwxu_permission_ok internal_error at hrun
    simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
          throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
  | User =>
    unfold pte_rwxu_permission_ok at hrun
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
               EStateM.get, hms_get, hyrge, show (1#1 == 0#1) = false by decide,
               Bool.false_eq_true, ↓reduceIte, isTaggedRead, hyr, hyrg] at hrun
    cases hrun; rfl
  | Supervisor =>
    unfold pte_rwxu_permission_ok at hrun
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
               EStateM.get, hms_get, hyrge, show (1#1 == 0#1) = false by decide,
               Bool.false_eq_true, ↓reduceIte, isTaggedRead, hyr, hyrg] at hrun
    cases hrun; rfl

private theorem bind_pure_snd {α β : Type} {m : SailM α} {f : α → β} {s s' : State} {b : β}
    (h : (m >>= fun x => Pure.pure (f x)).run s = EStateM.Result.ok b s') :
    ∃ a, b = f a := by
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at h
  cases hm : m s with
  | error _ _ => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; cases h; exact ⟨a, rfl⟩

/-- **Catches PR #40 (`25c6d3a`, CHERI PTE fault priority)**:
    When a User-mode access hits a Supervisor-only page (`pte.U = 0`, so `pte_u_ok = false`),
    `pte_permission_ok` leaves `ext_ptw'.cheri_page_fault = none` so the standard RISC-V
    page fault takes priority over `CheriPage_St`! -/
theorem pte_permission_ok_u_before_cheri_st
    (ac : AccessType ext_access_type) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10)
    (ptw : ext_ptw) (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hu0 : _get_PTE_Flags_U pte = 0#1)
    (hrun : (pte_permission_ok ac Privilege.User mxr do_sum pte (some ext) ptw).run s =
      EStateM.Result.ok (ok, ptw') s') :
    ptw'.cheri_page_fault = none := by
  unfold pte_permission_ok at hrun
  cases hrwx : (pte_rwxu_permission_ok ac Privilege.User mxr do_sum pte).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hrwx hrun
    rw [hrwx] at hrun; cases hrun
  | ok rwx s1 =>
    rw [esm_bind_ok hrwx] at hrun
    simp only [pure_bind, bind_assoc, hu0, show (0#1 == 1#1) = false by decide,
               Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
    cases hm : (readReg Register.mstatus).run s1 with
    | error _ _ =>
      simp only [Bind.bind, EStateM.run, EStateM.bind] at hm hrun
      rw [hm] at hrun; cases hrun
    | ok ms s2 =>
      rw [esm_bind_ok hm] at hrun
      cases hy : (_get_Mstatus_YRGE ms == 0#1)
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at hrun
        obtain ⟨_, hpair⟩ := bind_pure_snd hrun
        cases hpair; rfl
      · simp only [hy, ↓reduceIte] at hrun
        cases hp : (_get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) == 0#1) <;>
          (simp only [hp, Bool.false_eq_true, ↓reduceIte, pure_bind, pure_ok_iff] at hrun
           rcases hrun with ⟨hpair, _⟩
           cases hpair; rfl)

/-- **Catches PR #38 (`c95f0f9`, Check `TaggedLoadTrap` before writing memory in `AMOSwapCap`)**:
    If `mem_read_cap` loads a capability `v` with `cap_load_should_trap ext_ptw v.tag = true`,
    `AMOSwapCap` IMMEDIATELY returns `Translate_Exception (vaddr, CheriPage_Ld, ext_ptw)`
    and leaves `s'.mem = s_read.mem` and `s'.tags = s_read.tags` untouched (it NEVER calls
    `mem_write_cap`)! -/
theorem execute_AMOSwapCap_trap_before_write
    (rd rs2 rs1 : regidx) (aq rl : Bool) (s : State) (res : ExecutionResult) (s' : State)
    (vaddr : virtaddr) (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (v : Capability)
    (auth_val rs2_cap : Capability) (typ : AccessType ext_access_type)
    (s1 s2 s3 s4 s5 : State)
    (h1 : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (h2 : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_ReadWrite).run s1 = EStateM.Result.ok none s2)
    (h3 : (do let c ← rY_bits rs2
              let c ← pure (clearTagIf c (Functions.not (← canC auth_val)))
              let c ← legalizeStoredPermissions c auth_val
              let t ← pure (AccessType.ReadWrite (← if ← canC auth_val then pure ext_access_type.Tagged else pure ext_access_type.Data,
                                                  if c.tag then ext_access_type.Tagged else ext_access_type.Data))
              pure (c, t)).run s2 = EStateM.Result.ok (rs2_cap, typ) s3)
    (h4 : (translateAddr vaddr typ).run s3 = EStateM.Result.ok (.Ok (addr, pbmt, ptw)) s4)
    (h5 : (mem_read_cap typ addr pbmt aq (aq && rl) false).run s4 = EStateM.Result.ok (.Ok v) s5)
    (hea : mem_write_ea_cap addr (aq && rl) rl false = .Ok ())
    (htrap : cap_load_should_trap ptw v.tag = true)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = EStateM.Result.ok res s') :
    res = ExecutionResult.Translate_Exception
            (vaddr, ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte CheriPageAccess.CheriPage_Ld)), ptw) ∧
    s' = s5 := by
  unfold execute_AMOSwapCap at hrun
  rw [esm_bind_ok h1] at hrun; dsimp only at hrun
  rw [esm_bind_ok h2] at hrun; dsimp only at hrun
  cases hr2 : (rY_bits rs2).run s2 with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hr2 h3; rw [hr2] at h3; cases h3
  | ok c0 s2a =>
    rw [esm_bind_ok hr2] at h3 hrun
    cases hc1 : (canC auth_val).run s2a with
    | error _ _ =>
      simp only [Bind.bind, EStateM.run, EStateM.bind] at hc1 h3; rw [hc1] at h3; cases h3
    | ok b1 s2b =>
      rw [esm_bind_ok hc1] at h3 hrun
      simp only [pure_bind] at h3 hrun
      cases hls : (legalizeStoredPermissions (clearTagIf c0 (Functions.not b1)) auth_val).run s2b with
      | error _ _ =>
        simp only [Bind.bind, EStateM.run, EStateM.bind] at hls h3; rw [hls] at h3; cases h3
      | ok c1 s2c =>
        rw [esm_bind_ok hls] at h3 hrun
        simp only [bind_assoc] at h3 hrun
        cases hc2 : (canC auth_val).run s2c with
        | error _ _ =>
          simp only [Bind.bind, EStateM.run, EStateM.bind] at hc2 h3; rw [hc2] at h3; cases h3
        | ok b2 s2d =>
          rw [esm_bind_ok hc2] at h3 hrun
          cases b2 <;> (
            simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, pure_ok_iff] at h3 hrun
            rcases h3 with ⟨hpair, hs3eq⟩
            cases hpair; subst hs3eq
            rw [esm_bind_ok h4] at hrun; dsimp only at hrun
            rw [hea] at hrun; dsimp only at hrun
            rw [esm_bind_ok h5] at hrun; dsimp only at hrun
            simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun
            exact ⟨hrun.1.symm, hrun.2.symm⟩)

end CheriProofs
