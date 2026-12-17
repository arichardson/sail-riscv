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
     - `legalizeLoadedPermissions_clears_g_without_LG` — catches PR #45 (`686ceed`, `LG` vs `LM`).
  3. **Data, CBO, and Instruction Fetch Address Checks**:
     - `anyByteInCapBounds_zero_len_false` — catches PR #51 (`bba5483`, zero-len CBO).
     - `ext_data_get_addr_cbo_inval_spec` — catches `840093c` (`cbo.inval` whole-line bounds)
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
    · obtain ⟨rfl, _⟩ := pure_ok_iff.mp hr; exact ⟨s2, rfl⟩
    all_goals
      obtain ⟨hget, _⟩ := readReg_ok_elim hr
      exact ⟨s2, by simp [readReg, PreSail.readReg, get, MonadState.get, getThe,
                          MonadStateOf.get, EStateM.run, EStateM.get, Bind.bind,
                          EStateM.bind, Pure.pure, EStateM.pure, hregs, hget]⟩

private theorem destCapWF_bind_post_preserves {α β : Type} {rd : regidx}
    {m : SailM α} {f : α → SailM β}
    (hm : DestCapWF rd m) (hf : ∀ a, PreservesRegs (f a) (fun _ => True)) :
    DestCapWF rd (m >>= f) := by
  intro s b s' hrun v s'' hr
  sail_step hrun => a, s1, h
  obtain ⟨s1'', hr1⟩ := rY_bits_regs_only rd (hf a s1 b s' hrun).1.symm hr
  exact hm s a s1 h v s1'' hr1

private theorem destCapWF_bind_preserves {α β : Type} {rd : regidx} {P : α → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : PreservesRegs m P) (hf : ∀ a, P a → DestCapWF rd (f a)) :
    DestCapWF rd (m >>= f) := by
  intro s b s' hrun v s'' hr
  sail_step hrun => a, s1, h
  exact hf a (hm s a s1 h).2 s1 b s' hrun v s'' hr

private theorem destCapWF_bind_pure {α : Type} {rd : regidx} {m : SailM α} {b : ExecutionResult}
    (hm : DestCapWF rd m) : DestCapWF rd (m >>= fun _ => Pure.pure b) := by
  intro s res s' hrun v s'' hr
  sail_step hrun => a, s1, h
  obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
  exact hm s a s1 h v s'' hr

private theorem writeReg_readReg_eq {r : Register} {c : RegisterType r} {s s' s'' : State}
    {v : RegisterType r}
    (hw : (writeReg r c).run s = EStateM.Result.ok () s')
    (hr : (readReg r).run s' = EStateM.Result.ok v s'') : v = c := by
  simp only [writeReg, PreSail.writeReg, EStateM.run] at hw
  cases hw
  have ⟨hget, _⟩ := readReg_ok_elim hr
  simp only [Std.ExtDHashMap.get?_insert, beq_self_eq_true, ↓reduceDIte] at hget
  cases hget; rfl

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
      cases hr; exact capWellFormed_null_cap
    all_goals
      simp only [BitVec.toNatInt, h] at hrun hr
      rw [writeReg_readReg_eq hrun hr]; exact hwf

private theorem preservesRegs_rY_bits (r : regidx) :
    PreservesRegs (rY_bits r) (fun _ => True) := by
  cases r with
  | Regidx idx =>
    unfold rY_bits rY rX_full; dsimp only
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
  refine destCapWF_bind_preserves (preservesRegs_canX _) fun _ _ => ?_
  have hwf1 : capWellFormed (clearTagIf c1 (capIsSealed c1 || capIsMalformed c1)) :=
    capWellFormed_clearTagIf_malformed c1 (capIsSealed c1)
  split
  · refine destCapWF_bind_preserves (preservesRegs_setCapMode _ _) fun _ ⟨hwf_imp, _⟩ => ?_
    exact destCapWF_bind_pure (wY_bits_destCapWF rd (hwf_imp hwf1))
  · exact destCapWF_bind_pure (wY_bits_destCapWF rd hwf1)

/-- **Catches `04367e2`**:
    `YPERMC` ALWAYS writes a well-formed capability to `rd`, even if `rs1` holds a
    malformed tagged capability! -/
theorem execute_YPERMC_dest_wf (rd rs1 rs2 : regidx) :
    DestCapWF rd (execute_YPERMC rd rs1 rs2) := by
  unfold execute_YPERMC
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun _ _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_getCapPermsLegalized c1) fun _ _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_setArchPerms c1 _) fun _ ⟨_, hwf_imp, _⟩ => ?_
  simp only [pure_bind]
  refine destCapWF_bind_pure (wY_bits_destCapWF rd fun ht' => ?_)
  unfold clearTagIf at ht'
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht'
  exact hwf_imp (fun _ => ht'.2.2) ht'.1

/-- **Catches `04367e2` (`setCapAddrChecked`)**:
    `YADDRW` ALWAYS writes a well-formed capability to `rd`, even if `rs1` holds a
    malformed tagged capability! -/
theorem execute_YADDRW_dest_wf (rd rs1 rs2 : regidx) :
    DestCapWF rd (execute_YADDRW rd rs1 rs2) := by
  unfold execute_YADDRW
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun a _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_setCapAddrChecked c1 a false) fun _ ⟨hwf', _⟩ => ?_
  exact destCapWF_bind_pure (wY_bits_destCapWF rd hwf')

/-- **Catches forged-tag `bitsToCap`**:
    `YHIW` ALWAYS writes a well-formed (untagged) capability to `rd`! -/
theorem execute_YHIW_dest_wf (rd rs1 rs2 : regidx) :
    DestCapWF rd (execute_YHIW rd rs1 rs2) := by
  unfold execute_YHIW
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs1) fun _ _ => ?_
  refine destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun _ _ => ?_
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
  rcases p with ⟨R, W, C, X, LM, SL, LG, ASR⟩
  cases m <;> simp only [legalizePermsAndMode_64, pointer_mode_encdec_backwards,
    Bool.or_eq_true, Bool.and_eq_true] <;> grind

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
  simp only [hm, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, by rw [← hrun.1]; decide, by rw [← hrun.1]; decide⟩

private def PreservesState {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' → s' = s

private theorem PreservesState.pure {α : Type} (a : α) : PreservesState (Pure.pure a : SailM α) :=
  fun _ _ _ h => (pure_ok_iff.mp h).2.symm

private theorem PreservesState.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : PreservesState m) (hf : ∀ a, PreservesState (f a)) : PreservesState (m >>= f) := by
  intro s b s' h
  sail_step h => a, s1, h1
  exact (hf a s1 b s' h).trans (hm s a s1 h1)

private theorem PreservesState.sail_assert (b : Bool) (msg : String) :
    PreservesState (sail_assert b msg) :=
  fun _ _ _ h => (sail_assert_ok_elim h).2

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
  cases (clearWLM || clearLG)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact PreservesRegs.pure rfl
  · simp only [↓reduceIte]
    refine PreservesRegs.bind (preservesRegs_getArchPermsLegalized c) fun _ _ => ?_
    exact (preservesRegs_setArchPerms c _).weaken fun _ ⟨hg, _, _⟩ => by rw [hg]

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
    simp [ht, andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, hlg, Functions.not]
  unfold legalizeLoadedPermissions at hrun
  rw [esm_bind_ok hrg] at hrun; dsimp only at hrun
  split at hrun
  · exact (legalizeLoadedArchPerms_preserves_g { loaded with g := 0#1 } auth s res s' hrun).2
  · obtain ⟨rfl, _⟩ := pure_ok_iff.mp hrun; rfl

/-! ### 3. Zero-Length CBO, Whole-Line `cbo.inval`, and Fetch Checks (PR #51, `840093c`, `04367e2`) -/

/-- **Catches PR #51 (`bba5483`, Robert Watson AIVHAI zero-length CBO bug)**:
    A zero-length capability (`base = top`, hence non-infinite since `top < 2^64` or `base > 0`)
    NEVER satisfies `anyByteInCapBounds cap addr size`! -/
theorem anyByteInCapBounds_zero_len_false (cap : Capability) (addr : BitVec 64) (size base : Nat)
    (_hsize : size > 0) (hb : capBounds cap = some (base, base)) (_hlt : base < 2 ^ 64) :
    ∀ s res s',
      (anyByteInCapBounds cap addr size).run s = EStateM.Result.ok res s' →
      res = false := by
  intro s res s' hrun
  unfold anyByteInCapBounds at hrun
  sail_step hrun => _, s0, ha
  obtain ⟨_, hs0⟩ := sail_assert_ok_elim ha; rw [hs0] at hrun
  sail_step hrun => opt, s1, hgb
  have hopt := (preservesRegs_getCapBounds cap s opt s1 hgb).2
  rw [hb] at hopt; subst hopt
  obtain ⟨rfl, _⟩ := pure_ok_iff.mp hrun
  have hinf : decodedBoundsInfinite base base = false := by
    unfold decodedBoundsInfinite
    simp only [Functions.xlen, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases hz : base = 0
    · right; subst hz; decide
    · left; exact hz
  simp [hinf]

private theorem ap_p_decode_preservesState (x : BitVec 9) : PreservesState (ap_p_decode x) := by
  unfold ap_p_decode ap_p_encdec_64_forwards; dsimp only
  split
  · exact PreservesState.pure _
  · intro s _ s' h
    sail_step h => _, _, ha
    exact absurd (sail_assert_ok_elim ha).1 (by decide)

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
  sail_step hrun => _, s0, ha; obtain ⟨_, hs0⟩ := sail_assert_ok_elim ha; rw [hs0] at hrun
  sail_step hrun => pair, s1, hget; rcases pair with ⟨auth_val, newAddr⟩; dsimp only at hrun
  simp only [bind_assoc] at hrun
  sail_step hrun => hasR, s2, hr
  have hs2 : s2 = s1 := canR_preservesState auth_val s1 hasR s2 hr; rw [hs2] at hr hrun
  sail_step hrun => hasW, s3, hw
  have hs3 : s3 = s1 := canW_preservesState auth_val s1 hasW s3 hw; rw [hs3] at hw hrun
  simp only [pure_bind] at hrun
  sail_step hrun => okCond, s4, hcond
  cases okCond with
  | false => cases (pure_ok_iff.mp hrun).1
  | true =>
    simp only [↓reduceIte, pure_ok_iff] at hrun
    obtain ⟨hvaddr, hs4'⟩ := hrun; cases hvaddr
    obtain ⟨_, ha1, h1⟩ := andM_ok_true hcond; obtain ⟨htm, hsa⟩ := pure_ok_iff.mp ha1; rw [← hsa] at h1
    obtain ⟨_, hb1, h2⟩ := andM_ok_true h1; obtain ⟨hns, hsb⟩ := pure_ok_iff.mp hb1; rw [← hsb] at h2
    obtain ⟨_, hc1, h3⟩ := andM_ok_true h2; obtain ⟨rfl, hsc⟩ := pure_ok_iff.mp hc1; rw [← hsc] at h3
    obtain ⟨_, hd1, h4⟩ := andM_ok_true h3; obtain ⟨rfl, hsd⟩ := pure_ok_iff.mp hd1; rw [← hsd] at h4
    obtain ⟨se, he1, h5⟩ := andM_ok_true h4
    have hse : se = s1 := by
      rcases orM_ok_true he1 with hva | ⟨_, hva, hinf⟩
      · exact (pure_ok_iff.mp hva).2.symm
      · obtain ⟨_, hsm⟩ := pure_ok_iff.mp hva; rw [← hsm] at hinf
        exact capBoundsInfinite_preservesState auth_val s1 true se hinf
    rw [hse] at h5
    obtain ⟨sf, hf1, h6⟩ := andM_ok_true h5
    have hsf : sf = s1 := anyByteInCapBounds_preservesState auth_val _ _ s1 true sf hf1
    rw [hsf, orM_pure_false] at h6
    have hs4 : s4 = s1 := inCapBounds_preservesState auth_val _ _ s1 true s4 h6
    rw [hs4] at h6 hs4'
    rw [← hs4']
    have hseal : capIsSealed auth_val = false := by
      cases h : capIsSealed auth_val <;> simp [h, Functions.not] at hns ⊢
    exact ⟨auth_val, htm, hseal, hr, hw, h6⟩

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
  sail_step hrun => dbg, s0, hrd
  obtain ⟨hget, hs0⟩ := readReg_ok_elim hrd; rw [hs0] at hrun
  rw [hdbg] at hget; cases hget
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hrun
  sail_step hrun => okCond, s1, hcond
  cases okCond with
  | false => cases (pure_ok_iff.mp hrun).1
  | true =>
    obtain ⟨_, ha1, h1⟩ := andM_ok_true hcond; obtain ⟨htm, hs_a⟩ := pure_ok_iff.mp ha1; rw [← hs_a] at h1
    obtain ⟨_, hb1, h2⟩ := andM_ok_true h1; obtain ⟨hns, hs_b⟩ := pure_ok_iff.mp hb1; rw [← hs_b] at h2
    obtain ⟨sc, hx, h3⟩ := andM_ok_true h2
    have hsc : sc = s := canX_preservesState auth_cap s true sc hx; rw [hsc] at hx h3
    obtain ⟨sd, hd1, hinb⟩ := andM_ok_true h3
    have hsd : sd = s := by
      rcases orM_ok_true hd1 with hva | ⟨_, hva, hinf⟩
      · exact (pure_ok_iff.mp hva).2.symm
      · obtain ⟨_, hs_m⟩ := pure_ok_iff.mp hva; rw [← hs_m] at hinf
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
    `pte_permission_ok` sets `ext_ptw'.cap_load_behaviour = CapLoadClear`! -/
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
    sail_step hrun => _, _, h
    exact False.elim (internal_error_not_ok h)
  | User | Supervisor =>
    unfold pte_rwxu_permission_ok at hrun
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
               EStateM.get, hms_get, hyrge, show (1#1 == 0#1) = false by decide,
               Bool.false_eq_true, ↓reduceIte, isTaggedRead, hyr, hyrg] at hrun
    cases hrun; rfl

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
  sail_step hrun => _, s1, _
  simp only [pure_bind, bind_assoc, hu0, show (0#1 == 1#1) = false by decide,
             Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
  sail_step hrun => ms, s2, _
  cases hy : (_get_Mstatus_YRGE ms == 0#1)
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at hrun
    sail_step hrun => _, _, _
    obtain ⟨hpair, _⟩ := pure_ok_iff.mp hrun
    cases hpair; rfl
  · simp only [hy, ↓reduceIte] at hrun
    cases hp : (_get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) == 0#1) <;>
      (simp only [hp, Bool.false_eq_true, ↓reduceIte, pure_bind, pure_ok_iff] at hrun
       cases hrun.1; rfl)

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
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun; dsimp only at hrun
  sail_step h3 => c0, s2a, hr2; rw [esm_bind_ok hr2] at hrun
  sail_step h3 => b1, s2b, hc1; rw [esm_bind_ok hc1] at hrun
  simp only [pure_bind] at h3 hrun
  sail_step h3 => c1, s2c, hls; rw [esm_bind_ok hls] at hrun
  simp only [bind_assoc] at h3 hrun
  sail_step h3 => b2, s2d, hc2; rw [esm_bind_ok hc2] at hrun
  cases b2 <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, pure_ok_iff] at h3 hrun
    obtain ⟨hpair, rfl⟩ := h3; cases hpair
    rw [esm_bind_ok h4] at hrun; dsimp only at hrun
    rw [hea] at hrun; dsimp only at hrun
    rw [esm_bind_ok h5] at hrun; dsimp only at hrun
    simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun
    exact ⟨hrun.1.symm, hrun.2.symm⟩)

end CheriProofs
