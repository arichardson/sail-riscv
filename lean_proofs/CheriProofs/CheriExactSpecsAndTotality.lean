/-
  CheriProofs.CheriExactSpecsAndTotality
  ======================================
  Exact architectural input/output specifications for the remaining CHERI
  register instructions, plus totality (error-freedom and termination) for all
  26 non-memory CHERI register instruction executors:

  1. **Exact Input/Output Specifications**:
     - `execute_YBASER_spec` (`0#64` if malformed, else decoded `base`)
     - `execute_YTOPR_spec` (`0` if malformed, else `min top cap_max_addr`)
     - `execute_YLENR_spec` (`min len cap_max_addr`)
     - `execute_YTAGR_spec` (`1#64` iff `rs1_cap.tag = true`)
     - `execute_YTYPER_spec` (`1#64` iff `rs1_cap.sealed = true`)
     - `execute_YPERMR_spec` (writes `getCapPermsLegalized rs1_cap`)
     - `execute_YMODER_spec` (writes `pointer_mode_encdec_forwards (getCapMode rs1_cap)`)
     - `execute_YHIR_spec` (writes `capToMetadataBits rs1_cap`)
     - `execute_YEQ_spec` (`1#64` iff `rs1_cap == rs2_cap`)
     - `execute_YMV_spec` and `execute_C_YMV_spec` (copies `rs1_cap` verbatim)
     - `execute_YSEALE_spec` (`out.sealed = true` and exact tag preservation iff)
     - `execute_YHIW_untagged_spec` (writes `bitsToCap false (hi +++ lo)`, always untagged)
     - `execute_YMODESW_spec` (updates `nextPCC` to `setCapMode pcc mode` iff mode changes)

  2. **Totality of All 26 Non-Memory CHERI Register Instructions**:
     Under `AllRegsPresent s ∧ StateCanonical s`, every one of the 26 CHERI
     register executors terminates with `.ok RETIRE_SUCCESS s'` and preserves
     `AllRegsPresent s' ∧ StateCanonical s'`.
     (Note: `StateCanonical` strictly generalizes `AllCapsNonNegE` on
     non-malformed capabilities and is genuinely preserved by `execute_YHIW`,
     which can construct a malformed untagged capability with `E < 0` from
     arbitrary metadata bits.)
-/

import CheriProofs.BoundsAndArithExact
import CheriProofs.Totality

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open ExecutionResult

/-! ### 0. Shared Pure Helpers -/

private theorem read_rY_bits_write_wY_bits_ne_zero (rd : regidx) (v : Capability)
    (s s' : State) (hrd : rd ≠ .Regidx 0#5)
    (hw : (wY_bits rd v).run s = .ok () s') :
    (rY_bits rd).run s' = .ok v s' := by
  rcases rd with ⟨i⟩
  have hi_ne : i.toNat ≠ 0 := by
    intro hz; apply hrd; congr 1; exact BitVec.eq_of_toNat_eq (by simpa using hz)
  have hlt : i.toNat < 32 := i.isLt
  unfold wY_bits wY wX_full at hw
  unfold rY_bits rY rX_full
  dsimp only at hw ⊢
  simp only [BitVec.toNatInt] at hw ⊢
  match hno : i.toNat with
  | 0 => exact absurd hno hi_ne
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
  | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    simp only [hno, bne_iff_ne, ne_eq] at hw ⊢
    sail_step hw => _, sw, hwr
    have hs' : s' = sw := (pure_ok_iff.mp hw).2.symm
    subst hs'
    have hsw := writeReg_ok_elim hwr
    subst hsw
    exact readReg_eval (by simp [Std.ExtDHashMap.get?_insert_self])
  | n + 32 => omega

private theorem zero_extend_bool_to_bits_true :
    zero_extend (m := 64) (bool_to_bits true) = 1#64 := by decide

private theorem zero_extend_bool_to_bits_false :
    zero_extend (m := 64) (bool_to_bits false) = 0#64 := by decide

/-! ### 1. Exact Input/Output Specifications -/

/-- Exact spec for `YBASER`: writes `0#64` when `getCapBoundsBits` returns `none`,
    and writes the decoded `base` when it returns `some (base, _)`. -/
theorem execute_YBASER_spec (rd rs1 : regidx) (s s' : State)
    (rs1_cap : Capability) (bopt : Option (BitVec 64 × BitVec 65))
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hb : (getCapBoundsBits rs1_cap).run s = .ok bopt s)
    (hrun : (execute_YBASER rd rs1).run s = .ok RETIRE_SUCCESS s') :
    (wX_bits rd (match bopt with | none => 0#64 | some (base, _) => base)).run s = .ok () s' := by
  unfold execute_YBASER at hrun
  simp only [bind_assoc] at hrun
  rw [esm_bind_ok hr, esm_bind_ok hb] at hrun
  cases bopt with
  | none =>
    simp only [pure_bind] at hrun
    sail_step hrun => _, sw, hw
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
    exact hw
  | some p =>
    rcases p with ⟨base, top⟩
    simp only [pure_bind] at hrun
    sail_step hrun => _, sw, hw
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
    exact hw

/-- Exact spec for `YTOPR`: writes `0#64` when `getCapBounds` returns `none`,
    and saturates `top` at `cap_max_addr` otherwise. -/
theorem execute_YTOPR_spec (rd rs1 : regidx) (s s' : State)
    (rs1_cap : Capability) (bopt : Option (Nat × Nat))
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hb : (getCapBounds rs1_cap).run s = .ok bopt s)
    (hrun : (execute_YTOPR rd rs1).run s = .ok RETIRE_SUCCESS s') :
    let top := match bopt with | none => 0 | some (_, t) => t
    (wX_bits rd (to_bits (l := Functions.xlen) (if top >b cap_max_addr.toNat then cap_max_addr.toNat else top))).run s =
      .ok () s' := by
  unfold execute_YTOPR at hrun
  simp only [bind_assoc] at hrun
  rw [esm_bind_ok hr, esm_bind_ok hb] at hrun
  cases bopt with
  | none =>
    simp only [pure_bind] at hrun
    sail_step hrun => _, sw, hw
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
    exact hw
  | some p =>
    rcases p with ⟨b, t⟩
    simp only [pure_bind] at hrun
    sail_step hrun => _, sw, hw
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
    exact hw

/-- Exact spec for `YLENR`: writes `min len cap_max_addr` encoded as `xlen` bits. -/
theorem execute_YLENR_spec (rd rs1 : regidx) (s s' : State)
    (rs1_cap : Capability) (len : Nat)
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hl : (getCapLength rs1_cap).run s = .ok len s)
    (hrun : (execute_YLENR rd rs1).run s = .ok RETIRE_SUCCESS s') :
    (wX_bits rd (to_bits (l := Functions.xlen) (if len >b cap_max_addr then cap_max_addr else len))).run s =
      .ok () s' := by
  unfold execute_YLENR at hrun
  rw [esm_bind_ok hr, esm_bind_ok hl] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  exact hw

/-- Exact spec for `YTAGR`: writes `1#64` iff `rs1_cap.tag = true`, else `0#64`. -/
theorem execute_YTAGR_spec (rd rs1 : regidx) (s s' : State) (rs1_cap : Capability)
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrun : (execute_YTAGR rd rs1).run s = .ok RETIRE_SUCCESS s') :
    (wX_bits rd (if rs1_cap.tag then 1#64 else 0#64)).run s = .ok () s' := by
  unfold execute_YTAGR at hrun
  rw [esm_bind_ok hr] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  cases ht : rs1_cap.tag <;>
    simp only [ht, zero_extend_bool_to_bits_true, zero_extend_bool_to_bits_false,
               ↓reduceIte, Bool.false_eq_true] at hw ⊢ <;>
    exact hw

/-- Exact spec for `YTYPER`: writes `1#64` iff `rs1_cap.sealed = true`, else `0#64`. -/
theorem execute_YTYPER_spec (rd rs1 : regidx) (s s' : State) (rs1_cap : Capability)
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrun : (execute_YTYPER rd rs1).run s = .ok RETIRE_SUCCESS s') :
    (wX_bits rd (if rs1_cap.sealed then 1#64 else 0#64)).run s = .ok () s' := by
  unfold execute_YTYPER at hrun
  rw [esm_bind_ok hr] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  cases hs : rs1_cap.sealed <;>
    simp only [hs, zero_extend_bool_to_bits_true, zero_extend_bool_to_bits_false,
               ↓reduceIte, Bool.false_eq_true] at hw ⊢ <;>
    exact hw

/-- Exact spec for `YPERMR`: writes the legalized 64-bit permission word. -/
theorem execute_YPERMR_spec (rd rs1 : regidx) (s s' : State)
    (rs1_cap : Capability) (perms : BitVec 64)
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hp : (getCapPermsLegalized rs1_cap).run s = .ok perms s)
    (hrun : (execute_YPERMR rd rs1).run s = .ok RETIRE_SUCCESS s') :
    (wX_bits rd perms).run s = .ok () s' := by
  unfold execute_YPERMR at hrun
  rw [esm_bind_ok hr, esm_bind_ok hp] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  exact hw

/-- Exact spec for `YMODER`: writes the zero-extended encoded pointer mode. -/
theorem execute_YMODER_spec (rd rs1 : regidx) (s s' : State)
    (rs1_cap : Capability) (m : PointerMode)
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hm : (getCapMode rs1_cap).run s = .ok m s)
    (hrun : (execute_YMODER rd rs1).run s = .ok RETIRE_SUCCESS s') :
    (wX_bits rd (zero_extend (m := 64) (pointer_mode_encdec_forwards m))).run s = .ok () s' := by
  unfold execute_YMODER at hrun
  rw [esm_bind_ok hr, esm_bind_ok hm] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  exact hw

/-- Exact spec for `YHIR`: writes the encoded 64-bit capability metadata word. -/
theorem execute_YHIR_spec (rd rs1 : regidx) (s s' : State) (rs1_cap : Capability)
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrun : (execute_YHIR rd rs1).run s = .ok RETIRE_SUCCESS s') :
    (wX_bits rd (capToMetadataBits rs1_cap)).run s = .ok () s' := by
  unfold execute_YHIR at hrun
  rw [esm_bind_ok hr] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  exact hw

/-- Exact spec for `YEQ`: writes `1#64` iff `rs1_cap == rs2_cap`, else `0#64`. -/
theorem execute_YEQ_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability)
    (hr1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hr2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hrun : (execute_YEQ rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    (wX_bits rd (if (rs1_cap == rs2_cap) then 1#64 else 0#64)).run s = .ok () s' := by
  unfold execute_YEQ at hrun
  rw [esm_bind_ok hr1, esm_bind_ok hr2] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  cases hb : (rs1_cap == rs2_cap) <;>
    simp only [hb, zero_extend_bool_to_bits_true, zero_extend_bool_to_bits_false,
               ↓reduceIte, Bool.false_eq_true] at hw ⊢ <;>
    exact hw

/-- Exact spec for `YMV`: copies `rs1_cap` verbatim to `rd` (and reading `rd ≠ 0`
    immediately yields `rs1_cap`). -/
theorem execute_YMV_spec (rd rs1 : regidx) (s s' : State) (rs1_cap : Capability)
    (hr : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrun : (execute_YMV rd rs1).run s = .ok RETIRE_SUCCESS s') :
    (wY_bits rd rs1_cap).run s = .ok () s' ∧
    (rd ≠ .Regidx 0#5 → (rY_bits rd).run s' = .ok rs1_cap s') := by
  unfold execute_YMV at hrun
  rw [esm_bind_ok hr] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  exact ⟨hw, fun hne => read_rY_bits_write_wY_bits_ne_zero rd rs1_cap s sw hne hw⟩

/-- Exact spec for `C.YMV`: identical to `YMV`. -/
theorem execute_C_YMV_spec (rd rs2 : regidx) (s s' : State) (rs2_cap : Capability)
    (hr : (rY_bits rs2).run s = .ok rs2_cap s)
    (hrun : (execute_C_YMV rd rs2).run s = .ok RETIRE_SUCCESS s') :
    (wY_bits rd rs2_cap).run s = .ok () s' ∧
    (rd ≠ .Regidx 0#5 → (rY_bits rd).run s' = .ok rs2_cap s') :=
  execute_YMV_spec rd rs2 s s' rs2_cap hr hrun

/-- Exact spec for `YSEALE`: writes a sealed capability whose tag is preserved iff
    the input was tagged, unsealed, and (when `minimal_integrity_checks = false`)
    non-malformed. -/
theorem execute_YSEALE_spec (rd rs2 : regidx) (s s' : State) (rs2_cap : Capability)
    (hr : (rY_bits rs2).run s = .ok rs2_cap s)
    (hrun : (execute_YSEALE rd rs2).run s = .ok RETIRE_SUCCESS s') :
    let cond := capIsSealed rs2_cap || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed rs2_cap)
    let out := sealCap (clearTagIf rs2_cap cond)
    (wY_bits rd out).run s = .ok () s' ∧
    out.sealed = true ∧
    (out.tag = true ↔
      rs2_cap.tag = true ∧ capIsSealed rs2_cap = false ∧
      (sys_cheri_minimal_integrity_checks = true ∨ capIsMalformed rs2_cap = false)) := by
  unfold execute_YSEALE at hrun
  rw [esm_bind_ok hr] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  refine ⟨hw, rfl, ?_⟩
  simp only [sealCap, clearTagIf, Functions.not, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false']

/-- Exact untagged-output spec for `YHIW`: writes `bitsToCap false (hi +++ lo)`,
    which is always untagged. -/
theorem execute_YHIW_untagged_spec (rd rs1 rs2 : regidx) (s s' : State) (lo hi : BitVec 64)
    (hr1 : (rX_bits rs1).run s = .ok lo s)
    (hr2 : (rX_bits rs2).run s = .ok hi s)
    (hrun : (execute_YHIW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    let out := bitsToCap false (hi +++ lo)
    (wY_bits rd out).run s = .ok () s' ∧ out.tag = false := by
  unfold execute_YHIW at hrun
  rw [esm_bind_ok hr1, esm_bind_ok hr2] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
  exact ⟨hw, rfl⟩

/-- Exact spec for `YMODESW`: updates `nextPCC` to `convertInvalidAddrCap (setCapMode pcc mode)`
    iff `getCapMode pcc ≠ mode`, leaving `nextPCC` untouched otherwise. -/
theorem execute_YMODESW_spec (mode : PointerMode) (s s' : State)
    (pcc pcc' : Capability) (curMode : PointerMode)
    (hpcc : s.regs.get? Register.PCC = some pcc)
    (hm : (getCapMode pcc).run s = .ok curMode s)
    (hset : (setCapMode pcc mode).run s = .ok pcc' s)
    (hrun : (execute_YMODESW mode).run s = .ok RETIRE_SUCCESS s') :
    (curMode ≠ mode → (set_next_pcc pcc').run s = .ok () s') ∧
    (curMode = mode → s' = s) := by
  unfold execute_YMODESW at hrun
  simp only [bind_assoc] at hrun
  rw [esm_bind_ok (readReg_eval hpcc), esm_bind_ok hm] at hrun
  constructor
  · intro hne
    have hbn : bne curMode mode = true := by
      cases curMode <;> cases mode <;> first | exact absurd rfl hne | rfl
    simp only [hbn, ↓reduceIte, bind_assoc] at hrun
    rw [esm_bind_ok (readReg_eval hpcc), esm_bind_ok hset] at hrun
    sail_step hrun => _, sw, hw
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; subst hs'
    exact hw
  · intro heq
    have hbn : bne curMode mode = false := by
      subst heq; cases curMode <;> rfl
    simp only [hbn, Bool.false_eq_true, ↓reduceIte, pure_bind] at hrun
    exact (pure_ok_iff.mp hrun).2.symm

/-! ### 2. Totality of All 26 Non-Memory CHERI Register Instructions -/

private theorem stateCanonical_insert {s : State} (hc : StateCanonical s)
    (r : Register) (v : RegisterType r)
    (hv : RegCapProp CapCanonical CapCanonical r v) :
    StateCanonical { s with regs := s.regs.insert r v } := fun r' v' hg => by
  dsimp only at hg
  rw [Std.ExtDHashMap.get?_insert] at hg
  by_cases heq : (r == r') = true
  · have hreq : r = r' := eq_of_beq heq
    subst hreq
    simp only [BEq.rfl, ↓reduceDIte, Option.some.injEq] at hg
    cases hg
    exact hv
  · simp only [heq, Bool.false_eq_true, ↓reduceDIte] at hg
    exact hc r' v' hg

private theorem total_rY_bits (rs : regidx) {s : State}
    (hp : AllRegsPresent s) (hc : StateCanonical s) :
    ∃ v, (rY_bits rs).run s = .ok v s ∧ CapCanonical v := by
  rcases rs with ⟨i⟩
  have hlt : i.toNat < 32 := i.isLt
  unfold rY_bits rY rX_full
  dsimp only
  simp only [BitVec.toNatInt]
  match hno : i.toNat with
  | 0 => exact ⟨zero_reg, rfl, capCanonical_null_cap⟩
  | 1 => obtain ⟨v, hv⟩ := hp.get? .x1; exact ⟨v, readReg_eval hv, hc .x1 v hv⟩
  | 2 => obtain ⟨v, hv⟩ := hp.get? .x2; exact ⟨v, readReg_eval hv, hc .x2 v hv⟩
  | 3 => obtain ⟨v, hv⟩ := hp.get? .x3; exact ⟨v, readReg_eval hv, hc .x3 v hv⟩
  | 4 => obtain ⟨v, hv⟩ := hp.get? .x4; exact ⟨v, readReg_eval hv, hc .x4 v hv⟩
  | 5 => obtain ⟨v, hv⟩ := hp.get? .x5; exact ⟨v, readReg_eval hv, hc .x5 v hv⟩
  | 6 => obtain ⟨v, hv⟩ := hp.get? .x6; exact ⟨v, readReg_eval hv, hc .x6 v hv⟩
  | 7 => obtain ⟨v, hv⟩ := hp.get? .x7; exact ⟨v, readReg_eval hv, hc .x7 v hv⟩
  | 8 => obtain ⟨v, hv⟩ := hp.get? .x8; exact ⟨v, readReg_eval hv, hc .x8 v hv⟩
  | 9 => obtain ⟨v, hv⟩ := hp.get? .x9; exact ⟨v, readReg_eval hv, hc .x9 v hv⟩
  | 10 => obtain ⟨v, hv⟩ := hp.get? .x10; exact ⟨v, readReg_eval hv, hc .x10 v hv⟩
  | 11 => obtain ⟨v, hv⟩ := hp.get? .x11; exact ⟨v, readReg_eval hv, hc .x11 v hv⟩
  | 12 => obtain ⟨v, hv⟩ := hp.get? .x12; exact ⟨v, readReg_eval hv, hc .x12 v hv⟩
  | 13 => obtain ⟨v, hv⟩ := hp.get? .x13; exact ⟨v, readReg_eval hv, hc .x13 v hv⟩
  | 14 => obtain ⟨v, hv⟩ := hp.get? .x14; exact ⟨v, readReg_eval hv, hc .x14 v hv⟩
  | 15 => obtain ⟨v, hv⟩ := hp.get? .x15; exact ⟨v, readReg_eval hv, hc .x15 v hv⟩
  | 16 => obtain ⟨v, hv⟩ := hp.get? .x16; exact ⟨v, readReg_eval hv, hc .x16 v hv⟩
  | 17 => obtain ⟨v, hv⟩ := hp.get? .x17; exact ⟨v, readReg_eval hv, hc .x17 v hv⟩
  | 18 => obtain ⟨v, hv⟩ := hp.get? .x18; exact ⟨v, readReg_eval hv, hc .x18 v hv⟩
  | 19 => obtain ⟨v, hv⟩ := hp.get? .x19; exact ⟨v, readReg_eval hv, hc .x19 v hv⟩
  | 20 => obtain ⟨v, hv⟩ := hp.get? .x20; exact ⟨v, readReg_eval hv, hc .x20 v hv⟩
  | 21 => obtain ⟨v, hv⟩ := hp.get? .x21; exact ⟨v, readReg_eval hv, hc .x21 v hv⟩
  | 22 => obtain ⟨v, hv⟩ := hp.get? .x22; exact ⟨v, readReg_eval hv, hc .x22 v hv⟩
  | 23 => obtain ⟨v, hv⟩ := hp.get? .x23; exact ⟨v, readReg_eval hv, hc .x23 v hv⟩
  | 24 => obtain ⟨v, hv⟩ := hp.get? .x24; exact ⟨v, readReg_eval hv, hc .x24 v hv⟩
  | 25 => obtain ⟨v, hv⟩ := hp.get? .x25; exact ⟨v, readReg_eval hv, hc .x25 v hv⟩
  | 26 => obtain ⟨v, hv⟩ := hp.get? .x26; exact ⟨v, readReg_eval hv, hc .x26 v hv⟩
  | 27 => obtain ⟨v, hv⟩ := hp.get? .x27; exact ⟨v, readReg_eval hv, hc .x27 v hv⟩
  | 28 => obtain ⟨v, hv⟩ := hp.get? .x28; exact ⟨v, readReg_eval hv, hc .x28 v hv⟩
  | 29 => obtain ⟨v, hv⟩ := hp.get? .x29; exact ⟨v, readReg_eval hv, hc .x29 v hv⟩
  | 30 => obtain ⟨v, hv⟩ := hp.get? .x30; exact ⟨v, readReg_eval hv, hc .x30 v hv⟩
  | 31 => obtain ⟨v, hv⟩ := hp.get? .x31; exact ⟨v, readReg_eval hv, hc .x31 v hv⟩
  | n + 32 => omega

private theorem total_rX_bits (rs : regidx) {s : State}
    (hp : AllRegsPresent s) (hc : StateCanonical s) :
    ∃ v, (rX_bits rs).run s = .ok v s := by
  obtain ⟨c, hr, _⟩ := total_rY_bits rs hp hc
  refine ⟨regval_from_reg c, ?_⟩
  rcases rs with ⟨i⟩
  unfold rX_bits rX; unfold rY_bits rY at hr
  dsimp only at hr ⊢
  rw [esm_bind_ok hr]; rfl

private theorem total_wY_bits (rd : regidx) (v : Capability) {s : State}
    (hp : AllRegsPresent s) (hc : StateCanonical s) (hv : CapCanonical v) :
    ∃ s', (wY_bits rd v).run s = .ok () s' ∧ AllRegsPresent s' ∧ StateCanonical s' := by
  rcases rd with ⟨i⟩
  have hlt : i.toNat < 32 := i.isLt
  have hw_full : ∃ s', (wX_full (.Regno (BitVec.toNatInt i)) v).run s = .ok () s' ∧
      AllRegsPresent s' ∧ StateCanonical s' := by
    unfold wX_full
    dsimp only
    simp only [BitVec.toNatInt]
    match hno : i.toNat with
    | 0 => exact ⟨s, rfl, hp, hc⟩
    | 1 => exact ⟨_, rfl, hp.insert .x1 v, stateCanonical_insert hc .x1 v hv⟩
    | 2 => exact ⟨_, rfl, hp.insert .x2 v, stateCanonical_insert hc .x2 v hv⟩
    | 3 => exact ⟨_, rfl, hp.insert .x3 v, stateCanonical_insert hc .x3 v hv⟩
    | 4 => exact ⟨_, rfl, hp.insert .x4 v, stateCanonical_insert hc .x4 v hv⟩
    | 5 => exact ⟨_, rfl, hp.insert .x5 v, stateCanonical_insert hc .x5 v hv⟩
    | 6 => exact ⟨_, rfl, hp.insert .x6 v, stateCanonical_insert hc .x6 v hv⟩
    | 7 => exact ⟨_, rfl, hp.insert .x7 v, stateCanonical_insert hc .x7 v hv⟩
    | 8 => exact ⟨_, rfl, hp.insert .x8 v, stateCanonical_insert hc .x8 v hv⟩
    | 9 => exact ⟨_, rfl, hp.insert .x9 v, stateCanonical_insert hc .x9 v hv⟩
    | 10 => exact ⟨_, rfl, hp.insert .x10 v, stateCanonical_insert hc .x10 v hv⟩
    | 11 => exact ⟨_, rfl, hp.insert .x11 v, stateCanonical_insert hc .x11 v hv⟩
    | 12 => exact ⟨_, rfl, hp.insert .x12 v, stateCanonical_insert hc .x12 v hv⟩
    | 13 => exact ⟨_, rfl, hp.insert .x13 v, stateCanonical_insert hc .x13 v hv⟩
    | 14 => exact ⟨_, rfl, hp.insert .x14 v, stateCanonical_insert hc .x14 v hv⟩
    | 15 => exact ⟨_, rfl, hp.insert .x15 v, stateCanonical_insert hc .x15 v hv⟩
    | 16 => exact ⟨_, rfl, hp.insert .x16 v, stateCanonical_insert hc .x16 v hv⟩
    | 17 => exact ⟨_, rfl, hp.insert .x17 v, stateCanonical_insert hc .x17 v hv⟩
    | 18 => exact ⟨_, rfl, hp.insert .x18 v, stateCanonical_insert hc .x18 v hv⟩
    | 19 => exact ⟨_, rfl, hp.insert .x19 v, stateCanonical_insert hc .x19 v hv⟩
    | 20 => exact ⟨_, rfl, hp.insert .x20 v, stateCanonical_insert hc .x20 v hv⟩
    | 21 => exact ⟨_, rfl, hp.insert .x21 v, stateCanonical_insert hc .x21 v hv⟩
    | 22 => exact ⟨_, rfl, hp.insert .x22 v, stateCanonical_insert hc .x22 v hv⟩
    | 23 => exact ⟨_, rfl, hp.insert .x23 v, stateCanonical_insert hc .x23 v hv⟩
    | 24 => exact ⟨_, rfl, hp.insert .x24 v, stateCanonical_insert hc .x24 v hv⟩
    | 25 => exact ⟨_, rfl, hp.insert .x25 v, stateCanonical_insert hc .x25 v hv⟩
    | 26 => exact ⟨_, rfl, hp.insert .x26 v, stateCanonical_insert hc .x26 v hv⟩
    | 27 => exact ⟨_, rfl, hp.insert .x27 v, stateCanonical_insert hc .x27 v hv⟩
    | 28 => exact ⟨_, rfl, hp.insert .x28 v, stateCanonical_insert hc .x28 v hv⟩
    | 29 => exact ⟨_, rfl, hp.insert .x29 v, stateCanonical_insert hc .x29 v hv⟩
    | 30 => exact ⟨_, rfl, hp.insert .x30 v, stateCanonical_insert hc .x30 v hv⟩
    | 31 => exact ⟨_, rfl, hp.insert .x31 v, stateCanonical_insert hc .x31 v hv⟩
    | _ + 32 => omega
  obtain ⟨s', hwf, hp', hc'⟩ := hw_full
  refine ⟨s', ?_, hp', hc'⟩
  unfold wY_bits wY
  dsimp only
  rw [esm_bind_ok hwf]
  split <;> rfl

private theorem total_wX_bits (rd : regidx) (v : BitVec 64) {s : State}
    (hp : AllRegsPresent s) (hc : StateCanonical s) :
    ∃ s', (wX_bits rd v).run s = .ok () s' ∧ AllRegsPresent s' ∧ StateCanonical s' := by
  have hcan_v : CapCanonical (regval_into_reg v) := by
    unfold regval_into_reg; exact capCanonical_null_cap
  exact total_wY_bits rd (regval_into_reg v) hp hc hcan_v

private theorem capCanonical_nonneg_E {c : Capability} (hc : CapCanonical c)
    (hbm : capBoundsCheckMalformed c = false) :
    0 ≤ c.E := by
  unfold CapCanonical at hc
  cases hie : c.internal_exponent
  · rw [hie] at hc; exact Int.le_of_eq hc.1.symm
  · have hb : boundsMalformed c = false := by
      unfold capBoundsCheckMalformed capIsMalformed at hbm
      split at hbm
      · exact hbm
      · simp only [Bool.or_eq_false_iff] at hbm; exact hbm.2.2
    unfold boundsMalformed at hb
    rw [hie] at hb
    simp only [Bool.true_and, Bool.or_eq_false_iff] at hb
    have hlt : (c.E <b 0) = false := hb.2.1
    have hnotlt : ¬(c.E < 0) := by
      intro hneg
      have ht : (c.E <b 0) = true := by
        change decide (c.E < 0) = true; exact decide_eq_true hneg
      rw [ht] at hlt; cases hlt
    exact Int.not_lt.mp hnotlt

private theorem total_getCapBoundsBits (c : Capability) (hc : CapCanonical c) (s : State) :
    ∃ bopt, (getCapBoundsBits c).run s = .ok bopt s := by
  unfold getCapBoundsBits
  cases hbm : capBoundsCheckMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hE : (c.E ≥b 0) = true := by
      have := capCanonical_nonneg_E hc hbm; simp [this]
    exact ⟨_, by simp only [hE, sail_assert, PreSail.sail_assert, ↓reduceIte, pure_bind]; rfl⟩
  · exact ⟨none, by simp only [↓reduceIte]; rfl⟩

private theorem total_getCapBounds (c : Capability) (hc : CapCanonical c) (s : State) :
    ∃ bopt, (getCapBounds c).run s = .ok bopt s := by
  obtain ⟨bopt, hb⟩ := total_getCapBoundsBits c hc s
  unfold getCapBounds
  rw [esm_bind_ok hb]
  cases bopt with
  | none => exact ⟨none, rfl⟩
  | some p => rcases p with ⟨b, t⟩; exact ⟨some (b.toNat, t.toNat), rfl⟩

private theorem total_getCapLength (c : Capability) (hc : CapCanonical c) (s : State) :
    ∃ len, (getCapLength c).run s = .ok len s := by
  cases hbm : capBoundsCheckMalformed c with
  | true =>
    have hgb : (getCapBounds c).run s = .ok none s := by
      unfold getCapBounds getCapBoundsBits; simp [hbm]
    exact ⟨0, by unfold getCapLength; rw [esm_bind_ok hgb]; rfl⟩
  | false =>
    have hbm_only : boundsMalformed c = false := by
      unfold capBoundsCheckMalformed capIsMalformed at hbm
      split at hbm
      · exact hbm
      · simp only [Bool.or_eq_false_iff] at hbm; exact hbm.2.2
    let c0 : Capability := { c with reserved_0 := 0#15, reserved_1 := 0#7, g := 0#1, ap_p := null_ap_p }
    have hc0_can : CapCanonical c0 := hc
    have hc0_nm : capIsMalformed c0 = false := by
      unfold capIsMalformed capReservedValid permsMalformed
      have hrv : ((0#15 : BitVec 15) == zeros (n := 15)) = true := by decide
      have hrv1 : ((0#7 : BitVec 7) == zeros (n := 7)) = true := by decide
      have hgv : ((0#1 : BitVec 1) == zeros (n := 1)) = true := by decide
      have hpv : ap_p_valid_bits null_ap_p = true := by decide
      simp [c0, hrv, hrv1, hgv, hpv, Functions.not]
      exact hbm_only
    obtain ⟨b, t, _, _, hlen0⟩ := getCapLength_canonical_ok c0 hc0_can hc0_nm s
    have hc0_bm_check : capBoundsCheckMalformed c0 = false := by
      unfold capBoundsCheckMalformed
      split
      · exact hbm_only
      · exact hc0_nm
    have heq_gbb : (getCapBoundsBits c).run s = (getCapBoundsBits c0).run s := by
      unfold getCapBoundsBits
      rw [hbm, hc0_bm_check]
    obtain ⟨bopt, hgb_c⟩ := total_getCapBoundsBits c hc s
    have hgb_c0 : (getCapBoundsBits c0).run s = .ok bopt s := heq_gbb.symm.trans hgb_c
    have heq_gb : (getCapBounds c).run s = (getCapBounds c0).run s := by
      unfold getCapBounds
      rw [esm_bind_ok hgb_c, esm_bind_ok hgb_c0]
    obtain ⟨bopt', hgb'⟩ := total_getCapBounds c hc s
    have hgb0' : (getCapBounds c0).run s = .ok bopt' s := heq_gb.symm.trans hgb'
    refine ⟨t - b, ?_⟩
    unfold getCapLength at hlen0 ⊢
    rw [esm_bind_ok hgb']
    rw [esm_bind_ok hgb0'] at hlen0
    exact hlen0

private theorem ap_p_valid_decodes_bv' :
    ∀ (ap : BitVec 9), ap_p_encdec_64_forwards_matches ap = true →
      (match (ap_p_encdec_64_forwards ap).run default with
       | EStateM.Result.ok _ _ => true
       | EStateM.Result.error _ _ => false) = true := by decide

private theorem ap_p_encdec_64_forwards_indep' (ap : BitVec 9) (s : State) :
    (ap_p_encdec_64_forwards ap).run s =
      match (ap_p_encdec_64_forwards ap).run default with
      | .ok a _ => .ok a s
      | .error e _ => .error e s := by
  have h : ∀ (o : Option (ArchPerms × PointerMode)),
      (match o with
       | some result => (pure result : SailM (ArchPerms × PointerMode))
       | _ => do sail_assert false "Pattern match failure at unknown location"; throw Error.Exit).run s =
      match (match o with
             | some result => (pure result : SailM (ArchPerms × PointerMode))
             | _ => do sail_assert false "Pattern match failure at unknown location"; throw Error.Exit).run default with
      | .ok a _ => .ok a s
      | .error e _ => .error e s := fun o => by cases o <;> rfl
  unfold ap_p_encdec_64_forwards
  exact h _

private theorem total_ap_p_decode (ap : BitVec 9) (s : State)
    (hv : ap_p_valid_bits ap = true) :
    ∃ pm, (ap_p_decode ap).run s = .ok pm s := by
  have hd := ap_p_valid_decodes_bv' ap hv
  unfold ap_p_decode; dsimp only
  rw [ap_p_encdec_64_forwards_indep']
  cases h : (ap_p_encdec_64_forwards ap).run default with
  | ok a _ => exact ⟨a, rfl⟩
  | error _ _ => simp [h] at hd

private theorem ap_p_encdec_64_backwards_ok_of_matches (pm : ArchPerms × PointerMode) (s : State)
    (hm : ap_p_encdec_64_backwards_matches pm = true) :
    ∃ ap, (ap_p_encdec_64_backwards pm).run s = .ok ap s := by
  rcases pm with ⟨⟨r, w, c, x, lm, asr, sl, lg⟩, P⟩
  unfold ap_p_encdec_64_backwards_matches at hm
  unfold ap_p_encdec_64_backwards
  dsimp only at hm ⊢
  split at hm
  · next hcond =>
    simp only [hcond, ↓reduceIte]
    exact ⟨_, rfl⟩
  · cases hm

private theorem legalizePermsAndMode_matches (p : ArchPerms) (m : PointerMode) :
    ap_p_encdec_64_backwards_matches (legalizePermsAndMode p m) = true := by
  rcases p with ⟨r, w, c, x, lm, asr, sl, lg⟩
  cases hz : sys_cheri_zylg <;> cases m <;> cases r <;> cases w <;> cases c <;> cases x <;>
    (unfold legalizePermsAndMode legalizePermsAndMode_64 ap_p_encdec_64_backwards_matches;
     simp [hz, Functions.not, pointer_mode_encdec_backwards, BEq.beq]; try decide)

private theorem ap_p_encode_legalize_ok (p : ArchPerms) (m : PointerMode) (s : State) :
    ∃ ap, (ap_p_encode (legalizePermsAndMode p m)).run s = .ok ap s := by
  unfold ap_p_encode; dsimp only
  exact ap_p_encdec_64_backwards_ok_of_matches _ s (legalizePermsAndMode_matches p m)

private theorem total_getCapPermsAndMode (c : Capability) (s : State) :
    ∃ opt, (getCapPermsAndMode c).run s = .ok opt s := by
  unfold getCapPermsAndMode
  cases hm : capIsMalformed c with
  | true => exact ⟨none, by simp⟩
  | false =>
    have hv : ap_p_valid_bits c.ap_p = true := by
      unfold capIsMalformed permsMalformed at hm
      simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hm
      exact hm.2.1
    obtain ⟨pm, hpm⟩ := total_ap_p_decode c.ap_p s hv
    exact ⟨some pm, by simp only [Bool.false_eq_true, ↓reduceIte, esm_bind_ok hpm]; rfl⟩

private theorem total_getArchPermsLegalized (c : Capability) (s : State) :
    ∃ p, (getArchPermsLegalized c).run s = .ok p s := by
  obtain ⟨opt, hopt⟩ := total_getCapPermsAndMode c s
  exact ⟨match opt with | none => null_perms | some (p, _) => p, by
    unfold getArchPermsLegalized getArchPerms
    simp only [bind_assoc]
    rw [esm_bind_ok hopt]
    cases opt <;> rfl⟩

private theorem total_getCapMode (c : Capability) (s : State) :
    ∃ m, (getCapMode c).run s = .ok m s := by
  obtain ⟨opt, hopt⟩ := total_getCapPermsAndMode c s
  exact ⟨match opt with | none => pointer_mode_encdec_backwards 0#1 | some (_, m) => m, by
    unfold getCapMode
    rw [esm_bind_ok hopt]
    cases opt <;> rfl⟩

private theorem total_getCapPermsLegalized_bits (c : Capability) (s : State) :
    ∃ bits, (getCapPermsLegalized c).run s = .ok bits s := by
  unfold getCapPermsLegalized
  cases hm : capIsMalformed c with
  | true => exact ⟨packPerms null_perms zeros zeros, by simp⟩
  | false =>
    obtain ⟨p, hp⟩ := total_getArchPermsLegalized c s
    exact ⟨_, by simp only [Bool.false_eq_true, ↓reduceIte, esm_bind_ok hp]; rfl⟩

private theorem total_setCapPermsAndMode (c : Capability) (pm : ArchPerms × PointerMode)
    (hc : CapCanonical c) (s : State) :
    ∃ c', (setCapPermsAndMode c pm).run s = .ok c' s ∧ CapCanonical c' := by
  rcases pm with ⟨p, mode⟩
  obtain ⟨ap, hap⟩ := ap_p_encode_legalize_ok p mode s
  exact ⟨{ c with ap_p := ap }, by unfold setCapPermsAndMode; rw [esm_bind_ok hap]; rfl, hc⟩

private theorem total_setArchPerms (c : Capability) (perms : ArchPerms)
    (hc : CapCanonical c) (s : State) :
    ∃ c', (setArchPerms c perms).run s = .ok c' s ∧ CapCanonical c' := by
  obtain ⟨m, hm⟩ := total_getCapMode c s
  obtain ⟨c', hc', hcan'⟩ := total_setCapPermsAndMode c (perms, m) hc s
  exact ⟨c', by unfold setArchPerms; rw [esm_bind_ok hm]; exact hc', hcan'⟩

private theorem total_setCapMode (c : Capability) (mode : PointerMode)
    (hc : CapCanonical c) (s : State) :
    ∃ c', (setCapMode c mode).run s = .ok c' s ∧ CapCanonical c' := by
  obtain ⟨p, hp⟩ := total_getArchPermsLegalized c s
  obtain ⟨c', hc', hcan'⟩ := total_setCapPermsAndMode c (p, mode) hc s
  exact ⟨c', by unfold setCapMode; rw [esm_bind_ok hp]; exact hc', hcan'⟩

private theorem total_capIsSubset (c0 c1 : Capability)
    (hc0 : CapCanonical c0) (hc1 : CapCanonical c1) (s : State) :
    ∃ b, (capIsSubset c0 c1).run s = .ok b s := by
  obtain ⟨b0, hb0⟩ := total_getCapBounds c0 hc0 s
  obtain ⟨b1, hb1⟩ := total_getCapBounds c1 hc1 s
  obtain ⟨p0, hp0⟩ := total_getCapPermsAndMode c0 s
  obtain ⟨p1, hp1⟩ := total_getCapPermsAndMode c1 s
  unfold capIsSubset getArchPerms
  simp only [bind_assoc]
  rw [esm_bind_ok hb0, esm_bind_ok hb1]
  cases b0 <;> cases b1 <;> simp only [pure_bind] <;>
    (rw [esm_bind_ok hp0]; cases p0 <;> simp only [pure_bind] <;> rw [esm_bind_ok hp1] <;>
      cases p1 <;> exact ⟨_, rfl⟩)

private theorem total_inCapBoundsNoWrap (c : Capability) (addr : BitVec 64) (sz : Nat)
    (hc : CapCanonical c) (s : State) :
    ∃ b, (inCapBoundsNoWrap c addr sz).run s = .ok b s := by
  obtain ⟨bopt, hb⟩ := total_getCapBounds c hc s
  unfold inCapBoundsNoWrap
  rw [esm_bind_ok hb]
  cases bopt <;> exact ⟨_, rfl⟩

private theorem total_setCapAddrChecked (c : Capability) (addr : BitVec 64) (allow : Bool)
    (hc : CapCanonical c) (s : State) :
    ∃ c', (setCapAddrChecked c addr allow).run s = .ok c' s ∧ CapCanonical c' := by
  have hc_new : CapCanonical { c with address := addr } := hc
  obtain ⟨b0, hb0⟩ := total_getCapBounds c hc s
  obtain ⟨b1, hb1⟩ := total_getCapBounds { c with address := addr } hc_new s
  unfold setCapAddrChecked setCapAddr capBoundsEqual
  simp only [bind_assoc]
  rw [esm_bind_ok hb0, esm_bind_ok hb1]
  cases b0 <;> cases b1 <;> exact ⟨_, rfl, hc⟩

private theorem total_set_next_pcc (c : Capability) {s : State}
    (hp : AllRegsPresent s) (hc : StateCanonical s) (hcv : CapCanonical c) :
    ∃ s', (set_next_pcc c).run s = .ok () s' ∧ AllRegsPresent s' ∧ StateCanonical s' := by
  have ⟨c', hc', hcan'⟩ : ∃ c', (convertInvalidAddrCap c).run s = .ok c' s ∧ CapCanonical c' := by
    obtain ⟨bopt, hb⟩ := total_getCapBounds c hcv s
    have hinf : ∃ inf, (capBoundsInfinite c).run s = .ok inf s := by
      unfold capBoundsInfinite; rw [esm_bind_ok hb]
      cases bopt <;> exact ⟨_, rfl⟩
    obtain ⟨inf, hinf⟩ := hinf
    unfold convertInvalidAddrCap; dsimp only
    simp only [andM, pure_bind, toBool]
    split
    · refine ⟨clearTagIf { c with address := convertInvalidAddrBits c.address }
        (Functions.not (inf || (validAddr c.address ||
          sys_cheri_accurate_tag_clearing && Functions.not (convertInvalidAddrBits c.address != c.address)))), ?_, hcv⟩
      simp only [bind_assoc]
      rw [esm_bind_ok hinf]; simp only [pure_bind]; rfl
    · exact ⟨clearTagIf { c with address := convertInvalidAddrBits c.address }
        (Functions.not (Functions.not (convertInvalidAddrBits c.address != c.address && capIsSealed c))),
        by simp only [pure_bind]; rfl, hcv⟩
  exact ⟨{ s with regs := s.regs.insert .nextPCC c' }, by
    unfold set_next_pcc; rw [esm_bind_ok hc']; rfl,
    hp.insert .nextPCC c', stateCanonical_insert hc .nextPCC c' hcan'⟩

private theorem andM_pure_run (b : Bool) (m : SailM Bool) {s : State} {r : Bool}
    (hm : m.run s = .ok r s) :
    ((pure b : SailM Bool) <&&> m).run s = .ok (b && r) s := by
  cases b
  · rfl
  · unfold andM; simp only [pure_bind, toBool]; exact hm

/-- **Unified Totality Theorem for All 26 Non-Memory CHERI Register Instructions**:
    Under `AllRegsPresent s ∧ StateCanonical s`, every non-memory CHERI register
    instruction terminates with `.ok RETIRE_SUCCESS s'` (never hitting
    `Error.Assertion`, `Error.Exit`, or `internal_error`) and preserves both
    `AllRegsPresent s'` and `StateCanonical s'`. -/
theorem cheri_reg_insts_total (s : State)
    (hp : AllRegsPresent s) (hc : StateCanonical s) :
    (∀ rd rs1, ∃ s', (execute_YTYPER rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YTOPR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YTAGR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YSS rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs2, ∃ s', (execute_YSEALE rd rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YPERMR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YPERMC rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YMV rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs2, ∃ s', (execute_C_YMV rd rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YMODEW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ mode, ∃ s', (execute_YMODESW mode).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YMODER rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YLENR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YHIW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YHIR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YEQ rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 imm, ∃ s', (execute_YBNDSWI rd rs1 imm).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YBNDSW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YBNDSRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YBASER rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1, ∃ s', (execute_YAMASK rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YADDRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 imm, ∃ s', (execute_YADDI rd rs1 imm).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YADD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∀ rd rs1 rs2, ∃ s', (execute_YUNSEALS rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- YTYPER
    intro rd rs1
    obtain ⟨c1, hr1, _⟩ := total_rY_bits rs1 hp hc
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd _ hp hc
    exact ⟨s', by unfold execute_YTYPER; rw [esm_bind_ok hr1, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YTOPR
    intro rd rs1
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨bo, hb⟩ := total_getCapBounds c1 hc1 s
    let top : Nat := match bo with | none => 0 | some (_, t) => t
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd (to_bits (l := Functions.xlen) (if top >b cap_max_addr.toNat then cap_max_addr.toNat else top)) hp hc
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YTOPR; simp only [bind_assoc]
    rw [esm_bind_ok hr1, esm_bind_ok hb]
    cases bo <;> (simp only [pure_bind, top] at hw ⊢; rw [esm_bind_ok hw]; rfl)
  · -- YTAGR
    intro rd rs1
    obtain ⟨c1, hr1, _⟩ := total_rY_bits rs1 hp hc
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd _ hp hc
    exact ⟨s', by unfold execute_YTAGR; rw [esm_bind_ok hr1, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YSS
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨c2, hr2, hc2⟩ := total_rY_bits rs2 hp hc
    obtain ⟨sub, hsub⟩ := total_capIsSubset c2 c1 hc2 hc1 s
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd (zero_extend (m := 64) (bool_bits_forwards ((c1.tag == c2.tag) && sub))) hp hc
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YSS; rw [esm_bind_ok hr1, esm_bind_ok hr2]
    rw [esm_bind_ok (andM_pure_run (c1.tag == c2.tag) (capIsSubset c2 c1) hsub)]
    rw [esm_bind_ok hw]; rfl
  · -- YSEALE
    intro rd rs2
    obtain ⟨c2, hr2, hc2⟩ := total_rY_bits rs2 hp hc
    let out := sealCap (clearTagIf c2 (capIsSealed c2 || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed c2)))
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd out hp hc hc2
    exact ⟨s', by unfold execute_YSEALE; rw [esm_bind_ok hr2]; dsimp only [out] at hw ⊢; rw [esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YPERMR
    intro rd rs1
    obtain ⟨c1, hr1, _⟩ := total_rY_bits rs1 hp hc
    obtain ⟨pm, hpm⟩ := total_getCapPermsLegalized_bits c1 s
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd pm hp hc
    exact ⟨s', by unfold execute_YPERMR; rw [esm_bind_ok hr1, esm_bind_ok hpm, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YPERMC
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨v2, hr2⟩ := total_rX_bits rs2 hp hc
    obtain ⟨oldp, holdp⟩ := total_getCapPermsLegalized_bits c1 s
    let np := unpackPerms (oldp &&& Complement.complement v2)
    obtain ⟨newc, hnewc, hcnew⟩ := total_setArchPerms c1 np.1 hc1 s
    let newc2 : Capability := { newc with g := np.2.1, sd_perms := np.2.2 }
    let ct : Bool := (capIsSealed c1 && ((newc2.ap_p != c1.ap_p) || (newc2.sd_perms != c1.sd_perms))) || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed c1)
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd (clearTagIf newc2 ct) hp hc hcnew
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YPERMC
    rw [esm_bind_ok hr1, esm_bind_ok hr2, esm_bind_ok holdp, esm_bind_ok hnewc]
    simp only [pure_bind]
    exact by rw [esm_bind_ok hw]; rfl
  · -- YMV
    intro rd rs1
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd c1 hp hc hc1
    exact ⟨s', by unfold execute_YMV; rw [esm_bind_ok hr1, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- C_YMV
    intro rd rs2
    obtain ⟨c2, hr2, hc2⟩ := total_rY_bits rs2 hp hc
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd c2 hp hc hc2
    exact ⟨s', by unfold execute_C_YMV execute_YMV; rw [esm_bind_ok hr2, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YMODEW
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨v2, hr2⟩ := total_rX_bits rs2 hp hc
    obtain ⟨p1, hp1⟩ := total_getArchPermsLegalized c1 s
    let cond := capIsSealed c1 || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed c1)
    obtain ⟨cnew, hcnew, hcannew⟩ := total_setCapMode (clearTagIf c1 cond) (pointer_mode_encdec_backwards (Sail.BitVec.extractLsb v2 0 0)) hc1 s
    let out := if (p1.X && Functions.not cond) = true then cnew else clearTagIf c1 cond
    have hcan_out : CapCanonical out := by
      dsimp only [out]; split <;> assumption
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd out hp hc hcan_out
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YMODEW
    rw [esm_bind_ok hr1, esm_bind_ok hr2]
    simp only [pure_bind]
    have hcanX : (canX (clearTagIf c1 cond)).run s = .ok p1.X s := by
      have hpm_eq : (getCapPermsAndMode (clearTagIf c1 cond)).run s = (getCapPermsAndMode c1).run s := by
        unfold getCapPermsAndMode; rfl
      have hgap_eq : (getArchPermsLegalized (clearTagIf c1 cond)).run s = (getArchPermsLegalized c1).run s := by
        obtain ⟨opt, hopt⟩ := total_getCapPermsAndMode c1 s
        have hopt' : (getCapPermsAndMode (clearTagIf c1 cond)).run s = .ok opt s := hpm_eq.trans hopt
        unfold getArchPermsLegalized getArchPerms
        simp only [bind_assoc]
        rw [esm_bind_ok hopt', esm_bind_ok hopt]
      unfold canX
      rw [esm_bind_ok (hgap_eq.trans hp1)]
      rfl
    rw [esm_bind_ok hcanX]
    by_cases hcond : (p1.X && Functions.not cond) = true
    · simp only [out, hcond, ↓reduceIte] at hw
      simp only [show (p1.X && Functions.not (capIsSealed c1 || Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed c1)) = true from hcond, ↓reduceIte]
      rw [esm_bind_ok hcnew, esm_bind_ok hw]; rfl
    · have hcond_f : (p1.X && Functions.not cond) = false := Bool.eq_false_iff.mpr hcond
      simp only [out, hcond_f, Bool.false_eq_true, ↓reduceIte] at hw
      simp only [show (p1.X && Functions.not (capIsSealed c1 || Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed c1)) = false from hcond_f, Bool.false_eq_true, ↓reduceIte]
      rw [esm_bind_ok hw]; rfl
  · -- YMODESW
    intro mode
    obtain ⟨pcc, hpcc_get⟩ := hp.get? .PCC
    have hpcc_r := readReg_eval hpcc_get
    obtain ⟨cm, hcm⟩ := total_getCapMode pcc s
    obtain ⟨pcc', hpcc', hcan'⟩ := total_setCapMode pcc mode (hc .PCC pcc hpcc_get) s
    by_cases hbn : bne cm mode = true
    · obtain ⟨s', hsn, hp', hc'⟩ := total_set_next_pcc pcc' hp hc hcan'
      refine ⟨s', ?_, hp', hc'⟩
      unfold execute_YMODESW
      simp only [bind_assoc]
      rw [esm_bind_ok hpcc_r, esm_bind_ok hcm]
      simp only [hbn, ↓reduceIte, bind_assoc]
      rw [esm_bind_ok hpcc_r, esm_bind_ok hpcc', esm_bind_ok hsn]; rfl
    · refine ⟨s, ?_, hp, hc⟩
      unfold execute_YMODESW
      simp only [bind_assoc]
      rw [esm_bind_ok hpcc_r, esm_bind_ok hcm]
      simp only [hbn, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · -- YMODER
    intro rd rs1
    obtain ⟨c1, hr1, _⟩ := total_rY_bits rs1 hp hc
    obtain ⟨m, hm⟩ := total_getCapMode c1 s
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd _ hp hc
    exact ⟨s', by unfold execute_YMODER; rw [esm_bind_ok hr1, esm_bind_ok hm, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YLENR
    intro rd rs1
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨len, hlen⟩ := total_getCapLength c1 hc1 s
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd (to_bits (l := Functions.xlen) (if len >b cap_max_addr.toNat then cap_max_addr.toNat else len)) hp hc
    exact ⟨s', by unfold execute_YLENR; rw [esm_bind_ok hr1, esm_bind_ok hlen, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YHIW
    intro rd rs1 rs2
    obtain ⟨lo, hr1⟩ := total_rX_bits rs1 hp hc
    obtain ⟨hi, hr2⟩ := total_rX_bits rs2 hp hc
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd (bitsToCap false (hi +++ lo)) hp hc (capCanonical_bitsToCap false _)
    exact ⟨s', by unfold execute_YHIW; rw [esm_bind_ok hr1, esm_bind_ok hr2, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YHIR
    intro rd rs1
    obtain ⟨c1, hr1, _⟩ := total_rY_bits rs1 hp hc
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd _ hp hc
    exact ⟨s', by unfold execute_YHIR; rw [esm_bind_ok hr1, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YEQ
    intro rd rs1 rs2
    obtain ⟨c1, hr1, _⟩ := total_rY_bits rs1 hp hc
    obtain ⟨c2, hr2, _⟩ := total_rY_bits rs2 hp hc
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd _ hp hc
    exact ⟨s', by unfold execute_YEQ; rw [esm_bind_ok hr1, esm_bind_ok hr2, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YBNDSWI
    intro rd rs1 imm
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    have himm := (encdec_ybndsw_imm_forwards_exact imm s).1
    let len : CapLenBits := zero_extend (m := 65) (ybndswImmVal imm)
    obtain ⟨ib, hib⟩ := total_inCapBoundsNoWrap c1 c1.address len.toNat hc1 s
    have hle : c1.address.toNat ≤ (zero_extend (m := 65) c1.address + len).toNat := by
      have := (encdec_ybndsw_imm_forwards_exact imm s).2.2
      simp only [len, zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth]
      have ha := c1.address.isLt; omega
    let res := setCapBounds c1 c1.address (zero_extend (m := 65) c1.address + len)
    let cond := Functions.not ib || (Functions.not res.1 || (capBoundsCheckMalformed res.2 || capIsSealed res.2))
    have hcan_new : CapCanonical (clearTagIf res.2 cond) := capCanonical_setCapBounds c1 _ _ hle
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd (clearTagIf res.2 cond) hp hc hcan_new
    exact ⟨s', by unfold execute_YBNDSWI; rw [esm_bind_ok hr1]; simp only [bind_assoc]; rw [esm_bind_ok himm]; simp only [pure_bind, BitVec.toNatInt]; dsimp only [Int.toNat]; simp only [len] at hib; rw [esm_bind_ok hib]; simp only [res, cond, len] at hw ⊢; rw [esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YBNDSW
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨v2, hr2⟩ := total_rX_bits rs2 hp hc
    obtain ⟨ib, hib⟩ := total_inCapBoundsNoWrap c1 c1.address v2.toNat hc1 s
    have hle : c1.address.toNat ≤ (zero_extend (m := 65) c1.address + zero_extend (m := 65) v2).toNat := by
      simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth]
      have ha := c1.address.isLt; have hb := v2.isLt; omega
    let res := setCapBounds c1 c1.address (zero_extend (m := 65) c1.address + zero_extend (m := 65) v2)
    let cond := Functions.not (ib && res.1) || (capBoundsCheckMalformed res.2 || capIsSealed res.2)
    have hcan_new : CapCanonical (clearTagIf res.2 cond) := capCanonical_setCapBounds c1 _ _ hle
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd (clearTagIf res.2 cond) hp hc hcan_new
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YBNDSW
    rw [esm_bind_ok hr1, esm_bind_ok hr2]
    have ha : ((2 ^i Functions.xlen) ≤b Functions.cap_max_len) = true := by decide
    simp only [ha, sail_assert, PreSail.sail_assert, ↓reduceIte, pure_bind, BitVec.toNatInt]
    dsimp only [Int.toNat]
    rw [esm_bind_ok hib]; simp only [res, cond] at hw ⊢; rw [esm_bind_ok hw]; rfl
  · -- YBNDSRW
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨v2, hr2⟩ := total_rX_bits rs2 hp hc
    obtain ⟨ib, hib⟩ := total_inCapBoundsNoWrap c1 c1.address v2.toNat hc1 s
    have hle : c1.address.toNat ≤ (zero_extend (m := 65) c1.address + zero_extend (m := 65) v2).toNat := by
      simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth]
      have ha := c1.address.isLt; have hb := v2.isLt; omega
    let res := setCapBounds c1 c1.address (zero_extend (m := 65) c1.address + zero_extend (m := 65) v2)
    let cond := Functions.not ib || (capBoundsCheckMalformed res.2 || capIsSealed res.2)
    have hcan_new : CapCanonical (clearTagIf res.2 cond) := capCanonical_setCapBounds c1 _ _ hle
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd (clearTagIf res.2 cond) hp hc hcan_new
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YBNDSRW
    rw [esm_bind_ok hr1, esm_bind_ok hr2]
    have ha : ((2 ^i Functions.xlen) ≤b Functions.cap_max_len) = true := by decide
    simp only [ha, sail_assert, PreSail.sail_assert, ↓reduceIte, pure_bind, BitVec.toNatInt]
    dsimp only [Int.toNat]
    rw [esm_bind_ok hib]; simp only [res, cond] at hw ⊢; rw [esm_bind_ok hw]; rfl
  · -- YBLD
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨c2, hr2, hc2⟩ := total_rY_bits rs2 hp hc
    obtain ⟨sub, hsub⟩ := total_capIsSubset c2 c1 hc2 hc1 s
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd { c2 with tag := (c1.tag && (Functions.not (capIsSealed c1) && sub)) } hp hc hc2
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YBLD; rw [esm_bind_ok hr1, esm_bind_ok hr2]
    rw [esm_bind_ok (andM_pure_run c1.tag _ (andM_pure_run (Functions.not (capIsSealed c1)) (capIsSubset c2 c1) hsub))]
    rw [esm_bind_ok hw]; rfl
  · -- YBASER
    intro rd rs1
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨bo, hb⟩ := total_getCapBoundsBits c1 hc1 s
    let base : BitVec 64 := match bo with | none => zeros | some (b, _) => b
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd base hp hc
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YBASER; simp only [bind_assoc]
    rw [esm_bind_ok hr1, esm_bind_ok hb]
    cases bo <;> (simp only [pure_bind, base] at hw ⊢; rw [esm_bind_ok hw]; rfl)
  · -- YAMASK
    intro rd rs1
    obtain ⟨len, hr1⟩ := total_rX_bits rs1 hp hc
    obtain ⟨_, hmask, _, _⟩ := getRepresentableAlignmentMask_spec len s
    obtain ⟨s', hw, hp', hc'⟩ := total_wX_bits rd _ hp hc
    exact ⟨s', by unfold execute_YAMASK; rw [esm_bind_ok hr1, esm_bind_ok hmask, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YADDRW
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨v2, hr2⟩ := total_rX_bits rs2 hp hc
    obtain ⟨cn, hcn, hcan_n⟩ := total_setCapAddrChecked c1 v2 false hc1 s
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd cn hp hc hcan_n
    exact ⟨s', by unfold execute_YADDRW; rw [esm_bind_ok hr1, esm_bind_ok hr2, esm_bind_ok hcn, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YADDI
    intro rd rs1 imm
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨cn, hcn, hcan_n⟩ := total_setCapAddrChecked c1 (c1.address + sign_extend (m := 64) imm) false hc1 s
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd cn hp hc hcan_n
    exact ⟨s', by unfold execute_YADDI incCapAddrChecked; rw [esm_bind_ok hr1, esm_bind_ok hcn, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YADD
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨v2, hr2⟩ := total_rX_bits rs2 hp hc
    obtain ⟨cn, hcn, hcan_n⟩ := total_setCapAddrChecked c1 (c1.address + v2) false hc1 s
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd cn hp hc hcan_n
    exact ⟨s', by unfold execute_YADD incCapAddrChecked; rw [esm_bind_ok hr1, esm_bind_ok hr2, esm_bind_ok hcn, esm_bind_ok hw]; rfl, hp', hc'⟩
  · -- YUNSEALS
    intro rd rs1 rs2
    obtain ⟨c1, hr1, hc1⟩ := total_rY_bits rs1 hp hc
    obtain ⟨c2, hr2, hc2⟩ := total_rY_bits rs2 hp hc
    obtain ⟨sub, hsub⟩ := total_capIsSubset { c2 with sealed := false } c1 hc2 hc1 s
    let tag := c1.tag && (c2.tag && (Functions.not (capIsSealed c1) && (capIsSealed c2 && sub)))
    obtain ⟨s', hw, hp', hc'⟩ := total_wY_bits rd { c2 with sealed := false, tag := tag } hp hc hc2
    refine ⟨s', ?_, hp', hc'⟩
    unfold execute_YUNSEALS; rw [esm_bind_ok hr1, esm_bind_ok hr2]
    rw [esm_bind_ok (andM_pure_run c1.tag _ (andM_pure_run c2.tag _ (andM_pure_run (Functions.not (capIsSealed c1)) _ (andM_pure_run (capIsSealed c2) (capIsSubset { c2 with sealed := false } c1) hsub))))]
    rw [esm_bind_ok hw]; rfl

end CheriProofs
