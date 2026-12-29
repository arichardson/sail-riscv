/-
  Tests.TestBoundsAndArithExact
  =============================
  Concrete witnesses for `CheriProofs.BoundsAndArithExact`:
  1. `ybndswi_imm_decoding_witnesses`: `0 ↦ 4096`, `16 ↦ 16`, `0x100 ↦ 256`,
     and `0x1ff ↦ 4080` through `encdec_ybndsw_imm_forwards`.
  2. `ybndsw_exact_vs_rounded_bounds_witness`: exact power-of-two bounds preserve
     tag and decode to `(base, base + len)` exactly; non-representable `YBNDSW`
     clears the tag, while `YBNDSRW` keeps the tag with enclosing bounds.
  3. `yadd_yaddi_representable_and_oob_witness`: representable `YADDI` preserves
     tag at the exact target address; huge unrepresentable `YADD` clears tag.
  4. `zba_y_shift_add_witness`: `RISCV_YSH3ADD` shifts by 3 and `RISCV_YSH2ADDUW`
     zero-extends the low 32 bits before shifting by 2.
  5. `yss_true_implies_capLeq_witness`: a narrower sub-capability produces `1#64`
     and satisfies `capLeq`.
-/

import CheriProofs.BoundsAndArithExact
import CheriProofs.ResetBaseCase
import TestCommon

namespace CheriProofs.Tests

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open ExecutionResult

private def mkTestCap (addr : BitVec 64) (len : BitVec 64) : Capability :=
  (setCapBounds root_cap addr (zero_extend (m := 65) addr + zero_extend (m := 65) len)).2

private def mkState2 (c1 : Capability) (x2 : BitVec 64) : State :=
  setReg (setReg default .x1 c1) .x2 { null_cap with address := x2 }

private theorem rY_x1_eval (c1 : Capability) (x2 : BitVec 64) :
    (rY_bits (.Regidx 1#5)).run (mkState2 c1 x2) = .ok c1 (mkState2 c1 x2) := by
  unfold rY_bits rY rX_full
  exact readReg_eval (by
    unfold mkState2; rw [setReg_get?_ne _ _ (by decide)]; exact setReg_get?_eq _ _ _)

private theorem rX_x2_eval (c1 : Capability) (x2 : BitVec 64) :
    (rX_bits (.Regidx 2#5)).run (mkState2 c1 x2) = .ok x2 (mkState2 c1 x2) := by
  unfold rX_bits rX rX_full
  change (readReg Register.x2 >>= fun v => pure v.address).run (mkState2 c1 x2) = _
  rw [esm_bind_ok (readReg_eval (by unfold mkState2; exact setReg_get?_eq _ _ _))]
  rfl

private theorem capBounds_of_mk (c : Capability) (b t : Nat)
    (h : (getCapBounds c).run default = .ok (some (b, t)) default) :
    capBounds c = some (b, t) := by
  unfold capBounds; rw [h]

private theorem root_cap_meta_valid :
    capReservedValid root_cap = true ∧ permsMalformed root_cap = false := by
  have hm := capIsMalformed_root_cap_with_addr 0#64
  unfold capIsMalformed at hm
  simp only [Functions.not, Bool.or_eq_false_iff, Bool.not_eq_false'] at hm
  exact ⟨hm.1, hm.2.1⟩

private theorem capIsMalformed_setCapBounds_root (addr len : BitVec 64)
    (hbo : boundsMalformed (setCapBounds { root_cap with address := addr } addr
      (zero_extend (m := 65) addr + zero_extend (m := 65) len)).2 = false) :
    capIsMalformed (setCapBounds { root_cap with address := addr } addr
      (zero_extend (m := 65) addr + zero_extend (m := 65) len)).2 = false := by
  obtain ⟨hrv, hpm⟩ := root_cap_meta_valid
  unfold capIsMalformed
  have hrv' : capReservedValid (setCapBounds { root_cap with address := addr } addr
      (zero_extend (m := 65) addr + zero_extend (m := 65) len)).2 = true := by
    unfold setCapBounds; exact hrv
  have hpm' : permsMalformed (setCapBounds { root_cap with address := addr } addr
      (zero_extend (m := 65) addr + zero_extend (m := 65) len)).2 = false := by
    unfold setCapBounds; exact hpm
  simp [Functions.not, hrv', hpm', hbo]

private theorem capIsMalformed_mkTestCap (addr len : BitVec 64)
    (hbo : boundsMalformed (mkTestCap addr len) = false) :
    capIsMalformed (mkTestCap addr len) = false := by
  obtain ⟨hrv, hpm⟩ := root_cap_meta_valid
  unfold capIsMalformed
  have hrv' : capReservedValid (mkTestCap addr len) = true := by
    unfold mkTestCap setCapBounds; exact hrv
  have hpm' : permsMalformed (mkTestCap addr len) = false := by
    unfold mkTestCap setCapBounds; exact hpm
  simp [Functions.not, hrv', hpm', hbo]

private theorem capBoundsCheckMalformed_false_of_nm {c : Capability} (hm : capIsMalformed c = false) :
    capBoundsCheckMalformed c = false := by
  unfold capBoundsCheckMalformed
  split
  · unfold capIsMalformed at hm
    simp only [Functions.not, Bool.or_eq_false_iff, Bool.not_eq_false'] at hm
    exact hm.2.2
  · exact hm

private theorem clearTagIf_false (c : Capability) : clearTagIf c false = c := by
  unfold clearTagIf; simp [Functions.not]

private theorem capPackedPerms_mkTestCap (addr len : BitVec 64)
    (hbo : boundsMalformed (mkTestCap addr len) = false) :
    capPackedPerms (mkTestCap addr len) = capPackedPerms root_cap := by
  unfold capPackedPerms getArchPerms getCapPermsAndMode
  have hap : (mkTestCap addr len).ap_p = root_cap.ap_p := by unfold mkTestCap setCapBounds; rfl
  have hg : (mkTestCap addr len).g = root_cap.g := by unfold mkTestCap setCapBounds; rfl
  have hsd : (mkTestCap addr len).sd_perms = root_cap.sd_perms := by unfold mkTestCap setCapBounds; rfl
  have hm1 := capIsMalformed_mkTestCap addr len hbo
  have hm2 : capIsMalformed root_cap = false := capIsMalformed_root_cap_with_addr 0#64
  simp only [hm1, hm2, hap, hg, hsd, Bool.false_eq_true, ↓reduceIte]

/-- Witness 1: `encdec_ybndsw_imm_forwards` decodes key boundary values accurately. -/
theorem ybndswi_imm_decoding_witnesses (s : State) :
    (encdec_ybndsw_imm_forwards 0#9).run s = .ok 4096#13 s ∧
    (encdec_ybndsw_imm_forwards 16#9).run s = .ok 16#13 s ∧
    (encdec_ybndsw_imm_forwards 0x100#9).run s = .ok 256#13 s ∧
    (encdec_ybndsw_imm_forwards 0x1ff#9).run s = .ok 4080#13 s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [show ybndswImmVal 0#9 = 4096#13 by decide] using (encdec_ybndsw_imm_forwards_exact 0#9 s).1
  · simpa [show ybndswImmVal 16#9 = 16#13 by decide] using (encdec_ybndsw_imm_forwards_exact 16#9 s).1
  · simpa [show ybndswImmVal 0x100#9 = 256#13 by decide] using (encdec_ybndsw_imm_forwards_exact 0x100#9 s).1
  · simpa [show ybndswImmVal 0x1ff#9 = 4080#13 by decide] using (encdec_ybndsw_imm_forwards_exact 0x1ff#9 s).1

/-- Witness 2: Exact power-of-two `YBNDSW` keeps its tag and exact decoded bounds,
    whereas non-representable length `0x10001` clears the tag under `YBNDSW` but
    retains the tag with enclosing bounds under `YBNDSRW`. -/
theorem ybndsw_exact_vs_rounded_bounds_witness :
    let base : BitVec 64 := 0x80000000#64
    let exactLen : BitVec 64 := 0x1000#64
    let roughLen : BitVec 64 := 0x10001#64
    let cRoot : Capability := { root_cap with address := base }
    let outExact := (setCapBounds cRoot base (zero_extend (m := 65) base + zero_extend (m := 65) exactLen)).2
    let roughRes := setCapBounds cRoot base (zero_extend (m := 65) base + zero_extend (m := 65) roughLen)
    let outRoughExact := clearTagIf roughRes.2
      (!(true && roughRes.1) || (capBoundsCheckMalformed roughRes.2 || roughRes.2.sealed))
    let outRoughRound := clearTagIf roughRes.2
      (!true || (capBoundsCheckMalformed roughRes.2 || roughRes.2.sealed))
    outExact.tag = true ∧
    capBounds outExact = some (0x80000000, 0x80001000) ∧
    outRoughExact.tag = false ∧
    outRoughRound.tag = true ∧
    (∃ b t, capBounds outRoughRound = some (b, t) ∧ b ≤ 0x80000000 ∧ 0x80010001 ≤ t) := by
  intro base exactLen roughLen cRoot outExact roughRes outRoughExact outRoughRound
  have h1 : capBounds outExact = some (0x80000000, 0x80001000) := by
    apply capBounds_of_mk
    unfold outExact cRoot base exactLen setCapBounds getCapBounds getCapBoundsBits
      capBoundsCheckMalformed boundsMalformed
      Functions.cap_max_E Functions.cap_mantissa_width Functions.cap_len_width zeros
    rfl
  have hnm_rough : capIsMalformed roughRes.2 = false :=
    capIsMalformed_setCapBounds_root base roughLen (by decide)
  have hbm_rough : capBoundsCheckMalformed roughRes.2 = false :=
    capBoundsCheckMalformed_false_of_nm hnm_rough
  have h2 : ∃ b t, capBounds outRoughRound = some (b, t) ∧ b ≤ 0x80000000 ∧ 0x80010001 ≤ t := by
    have hle : base.toNat ≤ (zero_extend (m := 65) base + zero_extend (m := 65) roughLen).toNat := by decide
    obtain ⟨b, t, hb, hble, htle⟩ :=
      setCapBounds_contains_requested_range cRoot base
        (zero_extend (m := 65) base + zero_extend (m := 65) roughLen) hle hnm_rough
    exact ⟨b, t, hb, hble, by simpa [show (zero_extend (m := 65) base + zero_extend (m := 65) roughLen).toNat = 0x80010001 by decide] using htle⟩
  have htag_exact : outExact.tag = true := by unfold outExact setCapBounds; rfl
  have htag_re : outRoughExact.tag = false := by
    unfold outRoughExact clearTagIf
    have hf : roughRes.1 = false := by decide
    simp [Functions.not, hf]
  have htag_rr : outRoughRound.tag = true := by
    unfold outRoughRound clearTagIf
    have ht : roughRes.2.tag = true := by unfold roughRes cRoot setCapBounds; rfl
    have hs : roughRes.2.sealed = false := by unfold roughRes cRoot setCapBounds; rfl
    simp [Functions.not, ht, hbm_rough, hs]
  exact ⟨htag_exact, h1, htag_re, htag_rr, h2⟩

/-- Witness 3: Representable `YADDI` preserves tag at `base + 16`, while an
    out-of-representability `YADD` offset clears the tag. -/
theorem yadd_yaddi_representable_and_oob_witness :
    let cSmall := mkTestCap 0x80000000#64 0x100#64
    let sRep := mkState2 cSmall 0#64
    let sOob := mkState2 cSmall 0x100000000#64
    (∃ s' c', (execute_YADDI (.Regidx 3#5) (.Regidx 1#5) 16#12).run sRep = .ok RETIRE_SUCCESS s' ∧
      s'.regs.get? .x3 = some c' ∧ c'.address = 0x80000010#64 ∧ c'.tag = true) ∧
    (∃ s' c', (execute_YADD (.Regidx 3#5) (.Regidx 1#5) (.Regidx 2#5)).run sOob = .ok RETIRE_SUCCESS s' ∧
      s'.regs.get? .x3 = some c' ∧ c'.address = 0x180000000#64 ∧ c'.tag = false) := by
  intro cSmall sRep sOob
  have hnm_s : capIsMalformed cSmall = false := capIsMalformed_mkTestCap _ _ (by decide)
  have hbm_s : capBoundsCheckMalformed cSmall = false := capBoundsCheckMalformed_false_of_nm hnm_s
  have hb_s : capBounds cSmall = some (0x80000000, 0x80000100) := by
    apply capBounds_of_mk
    unfold cSmall mkTestCap setCapBounds getCapBounds getCapBoundsBits
      capBoundsCheckMalformed boundsMalformed
      Functions.cap_max_E Functions.cap_mantissa_width Functions.cap_len_width zeros
    rfl
  have hb_rep : capBounds { cSmall with address := 0x80000010#64 } = some (0x80000000, 0x80000100) := by
    apply capBounds_of_mk
    unfold cSmall mkTestCap setCapBounds getCapBounds getCapBoundsBits
      capBoundsCheckMalformed boundsMalformed
      Functions.cap_max_E Functions.cap_mantissa_width Functions.cap_len_width zeros
    rfl
  have hb_oob : capBounds { cSmall with address := 0x180000000#64 } = some (0x180000000, 0x180000100) := by
    apply capBounds_of_mk
    unfold cSmall mkTestCap setCapBounds getCapBounds getCapBoundsBits
      capBoundsCheckMalformed boundsMalformed
      Functions.cap_max_E Functions.cap_mantissa_width Functions.cap_len_width zeros
    rfl
  have hrep_ok : (capBoundsEqual cSmall { cSmall with address := 0x80000010#64 }).run sRep = .ok true sRep := by
    unfold capBoundsEqual
    rw [esm_bind_ok (getCapBounds_run_of_capBounds hb_s sRep),
        esm_bind_ok (getCapBounds_run_of_capBounds hb_rep sRep)]
    rfl
  have hoob_no : (capBoundsEqual cSmall { cSmall with address := 0x180000000#64 }).run sOob = .ok false sOob := by
    unfold capBoundsEqual
    rw [esm_bind_ok (getCapBounds_run_of_capBounds hb_s sOob),
        esm_bind_ok (getCapBounds_run_of_capBounds hb_oob sOob)]
    rfl
  constructor
  · have hset : (incCapAddrChecked cSmall (sign_extend (m := 64) 16#12)).run sRep =
        .ok { cSmall with address := 0x80000010#64 } sRep := by
      unfold incCapAddrChecked setCapAddrChecked setCapAddr
      have ht : cSmall.address + sign_extend (m := 64) 16#12 = 0x80000010#64 := by decide
      rw [ht, esm_bind_ok (by rw [esm_bind_ok hrep_ok]; rfl)]
      dsimp only
      have hs : capIsSealed cSmall = false := by unfold capIsSealed cSmall mkTestCap setCapBounds; rfl
      simp [Functions.not, hs, hbm_s, clearTagIf_false]
    refine ⟨setReg sRep .x3 { cSmall with address := 0x80000010#64 },
            { cSmall with address := 0x80000010#64 }, ?_, setReg_get?_eq _ _ _, rfl,
            by unfold cSmall mkTestCap setCapBounds; rfl⟩
    unfold execute_YADDI
    rw [esm_bind_ok (rY_x1_eval cSmall 0#64), esm_bind_ok hset]
    rfl
  · have hset : (incCapAddrChecked cSmall 0x100000000#64).run sOob =
        .ok { cSmall with address := 0x180000000#64, tag := false } sOob := by
      unfold incCapAddrChecked setCapAddrChecked setCapAddr
      have ht : cSmall.address + 0x100000000#64 = 0x180000000#64 := by decide
      rw [ht, esm_bind_ok (by rw [esm_bind_ok hoob_no]; rfl)]
      dsimp only; rfl
    refine ⟨setReg sOob .x3 { cSmall with address := 0x180000000#64, tag := false },
            { cSmall with address := 0x180000000#64, tag := false }, ?_, setReg_get?_eq _ _ _, rfl, rfl⟩
    unfold execute_YADD
    rw [esm_bind_ok (rY_x1_eval cSmall 0x100000000#64), esm_bind_ok (rX_x2_eval cSmall 0x100000000#64),
        esm_bind_ok hset]
    rfl

/-- Witness 4: `RISCV_YSH3ADD` adds `rs1 << 3`, and `RISCV_YSH2ADDUW` zero-extends
    the low 32 bits (discarding upper-32-bit garbage) before shifting left by 2. -/
theorem zba_y_shift_add_witness :
    let cRoot : Capability := { root_cap with address := 0x80000000#64 }
    let s := setReg (setReg default .x1 { null_cap with address := 0xdeadbeef00000004#64 }) .x2 cRoot
    (∃ s' c', (execute_ZBA_Y_RTYPE (.Regidx 2#5) (.Regidx 1#5) (.Regidx 3#5) .RISCV_YSH3ADD).run s =
        .ok RETIRE_SUCCESS s' ∧
      s'.regs.get? .x3 = some c' ∧ c'.address = (0x80000000#64 + shiftl 0xdeadbeef00000004#64 3)) ∧
    (∃ s' c', (execute_ZBA_Y_RTYPEUW (.Regidx 2#5) (.Regidx 1#5) (.Regidx 3#5) .RISCV_YSH2ADDUW).run s =
        .ok RETIRE_SUCCESS s' ∧
      s'.regs.get? .x3 = some c' ∧ c'.address = 0x80000010#64) := by
  intro cRoot s
  have hbm_r : capBoundsCheckMalformed cRoot = false :=
    capBoundsCheckMalformed_false_of_nm (capIsMalformed_root_cap_with_addr 0x80000000#64)
  have hx1 : (rX_bits (.Regidx 1#5)).run s = .ok 0xdeadbeef00000004#64 s := by
    unfold rX_bits rX rX_full
    change (readReg Register.x1 >>= fun v => pure v.address).run s = _
    rw [esm_bind_ok (readReg_eval (by unfold s; rw [setReg_get?_ne _ _ (by decide)]; exact setReg_get?_eq _ _ _))]
    rfl
  have hy2 : (rY_bits (.Regidx 2#5)).run s = .ok cRoot s := by
    unfold rY_bits rY rX_full
    exact readReg_eval (setReg_get?_eq _ _ _)
  have hrep : ∀ a : BitVec 64,
      (capBoundsEqual cRoot { cRoot with address := a }).run s = .ok true s := by
    intro a
    have hcb1 : capBounds cRoot = some (0, 2 ^ 64) := by
      apply capBounds_of_mk
      unfold getCapBounds getCapBoundsBits cRoot root_cap null_cap
        capBoundsCheckMalformed boundsMalformed
        Functions.cap_max_E Functions.cap_mantissa_width Functions.cap_len_width zeros
      rfl
    have hcb2 : capBounds { cRoot with address := a } = some (0, 2 ^ 64) := by
      have hcan : CapCanonical cRoot := by
        unfold CapCanonical cRoot root_cap null_cap; decide
      exact (capBounds_with_address_of_infinite cRoot a
        (capIsMalformed_root_cap_with_addr 0x80000000#64) hcan
        ⟨2 ^ 64, hcb1, Nat.le_refl _⟩).trans hcb1
    unfold capBoundsEqual
    rw [esm_bind_ok (getCapBounds_run_of_capBounds hcb1 s),
        esm_bind_ok (getCapBounds_run_of_capBounds hcb2 s)]
    rfl
  have hset_root : ∀ delta : BitVec 64,
      (incCapAddrChecked cRoot delta).run s = .ok { cRoot with address := cRoot.address + delta } s := by
    intro delta
    unfold incCapAddrChecked setCapAddrChecked setCapAddr
    rw [esm_bind_ok (by rw [esm_bind_ok (hrep (cRoot.address + delta))]; rfl)]
    dsimp only
    have hs : capIsSealed cRoot = false := rfl
    simp [Functions.not, hs, hbm_r, clearTagIf_false]
  constructor
  · let tgt := 0x80000000#64 + shiftl 0xdeadbeef00000004#64 3
    refine ⟨setReg s .x3 { cRoot with address := tgt }, { cRoot with address := tgt },
            ?_, setReg_get?_eq _ _ _, rfl⟩
    unfold execute_ZBA_Y_RTYPE
    rw [esm_bind_ok hx1, esm_bind_ok hy2, esm_bind_ok (hset_root _)]; rfl
  · have ht : cRoot.address + shiftl (zero_extend (m := 64) (Sail.BitVec.extractLsb 0xdeadbeef00000004#64 31 0)) 2 =
        0x80000010#64 := by decide
    refine ⟨setReg s .x3 { cRoot with address := 0x80000010#64 }, { cRoot with address := 0x80000010#64 },
            ?_, setReg_get?_eq _ _ _, rfl⟩
    unfold execute_ZBA_Y_RTYPEUW
    rw [esm_bind_ok hx1, esm_bind_ok hy2, esm_bind_ok (hset_root _), ht]; rfl

/-- Witness 5: `execute_YSS` writes `1#64` on a valid sub-capability and implies
    `Authority.capLeq`. -/
theorem yss_true_implies_capLeq_witness :
    let cBig := mkTestCap 0x80000000#64 0x1000#64
    let cSub := mkTestCap 0x80000100#64 0x100#64
    let s := setReg (setReg default .x1 cBig) .x2 cSub
    (∃ s', (execute_YSS (.Regidx 3#5) (.Regidx 1#5) (.Regidx 2#5)).run s = .ok RETIRE_SUCCESS s' ∧
      s'.regs.get? .x3 = some { null_cap with address := 1#64 } ∧
      capLeq cSub cBig) := by
  intro cBig cSub s
  have hnm_big : capIsMalformed cBig = false := capIsMalformed_mkTestCap _ _ (by decide)
  have hnm_sub : capIsMalformed cSub = false := capIsMalformed_mkTestCap _ _ (by decide)
  have hy1 : (rY_bits (.Regidx 1#5)).run s = .ok cBig s := by
    unfold rY_bits rY rX_full
    exact readReg_eval (by unfold s; rw [setReg_get?_ne _ _ (by decide)]; exact setReg_get?_eq _ _ _)
  have hy2 : (rY_bits (.Regidx 2#5)).run s = .ok cSub s := by
    unfold rY_bits rY rX_full
    exact readReg_eval (setReg_get?_eq _ _ _)
  have hb_big : capBounds cBig = some (0x80000000, 0x80001000) := by
    apply capBounds_of_mk
    unfold cBig mkTestCap setCapBounds getCapBounds getCapBoundsBits
      capBoundsCheckMalformed boundsMalformed
      Functions.cap_max_E Functions.cap_mantissa_width Functions.cap_len_width zeros
    rfl
  have hb_sub : capBounds cSub = some (0x80000100, 0x80000200) := by
    apply capBounds_of_mk
    unfold cSub mkTestCap setCapBounds getCapBounds getCapBoundsBits
      capBoundsCheckMalformed boundsMalformed
      Functions.cap_max_E Functions.cap_mantissa_width Functions.cap_len_width zeros
    rfl
  have hp_eq : capPackedPerms cSub = capPackedPerms cBig :=
    (capPackedPerms_mkTestCap _ _ (by decide)).trans (capPackedPerms_mkTestCap _ _ (by decide)).symm
  have hp_some : ∃ p, capPackedPerms cBig = some p := by
    obtain ⟨ap, hap, _⟩ := capPackedPerms_some_of_wf (c := cBig) (fun _ => hnm_big) (by unfold cBig mkTestCap setCapBounds; rfl)
    exact ⟨_, hap⟩
  obtain ⟨p, hp⟩ := hp_some
  have hg_le : cSub.g.toNat ≤ cBig.g.toNat := by
    have h1 : cSub.g = root_cap.g := by unfold cSub mkTestCap setCapBounds; rfl
    have h2 : cBig.g = root_cap.g := by unfold cBig mkTestCap setCapBounds; rfl
    rw [h1, h2]; exact Nat.le_refl _
  have hsub : (capIsSubset cSub cBig).run s = .ok true s := by
    apply (capIsSubset_true_iff cSub cBig s).mpr
    exact ⟨hnm_sub, hnm_big,
           ⟨0x80000100, 0x80000200, 0x80000000, 0x80001000, hb_sub, hb_big, by omega, by omega⟩,
           ⟨p, p, hp_eq.trans hp, hp, permsLeq_refl p⟩,
           hg_le⟩
  have hw : (wX_bits (.Regidx 3#5) 1#64).run s = .ok () (setReg s .x3 { null_cap with address := 1#64 }) := rfl
  obtain ⟨hexec, _, _, hleq⟩ := execute_YSS_true_implies_capLeq (.Regidx 3#5) (.Regidx 1#5) (.Regidx 2#5)
    s _ cBig cSub true hy1 hy2 hsub (by decide) hw
    (by unfold cBig mkTestCap setCapBounds; rfl) (by unfold cBig mkTestCap setCapBounds; rfl)
  exact ⟨_, hexec, setReg_get?_eq _ _ _, hleq⟩

end CheriProofs.Tests
