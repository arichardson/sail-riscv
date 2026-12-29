/-
  CheriProofs.BoundsAndArithExact
  ===============================
  Exact functional specifications for CHERI bounds-setting, address arithmetic,
  and subset-testing instructions, building on `RvyGatingAndExactSpecs`,
  `Compression`, and `CapOps`:

  1. **`YBNDSWI`, `YBNDSW`, and `YBNDSRW` decoded bounds**:
     - `encdec_ybndsw_imm_forwards_exact`: totality, exact 4-range formula, and
       `1 ≤ v.toNat ≤ 4096` for `encdec_ybndsw_imm_forwards`.
     - `execute_YBNDSWI_spec`: exact tag-preservation iff matching `YBNDSW`.
     - `execute_YBNDSW_exact_bounds` & `execute_YBNDSWI_exact_bounds`: whenever
       `outCap.tag = true`, `outCap` is non-malformed and its decoded bounds
       equal `(rs1_cap.address.toNat, rs1_cap.address.toNat + len.toNat)` exactly.
     - `execute_YBNDSRW_enclosing_bounds`: whenever `outCap.tag = true` (with
       `CapCanonical rs1_cap` and `capWellFormed rs1_cap`), `outCap`'s decoded
       bounds enclose `[rs1_cap.address.toNat, rs1_cap.address.toNat + len.toNat]`
       and stay within `rs1_cap`'s bounds.

  2. **Exact capability address arithmetic**:
     - `setCapAddrChecked_exact_spec`: exact output address and tag-clearing iff
       for `setCapAddrChecked`.
     - `execute_YADDRW_spec`, `execute_YADDI_spec`, `execute_YADD_spec`: exact
       address computation and tag-preservation iff.
     - `execute_ZBA_Y_RTYPE_spec` (`YSH1ADD`..`YSH4ADD`) &
       `execute_ZBA_Y_RTYPEUW_spec` (`YSH1ADDUW`..`YSH4ADDUW`): exact shift
       amounts `1..4` and 32-bit zero-extension for `UW`.
     - `execute_AUIPC_capmode_spec`: exact PC-relative `setCapAddr` on `PCC`
       with `PC + sign_extend (imm +++ 0x000#12)`.

  3. **Exact `YSS` (`capIsSubset`) semantics & `Authority.capLeq` connection**:
     - `capIsSubset_iff`: exact `↔` characterization of `capIsSubset c0 c1` in
       terms of `capIsMalformed`, decoded bounds containment, packed permission
       subset, `g` ordering, and `capReservedValid`.
     - `execute_YSS_true_implies_capLeq`: whenever `rs1_cap.tag = true`,
       `rs1_cap.sealed = false`, and `execute_YSS rd rs1 rs2` writes `1#64`,
       `rs2_cap.tag = true`, `capWellFormed rs2_cap`, and `capLeq rs2_cap rs1_cap`.
-/

import CheriProofs.RvyGatingAndExactSpecs

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open ExecutionResult

private theorem capMalformed_false_parts {c : Capability} (hm : capIsMalformed c = false) :
    boundsMalformed c = false ∧ permsMalformed c = false ∧ capReservedValid c = true := by
  unfold capIsMalformed at hm
  simp only [Functions.not, Bool.or_eq_false_iff, Bool.not_eq_false'] at hm
  exact ⟨hm.2.2, hm.2.1, hm.1⟩

/-! ### 1. `YBNDSWI`, `YBNDSW`, and `YBNDSRW` Exact & Enclosing Decoded Bounds -/

/-- Exact value specification for the 9-bit `YBNDSWI` immediate encoding
    (`1..255`, `256..504` step 8, `512..4080` step 16, and `0 ↦ 4096`). -/
def ybndswImmVal (uimm9 : BitVec 9) : BitVec 13 :=
  if uimm9 == 0b000000000#9 then
    0b1000000000000#13
  else if (Sail.BitVec.extractLsb uimm9 7 0 != 0x00#8) &&
          (Sail.BitVec.extractLsb uimm9 8 8 == 0#1) then
    0b00000#5 +++ Sail.BitVec.extractLsb uimm9 7 0
  else if Sail.BitVec.extractLsb uimm9 8 5 == 0x8#4 then
    0b00001#5 +++ (Sail.BitVec.extractLsb uimm9 3 0 +++ (Sail.BitVec.extractLsb uimm9 4 4 +++ 0b000#3))
  else
    0#1 +++ (Sail.BitVec.extractLsb uimm9 7 5 +++ (Sail.BitVec.extractLsb uimm9 4 0 +++ 0b0000#4))

private theorem encdec_ybndsw_imm_cover : ∀ b : BitVec 9,
    b == 0b000000000#9 ∨
    ((Sail.BitVec.extractLsb b 7 0 != 0x00#8) && (Sail.BitVec.extractLsb b 8 8 == 0#1)) ∨
    (Sail.BitVec.extractLsb b 8 5 == 0x8#4) ∨
    ((Sail.BitVec.extractLsb b 7 5 != 0b000#3) && (Sail.BitVec.extractLsb b 8 8 == 1#1)) := by
  decide

private theorem ybndswImmVal_range : ∀ b : BitVec 9,
    1 ≤ (ybndswImmVal b).toNat ∧ (ybndswImmVal b).toNat ≤ 4096 := by
  decide

/-- `encdec_ybndsw_imm_forwards` is total on all 512 9-bit immediates, returns
    `ybndswImmVal uimm9` without mutating state, and always lies in `[1, 4096]`. -/
theorem encdec_ybndsw_imm_forwards_exact (uimm9 : BitVec 9) (s : State) :
    (encdec_ybndsw_imm_forwards uimm9).run s = .ok (ybndswImmVal uimm9) s ∧
    1 ≤ (ybndswImmVal uimm9).toNat ∧ (ybndswImmVal uimm9).toNat ≤ 4096 := by
  have hrun : (encdec_ybndsw_imm_forwards uimm9).run s = .ok (ybndswImmVal uimm9) s := by
    unfold encdec_ybndsw_imm_forwards ybndswImmVal
    by_cases h1 : (uimm9 == 0b000000000#9) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (((Sail.BitVec.extractLsb uimm9 7 0 != 0x00#8) &&
            (Sail.BitVec.extractLsb uimm9 8 8 == 0#1))) = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (Sail.BitVec.extractLsb uimm9 8 5 == 0x8#4) = true
        · simp only [h3, ↓reduceIte]; rfl
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          have h4 : ((Sail.BitVec.extractLsb uimm9 7 5 != 0b000#3) &&
              (Sail.BitVec.extractLsb uimm9 8 8 == 1#1)) = true := by
            rcases encdec_ybndsw_imm_cover uimm9 with ha | hb | hc | hd
            · exact absurd ha h1
            · exact absurd hb h2
            · exact absurd hc h3
            · exact hd
          simp only [h4, ↓reduceIte]; rfl
  exact ⟨hrun, ybndswImmVal_range uimm9⟩

/-- **Exact `execute_YBNDSWI` Specification**:
    `execute_YBNDSWI rd rs1 uimm9` decodes `len = ybndswImmVal uimm9` and produces
    a tagged capability IFF `newCap.tag = true`, `inBounds = true`, `exact = true`,
    `capBoundsCheckMalformed newCap = false`, and `newCap.sealed = false`. -/
theorem execute_YBNDSWI_spec (rd rs1 : regidx) (uimm9 : BitVec 9) (s s' : State)
    (rs1_cap : Capability) (inBounds : Bool)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hib : (inCapBoundsNoWrap rs1_cap rs1_cap.address
              (Sail.BitVec.toNatInt (zero_extend (m := 65) (ybndswImmVal uimm9)))).run s = .ok inBounds s)
    (hrun : (execute_YBNDSWI rd rs1 uimm9).run s = .ok RETIRE_SUCCESS s') :
    let length : CapLenBits := zero_extend (m := 65) (ybndswImmVal uimm9)
    let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + length
    let (exact, newCap) := setCapBounds rs1_cap rs1_cap.address newTop
    let outCap := clearTagIf newCap (!inBounds || (!exact || (capBoundsCheckMalformed newCap || newCap.sealed)))
    (wY_bits rd outCap).run s = .ok () s' ∧
    (outCap.tag = true ↔
      newCap.tag = true ∧ inBounds = true ∧ exact = true ∧
      capBoundsCheckMalformed newCap = false ∧ newCap.sealed = false) := by
  unfold execute_YBNDSWI at hrun
  rw [esm_bind_ok h1] at hrun
  dsimp only at hrun
  simp only [bind_assoc, pure_bind] at hrun
  rw [esm_bind_ok (encdec_ybndsw_imm_forwards_exact uimm9 s).1] at hrun
  rw [esm_bind_ok hib] at hrun
  dsimp only at hrun ⊢
  generalize setCapBounds rs1_cap rs1_cap.address
    (zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) (ybndswImmVal uimm9)) = sb at hrun ⊢
  rcases sb with ⟨exact, newCap⟩
  dsimp only at hrun ⊢
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  subst hs'
  refine ⟨hw, ?_⟩
  simp only [clearTagIf, Functions.not, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.not_eq_false']

private theorem capLen_add_toNat (base len : BitVec 64) :
    (zero_extend (m := 65) base + zero_extend (m := 65) len).toNat = base.toNat + len.toNat := by
  have hb : (zero_extend (m := 65) base : BitVec 65).toNat = base.toNat := by
    simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans base.isLt (by decide))
  have hl : (zero_extend (m := 65) len : BitVec 65).toNat = len.toNat := by
    simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans len.isLt (by decide))
  have h1 := base.isLt
  have h2 := len.isLt
  rw [BitVec.toNat_add, hb, hl]
  omega

private theorem capLen_add_ext_toNat (base : BitVec 64) (len : BitVec 13) :
    (zero_extend (m := 65) base + zero_extend (m := 65) len).toNat = base.toNat + len.toNat := by
  have hb : (zero_extend (m := 65) base : BitVec 65).toNat = base.toNat := by
    simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans base.isLt (by decide))
  have hl : (zero_extend (m := 65) len : BitVec 65).toNat = len.toNat := by
    simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans len.isLt (by decide))
  have h1 := base.isLt
  have h2 := len.isLt
  rw [BitVec.toNat_add, hb, hl]
  omega

private theorem setCapBounds_preserves_meta (cap : Capability) (base : BitVec 64) (top : BitVec 65) :
    let n := (setCapBounds cap base top).2
    n.tag = cap.tag ∧ n.ap_p = cap.ap_p ∧ n.sd_perms = cap.sd_perms ∧
    n.g = cap.g ∧ n.reserved_0 = cap.reserved_0 ∧ n.reserved_1 = cap.reserved_1 := by
  unfold setCapBounds; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setCapBounds_exact_helper (rs1_cap : Capability) (newTop : CapLenBits)
    (hwf : capWellFormed rs1_cap) (hle : rs1_cap.address.toNat ≤ newTop.toNat)
    (hnew_tag : (setCapBounds rs1_cap rs1_cap.address newTop).2.tag = true)
    (hexact : (setCapBounds rs1_cap rs1_cap.address newTop).1 = true)
    (hbm : capBoundsCheckMalformed (setCapBounds rs1_cap rs1_cap.address newTop).2 = false) :
    capIsMalformed (setCapBounds rs1_cap rs1_cap.address newTop).2 = false ∧
    capBounds (setCapBounds rs1_cap rs1_cap.address newTop).2 = some (rs1_cap.address.toNat, newTop.toNat) := by
  obtain ⟨htag_eq, hap, hsd, hg, hres0, hres1⟩ := setCapBounds_preserves_meta rs1_cap rs1_cap.address newTop
  have htag1 : rs1_cap.tag = true := htag_eq.symm.trans hnew_tag
  have ⟨_, hpm, hrv⟩ := capMalformed_false_parts (hwf htag1)
  have hbo := boundsMalformed_eq_false_of_capBoundsCheckMalformed_false hbm
  have hnm : capIsMalformed (setCapBounds rs1_cap rs1_cap.address newTop).2 = false := by
    unfold capIsMalformed permsMalformed capReservedValid
    simp only [Functions.not, hbo, hap, hg, hres0, hres1,
      show ap_p_valid_bits rs1_cap.ap_p = true by simpa [permsMalformed, Functions.not] using hpm,
      show rs1_cap.reserved_0 == zeros (n := 15) ∧ rs1_cap.reserved_1 == zeros (n := 7) ∧ (sys_cheri_zylg || rs1_cap.g == zeros (n := 1)) by simpa [capReservedValid] using hrv]
    rfl
  obtain ⟨b', t', hcb', _, _⟩ := setCapBounds_contains_requested_range rs1_cap rs1_cap.address newTop hle hnm
  obtain ⟨hb_eq, ht_eq⟩ := (setCapBounds_exact_iff_bounds_eq rs1_cap rs1_cap.address newTop hle hnm b' t' hcb').mp hexact
  exact ⟨hnm, by rw [hcb', hb_eq, ht_eq]⟩

/-- **Exact Decoded Bounds for `YBNDSW`**:
    Whenever `execute_YBNDSW` produces a tagged capability `outCap` (with
    `capWellFormed rs1_cap`), `outCap` is non-malformed and its decoded bounds
    equal `(rs1_cap.address.toNat, rs1_cap.address.toNat + len.toNat)` exactly. -/
theorem execute_YBNDSW_exact_bounds (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap : Capability) (len : BitVec 64) (inBounds : Bool)
    (hwf : capWellFormed rs1_cap)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rX_bits rs2).run s = .ok len s)
    (hib : (inCapBoundsNoWrap rs1_cap rs1_cap.address (Sail.BitVec.toNatInt len)).run s = .ok inBounds s)
    (hrun : (execute_YBNDSW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len
    let (exact, newCap) := setCapBounds rs1_cap rs1_cap.address newTop
    let outCap := clearTagIf newCap (!(inBounds && exact) || (capBoundsCheckMalformed newCap || newCap.sealed))
    (wY_bits rd outCap).run s = .ok () s' ∧
    (outCap.tag = true →
      capIsMalformed outCap = false ∧
      capBounds outCap = some (rs1_cap.address.toNat, rs1_cap.address.toNat + len.toNat)) := by
  have ⟨hw, htag_iff⟩ := execute_YBNDSW_spec rd rs1 rs2 s s' rs1_cap len inBounds h1 h2 hib hrun
  refine ⟨hw, fun htag => ?_⟩
  let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len
  obtain ⟨hnew_tag, _, hexact, hbm, _⟩ := htag_iff.mp htag
  have hle : rs1_cap.address.toNat ≤ newTop.toNat := by
    rw [show newTop.toNat = rs1_cap.address.toNat + len.toNat from capLen_add_toNat ..]; omega
  obtain ⟨hnm, hcb⟩ := setCapBounds_exact_helper rs1_cap newTop hwf hle hnew_tag hexact hbm
  exact ⟨hnm, by
    change capBounds (setCapBounds rs1_cap rs1_cap.address newTop).2 = _
    rw [hcb, capLen_add_toNat]⟩

/-- **Exact Decoded Bounds for `YBNDSWI`**:
    Whenever `execute_YBNDSWI` produces a tagged capability `outCap` (with
    `capWellFormed rs1_cap`), `outCap` is non-malformed and its decoded bounds
    equal `(rs1_cap.address.toNat, rs1_cap.address.toNat + (ybndswImmVal uimm9).toNat)` exactly. -/
theorem execute_YBNDSWI_exact_bounds (rd rs1 : regidx) (uimm9 : BitVec 9) (s s' : State)
    (rs1_cap : Capability) (inBounds : Bool)
    (hwf : capWellFormed rs1_cap)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hib : (inCapBoundsNoWrap rs1_cap rs1_cap.address
              (Sail.BitVec.toNatInt (zero_extend (m := 65) (ybndswImmVal uimm9)))).run s = .ok inBounds s)
    (hrun : (execute_YBNDSWI rd rs1 uimm9).run s = .ok RETIRE_SUCCESS s') :
    let length : CapLenBits := zero_extend (m := 65) (ybndswImmVal uimm9)
    let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + length
    let (exact, newCap) := setCapBounds rs1_cap rs1_cap.address newTop
    let outCap := clearTagIf newCap (!inBounds || (!exact || (capBoundsCheckMalformed newCap || newCap.sealed)))
    (wY_bits rd outCap).run s = .ok () s' ∧
    (outCap.tag = true →
      capIsMalformed outCap = false ∧
      capBounds outCap = some (rs1_cap.address.toNat, rs1_cap.address.toNat + (ybndswImmVal uimm9).toNat)) := by
  have ⟨hw, htag_iff⟩ := execute_YBNDSWI_spec rd rs1 uimm9 s s' rs1_cap inBounds h1 hib hrun
  refine ⟨hw, fun htag => ?_⟩
  let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) (ybndswImmVal uimm9)
  obtain ⟨hnew_tag, _, hexact, hbm, _⟩ := htag_iff.mp htag
  have hle : rs1_cap.address.toNat ≤ newTop.toNat := by
    rw [show newTop.toNat = rs1_cap.address.toNat + (ybndswImmVal uimm9).toNat from capLen_add_ext_toNat ..]; omega
  obtain ⟨hnm, hcb⟩ := setCapBounds_exact_helper rs1_cap newTop hwf hle hnew_tag hexact hbm
  exact ⟨hnm, by
    change capBounds (setCapBounds rs1_cap rs1_cap.address newTop).2 = _
    rw [hcb, capLen_add_ext_toNat]⟩

/-- **Enclosing & Monotonic Decoded Bounds for `YBNDSRW`**:
    Whenever `execute_YBNDSRW` produces a tagged capability `outCap` from a
    canonical, well-formed `rs1_cap`, `outCap` is non-malformed and its decoded
    bounds `(b', t')` satisfy:
    - `b' ≤ rs1_cap.address.toNat ∧ rs1_cap.address.toNat + len.toNat ≤ t'` (encloses request)
    - `b1 ≤ b' ∧ t' ≤ t1` (stays within `rs1_cap`'s bounds `(b1, t1)`). -/
theorem execute_YBNDSRW_enclosing_bounds (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap : Capability) (len : BitVec 64) (inBounds : Bool)
    (hcan : CapCanonical rs1_cap) (hwf : capWellFormed rs1_cap)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rX_bits rs2).run s = .ok len s)
    (hib : (inCapBoundsNoWrap rs1_cap rs1_cap.address (Sail.BitVec.toNatInt len)).run s = .ok inBounds s)
    (hrun : (execute_YBNDSRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len
    let newCap := (setCapBounds rs1_cap rs1_cap.address newTop).2
    let outCap := clearTagIf newCap (!inBounds || (capBoundsCheckMalformed newCap || newCap.sealed))
    (wY_bits rd outCap).run s = .ok () s' ∧
    (outCap.tag = true →
      capIsMalformed outCap = false ∧
      ∃ b' t' b1 t1,
        capBounds outCap = some (b', t') ∧
        capBounds rs1_cap = some (b1, t1) ∧
        b' ≤ rs1_cap.address.toNat ∧
        rs1_cap.address.toNat + len.toNat ≤ t' ∧
        b1 ≤ b' ∧ t' ≤ t1) := by
  have ⟨hw, htag_iff⟩ := execute_YBNDSRW_spec rd rs1 rs2 s s' rs1_cap len inBounds h1 h2 hib hrun
  refine ⟨hw, fun htag => ?_⟩
  let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len
  obtain ⟨hnew_tag, hinB, hbm, _⟩ := htag_iff.mp htag
  have hle : rs1_cap.address.toNat ≤ newTop.toNat := by
    rw [show newTop.toNat = rs1_cap.address.toNat + len.toNat from capLen_add_toNat ..]; omega
  obtain ⟨htag_eq, hap, hsd, hg, hres0, hres1⟩ := setCapBounds_preserves_meta rs1_cap rs1_cap.address newTop
  have htag1 : rs1_cap.tag = true := htag_eq.symm.trans hnew_tag
  have hnm_new : capIsMalformed (setCapBounds rs1_cap rs1_cap.address newTop).2 = false := by
    have ⟨_, hpm, hrv⟩ := capMalformed_false_parts (hwf htag1)
    have hbo : boundsMalformed (setCapBounds rs1_cap rs1_cap.address newTop).2 = false :=
      boundsMalformed_eq_false_of_capBoundsCheckMalformed_false hbm
    unfold capIsMalformed permsMalformed capReservedValid
    simp only [Functions.not, hbo, hap, hg, hres0, hres1,
      show ap_p_valid_bits rs1_cap.ap_p = true by simpa [permsMalformed, Functions.not] using hpm,
      show rs1_cap.reserved_0 == zeros (n := 15) ∧ rs1_cap.reserved_1 == zeros (n := 7) ∧ (sys_cheri_zylg || rs1_cap.g == zeros (n := 1)) by simpa [capReservedValid] using hrv]
    rfl
  obtain ⟨b', t', hcb', hb'_le, ht'_ge⟩ :=
    setCapBounds_contains_requested_range rs1_cap rs1_cap.address newTop hle hnm_new
  have hin_len : (inCapBoundsNoWrap rs1_cap rs1_cap.address
      (BitVec.toNatInt (zero_extend (m := 65) len : CapLenBits))).run s = .ok true s := by
    have htoNat : BitVec.toNatInt (zero_extend (m := 65) len : CapLenBits) = BitVec.toNatInt len := by
      simp only [BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact congrArg Int.ofNat (Nat.mod_eq_of_lt (Nat.lt_trans len.isLt (by decide)))
    rw [htoNat, ← hinB]; exact hib
  obtain ⟨b'2, t'2, b1, t1, hcb'2, hcb1, hb1_le, ht1_ge⟩ :=
    setCapBounds_monotonic_canonical rs1_cap (setCapBounds rs1_cap rs1_cap.address newTop).2
      rs1_cap.address (zero_extend (m := 65) len) (setCapBounds rs1_cap rs1_cap.address newTop).1
      s s hcan hwf htag1 hin_len (Prod.eta _).symm hnm_new
  rw [hcb'] at hcb'2
  cases hcb'2
  rw [capLen_add_toNat] at ht'_ge
  exact ⟨hnm_new, b', t', b1, t1, hcb', hcb1, hb'_le, ht'_ge, hb1_le, ht1_ge⟩

/-! ### 2. Exact Capability Address Arithmetic -/

/-- Exact address and tag-preservation characterization of `setCapAddrChecked`. -/
theorem setCapAddrChecked_exact_spec (c c' : Capability) (addr : BitVec 64)
    (allowSealedUnchanged : Bool) (s s' : State)
    (hrun : (setCapAddrChecked c addr allowSealedUnchanged).run s = .ok c' s') :
    s' = s ∧
    c'.address = addr ∧
    ∃ rep : Bool,
      (capBoundsEqual c { c with address := addr }).run s = .ok rep s ∧
      (c'.tag = true ↔
        c.tag = true ∧ rep = true ∧
        (c.sealed = false ∨ (allowSealedUnchanged = true ∧ addr = c.address)) ∧
        capBoundsCheckMalformed c = false) := by
  unfold setCapAddrChecked setCapAddr at hrun
  simp only [bind_assoc, pure_bind] at hrun
  sail_step hrun => rep, s1, hrep
  have hs1 := (pureSail_capBoundsEqual c { c with address := addr }).toStateEq s rep s1 hrep
  subst s1
  obtain ⟨hc', hs'⟩ := pure_ok_iff.mp hrun
  subst hs'; subst hc'
  refine ⟨rfl, rfl, rep, hrep, ?_⟩
  simp only [clearTagIf, capIsSealed, Functions.not, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq]

/-- **Exact `execute_YADDRW` Specification**: writes `rs2_val` as the address of
    `rs1_cap`, preserving the tag IFF `rs1_cap` is tagged, the new address is
    representable, `rs1_cap` is unsealed, and `capBoundsCheckMalformed rs1_cap = false`. -/
theorem execute_YADDRW_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap : Capability) (rs2_val : BitVec 64)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rX_bits rs2).run s = .ok rs2_val s)
    (hrun : (execute_YADDRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    ∃ (rep : Bool) (outCap : Capability),
      (capBoundsEqual rs1_cap { rs1_cap with address := rs2_val }).run s = .ok rep s ∧
      (wY_bits rd outCap).run s = .ok () s' ∧
      outCap.address = rs2_val ∧
      (outCap.tag = true ↔
        rs1_cap.tag = true ∧ rep = true ∧
        rs1_cap.sealed = false ∧ capBoundsCheckMalformed rs1_cap = false) := by
  unfold execute_YADDRW at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun
  sail_step hrun => outCap, s1, hset
  obtain ⟨hs1, haddr, rep, hrep, htag⟩ := setCapAddrChecked_exact_spec rs1_cap outCap rs2_val false s s1 hset
  subst s1
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  subst hs'
  exact ⟨rep, outCap, hrep, hw, haddr, by simpa using htag⟩

/-- **Exact `execute_YADDI` Specification**: increments `rs1_cap.address` by
    `sign_extend imm`, preserving the tag IFF `rs1_cap` is tagged, the new address
    is representable, `rs1_cap` is unsealed, and `capBoundsCheckMalformed rs1_cap = false`. -/
theorem execute_YADDI_spec (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (rs1_cap : Capability)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrun : (execute_YADDI rd rs1 imm).run s = .ok RETIRE_SUCCESS s') :
    let target := rs1_cap.address + sign_extend (m := 64) imm
    ∃ (rep : Bool) (outCap : Capability),
      (capBoundsEqual rs1_cap { rs1_cap with address := target }).run s = .ok rep s ∧
      (wY_bits rd outCap).run s = .ok () s' ∧
      outCap.address = target ∧
      (outCap.tag = true ↔
        rs1_cap.tag = true ∧ rep = true ∧
        rs1_cap.sealed = false ∧ capBoundsCheckMalformed rs1_cap = false) := by
  intro target
  unfold execute_YADDI incCapAddrChecked at hrun
  rw [esm_bind_ok h1] at hrun
  sail_step hrun => outCap, s1, hset
  obtain ⟨hs1, haddr, rep, hrep, htag⟩ := setCapAddrChecked_exact_spec rs1_cap outCap target false s s1 hset
  subst s1
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  subst hs'
  exact ⟨rep, outCap, hrep, hw, haddr, by simpa using htag⟩

/-- **Exact `execute_YADD` Specification**: increments `rs1_cap.address` by
    `rs2_val`, preserving the tag IFF `rs1_cap` is tagged, the new address is
    representable, `rs1_cap` is unsealed, and `capBoundsCheckMalformed rs1_cap = false`. -/
theorem execute_YADD_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap : Capability) (rs2_val : BitVec 64)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rX_bits rs2).run s = .ok rs2_val s)
    (hrun : (execute_YADD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    let target := rs1_cap.address + rs2_val
    ∃ (rep : Bool) (outCap : Capability),
      (capBoundsEqual rs1_cap { rs1_cap with address := target }).run s = .ok rep s ∧
      (wY_bits rd outCap).run s = .ok () s' ∧
      outCap.address = target ∧
      (outCap.tag = true ↔
        rs1_cap.tag = true ∧ rep = true ∧
        rs1_cap.sealed = false ∧ capBoundsCheckMalformed rs1_cap = false) := by
  intro target
  unfold execute_YADD incCapAddrChecked at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun
  sail_step hrun => outCap, s1, hset
  obtain ⟨hs1, haddr, rep, hrep, htag⟩ := setCapAddrChecked_exact_spec rs1_cap outCap target false s s1 hset
  subst s1
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  subst hs'
  exact ⟨rep, outCap, hrep, hw, haddr, by simpa using htag⟩

/-- Shift amount for `brop_zba_y` (`YSH1ADD`..`YSH4ADD`). -/
def zbaYShift (op : brop_zba_y) : Nat :=
  match op with
  | .RISCV_YSH1ADD => 1
  | .RISCV_YSH2ADD => 2
  | .RISCV_YSH3ADD => 3
  | .RISCV_YSH4ADD => 4

/-- Shift amount for `bropw_zba_y` (`YSH1ADDUW`..`YSH4ADDUW`). -/
def zbaYWShift (op : bropw_zba_y) : Nat :=
  match op with
  | .RISCV_YSH1ADDUW => 1
  | .RISCV_YSH2ADDUW => 2
  | .RISCV_YSH3ADDUW => 3
  | .RISCV_YSH4ADDUW => 4

/-- **Exact `execute_ZBA_Y_RTYPE` Specification** (`YSH1ADD`..`YSH4ADD`). -/
theorem execute_ZBA_Y_RTYPE_spec (rs2 rs1 rd : regidx) (op : brop_zba_y) (s s' : State)
    (rs1_val : BitVec 64) (rs2_cap : Capability)
    (h1 : (rX_bits rs1).run s = .ok rs1_val s)
    (h2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hrun : (execute_ZBA_Y_RTYPE rs2 rs1 rd op).run s = .ok RETIRE_SUCCESS s') :
    let target := rs2_cap.address + shiftl rs1_val (zbaYShift op)
    ∃ (rep : Bool) (outCap : Capability),
      (capBoundsEqual rs2_cap { rs2_cap with address := target }).run s = .ok rep s ∧
      (wY_bits rd outCap).run s = .ok () s' ∧
      outCap.address = target ∧
      (outCap.tag = true ↔
        rs2_cap.tag = true ∧ rep = true ∧
        rs2_cap.sealed = false ∧ capBoundsCheckMalformed rs2_cap = false) := by
  intro target
  unfold execute_ZBA_Y_RTYPE incCapAddrChecked at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun
  cases op <;> (
    dsimp only at hrun
    sail_step hrun => outCap, s1, hset
    obtain ⟨hs1, haddr, rep, hrep, htag⟩ := setCapAddrChecked_exact_spec rs2_cap outCap target false s s1 hset
    subst s1
    sail_step hrun => _, sw, hw
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
    subst hs'
    exact ⟨rep, outCap, hrep, hw, haddr, by simpa using htag⟩)

/-- **Exact `execute_ZBA_Y_RTYPEUW` Specification** (`YSH1ADDUW`..`YSH4ADDUW`):
    zero-extends the low 32 bits of `rs1_val`, shifts left by `1..4`, and adds to
    `rs2_cap.address` via `incCapAddrChecked`. -/
theorem execute_ZBA_Y_RTYPEUW_spec (rs2 rs1 rd : regidx) (op : bropw_zba_y) (s s' : State)
    (rs1_val : BitVec 64) (rs2_cap : Capability)
    (h1 : (rX_bits rs1).run s = .ok rs1_val s)
    (h2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hrun : (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op).run s = .ok RETIRE_SUCCESS s') :
    let target := rs2_cap.address +
      shiftl (zero_extend (m := 64) (Sail.BitVec.extractLsb rs1_val 31 0)) (zbaYWShift op)
    ∃ (rep : Bool) (outCap : Capability),
      (capBoundsEqual rs2_cap { rs2_cap with address := target }).run s = .ok rep s ∧
      (wY_bits rd outCap).run s = .ok () s' ∧
      outCap.address = target ∧
      (outCap.tag = true ↔
        rs2_cap.tag = true ∧ rep = true ∧
        rs2_cap.sealed = false ∧ capBoundsCheckMalformed rs2_cap = false) := by
  intro target
  unfold execute_ZBA_Y_RTYPEUW incCapAddrChecked at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun
  cases op <;> (
    dsimp only at hrun
    sail_step hrun => outCap, s1, hset
    obtain ⟨hs1, haddr, rep, hrep, htag⟩ := setCapAddrChecked_exact_spec rs2_cap outCap target false s s1 hset
    subst s1
    sail_step hrun => _, sw, hw
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
    subst hs'
    exact ⟨rep, outCap, hrep, hw, haddr, by simpa using htag⟩)

/-- **Exact `execute_AUIPC_capmode` Specification**:
    computes `setCapAddr PCC (PC + sign_extend (imm +++ 0x000#12))` and clears
    the tag iff `target` is unrepresentable. -/
theorem execute_AUIPC_capmode_spec (imm : BitVec 20) (rd : regidx) (s s' : State)
    (pcc : Capability) (pc : BitVec 64)
    (hpcc : s.regs.get? Register.PCC = some pcc)
    (hpc : s.regs.get? Register.PC = some pc)
    (hrun : (execute_AUIPC_capmode imm rd).run s = .ok RETIRE_SUCCESS s') :
    let target := pc + sign_extend (m := 64) (imm +++ 0x000#12)
    ∃ (rep : Bool),
      (capBoundsEqual pcc { pcc with address := target }).run s = .ok rep s ∧
      let outCap := clearTagIf { pcc with address := target } (!rep)
      (wY_bits rd outCap).run s = .ok () s' ∧
      outCap.address = target ∧
      (outCap.tag = true ↔ pcc.tag = true ∧ rep = true) := by
  intro target
  unfold execute_AUIPC_capmode setCapAddr at hrun
  rw [esm_bind_ok (readReg_eval hpcc), esm_bind_ok (readReg_eval hpc)] at hrun
  simp only [bind_assoc, pure_bind] at hrun
  sail_step hrun => rep, s1, hrep
  have hs1 := (pureSail_capBoundsEqual pcc { pcc with address := target }).toStateEq s rep s1 hrep
  subst s1
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  subst hs'
  refine ⟨rep, hrep, hw, rfl, ?_⟩
  simp [clearTagIf, Functions.not]

/-! ### 3. Exact `YSS` (`capIsSubset`) Semantics & `Authority.capLeq` Connection -/

/-- Exact `↔` characterization of `capIsSubset c0 c1`. -/
theorem capIsSubset_true_iff (c0 c1 : Capability) (s : State) :
    (capIsSubset c0 c1).run s = .ok true s ↔
      capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
      (∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧ b1 ≤ b0 ∧ t0 ≤ t1) ∧
      (∃ p0 p1, capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧ permsLeq p0 p1) ∧
      c0.g.toNat ≤ c1.g.toNat := by
  constructor
  · intro h
    exact (pureSail_capIsSubset c0 c1).post h rfl
  · rintro ⟨hm0, hm1, ⟨b0, t0, b1, t1, hcb0, hcb1, hble, htle⟩,
            ⟨p0, p1, hcp0, hcp1, hple⟩, hgle⟩
    have hgb0 : (getCapBounds c0).run s = .ok (some (b0, t0)) s :=
      getCapBounds_run_of_capBounds hcb0 s
    have hgb1 : (getCapBounds c1).run s = .ok (some (b1, t1)) s :=
      getCapBounds_run_of_capBounds hcb1 s
    have hgap0 : ∃ a0, (getArchPerms c0).run s = .ok (some a0) s ∧ packPerms a0 c0.g c0.sd_perms = p0 := by
      unfold capPackedPerms at hcp0
      cases h : (getArchPerms c0).run default with
      | error _ _ => rw [h] at hcp0; cases hcp0
      | ok opt s0 =>
        cases opt with
        | none => rw [h] at hcp0; cases hcp0
        | some a0 =>
          rw [h] at hcp0; cases hcp0
          exact ⟨a0, (pureSail_getArchPerms c0).transfer h s, rfl⟩
    have hgap1 : ∃ a1, (getArchPerms c1).run s = .ok (some a1) s ∧ packPerms a1 c1.g c1.sd_perms = p1 := by
      unfold capPackedPerms at hcp1
      cases h : (getArchPerms c1).run default with
      | error _ _ => rw [h] at hcp1; cases hcp1
      | ok opt s0 =>
        cases opt with
        | none => rw [h] at hcp1; cases hcp1
        | some a1 =>
          rw [h] at hcp1; cases hcp1
          exact ⟨a1, (pureSail_getArchPerms c1).transfer h s, rfl⟩
    obtain ⟨a0, ha0, hp0_eq⟩ := hgap0
    obtain ⟨a1, ha1, hp1_eq⟩ := hgap1
    have hrv0 : capReservedValid c0 = true := (capMalformed_false_parts hm0).2.2
    have hrv1 : capReservedValid c1 = true := (capMalformed_false_parts hm1).2.2
    unfold capIsSubset
    simp only [bind_assoc]
    rw [esm_bind_ok hgb0, esm_bind_ok hgb1]
    dsimp only
    rw [esm_bind_ok (rfl : (pure ((b0 ≥b b1) && (t0 ≤b t1)) : SailM Bool).run s = .ok _ s)]
    rw [esm_bind_ok ha0, esm_bind_ok ha1]
    dsimp only
    rw [hp0_eq, hp1_eq]
    rw [esm_bind_ok (rfl : (pure ((p0 &&& p1) == p0) : SailM Bool).run s = .ok _ s)]
    have hb_true : ((b0 ≥b b1) && (t0 ≤b t1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hble, htle⟩
    have hp_true : ((p0 &&& p1) == p0) = true := beq_iff_eq.mpr hple
    have hg_true : zopz0zIzJ_u c0.g c1.g = true := by
      unfold zopz0zIzJ_u; simp only [BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_le.mpr hgle)
    simp only [hb_true, hp_true, hg_true, hrv0, hrv1, Bool.and_self]; rfl

/-- **Connecting `YSS` to `Authority.capLeq`**:
    When `rs1_cap` is tagged and unsealed, and `execute_YSS rd rs1 rs2` writes
    `1#64` to `rd`, then `rs2_cap` is tagged, well-formed, and satisfies
    `capLeq rs2_cap rs1_cap`. -/
theorem execute_YSS_true_implies_capLeq (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability) (sub : Bool)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hsub : (capIsSubset rs2_cap rs1_cap).run s = .ok sub s)
    (hres : (if (rs1_cap.tag == rs2_cap.tag) && sub then 1#64 else 0#64) = 1#64)
    (hw : (wX_bits rd 1#64).run s = .ok () s')
    (htag1 : rs1_cap.tag = true) (huns1 : rs1_cap.sealed = false) :
    (execute_YSS rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧
    rs2_cap.tag = true ∧ capWellFormed rs2_cap ∧ capLeq rs2_cap rs1_cap := by
  have hcond : ((rs1_cap.tag == rs2_cap.tag) && sub) = true := by
    cases hc : ((rs1_cap.tag == rs2_cap.tag) && sub)
    · simp [hc] at hres
    · rfl
  have hexec := execute_YSS_spec rd rs1 rs2 s s' rs1_cap rs2_cap sub h1 h2 hsub (by rw [hres]; exact hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨hteq, hsub_t⟩ := hcond
  have htag2 : rs2_cap.tag = true := hteq.symm.trans htag1
  subst hsub_t
  obtain ⟨hm2, hm1, hb, hp, hg⟩ := (capIsSubset_true_iff rs2_cap rs1_cap s).mp hsub
  refine ⟨hexec, htag2, fun _ => hm2, fun _ => ?_⟩
  exact ⟨htag1, fun _ => hm2, fun _ => hm1, hb, hp, hg, fun hs => by rw [huns1] at hs; cases hs⟩

end CheriProofs
