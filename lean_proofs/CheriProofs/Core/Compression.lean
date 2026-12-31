/-
  CheriProofs.Core.Compression
  =======================
  Formal proofs of CHERI Concentrate (RV64Y / RV64LYA) capability compression:
  1. 129-bit canonical representation (`CapCanonical`) and exact `bitsToCap ∘ capToBits`
     round-trip (discharging `mem_write_cap`'s runtime assertion).
  2. Exact arithmetic decoding of `getCapBoundsBits` / `getCapBounds` for all exponents
     `E ∈ 0..52` (alignment, `base ≤ top`, exact length `(T - B) * 2^E`).
  3. Exact arithmetic specification of `setCapBounds` (floor/ceil rounding & `exact` iff)
     and a complete, assumption-free proof of `setCapBounds` bounds monotonicity on
     129-bit `CapCanonical` capabilities.
  4. `YAMASK` (`getRepresentableAlignmentMask`) & `getRepresentableLength` exactness.
-/

import CheriProofs.Core.CapOps

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 0. Bitvector & Sail Arithmetic Bridge Lemmas -/

theorem zopz0zI_u_eq_ult {n : Nat} (x y : BitVec n) :
    zopz0zI_u x y = BitVec.ult x y := by
  unfold zopz0zI_u BitVec.toNatInt BitVec.ult
  change decide ((x.toNat : Int) < (y.toNat : Int)) = decide (x.toNat < y.toNat)
  by_cases h : x.toNat < y.toNat <;> simp [h]

theorem zopz0zK_u_eq_ugt {n : Nat} (x y : BitVec n) :
    zopz0zK_u x y = BitVec.ult y x := by
  unfold zopz0zK_u BitVec.toNatInt BitVec.ult
  change decide ((x.toNat : Int) > (y.toNat : Int)) = decide (y.toNat < x.toNat)
  by_cases h : y.toNat < x.toNat <;> simp [h]

theorem internal_exponent_encdec_backwards_eq (x : BitVec 1) :
    internal_exponent_encdec_backwards x = (x != 1#1) := by
  revert x; decide

/-! ### 1. Canonical 129-bit Capabilities & `bitsToCap ∘ capToBits` Round-Trip -/
-- `CapCanonical`, `capCanonical_null_cap`, and `capCanonical_root_cap` are defined in `Basic.lean`.

private theorem bitsToCap_canonical_bv (meta_bits : BitVec 64) :
    let m := dec_EncMetadata meta_bits
    let ie := internal_exponent_encdec_backwards m.EF
    let LMSB : BitVec 2 := if ie then 0b01#2 else 0#1 +++ getMetadataLE m
    let T_low : BitVec 3 := if Functions.not ie then m.TE else zeros (n := 3)
    let B_low : BitVec 3 := if Functions.not ie then m.BE else zeros (n := 3)
    let T12 : BitVec 12 := m.Tm +++ T_low
    let B : BitVec 14 := m.Bm +++ B_low
    let LCout : BitVec 2 := if zopz0zI_u T12 (Sail.BitVec.extractLsb B 11 0) then 0b01#2 else 0b00#2
    let T : BitVec 14 := ((Sail.BitVec.extractLsb B 13 12 + LCout) + LMSB) +++ T12
    (ie = false → Sail.BitVec.extractLsb (T - B) 13 12 = 0#2) ∧
    (ie = true →
      Sail.BitVec.extractLsb B 2 0 = 0#3 ∧
      Sail.BitVec.extractLsb T 2 0 = 0#3 ∧
      Sail.BitVec.extractLsb (T - B) 13 12 = 1#2) := by
  dsimp only
  rw [internal_exponent_encdec_backwards_eq, zopz0zI_u_eq_ult]
  unfold dec_EncMetadata Mk_EncMetadata_64 _get_EncMetadata_64_SDP _get_EncMetadata_64_AP_P
    _get_EncMetadata_64_G _get_EncMetadata_64_CT _get_EncMetadata_64_EF _get_EncMetadata_64_Tm
    _get_EncMetadata_64_Bm _get_EncMetadata_64_TE _get_EncMetadata_64_BE
    _get_EncMetadata_64_reserved_1 _get_EncMetadata_64_reserved_0
    getMetadataLE Functions.not zeros Sail.BitVec.extractLsb BitVec.slice
  simp only [BitVec.zero_eq]
  bv_decide

/-- Every capability decoded from 129 hardware bits via `bitsToCap` is canonical. -/
theorem capCanonical_bitsToCap (tag : Bool) (cap_bits : BitVec 128) :
    CapCanonical (bitsToCap tag cap_bits) := by
  have hbv := bitsToCap_canonical_bv (Sail.BitVec.extractLsb cap_bits 127 64)
  unfold CapCanonical
  cases hie : (bitsToCap tag cap_bits).internal_exponent
  · have hie' : internal_exponent_encdec_backwards (dec_EncMetadata (Sail.BitVec.extractLsb cap_bits 127 64)).EF = false := hie
    refine ⟨?_, ?_⟩
    · change (if internal_exponent_encdec_backwards (dec_EncMetadata (Sail.BitVec.extractLsb cap_bits 127 64)).EF = true then _ else (0 : Int)) = 0
      rw [hie']; rfl
    · exact hbv.1 hie'
  · have hie' : internal_exponent_encdec_backwards (dec_EncMetadata (Sail.BitVec.extractLsb cap_bits 127 64)).EF = true := hie
    have hlt : (getMetadataInternalExponent (dec_EncMetadata (Sail.BitVec.extractLsb cap_bits 127 64))).toNat < 64 := BitVec.isLt _
    refine ⟨?_, ?_, (hbv.2 hie').1, (hbv.2 hie').2.1, (hbv.2 hie').2.2⟩
    · change (-11 : Int) ≤ if internal_exponent_encdec_backwards (dec_EncMetadata (Sail.BitVec.extractLsb cap_bits 127 64)).EF = true then
        (52 : Int) - (getMetadataInternalExponent (dec_EncMetadata (Sail.BitVec.extractLsb cap_bits 127 64))).toNat else 0
      rw [hie']; simp only [↓reduceIte]; omega
    · change (if internal_exponent_encdec_backwards (dec_EncMetadata (Sail.BitVec.extractLsb cap_bits 127 64)).EF = true then
        (52 : Int) - (getMetadataInternalExponent (dec_EncMetadata (Sail.BitVec.extractLsb cap_bits 127 64))).toNat else 0) ≤ 52
      rw [hie']; simp only [↓reduceIte]; omega

private theorem dec_enc_EncMetadata_fields
    (SDP : BitVec 4) (AP_P : BitVec 9) (G CT EF : BitVec 1)
    (Tm : BitVec 9) (Bm : BitVec 11) (TE BE : BitVec 3)
    (r1 : BitVec 7) (r0 : BitVec 15) :
    let m : EncMetadata :=
      { SDP := SDP, AP_P := AP_P, G := G, CT := CT, EF := EF,
        Tm := Tm, Bm := Bm, TE := TE, BE := BE,
        reserved_1 := r1, reserved_0 := r0, LE := zeros (n := 0) }
    dec_EncMetadata (enc_EncMetadata m) = m := by
  unfold dec_EncMetadata enc_EncMetadata Mk_EncMetadata_64
    _get_EncMetadata_64_SDP _get_EncMetadata_64_AP_P _get_EncMetadata_64_G _get_EncMetadata_64_CT
    _get_EncMetadata_64_EF _get_EncMetadata_64_Tm _get_EncMetadata_64_Bm _get_EncMetadata_64_TE
    _get_EncMetadata_64_BE _get_EncMetadata_64_reserved_1 _get_EncMetadata_64_reserved_0
    _update_EncMetadata_64_SDP _update_EncMetadata_64_AP_P _update_EncMetadata_64_G
    _update_EncMetadata_64_CT _update_EncMetadata_64_EF _update_EncMetadata_64_Tm
    _update_EncMetadata_64_Bm _update_EncMetadata_64_TE _update_EncMetadata_64_BE
    _update_EncMetadata_64_reserved_1 _update_EncMetadata_64_reserved_0
    Sail.BitVec.extractLsb Sail.BitVec.updateSubrange BitVec.updateSubrange' BitVec.slice zeros
  simp only [BitVec.zero_eq]
  congr 1 <;> bv_decide

private theorem roundtrip_T_ie_false (B T : BitVec 14)
    (h : Sail.BitVec.extractLsb (T - B) 13 12 = 0#2) :
    let T12 : BitVec 12 := Sail.BitVec.extractLsb T 11 3 +++ Sail.BitVec.extractLsb T 2 0
    let B14 : BitVec 14 := Sail.BitVec.extractLsb B 13 3 +++ Sail.BitVec.extractLsb B 2 0
    let LCout : BitVec 2 := if zopz0zI_u T12 (Sail.BitVec.extractLsb B14 11 0) then 0b01#2 else 0b00#2
    B14 = B ∧ (((Sail.BitVec.extractLsb B14 13 12 + LCout) + (0#1 +++ 0#1)) +++ T12) = T := by
  dsimp only; rw [zopz0zI_u_eq_ult]
  unfold Sail.BitVec.extractLsb at h ⊢
  bv_decide

private theorem roundtrip_T_ie_true (B T : BitVec 14)
    (hB : Sail.BitVec.extractLsb B 2 0 = 0#3)
    (hT : Sail.BitVec.extractLsb T 2 0 = 0#3)
    (hL : Sail.BitVec.extractLsb (T - B) 13 12 = 1#2) :
    let T12 : BitVec 12 := Sail.BitVec.extractLsb T 11 3 +++ zeros (n := 3)
    let B14 : BitVec 14 := Sail.BitVec.extractLsb B 13 3 +++ zeros (n := 3)
    let LCout : BitVec 2 := if zopz0zI_u T12 (Sail.BitVec.extractLsb B14 11 0) then 0b01#2 else 0b00#2
    B14 = B ∧ (((Sail.BitVec.extractLsb B14 13 12 + LCout) + 0b01#2) +++ T12) = T := by
  dsimp only; rw [zopz0zI_u_eq_ult]
  unfold Sail.BitVec.extractLsb at hB hT hL ⊢
  unfold zeros
  simp only [BitVec.zero_eq] at *
  bv_decide

private theorem roundtrip_E_ie_true (E : Int) (hlo : (-11 : Int) ≤ E) (hhi : E ≤ 52) :
    let ebits : BitVec 6 := to_bits (l := 6) (52 -i E)
    52 -i BitVec.toNatInt (Sail.BitVec.extractLsb ebits 5 3 +++ Sail.BitVec.extractLsb ebits 2 0) = E := by
  have hfin : ∃ n : Fin 64, E = 52 - Int.ofNat n.val := ⟨⟨(52 - E).toNat, by omega⟩, by dsimp; omega⟩
  rcases hfin with ⟨n, rfl⟩
  revert n; decide

private theorem extractLsb_append_hi (hi lo : BitVec 64) :
    Sail.BitVec.extractLsb (hi +++ lo) 127 64 = hi := by
  unfold Sail.BitVec.extractLsb; bv_decide

private theorem extractLsb_append_lo (hi lo : BitVec 64) :
    Sail.BitVec.extractLsb (hi +++ lo) 63 0 = lo := by
  unfold Sail.BitVec.extractLsb; bv_decide

private theorem dec_enc_EncMetadata (m : EncMetadata) (hLE : m.LE = zeros (n := 0)) :
    dec_EncMetadata (enc_EncMetadata m) = m := by
  rcases m with ⟨SDP, AP_P, G, CT, EF, Tm, Bm, TE, BE, r1, r0, LE⟩
  dsimp only at hLE; subst hLE
  exact dec_enc_EncMetadata_fields SDP AP_P G CT EF Tm Bm TE BE r1 r0

/-- **129-bit Round-Trip Theorem**: For every canonical capability `c`, serializing `c` with
    `capToMetadataBits c +++ c.address` and decoding with `bitsToCap c.tag` recovers `c`
    identically. In particular, the runtime assertion `assert(bitsToCap(cap.tag, cap_bits) == cap)`
    in `mem_write_cap` can never fail on any canonical capability. -/
theorem bitsToCap_capToBits_roundtrip (c : Capability) (hc : CapCanonical c) :
    bitsToCap c.tag (capToMetadataBits c +++ c.address) = c := by
  unfold bitsToCap
  change let meta' := dec_EncMetadata (Sail.BitVec.extractLsb (capToMetadataBits c +++ c.address) 127 64)
         let internal_exponent := internal_exponent_encdec_backwards meta'.EF
         let E : CapExponent := if internal_exponent then 52 -i BitVec.toNatInt (getMetadataInternalExponent meta') else 0
         let LMSB : BitVec 2 := if internal_exponent then 0b01#2 else 0#1 +++ getMetadataLE meta'
         let T_low : BitVec 3 := if Functions.not internal_exponent then meta'.TE else zeros (n := 3)
         let B_low : BitVec 3 := if Functions.not internal_exponent then meta'.BE else zeros (n := 3)
         let T12 : BitVec 12 := meta'.Tm +++ T_low
         let B : BitVec 14 := meta'.Bm +++ B_low
         let LCout : BitVec 2 := if zopz0zI_u T12 (Sail.BitVec.extractLsb B 11 0) then 0b01#2 else 0b00#2
         let T : BitVec 14 := ((Sail.BitVec.extractLsb B 13 12 + LCout) + LMSB) +++ T12
         { tag := c.tag, sd_perms := meta'.SDP, ap_p := meta'.AP_P, g := meta'.G,
           sealed := bool_bits_backwards meta'.CT, internal_exponent := internal_exponent,
           E := E, B := B, T := T, reserved_0 := meta'.reserved_0, reserved_1 := meta'.reserved_1,
           address := Sail.BitVec.extractLsb (capToMetadataBits c +++ c.address) 63 0 } = c
  rw [extractLsb_append_hi, extractLsb_append_lo]
  unfold capToMetadataBits setMetadataLE
  dsimp only
  rw [dec_enc_EncMetadata _ rfl]
  rcases c with ⟨tag, sd, ap, g, sealed, ie, E, B, T, r0, r1, addr⟩
  unfold CapCanonical at hc
  cases ie with
  | false =>
    obtain ⟨rfl, hL⟩ := hc
    have ⟨hBeq, hTeq⟩ := roundtrip_T_ie_false B T hL
    have hBT : (Sail.BitVec.extractLsb B 13 3 +++ Sail.BitVec.extractLsb B 2 0,
        (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb B 13 3 +++ Sail.BitVec.extractLsb B 2 0) 13 12 +
          if zopz0zI_u (Sail.BitVec.extractLsb T 11 3 +++ Sail.BitVec.extractLsb T 2 0)
            (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb B 13 3 +++ Sail.BitVec.extractLsb B 2 0) 11 0) = true
          then 1#2 else 0#2) + (0#1 +++ 0#1) +++ (Sail.BitVec.extractLsb T 11 3 +++ Sail.BitVec.extractLsb T 2 0)) = (B, T) :=
      Prod.ext hBeq hTeq
    cases sealed <;> exact congrArg (fun p : BitVec 14 × BitVec 14 =>
      Capability.mk tag sd ap g _ false 0 p.1 p.2 r0 r1 addr) hBT
  | true =>
    obtain ⟨hlo, hhi, hB0, hT0, hL⟩ := hc
    have ⟨hBeq, hTeq⟩ := roundtrip_T_ie_true B T hB0 hT0 hL
    have hEeq := roundtrip_E_ie_true E hlo hhi
    have hEBT : (52 -i BitVec.toNatInt (Sail.BitVec.extractLsb (to_bits (l := 6) (52 -i E)) 5 3 +++
          Sail.BitVec.extractLsb (to_bits (l := 6) (52 -i E)) 2 0),
        Sail.BitVec.extractLsb B 13 3 +++ zeros (n := 3),
        (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb B 13 3 +++ zeros (n := 3)) 13 12 +
          if zopz0zI_u (Sail.BitVec.extractLsb T 11 3 +++ zeros (n := 3))
            (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb B 13 3 +++ zeros (n := 3)) 11 0) = true
          then 1#2 else 0#2) + 1#2 +++ (Sail.BitVec.extractLsb T 11 3 +++ zeros (n := 3))) = (E, B, T) :=
      Prod.ext hEeq (Prod.ext hBeq hTeq)
    cases sealed <;> exact congrArg (fun p : Int × BitVec 14 × BitVec 14 =>
      Capability.mk tag sd ap g _ true p.1 p.2.1 p.2.2 r0 r1 addr) hEBT

/-- `CapCanonical c` characterizes the exact image of 129-bit hardware capabilities (`bitsToCap`). -/
theorem capCanonical_iff_bitsToCap (c : Capability) :
    CapCanonical c ↔ ∃ cap_bits : BitVec 128, bitsToCap c.tag cap_bits = c :=
  ⟨fun hc => ⟨capToMetadataBits c +++ c.address, bitsToCap_capToBits_roundtrip c hc⟩,
   fun ⟨bits, h⟩ => h ▸ capCanonical_bitsToCap c.tag bits⟩

/-! ### 2. Exact Arithmetic Decoding of `getCapBoundsBits` / `getCapBounds` -/

private theorem tHi_sub_bHi_eq_ult (B T : BitVec 14)
    (hL : Sail.BitVec.extractLsb (T - B) 13 12 = 0#2 ∨ Sail.BitVec.extractLsb (T - B) 13 12 = 1#2) :
    let R : BitVec 14 := B - (0b01#2 +++ zeros (n := 12))
    (if BitVec.ult T R then (1 : Int) else 0) - (if BitVec.ult B R then (1 : Int) else 0) =
      if BitVec.ult T B then 1 else 0 := by
  have hbv :
      let R : BitVec 14 := B - 4096#14
      ((BitVec.ult T R = true ∧ BitVec.ult B R = false ∧ BitVec.ult T B = true) ∨
       (BitVec.ult T R = BitVec.ult B R ∧ BitVec.ult T B = false)) := by
    unfold Sail.BitVec.extractLsb at hL
    bv_decide
  have hz : (0b01#2 +++ zeros (n := 12) : BitVec 14) = 4096#14 := by decide
  dsimp only; rw [hz]
  rcases hbv with ⟨ht, hb, htb⟩ | ⟨heq, htb⟩
  · simp [ht, hb, htb]
  · simp [heq, htb]

private theorem sub_toNat_14_of_ult (B T : BitVec 14) :
    (T - B).toNat + B.toNat = (if BitVec.ult T B then (2 ^ 14 : Nat) else 0) + T.toNat := by
  simp only [BitVec.toNat_sub, BitVec.ult_iff_toNat_lt]
  have hB : B.toNat < 2 ^ 14 := B.isLt
  have hT : T.toNat < 2 ^ 14 := T.isLt
  by_cases h : T.toNat < B.toNat
  · simp only [h, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, ↓reduceIte]
    have : (2 ^ 14 - B.toNat + T.toNat) % 2 ^ 14 = T.toNat - B.toNat := by
      have h1 : 2 ^ 14 - B.toNat + T.toNat = 2 ^ 14 + (T.toNat - B.toNat) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega

private theorem extractLsb_13_12_lt (x : BitVec 14) :
    (Sail.BitVec.extractLsb x 13 12 = 0#2 → x.toNat < 2 ^ 12) ∧
    (Sail.BitVec.extractLsb x 13 12 = 1#2 → 2 ^ 12 ≤ x.toNat ∧ x.toNat < 2 ^ 13) := by
  unfold Sail.BitVec.extractLsb
  have hto : (BitVec.extractLsb 13 12 x).toNat = x.toNat / 2 ^ 12 := by
    rw [BitVec.extractLsb_toNat]; simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
  constructor
  · intro h; have : x.toNat / 2 ^ 12 = 0 := by rw [← hto, h]; rfl
    omega
  · intro h; have : x.toNat / 2 ^ 12 = 1 := by rw [← hto, h]; rfl
    omega

private theorem extractLsb_2_0_zero_dvd (x : BitVec 14)
    (h : Sail.BitVec.extractLsb x 2 0 = 0#3) : 8 ∣ x.toNat := by
  unfold Sail.BitVec.extractLsb at h
  have : (BitVec.extractLsb 2 0 x).toNat = x.toNat % 8 := by
    rw [BitVec.extractLsb_toNat]; simp
  have h0 : x.toNat % 8 = 0 := by rw [← this, h]; rfl
  exact Nat.dvd_of_mod_eq_zero h0

private theorem or_eq_add_of_lt (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hlt : b / 2 < 2 ^ k := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hi : i < k + 1
    · have h1 : (a * 2 ^ (k + 1)).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd : 2 ^ i ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
        have h2 : 2 ^ (i + 1) ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨m, hm⟩ := h2
        have hdiv : a * 2 ^ (k + 1) / 2 ^ i = 2 * (a * m) := by
          rw [hm, Nat.pow_succ, show a * (2 ^ i * 2 * m) = 2 ^ i * (2 * (a * m)) by
            rw [Nat.mul_assoc (2 ^ i) 2 m, Nat.mul_left_comm a (2 ^ i), Nat.mul_left_comm a 2]]
          exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)
        rw [hdiv]; simp
      have h2 : (a * 2 ^ (k + 1) + b).testBit i = b.testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have h2d : 2 ^ (i + 1) ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨m, hm⟩ := h2d
        have hdiv : (a * 2 ^ (k + 1) + b) / 2 ^ i = 2 * (a * m) + b / 2 ^ i := by
          rw [hm, Nat.pow_succ, show a * (2 ^ i * 2 * m) = 2 ^ i * (2 * (a * m)) by
            rw [Nat.mul_assoc (2 ^ i) 2 m, Nat.mul_left_comm a (2 ^ i), Nat.mul_left_comm a 2]]
          exact Nat.mul_add_div (Nat.two_pow_pos i) _ _
        rw [hdiv, Nat.mul_add_mod]
      rw [h1, h2, Bool.false_or]
    · have hge : k + 1 ≤ i := by omega
      have hb0 : b.testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt2 : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge)
        rw [Nat.div_eq_of_lt hlt2]; simp
      have h1 : (a * 2 ^ (k + 1) + b).testBit i = (a * 2 ^ (k + 1)).testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv1 : (a * 2 ^ (k + 1) + b) / 2 ^ (k + 1) = a := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hb, Nat.add_zero]
        have hdiv2 : a * 2 ^ (k + 1) / 2 ^ (k + 1) = a := Nat.mul_div_cancel a (Nat.two_pow_pos (k + 1))
        have hsplit : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
        rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1, hdiv2]
      rw [hb0, h1, Bool.or_false]

private theorem truncate_append_zeros_toNat (x : BitVec 64) (M : BitVec 14) (E : Nat) :
    (Sail.BitVec.truncate (x +++ (M +++ zeros (n := E))) 65).toNat =
      (x.toNat * 2 ^ (E + 14) + M.toNat * 2 ^ E) % 2 ^ 65 := by
  unfold Sail.BitVec.truncate zeros
  rw [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_append, BitVec.zero_eq, BitVec.toNat_zero]
  simp only [Nat.shiftLeft_eq, Nat.or_zero]
  have hlt : M.toNat * 2 ^ E < 2 ^ (14 + E) := by
    have := M.isLt
    calc M.toNat * 2 ^ E < 2 ^ 14 * 2 ^ E := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos E)
      _ = 2 ^ (14 + E) := (Nat.pow_add 2 14 E).symm
  rw [or_eq_add_of_lt x.toNat (M.toNat * 2 ^ E) (14 + E) hlt, Nat.add_comm 14 E]

private theorem join1_access63_eq (b : BitVec 65) :
    BitVec.join1 [BitVec.access b 63] = Sail.BitVec.extractLsb b 63 63 := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.join1 BitVec.access Sail.BitVec.extractLsb
  rw [getElem!_pos b 63 (by omega)]
  simp only [List.map, BitVec.ofBoolListBE, BitVec.toNat_cast, BitVec.toNat_cons,
             BitVec.toNat_ofBool, BitVec.getElem_eq_testBit_toNat, BitVec.extractLsb_toNat,
             Nat.sub_self]
  cases h : b.toNat.testBit 63
  · have hmod : b.toNat >>> 63 % 2 = 0 := by
      have : (b.toNat >>> 63 &&& 1) ≠ 1 := by simpa [Nat.testBit] using h
      rw [Nat.and_one_is_mod] at this; omega
    simp [hmod]
  · have hmod : b.toNat >>> 63 % 2 = 1 := by
      have : (b.toNat >>> 63 &&& 1) = 1 := by simpa [Nat.testBit] using h
      rw [Nat.and_one_is_mod] at this; exact this
    simp [hmod]

private theorem update64_complement_eq (x : BitVec 65) :
    BitVec.update x 64 (Complement.complement (BitVec.access x 64)) = x ^^^ (1#65 <<< 64) := by
  unfold BitVec.update BitVec.updateSubrange' BitVec.access Complement.complement
  rw [getElem!_pos x 64 (by omega)]
  bv_decide

private theorem top_msb_correction_bv (base65 Lbv : BitVec 65)
    (hL : BitVec.ult Lbv (BitVec.ofNat 65 (2 ^ 63)) = true) :
    let top65 : BitVec 65 := base65 + Lbv
    let base2 : BitVec 2 := 0#1 +++ Sail.BitVec.extractLsb base65 63 63
    let top2 : BitVec 2 := Sail.BitVec.extractLsb top65 64 63
    let top : BitVec 65 :=
      if BitVec.ult 0b01#2 (top2 - base2) then top65 ^^^ (1#65 <<< 64) else top65
    top = (0#1 +++ Sail.BitVec.extractLsb base65 63 0) + Lbv := by
  dsimp only
  unfold Sail.BitVec.extractLsb
  bv_decide

private theorem top_msb_correction_eq (base65 : BitVec 65) (L : Nat) (hL : L < 2 ^ 63) :
    let top65 : BitVec 65 := BitVec.ofNat 65 (base65.toNat + L)
    let base2 : BitVec 2 := 0#1 +++ BitVec.join1 [BitVec.access base65 63]
    let top2 : BitVec 2 := Sail.BitVec.extractLsb top65 64 63
    let top : BitVec 65 :=
      if zopz0zK_u (top2 - base2) 0b01#2 then
        BitVec.update top65 64 (Complement.complement (BitVec.access top65 64))
      else top65
    top.toNat = (Sail.BitVec.extractLsb base65 63 0).toNat + L := by
  let Lbv : BitVec 65 := BitVec.ofNat 65 L
  have hLbv_toNat : Lbv.toNat = L := by
    show (BitVec.ofNat 65 L).toNat = L
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLbv_lt : BitVec.ult Lbv (BitVec.ofNat 65 (2 ^ 63)) = true := by
    rw [BitVec.ult_iff_toNat_lt, hLbv_toNat, BitVec.toNat_ofNat]; simp [hL]
  have htop65 : BitVec.ofNat 65 (base65.toNat + L) = base65 + Lbv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, hLbv_toNat]
  have hbv := top_msb_correction_bv base65 Lbv hLbv_lt
  dsimp only at hbv ⊢
  rw [htop65, join1_access63_eq, update64_complement_eq, zopz0zK_u_eq_ugt]
  have heq := congrArg BitVec.toNat hbv
  rw [heq, BitVec.toNat_add, BitVec.toNat_append, hLbv_toNat]
  have hbase_lt : (Sail.BitVec.extractLsb base65 63 0).toNat < 2 ^ 64 := BitVec.isLt _
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mod_mul_mod_dvd (n a b m : Nat) (hd : m ∣ a * b) :
    (n % a) * b % m = (n * b) % m := by
  obtain ⟨k, hk⟩ := hd
  have hdiv : n % a + a * (n / a) = n := Nat.mod_add_div n a
  have hmul : (n % a) * b + m * (k * (n / a)) = n * b := by
    calc (n % a) * b + m * (k * (n / a))
        = (n % a) * b + (m * k) * (n / a) := by rw [Nat.mul_assoc]
      _ = (n % a) * b + (a * b) * (n / a) := by rw [← hk]
      _ = (n % a) * b + (a * (n / a)) * b := by rw [Nat.mul_right_comm a b (n / a)]
      _ = (n % a + a * (n / a)) * b := (Nat.add_mul _ _ _).symm
      _ = n * b := by rw [hdiv]
  rw [← hmul, Nat.add_mul_mod_self_left]

private theorem top65_mod_step (xb d p64 p14 pE B T L M : Nat)
    (hmod : (xb + d) % p64 * p14 % M = (xb + d) * p14 % M)
    (hpow : d * p14 + T * pE = B * pE + L * pE) :
    ((xb + d) % p64 * p14 + T * pE) % M = ((xb * p14 + B * pE) % M + L * pE) % M := by
  calc ((xb + d) % p64 * p14 + T * pE) % M
      = (((xb + d) % p64 * p14) % M + T * pE) % M := (Nat.mod_add_mod _ _ _).symm
    _ = (((xb + d) * p14) % M + T * pE) % M := by rw [hmod]
    _ = ((xb + d) * p14 + T * pE) % M := Nat.mod_add_mod _ _ _
    _ = (xb * p14 + B * pE + L * pE) % M := by
          congr 1; rw [Nat.add_mul, Nat.add_assoc, hpow, ← Nat.add_assoc]
    _ = ((xb * p14 + B * pE) % M + L * pE) % M := (Nat.mod_add_mod _ _ _).symm

private theorem top65_eq_base65_add_len (xb : BitVec 64) (B T : BitVec 14) (E : Nat) :
    let xt := BitVec.addInt xb (if BitVec.ult T B then 1 else 0)
    (xt.toNat * 2 ^ (E + 14) + T.toNat * 2 ^ E) % 2 ^ 65 =
      ((xb.toNat * 2 ^ (E + 14) + B.toNat * 2 ^ E) % 2 ^ 65 + (T - B).toNat * 2 ^ E) % 2 ^ 65 := by
  dsimp only
  have hxb_add : (BitVec.addInt xb (if BitVec.ult T B then 1 else 0)).toNat =
      (xb.toNat + if BitVec.ult T B then 1 else 0) % 2 ^ 64 := by
    cases BitVec.ult T B
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      change (xb + BitVec.ofInt 64 0).toNat = xb.toNat % 2 ^ 64
      rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt xb.isLt]
    · simp only [↓reduceIte]
      change (xb + BitVec.ofInt 64 1).toNat = (xb.toNat + 1) % 2 ^ 64
      rw [BitVec.toNat_add]; simp
  rw [hxb_add]
  have hpow_dvd : 2 ^ 65 ∣ 2 ^ 64 * 2 ^ (E + 14) := by
    rw [← Nat.pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
  have hmod_mul := mod_mul_mod_dvd (xb.toNat + if BitVec.ult T B then 1 else 0) (2 ^ 64) (2 ^ (E + 14)) (2 ^ 65) hpow_dvd
  have hsub14 := sub_toNat_14_of_ult B T
  have hpow_eq : (if BitVec.ult T B then 1 else 0) * 2 ^ (E + 14) + T.toNat * 2 ^ E =
      B.toNat * 2 ^ E + (T - B).toNat * 2 ^ E := by
    have : 2 ^ (E + 14) = 2 ^ 14 * 2 ^ E := by rw [Nat.add_comm, Nat.pow_add]
    rw [this, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul]
    congr 1
    cases hult : BitVec.ult T B
    · have hge : B.toNat ≤ T.toNat := by
        have := BitVec.ult_iff_toNat_lt (x := T) (y := B)
        rw [hult] at this; simp at this; exact this
      simp only [hult, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.zero_mul] at hsub14 ⊢
      omega
    · have hlt : T.toNat < B.toNat := (BitVec.ult_iff_toNat_lt (x := T) (y := B)).mp hult
      simp only [hult, ↓reduceIte, Nat.one_mul] at hsub14 ⊢
      have := B.isLt; omega
  exact top65_mod_step xb.toNat (if BitVec.ult T B then 1 else 0) (2 ^ 64) (2 ^ (E + 14)) (2 ^ E)
    B.toNat T.toNat (T - B).toNat (2 ^ 65) hmod_mul hpow_eq

private theorem access13_zero_lt (b : BitVec 14) (h : BitVec.access b 13 = 0#1) : b.toNat < 2 ^ 13 := by
  unfold BitVec.access at h
  rw [getElem!_pos b 13 (by omega)] at h
  have hbv : BitVec.ult b 8192#14 = true := by bv_decide
  simpa [BitVec.ult] using hbv

/-- **Exact Arithmetic Specification of `getCapBounds` on Canonical Capabilities**:
    For every canonical, non-malformed capability `c`, `getCapBounds c` succeeds and decodes
    `(b, t)` satisfying:
    - `b < 2^64`, `t < 2^65`, `b ≤ t` (so `getCapLength`'s assertion `top ≥ base` never fails),
    - exact alignment `2^s ∣ b` and `2^s ∣ t` where `s = if c.internal_exponent then c.E + 3 else 0`,
    - exact length `t - b = (c.T - c.B).toNat * 2^E`,
    - exact length band (`< 2^12` when `ie = false`, `[2^(E+12), 2^(E+13))` when `ie = true`). -/
theorem getCapBounds_canonical_spec (c : Capability) (hcan : CapCanonical c)
    (hm : capIsMalformed c = false) :
    let E : Nat := c.E.toNat
    let s : Nat := if c.internal_exponent then E + 3 else 0
    ∃ b t : Nat,
      capBounds c = some (b, t) ∧
      0 ≤ c.E ∧ c.E ≤ 52 ∧
      2 ^ s ∣ b ∧ 2 ^ s ∣ t ∧
      b < 2 ^ 64 ∧ t < 2 ^ 65 ∧ b ≤ t ∧
      t - b = (c.T - c.B).toNat * 2 ^ E ∧
      (c.internal_exponent = false → t - b < 2 ^ 12) ∧
      (c.internal_exponent = true → 2 ^ (E + 12) ≤ t - b ∧ t - b < 2 ^ (E + 13)) := by
  have hbm : boundsMalformed c = false := by
    unfold capIsMalformed at hm; simp only [Bool.or_eq_false_iff] at hm; exact hm.2.2
  have hE_bounds : 0 ≤ c.E ∧ c.E ≤ 52 := by
    unfold CapCanonical at hcan
    unfold boundsMalformed at hbm
    cases hie : c.internal_exponent <;> simp only [hie] at hcan hbm
    · rw [hcan.1]; decide
    · simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hbm
      have hge : ¬ (c.E < 0) := by
        have h : decide (c.E < 0) = false := hbm.2.1
        simpa [decide_eq_false_iff_not] using h
      exact ⟨Int.not_lt.mp hge, hcan.2.1⟩
  have hE_eq : (c.E.toNat : Int) = c.E := Int.toNat_of_nonneg hE_bounds.1
  let E : Nat := c.E.toNat
  have hE_le : E ≤ 52 := by have h52 := hE_bounds.2; rw [← hE_eq] at h52; exact Int.ofNat_le.mp h52
  have hL_bits : Sail.BitVec.extractLsb (c.T - c.B) 13 12 = 0#2 ∨
      Sail.BitVec.extractLsb (c.T - c.B) 13 12 = 1#2 := by
    unfold CapCanonical at hcan; cases hie : c.internal_exponent <;> simp only [hie] at hcan
    · exact Or.inl hcan.2
    · exact Or.inr hcan.2.2.2.2
  have hL_lt_8192 : (c.T - c.B).toNat < 2 ^ 13 := by
    rcases hL_bits with h0 | h1
    · exact Nat.lt_trans ((extractLsb_13_12_lt (c.T - c.B)).1 h0) (by decide)
    · exact ((extractLsb_13_12_lt (c.T - c.B)).2 h1).2
  have hassert : (c.E ≥b 0) = true := by
    show decide (c.E ≥ 0) = true; exact decide_eq_true hE_bounds.1
  let a_mid := Sail.BitVec.truncate (shiftr c.address c.E) 14
  let R := c.B - (0b01#2 +++ zeros (n := 12))
  let aHi : Int := if zopz0zI_u a_mid R then 1 else 0
  let bHi : Int := if zopz0zI_u c.B R then 1 else 0
  let tHi : Int := if zopz0zI_u c.T R then 1 else 0
  let a_top := shiftr c.address (c.E +i 14)
  let xb : BitVec 64 := BitVec.addInt a_top (bHi -i aHi)
  let xt : BitVec 64 := BitVec.addInt a_top (tHi -i aHi)
  let base65 : BitVec 65 := Sail.BitVec.truncate (xb +++ (c.B +++ zeros (n := E))) 65
  let top65 : BitVec 65 := Sail.BitVec.truncate (xt +++ (c.T +++ zeros (n := E))) 65
  let base2 : BitVec 2 := 0#1 +++ BitVec.join1 [BitVec.access base65 63]
  let top2 : BitVec 2 := Sail.BitVec.extractLsb top65 64 63
  let top : BitVec 65 :=
    if (c.E <b 51) && zopz0zK_u (top2 - base2) 0b01#2 then
      BitVec.update top65 64 (Complement.complement (BitVec.access top65 64))
    else top65
  let base : BitVec 64 := Sail.BitVec.extractLsb base65 63 0
  have hcb : capBounds c = some (base.toNat, top.toNat) := by
    unfold capBounds getCapBounds
    have hrun' : (getCapBoundsBits c).run default = EStateM.Result.ok (some (base, top)) default := by
      unfold getCapBoundsBits
      simp only [capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
                 sail_assert, PreSail.sail_assert, hassert, Pure.pure, EStateM.pure]
      rfl
    rw [esm_bind_ok hrun']; rfl
  have ht_sub_b : tHi - bHi = if BitVec.ult c.T c.B then 1 else 0 := by
    simpa [tHi, bHi, R, zopz0zI_u_eq_ult] using tHi_sub_bHi_eq_ult c.B c.T hL_bits
  have hbase65_nat : base65.toNat = (xb.toNat * 2 ^ (E + 14) + c.B.toNat * 2 ^ E) % 2 ^ 65 :=
    truncate_append_zeros_toNat xb c.B E
  have htop65_nat : top65.toNat = (xt.toNat * 2 ^ (E + 14) + c.T.toNat * 2 ^ E) % 2 ^ 65 :=
    truncate_append_zeros_toNat xt c.T E
  have hx_rel : xt = BitVec.addInt xb (if BitVec.ult c.T c.B then 1 else 0) := by
    have hsub_int : tHi - aHi = (bHi - aHi) + (tHi - bHi) := by omega
    show a_top + BitVec.ofInt 64 (tHi - aHi) = a_top + BitVec.ofInt 64 (bHi - aHi) + BitVec.ofInt 64 _
    rw [hsub_int, ht_sub_b, BitVec.ofInt_add, BitVec.add_assoc]
  have htop65_eq : top65.toNat = (base65.toNat + (c.T - c.B).toNat * 2 ^ E) % 2 ^ 65 := by
    rw [htop65_nat, hbase65_nat, hx_rel]
    exact top65_eq_base65_add_len xb c.B c.T E
  have htop_eq : top.toNat = base.toNat + (c.T - c.B).toNat * 2 ^ E := by
    by_cases hE51 : E < 51
    · have hE_lt : (c.E <b 51) = true := by
        show decide (c.E < 51) = true
        refine decide_eq_true ?_
        rw [← hE_eq]; change (E : Int) < 51; omega
      have hL_lt : (c.T - c.B).toNat * 2 ^ E < 2 ^ 63 := by
        calc (c.T - c.B).toNat * 2 ^ E < 2 ^ 13 * 2 ^ E := Nat.mul_lt_mul_of_pos_right hL_lt_8192 (Nat.two_pow_pos E)
          _ = 2 ^ (13 + E) := (Nat.pow_add 2 13 E).symm
          _ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      have htop65_ofNat : top65 = BitVec.ofNat 65 (base65.toNat + (c.T - c.B).toNat * 2 ^ E) := by
        apply BitVec.eq_of_toNat_eq; rw [htop65_eq, BitVec.toNat_ofNat]
      have hcorr := top_msb_correction_eq base65 ((c.T - c.B).toNat * 2 ^ E) hL_lt
      simpa [top, base, base2, top2, hE_lt, htop65_ofNat] using hcorr
    · have hE_ge : (c.E <b 51) = false := by
        show decide (c.E < 51) = false
        refine decide_eq_false ?_
        rw [← hE_eq]; change ¬((E : Int) < 51); omega
      have htop_no_corr : top = top65 := by simp [top, hE_ge]
      rw [htop_no_corr, htop65_eq]
      have hxb_vanish : ∀ x : Nat, (x * 2 ^ (E + 14) + c.B.toNat * 2 ^ E) % 2 ^ 65 = (c.B.toNat * 2 ^ E) % 2 ^ 65 := by
        intro x
        have hdvd : 2 ^ 65 ∣ 2 ^ (E + 14) := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨k, hk⟩ := hdvd
        rw [hk, show x * (2 ^ 65 * k) = 2 ^ 65 * (x * k) by rw [Nat.mul_left_comm], Nat.mul_add_mod]
      have hbase65_small : base65.toNat = c.B.toNat * 2 ^ E ∧ c.B.toNat * 2 ^ E < 2 ^ 64 ∧
          c.B.toNat * 2 ^ E + (c.T - c.B).toNat * 2 ^ E < 2 ^ 65 := by
        rw [hbase65_nat, hxb_vanish]
        have hie_true : c.internal_exponent = true := by
          unfold CapCanonical at hcan; cases hie : c.internal_exponent <;> simp [hie] at hcan
          · have : E = 0 := by show c.E.toNat = 0; rw [hcan.1]; rfl
            omega
          · rfl
        unfold boundsMalformed at hbm
        simp only [hie_true, Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hbm
        have hE_cases : E = 51 ∨ E = 52 := by omega
        rcases hE_cases with h51 | h52
        · have hcE : c.E = 51 := by rw [← hE_eq]; exact congrArg Int.ofNat h51
          have hB13 : BitVec.access c.B 13 = 0#1 := by
            have h := hbm.1.2
            have he51 : (c.E == Functions.cap_max_E -i 1) = true := by rw [hcE]; rfl
            simp only [he51, Bool.true_eq_false, false_or, bne_eq_false_iff_eq] at h
            exact h
          have hB_lt : c.B.toNat < 2 ^ 13 := access13_zero_lt c.B hB13
          rw [h51]
          exact ⟨Nat.mod_eq_of_lt (by omega), by omega, by omega⟩
        · have hcE : c.E = 52 := by rw [← hE_eq]; exact congrArg Int.ofNat h52
          have hB0 : c.B = 0#14 := by
            have h := hbm.1.1
            have he52 : (c.E == Functions.cap_max_E) = true := by rw [hcE]; rfl
            simp only [he52, Bool.true_eq_false, false_or] at h
            simpa [zeros, Functions.cap_mantissa_width, bne_eq_false_iff_eq] using h
          have hB0_nat : c.B.toNat = 0 := by rw [hB0]; rfl
          rw [h52, hB0_nat]; simp only [Nat.zero_mul, Nat.zero_add]
          exact ⟨trivial, by omega, by omega⟩
      have hbase_eq : base.toNat = base65.toNat := by
        unfold base Sail.BitVec.extractLsb
        rw [BitVec.extractLsb_toNat]; simp only [Nat.shiftRight_zero, Nat.sub_zero]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hbase_eq, hbase65_small.1, Nat.mod_eq_of_lt hbase65_small.2.2]
  have hbase_dvd : 2 ^ (if c.internal_exponent then E + 3 else 0) ∣ base.toNat := by
    cases hie : c.internal_exponent
    · simp
    · simp only [↓reduceIte]
      unfold CapCanonical at hcan; simp only [hie] at hcan
      have hB8 : 8 ∣ c.B.toNat := extractLsb_2_0_zero_dvd c.B hcan.2.2.1
      have hbase_mod : base.toNat = base65.toNat % 2 ^ 64 := by
        unfold base Sail.BitVec.extractLsb; rw [BitVec.extractLsb_toNat]; simp
      rw [hbase_mod, hbase65_nat]
      have hd1 : 2 ^ (E + 3) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      have hd2 : 2 ^ (E + 3) ∣ 2 ^ 65 := Nat.pow_dvd_pow 2 (by omega)
      have hd3 : 2 ^ (E + 3) ∣ 2 ^ (E + 14) := Nat.pow_dvd_pow 2 (by omega)
      have hdB : 2 ^ (E + 3) ∣ c.B.toNat * 2 ^ E := by
        obtain ⟨k, hk⟩ := hB8
        rw [hk, Nat.pow_add, show 2 ^ 3 = 8 by decide,
            show 8 * k * 2 ^ E = 2 ^ E * 8 * k by rw [Nat.mul_right_comm, Nat.mul_comm 8]]
        exact Nat.dvd_mul_right _ _
      exact (Nat.dvd_mod_iff hd1).mpr ((Nat.dvd_mod_iff hd2).mpr (Nat.dvd_add (Nat.dvd_mul_left_of_dvd hd3 _) hdB))
  have htop_dvd : 2 ^ (if c.internal_exponent then E + 3 else 0) ∣ top.toNat := by
    rw [htop_eq]
    cases hie : c.internal_exponent
    · simp
    · simp only [hie, ↓reduceIte] at hbase_dvd ⊢
      unfold CapCanonical at hcan; simp only [hie] at hcan
      have hB8 : 8 ∣ c.B.toNat := extractLsb_2_0_zero_dvd c.B hcan.2.2.1
      have hT8 : 8 ∣ c.T.toNat := extractLsb_2_0_zero_dvd c.T hcan.2.2.2.1
      have hTB8 : 8 ∣ (c.T - c.B).toNat := by
        obtain ⟨kb, hkb⟩ := hB8
        obtain ⟨kt, hkt⟩ := hT8
        have hsub := sub_toNat_14_of_ult c.B c.T
        cases hult : BitVec.ult c.T c.B
        · simp only [hult, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsub
          exact ⟨kt - kb, by omega⟩
        · simp only [hult, ↓reduceIte] at hsub
          exact ⟨2048 + kt - kb, by omega⟩
      obtain ⟨k, hk⟩ := hTB8
      have hdL : 2 ^ (E + 3) ∣ (c.T - c.B).toNat * 2 ^ E := by
        rw [hk, Nat.pow_add, show 2 ^ 3 = 8 by decide,
            show 8 * k * 2 ^ E = 2 ^ E * 8 * k by rw [Nat.mul_right_comm, Nat.mul_comm 8]]
        exact Nat.dvd_mul_right _ _
      exact Nat.dvd_add hbase_dvd hdL
  refine ⟨base.toNat, top.toNat, hcb, hE_bounds.1, hE_bounds.2, hbase_dvd, htop_dvd,
          base.isLt, top.isLt, by omega, by rw [htop_eq]; exact Nat.add_sub_cancel_left _ _, ?_, ?_⟩
  · intro hie
    unfold CapCanonical at hcan; simp only [hie] at hcan
    have hE0 : E = 0 := by show c.E.toNat = 0; rw [hcan.1]; rfl
    have hlt := (extractLsb_13_12_lt (c.T - c.B)).1 hcan.2
    rw [htop_eq, Nat.add_sub_cancel_left, hE0, Nat.pow_zero, Nat.mul_one]
    exact hlt
  · intro hie
    unfold CapCanonical at hcan; simp only [hie] at hcan
    have ⟨hlo, hhi⟩ := (extractLsb_13_12_lt (c.T - c.B)).2 hcan.2.2.2.2
    rw [htop_eq]
    constructor
    · calc 2 ^ (E + 12) = 2 ^ 12 * 2 ^ E := by rw [Nat.add_comm, Nat.pow_add]
        _ ≤ (c.T - c.B).toNat * 2 ^ E := Nat.mul_le_mul_right _ hlo
        _ = base.toNat + (c.T - c.B).toNat * 2 ^ E - base.toNat := by omega
    · calc base.toNat + (c.T - c.B).toNat * 2 ^ E - base.toNat = (c.T - c.B).toNat * 2 ^ E := by omega
        _ < 2 ^ 13 * 2 ^ E := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos E)
        _ = 2 ^ (E + 13) := by rw [Nat.add_comm, Nat.pow_add]

/-- `getCapLength` never fails its internal `sail_assert (top ≥b base)` on any canonical,
    non-malformed capability. -/
theorem getCapLength_canonical_ok (c : Capability) (hcan : CapCanonical c)
    (hm : capIsMalformed c = false) (s : State) :
    ∃ b t : Nat, capBounds c = some (b, t) ∧ b ≤ t ∧
      (getCapLength c).run s = EStateM.Result.ok (t - b) s := by
  obtain ⟨b, t, hcb, _, _, _, _, _, _, hle, _⟩ := getCapBounds_canonical_spec c hcan hm
  have hgb : (getCapBounds c).run s = EStateM.Result.ok (some (b, t)) s :=
    getCapBounds_run_of_capBounds hcb s
  refine ⟨b, t, hcb, hle, ?_⟩
  unfold getCapLength
  rw [esm_bind_ok hgb]
  have hge : (t ≥b b) = true := decide_eq_true (by omega)
  simp only [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert, hge,
             ↓reduceIte, Pure.pure, EStateM.pure]
  congr 1; omega

/-! ### 3. Exact Arithmetic Specification & Monotonicity of `setCapBounds`

We prove that for every valid range `base.toNat ≤ top.toNat`:
1. `setCapBounds` ALWAYS produces a `CapCanonical` capability.
2. Whenever the resulting capability is non-malformed, its decoded bounds are the exact
   floor/ceiling rounding of `[base, top]` to the alignment granule `2^s`, and `exact = true`
   holds if and only if both endpoints are already `2^s`-aligned.
3. Tightening any canonical, well-formed capability to an in-bounds sub-interval never widens
   its decoded bounds (`setCapBounds_monotonic_canonical`), eliminating any compression
   assumption on reachable capabilities. -/

private theorem countLeadingZeros_52_spec (x : BitVec 52) :
    BitVec.countLeadingZeros x ≤ 52 ∧
    (BitVec.countLeadingZeros x = 52 ↔ x = 0#52) ∧
    (BitVec.countLeadingZeros x < 52 →
      2 ^ (51 - BitVec.countLeadingZeros x) ≤ x.toNat ∧
      x.toNat < 2 ^ (52 - BitVec.countLeadingZeros x)) := by
  unfold BitVec.countLeadingZeros
  have hle : x.clz.toNat ≤ 52 := by
    have h := BitVec.clz_le (x := x)
    rw [BitVec.le_def] at h
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · constructor
    · intro h52
      have hbv : x.clz = BitVec.ofNat 52 52 := by
        apply BitVec.eq_of_toNat_eq; simpa using h52
      exact (BitVec.clz_eq_iff_eq_zero (x := x)).mp hbv
    · intro hx0
      have hbv := (BitVec.clz_eq_iff_eq_zero (x := x)).mpr hx0
      simpa using congrArg BitVec.toNat hbv
  · intro hlt
    have hne : x ≠ 0#52 := by
      intro hx0
      have hbv := (BitVec.clz_eq_iff_eq_zero (x := x)).mpr hx0
      have h52 : x.clz.toNat = 52 := by simpa using congrArg BitVec.toNat hbv
      omega
    exact ⟨BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by omega) hne,
           BitVec.toNat_lt_two_pow_sub_clz⟩

private theorem and_two_pow_sub_one_eq_mod (a n : Nat) : a &&& (2 ^ n - 1) = a % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  cases decide (i < n) <;> simp

private theorem ones_eq_allOnes (n : Nat) : ones (n := n) = BitVec.allOnes n := by
  unfold ones sail_ones Complement.complement
  rw [BitVec.zero_eq]
  apply BitVec.eq_of_toNat_eq
  change (~~~0#n).toNat = (BitVec.allOnes n).toNat
  rw [BitVec.toNat_not, BitVec.toNat_zero, BitVec.toNat_allOnes]
  simp

private theorem and_ones_ne_zero_iff {w : Nat} (x : BitVec w) (n : Nat) (hn : n ≤ w) :
    ((x &&& zero_extend (m := w) (ones (n := n))) != zeros (n := w)) =
      decide (x.toNat % 2 ^ n ≠ 0) := by
  have hones : (zero_extend (m := w) (ones (n := n))).toNat = 2 ^ n - 1 := by
    rw [ones_eq_allOnes]
    unfold zero_extend Sail.BitVec.zeroExtend
    rw [BitVec.toNat_setWidth, BitVec.toNat_allOnes]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos n) (by omega))
      (Nat.pow_le_pow_right (by omega) hn))
  have hand : (x &&& zero_extend (m := w) (ones (n := n))).toNat = x.toNat % 2 ^ n := by
    rw [BitVec.toNat_and, hones, and_two_pow_sub_one_eq_mod]
  have hzeros : (zeros (n := w)).toNat = 0 := by
    unfold zeros; rw [BitVec.zero_eq, BitVec.toNat_zero]
  cases h : decide (x.toNat % 2 ^ n ≠ 0)
  · have hm : x.toNat % 2 ^ n = 0 := by simpa using h
    have heq : x &&& zero_extend (m := w) (ones (n := n)) = zeros (n := w) := by
      apply BitVec.eq_of_toNat_eq; rw [hand, hzeros, hm]
    simp [heq]
  · have hm : x.toNat % 2 ^ n ≠ 0 := by simpa using h
    have hne : x &&& zero_extend (m := w) (ones (n := n)) ≠ zeros (n := w) := by
      intro heq; have := congrArg BitVec.toNat heq; rw [hand, hzeros] at this; exact hm this
    simp [hne]

private theorem shiftr_toNat {w : Nat} (x : BitVec w) (n : Nat) :
    (shiftr x n).toNat = x.toNat / 2 ^ n := by
  unfold shiftr
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem aHi_eq_bHi_of_rem8 (B rem : BitVec 14)
    (hB : Sail.BitVec.extractLsb B 2 0 = 0#3) (hrem : BitVec.ult rem 8#14 = true) :
    let R := B - (0b01#2 +++ zeros (n := 12))
    zopz0zI_u (B + rem) R = zopz0zI_u B R := by
  dsimp only
  rw [zopz0zI_u_eq_ult, zopz0zI_u_eq_ult]
  unfold Sail.BitVec.extractLsb at hB
  unfold zeros
  rw [BitVec.zero_eq]
  bv_decide

private theorem extractLsb_13_12_of_nat (v : BitVec 14) :
    (v.toNat < 2 ^ 12 → Sail.BitVec.extractLsb v 13 12 = 0#2) ∧
    (2 ^ 12 ≤ v.toNat → v.toNat < 2 ^ 13 → Sail.BitVec.extractLsb v 13 12 = 1#2) := by
  constructor
  · intro h
    have hult : BitVec.ult v 4096#14 = true := (BitVec.ult_iff_toNat_lt).mpr h
    unfold Sail.BitVec.extractLsb; bv_decide
  · intro h1 h2
    have hge : BitVec.ult v 4096#14 = false := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt]; simp; omega
    have hlt : BitVec.ult v 8192#14 = true := (BitVec.ult_iff_toNat_lt).mpr h2
    unfold Sail.BitVec.extractLsb; bv_decide

private theorem bit10_of_nat11 (x : BitVec 11) :
    (BitVec.access x 10 == 1#1) = decide (1024 ≤ x.toNat) := by
  unfold BitVec.access
  rw [getElem!_pos x 10 (by omega)]
  cases h : decide (1024 ≤ x.toNat)
  · have hlt : BitVec.ult x 1024#11 = true := by
      rw [BitVec.ult_iff_toNat_lt]; simp only [decide_eq_false_iff_not] at h; simpa using Nat.lt_of_not_ge h
    have : x[10] = false := by bv_decide
    simp [this]
  · have hge : BitVec.ult x 1024#11 = false := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt]; simp only [decide_eq_true_eq] at h; simp; omega
    have : x[10] = true := by bv_decide
    simp [this]

private theorem bit0_of_nat11 (x : BitVec 11) :
    (BitVec.access x 0 == 1#1) = decide (x.toNat % 2 = 1) := by
  unfold BitVec.access
  rw [getElem!_pos x 0 (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
  cases h : decide (x.toNat % 2 = 1) <;> simp_all

private theorem bit12_of_nat65 (x : BitVec 65) (hlt : x.toNat < 2 ^ 13) :
    (BitVec.access x 12 == 1#1) = decide (2 ^ 12 ≤ x.toNat) := by
  unfold BitVec.access
  rw [getElem!_pos x 12 (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have : x.toNat / 2 ^ 12 = 0 ∨ x.toNat / 2 ^ 12 = 1 := by omega
  rcases this with h0 | h1
  · rw [h0]; simp [show ¬(2 ^ 12 ≤ x.toNat) by omega]
  · rw [h1]; simp [show 2 ^ 12 ≤ x.toNat by omega]

private theorem mul_div_mul_add (n k m : Nat) :
    (n / (k * m)) * (k * m) + ((n / k) % m) * k = (n / k) * k := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm k m, ← Nat.mul_assoc, ← Nat.add_mul,
      Nat.mul_comm (n / k / m) m, Nat.div_add_mod]

private theorem base_decode_of_setCapBounds (base : BitVec 64) (E : Nat) (_hE : E ≤ 52)
    (ie : Bool) (hie : ie = false → E = 0) :
    let s : Nat := if ie then E + 3 else 0
    let B : BitVec 14 :=
      if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
      else Sail.BitVec.truncate base 14
    let a_mid : BitVec 14 := Sail.BitVec.truncate (shiftr base E) 14
    let R : BitVec 14 := B - (0b01#2 +++ zeros (n := 12))
    let aHi : Int := if zopz0zI_u a_mid R then 1 else 0
    let bHi : Int := if zopz0zI_u B R then 1 else 0
    let xb : BitVec 64 := BitVec.addInt (shiftr base (E + 14)) (bHi -i aHi)
    let base65 : BitVec 65 := Sail.BitVec.truncate (xb +++ (B +++ zeros (n := E))) 65
    (Sail.BitVec.extractLsb base65 63 0).toNat = (base.toNat / 2 ^ s) * 2 ^ s := by
  dsimp only
  have hB_toNat : (if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
                   else Sail.BitVec.truncate base 14).toNat =
      if ie then ((base.toNat / 2 ^ (E + 3)) % 2 ^ 11) * 8 else base.toNat % 2 ^ 14 := by
    cases ie
    · simp only [Bool.false_eq_true, ↓reduceIte, Sail.BitVec.truncate, BitVec.toNat_setWidth]
    · simp only [↓reduceIte, Sail.BitVec.truncate, BitVec.toNat_append, BitVec.toNat_setWidth,
                 shiftr_toNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.or_zero]
  have haHi_eq : zopz0zI_u (Sail.BitVec.truncate (shiftr base E) 14)
      ((if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
        else Sail.BitVec.truncate base 14) - (0b01#2 +++ zeros (n := 12))) =
      zopz0zI_u (if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
                 else Sail.BitVec.truncate base 14)
      ((if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
        else Sail.BitVec.truncate base 14) - (0b01#2 +++ zeros (n := 12))) := by
    cases ie
    · have hE0 := hie rfl; subst hE0
      have hsh0 : shiftr base 0 = base := by
        apply BitVec.eq_of_toNat_eq; rw [shiftr_toNat]; simp
      simp [hsh0]
    · simp only [↓reduceIte]
      let B0 : BitVec 14 := Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
      let rem : BitVec 14 := BitVec.ofNat 14 ((base.toNat / 2 ^ E) % 8)
      have hB0_low : Sail.BitVec.extractLsb B0 2 0 = 0#3 := by
        unfold B0 Sail.BitVec.extractLsb; bv_decide
      have hrem_lt : BitVec.ult rem 8#14 = true := by
        rw [BitVec.ult_iff_toNat_lt]; unfold rem; rw [BitVec.toNat_ofNat]; simp; omega
      have hamid_eq : Sail.BitVec.truncate (shiftr base E) 14 = B0 + rem := by
        apply BitVec.eq_of_toNat_eq
        unfold B0 rem Sail.BitVec.truncate
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_append, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, shiftr_toNat, shiftr_toNat, BitVec.toNat_ofNat]
        simp only [Nat.zero_mod, Nat.shiftLeft_eq, Nat.or_zero]
        have h1 : base.toNat / 2 ^ (E + 3) = (base.toNat / 2 ^ E) / 8 := by
          rw [Nat.pow_add, show 2 ^ 3 = 8 by decide, Nat.div_div_eq_div_mul]
        rw [h1]
        have hrem8 : (base.toNat / 2 ^ E) % 8 < 2 ^ 14 := by omega
        rw [Nat.mod_eq_of_lt hrem8]
        have hmod : ((base.toNat / 2 ^ E / 8) % 2048 * 8 + base.toNat / 2 ^ E % 8) % 16384 =
            base.toNat / 2 ^ E % 16384 := by
          have hdiv := Nat.div_add_mod (base.toNat / 2 ^ E) 8
          omega
        simpa using hmod.symm
      rw [hamid_eq]
      exact aHi_eq_bHi_of_rem8 B0 rem hB0_low hrem_lt
  have hxb_eq : BitVec.addInt (shiftr base (E + 14))
      ((if zopz0zI_u (if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
                      else Sail.BitVec.truncate base 14)
           ((if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
             else Sail.BitVec.truncate base 14) - (0b01#2 +++ zeros (n := 12)))
        then (1 : Int) else 0) -i
       (if zopz0zI_u (Sail.BitVec.truncate (shiftr base E) 14)
           ((if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
             else Sail.BitVec.truncate base 14) - (0b01#2 +++ zeros (n := 12)))
        then (1 : Int) else 0)) = shiftr base (E + 14) := by
    rw [haHi_eq]
    have hsub0 : ∀ x : Int, x -i x = 0 := fun x => Int.sub_self x
    rw [hsub0]
    apply BitVec.eq_of_toNat_eq
    change (shiftr base (E + 14) + BitVec.ofInt 64 0).toNat = (shiftr base (E + 14)).toNat
    rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [hxb_eq]
  have hbase65 : (Sail.BitVec.truncate (shiftr base (E + 14) +++
      ((if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
        else Sail.BitVec.truncate base 14) +++ zeros (n := E))) 65).toNat =
      ((base.toNat / 2 ^ (E + 14)) * 2 ^ (E + 14) +
       (if ie then ((base.toNat / 2 ^ (E + 3)) % 2 ^ 11) * 8 else base.toNat % 2 ^ 14) * 2 ^ E) % 2 ^ 65 := by
    rw [truncate_append_zeros_toNat, shiftr_toNat, hB_toNat]
  have hex_mod : (Sail.BitVec.extractLsb (Sail.BitVec.truncate (shiftr base (E + 14) +++
      ((if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
        else Sail.BitVec.truncate base 14) +++ zeros (n := E))) 65) 63 0).toNat =
      (Sail.BitVec.truncate (shiftr base (E + 14) +++
      ((if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
        else Sail.BitVec.truncate base 14) +++ zeros (n := E))) 65).toNat % 2 ^ 64 := by
    unfold Sail.BitVec.extractLsb; rw [BitVec.extractLsb_toNat]; simp
  rw [hex_mod, hbase65]
  cases ie
  · have hE0 := hie rfl; subst hE0
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.div_one]
    have hsplit : base.toNat / 2 ^ 14 * 2 ^ 14 + base.toNat % 2 ^ 14 = base.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod base.toNat (2 ^ 14)
    rw [hsplit, Nat.mod_eq_of_lt (Nat.lt_trans base.isLt (by decide)), Nat.mod_eq_of_lt base.isLt]
  · simp only [↓reduceIte]
    have hpow : 2 ^ (E + 14) = 2 ^ (E + 3) * 2 ^ 11 := by
      rw [← Nat.pow_add]
    have h8 : 8 * 2 ^ E = 2 ^ (E + 3) := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hsum : base.toNat / 2 ^ (E + 14) * 2 ^ (E + 14) +
        base.toNat / 2 ^ (E + 3) % 2 ^ 11 * 8 * 2 ^ E =
        (base.toNat / 2 ^ (E + 3)) * 2 ^ (E + 3) := by
      rw [Nat.mul_assoc _ 8, h8, hpow]
      exact mul_div_mul_add base.toNat (2 ^ (E + 3)) (2 ^ 11)
    rw [hsum]
    have hle64 : base.toNat / 2 ^ (E + 3) * 2 ^ (E + 3) < 2 ^ 64 := by
      have hdiv := Nat.div_mul_le_self base.toNat (2 ^ (E + 3))
      exact Nat.lt_of_le_of_lt hdiv base.isLt
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hle64 (by decide)), Nat.mod_eq_of_lt hle64]

private theorem ceil_div_spec (top s : Nat) (hs : 0 < s) :
    (top / s + if top % s ≠ 0 then 1 else 0) = (top + s - 1) / s := by
  have hdiv := Nat.div_add_mod top s
  have hrem := Nat.mod_lt top hs
  by_cases hm : top % s = 0
  · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
    have hnum : top + s - 1 = s * (top / s) + (s - 1) := by omega
    rw [hnum, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : s - 1 < s), Nat.add_zero]
  · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte]
    have hnum : top + s - 1 = s * (top / s + 1) + (top % s - 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hnum, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : top % s - 1 < s), Nat.add_zero]

private theorem nat_mod_mul_two (n a : Nat) :
    n % (a * 2) = n % a + a * (n / a % 2) := by
  have h1 := Nat.div_add_mod n (a * 2)
  have h2 := Nat.div_add_mod n a
  have h3 := Nat.div_add_mod (n / a) 2
  have hdiv : n / (a * 2) = n / a / 2 := (Nat.div_div_eq_div_mul n a 2).symm
  rw [hdiv] at h1
  rw [← h3] at h2
  have hmul : a * 2 * (n / a / 2) = a * (2 * (n / a / 2)) := Nat.mul_assoc a 2 _
  have hmul2 : a * (2 * (n / a / 2) + n / a % 2) = a * (2 * (n / a / 2)) + a * (n / a % 2) :=
    Nat.mul_add a _ _
  omega

private theorem capBounds_base_of_setCapBounds (cap : Capability) (base : BitVec 64)
    (E : Nat) (hE : E ≤ 52) (ie : Bool) (hie : ie = false → E = 0)
    (T : BitVec 14) (b1 t1 : Nat) :
    let B := if ie then Sail.BitVec.truncate (shiftr base (E + 3)) 11 +++ 0#3
             else Sail.BitVec.truncate base 14
    let c : Capability :=
      { cap with address := base, E := (E : Int), B := B, T := T, internal_exponent := ie }
    capIsMalformed c = false →
    capBounds c = some (b1, t1) →
    b1 = (base.toNat / 2 ^ (if ie then E + 3 else 0)) * 2 ^ (if ie then E + 3 else 0) := by
  intro B c hm hcb
  have hassert : ((E : Int) ≥b 0) = true := decide_eq_true (Int.natCast_nonneg E)
  have hcb_def : capBounds c =
      some ((Sail.BitVec.extractLsb (Sail.BitVec.truncate
        (BitVec.addInt (shiftr base (E + 14))
          ((if zopz0zI_u B (B - (0b01#2 +++ zeros (n := 12))) then 1 else 0) -i
           (if zopz0zI_u (Sail.BitVec.truncate (shiftr base E) 14) (B - (0b01#2 +++ zeros (n := 12))) then 1 else 0)) +++
         (B +++ zeros (n := E))) 65) 63 0).toNat, t1) := by
    unfold c at hm
    unfold capBounds getCapBounds getCapBoundsBits c at hcb ⊢
    simp only [capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
               sail_assert, PreSail.sail_assert, hassert, Pure.pure, EStateM.pure] at hcb ⊢
    cases hcb; rfl
  rw [hcb] at hcb_def
  have hb_eq := (Prod.mk.inj (Option.some.inj hcb_def)).1
  rw [hb_eq]
  exact base_decode_of_setCapBounds base E hE ie hie

/-- **Complete Exact Specification of `setCapBounds`**:
    For every capability `cap` and valid interval `base.toNat ≤ top.toNat`,
    let `(exact, newCap) := setCapBounds cap base top`. Then:
    1. `CapCanonical newCap` ALWAYS holds (even on overflow to `E = -11`).
    2. `newCap.address = base`.
    3. `newCap.internal_exponent = false ↔ top.toNat - base.toNat < 2^12`.
    4. Whenever `top.toNat - base.toNat < 2^64`, `0 ≤ newCap.E ≤ 52` (no exponent overflow).
    5. Whenever `0 ≤ newCap.E`, `exact = true ↔ (base.toNat % 2^s = 0 ∧ top.toNat % 2^s = 0)`
       and the exact exponent band holds.
    6. Whenever `capIsMalformed newCap = false`, `0 ≤ newCap.E ≤ 52` and `capBounds newCap`
       decodes the exact floor/ceiling rounding to `2^s`. -/
theorem setCapBounds_spec (cap : Capability) (base : BitVec 64) (top : BitVec 65)
    (hle : base.toNat ≤ top.toNat) :
    let res := setCapBounds cap base top
    let exact := res.1
    let newCap := res.2
    let E : Nat := newCap.E.toNat
    let s : Nat := if newCap.internal_exponent then E + 3 else 0
    CapCanonical newCap ∧
    newCap.address = base ∧
    (newCap.internal_exponent = false ↔ top.toNat - base.toNat < 2 ^ 12) ∧
    (top.toNat - base.toNat < 2 ^ 64 → 0 ≤ newCap.E ∧ newCap.E ≤ 52) ∧
    (0 ≤ newCap.E →
      (exact = true ↔ (base.toNat % 2 ^ s = 0 ∧ top.toNat % 2 ^ s = 0)) ∧
      (newCap.internal_exponent = true →
        (2 ^ (E + 12) ≤ top.toNat - base.toNat ∧ top.toNat - base.toNat < 2 ^ (E + 13)) ∨
        (1 ≤ E ∧ 2 ^ (E + 11) ≤ top.toNat - base.toNat ∧ top.toNat - base.toNat < 2 ^ (E + 12) ∧
         1024 ≤ (top.toNat + 2 ^ (E + 2) - 1) / 2 ^ (E + 2) - base.toNat / 2 ^ (E + 2)))) ∧
    (capIsMalformed newCap = false →
      0 ≤ newCap.E ∧ newCap.E ≤ 52 ∧
      capBounds newCap = some ((base.toNat / 2 ^ s) * 2 ^ s, ((top.toNat + 2 ^ s - 1) / 2 ^ s) * 2 ^ s)) := by
  let ext_base : BitVec 65 := 0#1 +++ base
  let length : BitVec 65 := top - ext_base
  have hext_nat : ext_base.toNat = base.toNat := by
    unfold ext_base; rw [BitVec.toNat_append]; simp
  have hlen_nat : length.toNat = top.toNat - base.toNat := by
    unfold length
    rw [BitVec.toNat_sub, hext_nat]
    have ht := top.isLt; omega
  let hi52 : BitVec 52 := Sail.BitVec.extractLsb length 64 13
  have hhi52_nat : hi52.toNat = length.toNat / 2 ^ 13 := by
    unfold hi52 Sail.BitVec.extractLsb
    rw [BitVec.extractLsb_toNat, Nat.shiftRight_eq_div_pow]
    have hlt := length.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have ⟨hclz_le, hclz_52, hclz_lt⟩ := countLeadingZeros_52_spec hi52
  let E0 : Nat := 52 - BitVec.countLeadingZeros hi52
  have hE0_le : E0 ≤ 52 := by omega
  have he_eq : (52 : Int) - (BitVec.countLeadingZeros hi52 : Int) = (E0 : Int) := by
    dsimp only [E0]; omega
  have he_nat3 : ((E0 : Int) + 3).toNat = E0 + 3 := by omega
  have he_nat4 : ((E0 : Int) + 3 + 1).toNat = E0 + 4 := by omega
  let ie : Bool := (E0 != 0) || ((BitVec.access length 12) == 1#1)
  have hie_iff : ie = false ↔ top.toNat - base.toNat < 2 ^ 12 := by
    unfold ie
    rw [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
    constructor
    · rintro ⟨hE0z, hb12⟩
      have hclz52 : BitVec.countLeadingZeros hi52 = 52 := by omega
      have hhi0 : hi52 = 0#52 := hclz_52.mp hclz52
      have hdiv0 : length.toNat / 2 ^ 13 = 0 := by rw [← hhi52_nat, hhi0]; rfl
      have hlt13 : length.toNat < 2 ^ 13 := by omega
      rw [bit12_of_nat65 length hlt13] at hb12
      simp only [decide_eq_false_iff_not] at hb12; omega
    · intro hlt12
      have hdiv0 : hi52.toNat = 0 := by rw [hhi52_nat]; omega
      have hhi0 : hi52 = 0#52 := by apply BitVec.eq_of_toNat_eq; simpa using hdiv0
      have hclz52 : BitVec.countLeadingZeros hi52 = 52 := hclz_52.mpr hhi0
      have hE0z : E0 = 0 := by omega
      refine ⟨hE0z, ?_⟩
      rw [bit12_of_nat65 length (by omega)]
      exact decide_eq_false (by omega)
  have hset_unfold : setCapBounds cap base top =
      (let Bbits := Sail.BitVec.truncate base 14
       let Tbits := Sail.BitVec.truncate top 14
       let (Bbits, Tbits, incE, lsb, lst) : (BitVec 14 × BitVec 14 × Bool × Bool × Bool) :=
         if ie then
           let B_ie := Sail.BitVec.truncate (shiftr base (E0 + 3)) 11
           let T_ie := Sail.BitVec.truncate (shiftr top (E0 + 3)) 11
           let maskLo : BitVec 65 := zero_extend (m := 65) (ones (n := E0 + 3))
           let lsb := (ext_base &&& maskLo) != zeros (n := 65)
           let lst := (top &&& maskLo) != zeros (n := 65)
           let T_ie := if lst then BitVec.addInt T_ie 1 else T_ie
           let len_ie := T_ie - B_ie
           let (B_ie, T_ie, incE, lsb, lst) :=
             if (BitVec.access len_ie 10) == 1#1 then
               let lsb := lsb || ((BitVec.access B_ie 0) == 1#1)
               let lst := lst || ((BitVec.access T_ie 0) == 1#1)
               let B_ie := Sail.BitVec.truncate (shiftr base (E0 + 4)) 11
               let T_ie := BitVec.addInt (Sail.BitVec.truncate (shiftr top (E0 + 4)) 11) ((if lst then (1 : Nat) else 0) : Nat)
               (B_ie, T_ie, true, lsb, lst)
             else (B_ie, T_ie, false, lsb, lst)
           (B_ie +++ 0#3, T_ie +++ 0#3, incE, lsb, lst)
         else (Bbits, Tbits, false, false, false)
       let newCap :=
         { cap with address := base,
                    E := if incE then (if ((E0 : Int) + 1 ≤b 52) then (E0 : Int) + 1 else -11) else (E0 : Int),
                    B := Bbits, T := Tbits, internal_exponent := ie }
       (!(lsb || lst), newCap)) := by
    let eRaw : Int := (52 : Int) - (BitVec.countLeadingZeros hi52 : Int)
    have hlhs : setCapBounds cap base top =
        (let Bbits := Sail.BitVec.truncate base 14
         let Tbits := Sail.BitVec.truncate top 14
         let ieRaw := (eRaw != 0) || (true && ((BitVec.access length 12) == 1#1))
         let (Bbits, Tbits, incE, lsb, lst) : (BitVec 14 × BitVec 14 × Bool × Bool × Bool) :=
           if ieRaw then
             let B_ie := Sail.BitVec.truncate (shiftr base (eRaw + 3).toNat) 11
             let T_ie := Sail.BitVec.truncate (shiftr top (eRaw + 3).toNat) 11
             let maskLo : BitVec 65 := zero_extend (m := 65) (ones (n := (eRaw + 3).toNat))
             let lsb := (ext_base &&& maskLo) != zeros (n := 65)
             let lst := (top &&& maskLo) != zeros (n := 65)
             let T_ie := if lst then BitVec.addInt T_ie 1 else T_ie
             let len_ie := T_ie - B_ie
             let (B_ie, T_ie, incE, lsb, lst) :=
               if (BitVec.access len_ie 10) == 1#1 then
                 let lsb := lsb || ((BitVec.access B_ie 0) == 1#1)
                 let lst := lst || ((BitVec.access T_ie 0) == 1#1)
                 let B_ie := Sail.BitVec.truncate (shiftr base (eRaw + 3 + 1).toNat) 11
                 let T_ie := BitVec.addInt (Sail.BitVec.truncate (shiftr top (eRaw + 3 + 1).toNat) 11) ((if lst then (1 : Nat) else 0) : Nat)
                 (B_ie, T_ie, true, lsb, lst)
               else (B_ie, T_ie, false, lsb, lst)
             (B_ie +++ zeros (n := 3), T_ie +++ zeros (n := 3), incE, lsb, lst)
           else (Bbits, Tbits, false, false, false)
         let newCap :=
           { cap with address := base,
                      E := if incE then (if (eRaw + 1 ≤b 52) then eRaw + 1 else -11) else eRaw,
                      B := Bbits, T := Tbits, internal_exponent := ieRaw }
         (!(lsb || lst), newCap)) := rfl
    rw [hlhs]
    have h03 : zeros (n := 3) = 0#3 := BitVec.zero_eq (n := 3)
    have he_raw : eRaw = (E0 : Int) := he_eq
    have hones : zero_extend (m := 65) (ones (n := (eRaw + 3).toNat)) =
        zero_extend (m := 65) (ones (n := E0 + 3)) :=
      congrArg (fun n => zero_extend (m := 65) (ones (n := n))) (by rw [he_raw, he_nat3])
    have hie_eq : (((E0 : Int) != 0) || (true && ((BitVec.access length 12) == 1#1))) = ie := by
      unfold ie; cases E0 <;> rfl
    simp only [hones, he_raw, he_nat3, he_nat4, h03, hie_eq]
  rw [hset_unfold]
  cases hie_val : ie
  · -- Case 1: internal_exponent = false (length < 2^12, E = 0, exact = true)
    have hlt12 : top.toNat - base.toNat < 2 ^ 12 := hie_iff.mp hie_val
    have hE0z : E0 = 0 := by
      unfold ie at hie_val; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hie_val; exact hie_val.1
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.not_false]
    have hsub_nat : (Sail.BitVec.truncate top 14 - Sail.BitVec.truncate base 14).toNat = top.toNat - base.toNat := by
      unfold Sail.BitVec.truncate
      have hsub := BitVec.toNat_sub (Sail.BitVec.truncate top 14) (Sail.BitVec.truncate base 14)
      unfold Sail.BitVec.truncate at hsub
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at hsub
      rw [hsub]
      have h1 : top.toNat = base.toNat + (top.toNat - base.toNat) := by omega
      rw [h1]; omega
    let c_lo : Capability :=
      { cap with address := base, E := (E0 : Int),
                 B := Sail.BitVec.truncate base 14, T := Sail.BitVec.truncate top 14,
                 internal_exponent := false }
    have hcan : CapCanonical c_lo := by
      unfold CapCanonical c_lo; simp only [hE0z]
      exact ⟨rfl, (extractLsb_13_12_of_nat _).1 (by rw [hsub_nat]; exact hlt12)⟩
    refine ⟨hcan, trivial, by simp [hlt12], fun _ => ⟨by rw [hE0z]; decide, by rw [hE0z]; decide⟩,
            fun _ => ⟨by simp [Nat.pow_zero, Nat.mod_one], fun h => by cases h⟩, ?_⟩
    intro hm
    refine ⟨by rw [hE0z]; decide, by rw [hE0z]; decide, ?_⟩
    have hspec := getCapBounds_canonical_spec c_lo hcan hm
    obtain ⟨b1, t1, hcb, _, _, _, _, _, _, _, hlen_dec, _, _⟩ := hspec
    have hbase_dec : b1 = base.toNat := by
      have hassert : ((E0 : Int) ≥b 0) = true := decide_eq_true (by omega)
      have hcb_def : capBounds c_lo =
          some ((Sail.BitVec.extractLsb (Sail.BitVec.truncate
            (BitVec.addInt (shiftr base ((E0 : Int) +i 14))
              ((if zopz0zI_u (Sail.BitVec.truncate base 14) (Sail.BitVec.truncate base 14 - (0b01#2 +++ zeros (n := 12))) then 1 else 0) -i
               (if zopz0zI_u (Sail.BitVec.truncate (shiftr base (E0 : Int)) 14) (Sail.BitVec.truncate base 14 - (0b01#2 +++ zeros (n := 12))) then 1 else 0)) +++
             (Sail.BitVec.truncate base 14 +++ zeros (n := E0))) 65) 63 0).toNat, t1) := by
        unfold capBounds getCapBounds getCapBoundsBits c_lo at hcb ⊢
        simp only [capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
                   sail_assert, PreSail.sail_assert, hassert, Pure.pure, EStateM.pure] at hcb ⊢
        cases hcb; rfl
      have hdec := base_decode_of_setCapBounds base E0 hE0_le false (fun _ => hE0z)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.div_one, Nat.mul_one] at hdec
      rw [hcb] at hcb_def
      have hb_eq : b1 = (Sail.BitVec.extractLsb (Sail.BitVec.truncate
        (BitVec.addInt (shiftr base (E0 + 14))
          ((if zopz0zI_u (Sail.BitVec.truncate base 14) (Sail.BitVec.truncate base 14 - (0b01#2 +++ zeros (n := 12))) then 1 else 0) -i
           (if zopz0zI_u (Sail.BitVec.truncate (shiftr base E0) 14) (Sail.BitVec.truncate base 14 - (0b01#2 +++ zeros (n := 12))) then 1 else 0)) +++
         (Sail.BitVec.truncate base 14 +++ zeros (n := E0))) 65) 63 0).toNat := by
        simpa [hE0z] using (Prod.mk.inj (Option.some.inj hcb_def)).1
      rw [hb_eq]; exact hdec
    have ht1 : t1 = top.toNat := by
      have hE0_nat : (Int.toNat (E0 : Int)) = 0 := by omega
      rw [hE0_nat, Nat.pow_zero, Nat.mul_one, hsub_nat, hbase_dec] at hlen_dec
      omega
    simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.add_sub_cancel]
    rw [hcb, hbase_dec, ht1]
  · -- Case 2: internal_exponent = true (2^(E0+12) ≤ top - base < 2^(E0+13))
    have hge12 : 2 ^ 12 ≤ top.toNat - base.toNat := by
      by_cases hlt : top.toNat - base.toNat < 2 ^ 12
      · exact absurd (hie_iff.mpr hlt) (by rw [hie_val]; decide)
      · exact Nat.le_of_not_lt hlt
    have hband : 2 ^ (E0 + 12) ≤ top.toNat - base.toNat ∧ top.toNat - base.toNat < 2 ^ (E0 + 13) := by
      by_cases hE0z : E0 = 0
      · have hclz52 : BitVec.countLeadingZeros hi52 = 52 := by omega
        have hhi0 : hi52 = 0#52 := hclz_52.mp hclz52
        have hdiv0 : length.toNat / 2 ^ 13 = 0 := by rw [← hhi52_nat, hhi0]; rfl
        rw [hE0z]; omega
      · have hlt52 : BitVec.countLeadingZeros hi52 < 52 := by omega
        have ⟨hlo, hhi⟩ := hclz_lt hlt52
        rw [hhi52_nat, hlen_nat] at hlo hhi
        have h1 : 51 - BitVec.countLeadingZeros hi52 = E0 - 1 := by omega
        have h2 : 52 - BitVec.countLeadingZeros hi52 = E0 := by omega
        rw [h1] at hlo; rw [h2] at hhi
        constructor
        · calc 2 ^ (E0 + 12) = 2 ^ (E0 - 1) * 2 ^ 13 := by rw [← Nat.pow_add]; congr 1; omega
            _ ≤ (top.toNat - base.toNat) / 2 ^ 13 * 2 ^ 13 := Nat.mul_le_mul_right _ hlo
            _ ≤ top.toNat - base.toNat := Nat.div_mul_le_self _ _
        · have hlt' : (top.toNat - base.toNat) / 2 ^ 13 + 1 ≤ 2 ^ E0 := hhi
          have hdiv := Nat.div_add_mod (top.toNat - base.toNat) (2 ^ 13)
          have hmod := Nat.mod_lt (top.toNat - base.toNat) (show 0 < 2 ^ 13 by decide)
          calc top.toNat - base.toNat
              < ((top.toNat - base.toNat) / 2 ^ 13 + 1) * 2 ^ 13 := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ 13)]; omega
            _ ≤ 2 ^ E0 * 2 ^ 13 := Nat.mul_le_mul_right _ hlt'
            _ = 2 ^ (E0 + 13) := (Nat.pow_add 2 E0 13).symm
    let s0 : Nat := E0 + 3
    have hs0_le : s0 ≤ 55 := by omega
    have hlsb0 : ((ext_base &&& zero_extend (m := 65) (ones (n := s0))) != zeros (n := 65)) =
        decide (base.toNat % 2 ^ s0 ≠ 0) := by
      rw [and_ones_ne_zero_iff ext_base s0 (by omega), hext_nat]
    have hlst0 : ((top &&& zero_extend (m := 65) (ones (n := s0))) != zeros (n := 65)) =
        decide (top.toNat % 2 ^ s0 ≠ 0) :=
      and_ones_ne_zero_iff top s0 (by omega)
    let qB0 := base.toNat / 2 ^ s0
    let qT0 := (top.toNat + 2 ^ s0 - 1) / 2 ^ s0
    have hqT0_eq : top.toNat / 2 ^ s0 + (if top.toNat % 2 ^ s0 ≠ 0 then 1 else 0) = qT0 :=
      ceil_div_spec top.toNat (2 ^ s0) (Nat.two_pow_pos s0)
    have hdiff0 : 512 ≤ qT0 - qB0 ∧ qT0 - qB0 ≤ 1025 := by
      have hp12 : 2 ^ (E0 + 12) = 512 * 2 ^ s0 := by
        rw [show 512 = 2 ^ 9 by decide, ← Nat.pow_add]; congr 1; omega
      have hp13 : 2 ^ (E0 + 13) = 1024 * 2 ^ s0 := by
        rw [show 1024 = 2 ^ 10 by decide, ← Nat.pow_add]; congr 1; omega
      have hb_div := Nat.div_add_mod base.toNat (2 ^ s0)
      have ht_div := Nat.div_add_mod top.toNat (2 ^ s0)
      have hb_rem := Nat.mod_lt base.toNat (Nat.two_pow_pos s0)
      have ht_rem := Nat.mod_lt top.toNat (Nat.two_pow_pos s0)
      have hpos := Nat.two_pow_pos s0
      have hqB_mul : qB0 * 2 ^ s0 ≤ base.toNat := Nat.div_mul_le_self _ _
      have hqB_hi : base.toNat < qB0 * 2 ^ s0 + 2 ^ s0 := by
        unfold qB0; rw [Nat.mul_comm (base.toNat / 2 ^ s0)]; omega
      have hqT_lo : top.toNat ≤ qT0 * 2 ^ s0 := by
        rw [← hqT0_eq]; split
        · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (top.toNat / 2 ^ s0)]; omega
        · rw [Nat.add_zero, Nat.mul_comm (top.toNat / 2 ^ s0)]; omega
      have hqT_hi : qT0 * 2 ^ s0 < top.toNat + 2 ^ s0 := by
        rw [← hqT0_eq]; split
        · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (top.toNat / 2 ^ s0)]; omega
        · rw [Nat.add_zero, Nat.mul_comm (top.toNat / 2 ^ s0)]; omega
      constructor
      · have hmul : 512 * 2 ^ s0 ≤ (qT0 - qB0) * 2 ^ s0 := by
          rw [Nat.sub_mul]; omega
        exact Nat.le_of_mul_le_mul_right hmul hpos
      · have h1026 : 1026 * 2 ^ s0 = 1024 * 2 ^ s0 + 2 ^ s0 + 2 ^ s0 := by omega
        have hmul : (qT0 - qB0) * 2 ^ s0 < 1026 * 2 ^ s0 := by
          rw [Nat.sub_mul, h1026]; omega
        have hlt := Nat.lt_of_mul_lt_mul_right hmul
        omega
    let B_ie0 : BitVec 11 := Sail.BitVec.truncate (shiftr base s0) 11
    let T_ie0 : BitVec 11 :=
      if decide (top.toNat % 2 ^ s0 ≠ 0) then
        BitVec.addInt (Sail.BitVec.truncate (shiftr top s0) 11) 1
      else Sail.BitVec.truncate (shiftr top s0) 11
    have hB_ie0_nat : B_ie0.toNat = qB0 % 2048 := by
      unfold B_ie0 Sail.BitVec.truncate; rw [BitVec.toNat_setWidth, shiftr_toNat]
    have hT_ie0_nat : T_ie0.toNat = qT0 % 2048 := by
      unfold T_ie0 Sail.BitVec.truncate
      rw [← hqT0_eq]
      cases h : decide (top.toNat % 2 ^ s0 ≠ 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, shiftr_toNat]
        simp only [decide_eq_false_iff_not] at h; simp [h]
      · simp only [↓reduceIte]
        simp only [decide_eq_true_eq] at h; simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
        change (BitVec.setWidth 11 (shiftr top s0) + BitVec.ofInt 11 1).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, shiftr_toNat]; simp [Nat.mod_add_mod]
    have hlen_ie0_nat : (T_ie0 - B_ie0).toNat = qT0 - qB0 := by
      rw [BitVec.toNat_sub, hT_ie0_nat, hB_ie0_nat]
      have hq : qT0 = qB0 + (qT0 - qB0) := by omega
      rw [hq]; omega
    have hinc_iff : ((BitVec.access (T_ie0 - B_ie0) 10) == 1#1) = decide (1024 ≤ qT0 - qB0) := by
      rw [bit10_of_nat11, hlen_ie0_nat]
    dsimp only
    simp only [↓reduceIte, hlsb0, hlst0]
    by_cases hinc : 1024 ≤ qT0 - qB0
    · -- Subcase 2b: incE = true (qT0 - qB0 ∈ {1024, 1025}, shift s1 = E0 + 4)
      have hinc_t : ((BitVec.access (T_ie0 - B_ie0) 10) == 1#1) = true := by
        rw [hinc_iff]; exact decide_eq_true hinc
      let s1 : Nat := E0 + 4
      let qB1 := base.toNat / 2 ^ s1
      let qT1 := (top.toNat + 2 ^ s1 - 1) / 2 ^ s1
      have hlsb1 : (decide (base.toNat % 2 ^ s0 ≠ 0) || ((BitVec.access B_ie0 0) == 1#1)) =
          decide (base.toNat % 2 ^ s1 ≠ 0) := by
        rw [bit0_of_nat11, hB_ie0_nat]
        have hs1_eq : 2 ^ s1 = 2 ^ s0 * 2 := by rw [show s1 = s0 + 1 by omega, Nat.pow_succ]
        have hrem : base.toNat % (2 ^ s0 * 2) = base.toNat % 2 ^ s0 + 2 ^ s0 * (qB0 % 2) :=
          nat_mod_mul_two base.toNat (2 ^ s0)
        rw [hs1_eq, hrem]
        have h2048 : qB0 % 2048 % 2 = qB0 % 2 := by omega
        rw [h2048]
        have hpos := Nat.two_pow_pos s0
        by_cases h1 : base.toNat % 2 ^ s0 = 0 <;> by_cases h2 : qB0 % 2 = 0
        · simp only [h1, h2, ne_eq, not_true_eq_false, decide_false, Nat.mul_zero, Nat.add_zero]; rfl
        · have hne : base.toNat % 2 ^ s0 + 2 ^ s0 * (qB0 % 2) ≠ 0 := by
            have : qB0 % 2 = 1 := by omega
            rw [this, Nat.mul_one]; omega
          rw [decide_eq_false (by omega), decide_eq_true (by omega : qB0 % 2 = 1), decide_eq_true hne]; rfl
        · have hne : base.toNat % 2 ^ s0 + 2 ^ s0 * (qB0 % 2) ≠ 0 := by omega
          rw [decide_eq_true h1, decide_eq_true hne]; rfl
        · have hne : base.toNat % 2 ^ s0 + 2 ^ s0 * (qB0 % 2) ≠ 0 := by omega
          rw [decide_eq_true h1, decide_eq_true hne]; rfl
      have hlst1 : (decide (top.toNat % 2 ^ s0 ≠ 0) || ((BitVec.access T_ie0 0) == 1#1)) =
          decide (top.toNat % 2 ^ s1 ≠ 0) := by
        rw [bit0_of_nat11, hT_ie0_nat]
        have hs1_eq : 2 ^ s1 = 2 ^ s0 * 2 := by rw [show s1 = s0 + 1 by omega, Nat.pow_succ]
        have hrem : top.toNat % (2 ^ s0 * 2) = top.toNat % 2 ^ s0 + 2 ^ s0 * ((top.toNat / 2 ^ s0) % 2) :=
          nat_mod_mul_two top.toNat (2 ^ s0)
        rw [hs1_eq, hrem]
        have h2048 : qT0 % 2048 % 2 = qT0 % 2 := by omega
        rw [h2048, ← hqT0_eq]
        have hpos := Nat.two_pow_pos s0
        by_cases h1 : top.toNat % 2 ^ s0 = 0 <;> by_cases h2 : (top.toNat / 2 ^ s0) % 2 = 0
        · simp only [h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero, Nat.mul_zero, decide_false]
          rfl
        · have hmod1 : top.toNat / 2 ^ s0 % 2 = 1 := by omega
          have hne0 : 0 + 2 ^ s0 * (top.toNat / 2 ^ s0 % 2) ≠ 0 := by
            rw [hmod1, Nat.mul_one]; omega
          simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
          rw [decide_eq_true hmod1, decide_eq_true hne0]; rfl
        · have hne : top.toNat % 2 ^ s0 + 2 ^ s0 * (top.toNat / 2 ^ s0 % 2) ≠ 0 := by omega
          rw [decide_eq_true h1, decide_eq_true hne]; rfl
        · have hne : top.toNat % 2 ^ s0 + 2 ^ s0 * (top.toNat / 2 ^ s0 % 2) ≠ 0 := by omega
          rw [decide_eq_true h1, decide_eq_true hne]; rfl
      have hqB1_eq : qB1 = qB0 / 2 := by
        unfold qB1 qB0; rw [show s1 = s0 + 1 by omega, Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hqT1_eq : qT1 = (qT0 + 1) / 2 := by
        unfold qT1
        have h1 := ceil_div_spec top.toNat (2 ^ s1) (Nat.two_pow_pos s1)
        rw [← h1, ← hqT0_eq]
        have hs1_eq : 2 ^ s1 = 2 ^ s0 * 2 := by rw [show s1 = s0 + 1 by omega, Nat.pow_succ]
        have hdiv : top.toNat / 2 ^ s1 = (top.toNat / 2 ^ s0) / 2 := by
          rw [hs1_eq, Nat.div_div_eq_div_mul]
        have hrem : top.toNat % 2 ^ s1 = top.toNat % 2 ^ s0 + 2 ^ s0 * ((top.toNat / 2 ^ s0) % 2) := by
          rw [hs1_eq]; exact nat_mod_mul_two top.toNat (2 ^ s0)
        rw [hdiv, hrem]
        have hpos := Nat.two_pow_pos s0
        by_cases h0 : top.toNat % 2 ^ s0 = 0 <;> by_cases h2 : (top.toNat / 2 ^ s0) % 2 = 0
        · simp only [h0, h2, ne_eq, not_true_eq_false, ↓reduceIte, Nat.mul_zero, Nat.add_zero]; omega
        · have hmod1 : top.toNat / 2 ^ s0 % 2 = 1 := by omega
          have hne : top.toNat % 2 ^ s0 + 2 ^ s0 * (top.toNat / 2 ^ s0 % 2) ≠ 0 := by
            rw [hmod1, Nat.mul_one]; omega
          have hite0 : (if top.toNat % 2 ^ s0 ≠ 0 then 1 else 0) = 0 := by split <;> omega
          have hite1 : (if top.toNat % 2 ^ s0 + 2 ^ s0 * (top.toNat / 2 ^ s0 % 2) ≠ 0 then 1 else 0) = 1 := by
            split <;> omega
          rw [hite0, hite1, Nat.add_zero]
          have hdm := Nat.div_add_mod (top.toNat / 2 ^ s0) 2
          omega
        · have hne : top.toNat % 2 ^ s0 + 2 ^ s0 * (top.toNat / 2 ^ s0 % 2) ≠ 0 := by omega
          simp only [h0, hne, ne_eq, not_false_eq_true, ↓reduceIte]; omega
        · have hne : top.toNat % 2 ^ s0 + 2 ^ s0 * (top.toNat / 2 ^ s0 % 2) ≠ 0 := by omega
          simp only [h0, hne, ne_eq, not_false_eq_true, ↓reduceIte]; omega
      have hdiff1 : 512 ≤ qT1 - qB1 ∧ qT1 - qB1 ≤ 513 := by omega
      let B_ie1 : BitVec 11 := Sail.BitVec.truncate (shiftr base s1) 11
      let T_ie1 : BitVec 11 :=
        BitVec.addInt (Sail.BitVec.truncate (shiftr top s1) 11) ((if decide (top.toNat % 2 ^ s1 ≠ 0) then (1 : Nat) else 0) : Nat)
      have hT_ie1_nat : T_ie1.toNat = qT1 % 2048 := by
        unfold T_ie1 qT1 Sail.BitVec.truncate
        rw [← ceil_div_spec top.toNat (2 ^ s1) (Nat.two_pow_pos s1)]
        cases h : decide (top.toNat % 2 ^ s1 ≠ 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [decide_eq_false_iff_not] at h; simp only [h, ↓reduceIte, Nat.add_zero]
          change (BitVec.setWidth 11 (shiftr top s1) + BitVec.ofInt 11 0).toNat = _
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, shiftr_toNat]; simp
        · simp only [↓reduceIte]
          simp only [decide_eq_true_eq] at h; simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
          change (BitVec.setWidth 11 (shiftr top s1) + BitVec.ofInt 11 1).toNat = _
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, shiftr_toNat]; simp [Nat.mod_add_mod]
      have hB_ie1_nat : B_ie1.toNat = qB1 % 2048 := by
        unfold B_ie1 Sail.BitVec.truncate; rw [BitVec.toNat_setWidth, shiftr_toNat]
      have hTB1_nat : ((T_ie1 +++ 0#3) - (B_ie1 +++ 0#3)).toNat = 8 * (qT1 - qB1) := by
        have hsub := BitVec.toNat_sub (T_ie1 +++ 0#3) (B_ie1 +++ 0#3)
        rw [hsub, BitVec.toNat_append, BitVec.toNat_append, hT_ie1_nat, hB_ie1_nat]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.or_zero]
        have hq : qT1 = qB1 + (qT1 - qB1) := by omega
        rw [hq]; omega
      let c1 : Capability :=
        { cap with address := base,
                   E := if ((E0 : Int) + 1 ≤b 52) then (E0 : Int) + 1 else -11,
                   B := B_ie1 +++ 0#3, T := T_ie1 +++ 0#3, internal_exponent := true }
      have hcan1 : CapCanonical c1 := by
        unfold CapCanonical c1
        dsimp only [Functions.cap_min_E, Functions.cap_max_E, Functions.cap_addr_width,
                    Functions.cap_mantissa_width, Functions.cap_mantissa_width_64]
        refine ⟨?_, ?_, by unfold Sail.BitVec.extractLsb; bv_decide,
                by unfold Sail.BitVec.extractLsb; bv_decide,
                (extractLsb_13_12_of_nat _).2 (by rw [hTB1_nat]; omega) (by rw [hTB1_nat]; omega)⟩
        · split
          · rename_i hc; simp only [decide_eq_true_eq] at hc; omega
          · decide
        · split
          · rename_i hc; simp only [decide_eq_true_eq] at hc; omega
          · decide
      dsimp only [s0]
      dsimp only [T_ie0, B_ie0, s0] at hinc_t hlsb1 hlst1
      simp only [hinc_t, ↓reduceIte, hlsb1, hlst1]
      refine ⟨hcan1, trivial, by simp; omega, ?_, ?_, ?_⟩
      · intro hlt64
        have hE0_lt52 : E0 < 52 := by
          rcases Nat.lt_or_ge E0 52 with hlt | hge
          · exact hlt
          · have : E0 = 52 := by omega
            rw [this] at hband; omega
        have hcond : ((E0 : Int) + 1 ≤b 52) = true := decide_eq_true (by omega)
        rw [hcond]; simp only [↓reduceIte]
        have hnn : (0 : Int) ≤ (E0 : Int) := Int.natCast_nonneg E0
        have hlt : (E0 : Int) < 52 := Int.ofNat_lt.mpr hE0_lt52
        exact ⟨Int.add_nonneg hnn (by decide), Int.add_one_le_iff.mpr hlt⟩
      · intro hnonneg
        have hE0_lt52 : E0 < 52 := by
          rcases Nat.lt_or_ge E0 52 with hlt | hge
          · exact hlt
          · have hcond : ((E0 : Int) + 1 ≤b 52) = false := decide_eq_false (by omega)
            rw [hcond] at hnonneg; simp at hnonneg
        have hcond : ((E0 : Int) + 1 ≤b 52) = true := decide_eq_true (by omega)
        have hE_nat : (Int.toNat (if ((E0 : Int) + 1 ≤b 52) then (E0 : Int) + 1 else -11)) = E0 + 1 := by
          rw [hcond]; simp
        refine ⟨?_, ?_⟩
        · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Classical.not_not, hE_nat]; rfl
        · intro _; right; rw [hE_nat]; exact ⟨by omega, hband.1, hband.2, hinc⟩
      · intro hm
        have hE0_lt52 : E0 < 52 := by
          rcases Nat.lt_or_ge E0 52 with hlt | hge52
          · exact hlt
          · have hcond : ((E0 : Int) + 1 ≤b 52) = false := decide_eq_false (by omega)
            unfold capIsMalformed boundsMalformed at hm
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, Bool.true_and] at hm
            simp at hm
        have hcond : ((E0 : Int) + 1 ≤b 52) = true := decide_eq_true (by omega)
        have hE_nat : (Int.toNat (if ((E0 : Int) + 1 ≤b 52) then (E0 : Int) + 1 else -11)) = E0 + 1 := by
          rw [hcond]; simp
        have hspec := getCapBounds_canonical_spec c1 hcan1 hm
        obtain ⟨b1, t1, hcb, hE_lo, hE_hi, _, _, _, _, _, hlen_dec, _, _⟩ := hspec
        have hbase_dec : b1 = qB1 * 2 ^ s1 := by
          have hc1_eq : c1 =
              { cap with address := base, E := ((E0 + 1 : Nat) : Int),
                         B := B_ie1 +++ 0#3, T := T_ie1 +++ 0#3, internal_exponent := true } := by
            unfold c1; simp only [hcond, ↓reduceIte, Int.natCast_add, Int.natCast_one]
          have hm1 : capIsMalformed
              { cap with address := base, E := ((E0 + 1 : Nat) : Int),
                         B := B_ie1 +++ 0#3, T := T_ie1 +++ 0#3, internal_exponent := true } = false := by
            have h : capIsMalformed c1 = false := hm
            rwa [hc1_eq] at h
          have hcb1 : capBounds
              { cap with address := base, E := ((E0 + 1 : Nat) : Int),
                         B := B_ie1 +++ 0#3, T := T_ie1 +++ 0#3, internal_exponent := true } = some (b1, t1) := by
            rwa [hc1_eq] at hcb
          have hdec := capBounds_base_of_setCapBounds cap base (E0 + 1) (by omega) true (fun h => by cases h)
            (T_ie1 +++ 0#3) b1 t1 hm1 hcb1
          simpa [qB1, s1] using hdec
        have ht1 : t1 = qT1 * 2 ^ s1 := by
          rw [hE_nat, hTB1_nat, hbase_dec] at hlen_dec
          have hmul : 8 * (qT1 - qB1) * 2 ^ (E0 + 1) = (qT1 - qB1) * 2 ^ s1 := by
            rw [show s1 = (E0 + 1) + 3 by omega, Nat.pow_add 2 (E0 + 1) 3, show 2 ^ 3 = 8 by decide,
                Nat.mul_right_comm, Nat.mul_comm 8, Nat.mul_comm (2 ^ (E0 + 1) * 8)]
          rw [hmul, Nat.sub_mul] at hlen_dec
          have hle_q : qB1 * 2 ^ s1 ≤ qT1 * 2 ^ s1 := Nat.mul_le_mul_right _ (by omega)
          omega
        exact ⟨hE_lo, hE_hi, by rw [hcb, hbase_dec, ht1, hE_nat]⟩
    · -- Subcase 2a: incE = false (512 ≤ qT0 - qB0 ≤ 1023, shift s0 = E0 + 3)
      have hinc_f : ((BitVec.access (T_ie0 - B_ie0) 10) == 1#1) = false := by
        rw [hinc_iff]; exact decide_eq_false hinc
      have hTB0_nat : ((T_ie0 +++ 0#3) - (B_ie0 +++ 0#3)).toNat = 8 * (qT0 - qB0) := by
        have hsub := BitVec.toNat_sub (T_ie0 +++ 0#3) (B_ie0 +++ 0#3)
        rw [hsub, BitVec.toNat_append, BitVec.toNat_append, hT_ie0_nat, hB_ie0_nat]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.or_zero]
        have hq : qT0 = qB0 + (qT0 - qB0) := by omega
        rw [hq]; omega
      let c0 : Capability :=
        { cap with address := base, E := (E0 : Int),
                   B := B_ie0 +++ 0#3, T := T_ie0 +++ 0#3, internal_exponent := true }
      have hcan0 : CapCanonical c0 := by
        unfold CapCanonical c0
        exact ⟨Int.le_trans (by decide) (Int.natCast_nonneg E0), Int.ofNat_le.mpr hE0_le,
               by unfold Sail.BitVec.extractLsb; bv_decide,
               by unfold Sail.BitVec.extractLsb; bv_decide,
               (extractLsb_13_12_of_nat _).2 (by rw [hTB0_nat]; omega) (by rw [hTB0_nat]; omega)⟩
      dsimp only [s0]
      dsimp only [T_ie0, B_ie0, s0] at hinc_f
      simp only [hinc_f, Bool.false_eq_true, ↓reduceIte]
      have hE_nat : (Int.toNat (E0 : Int)) = E0 := by omega
      refine ⟨hcan0, trivial, by simp; omega, fun _ => ⟨Int.natCast_nonneg E0, Int.ofNat_le.mpr hE0_le⟩, ?_, ?_⟩
      · intro _
        refine ⟨?_, fun _ => Or.inl (by rw [hE_nat]; exact hband)⟩
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Classical.not_not, hE_nat]
      · intro hm
        have hspec := getCapBounds_canonical_spec c0 hcan0 hm
        obtain ⟨b1, t1, hcb, hE_lo, hE_hi, _, _, _, _, _, hlen_dec, _, _⟩ := hspec
        have hbase_dec : b1 = qB0 * 2 ^ s0 := by
          have hdec := capBounds_base_of_setCapBounds cap base E0 hE0_le true (fun h => by cases h)
            (T_ie0 +++ 0#3) b1 t1 hm hcb
          simpa [qB0, s0] using hdec
        have ht1 : t1 = qT0 * 2 ^ s0 := by
          rw [hE_nat, hTB0_nat, hbase_dec] at hlen_dec
          have hmul : 8 * (qT0 - qB0) * 2 ^ E0 = (qT0 - qB0) * 2 ^ s0 := by
            rw [show s0 = E0 + 3 by omega, Nat.pow_add 2 E0 3, show 2 ^ 3 = 8 by decide,
                Nat.mul_right_comm, Nat.mul_comm 8, Nat.mul_comm (2 ^ E0 * 8)]
          rw [hmul, Nat.sub_mul] at hlen_dec
          have hle_q : qB0 * 2 ^ s0 ≤ qT0 * 2 ^ s0 := Nat.mul_le_mul_right _ (by omega)
          omega
        exact ⟨hE_lo, hE_hi, by rw [hcb, hbase_dec, ht1, hE_nat]⟩

/-- `setCapBounds` always produces a `CapCanonical` capability on every valid `[base, top]`. -/
theorem capCanonical_setCapBounds (cap : Capability) (base : BitVec 64) (top : BitVec 65)
    (hle : base.toNat ≤ top.toNat) :
    CapCanonical (setCapBounds cap base top).2 :=
  (setCapBounds_spec cap base top hle).1

/-- **CHERI Concentrate Bounds Monotonicity (Assumption-Free on Canonical Capabilities)**:
    For every canonical, well-formed, tagged capability `c`, tightening its bounds with
    `setCapBounds` to any in-bounds sub-interval `[newBase, newBase + len]` (verified via
    `inCapBoundsNoWrap`) never widens the decoded bounds `[b2, t2]`. -/
theorem setCapBounds_monotonic_canonical
    (c newCap : Capability) (newBase : BitVec 64) (len : CapLenBits)
    (exact : Bool) (s s' : State)
    (hcan : CapCanonical c)
    (hwf : capWellFormed c) (htag : c.tag = true)
    (hin : (inCapBoundsNoWrap c newBase (BitVec.toNatInt len)).run s = EStateM.Result.ok true s')
    (hset : setCapBounds c newBase ((zero_extend (m := 65) newBase) + len) = (exact, newCap))
    (hm_new : capIsMalformed newCap = false) :
    ∃ b1 t1 b2 t2,
      capBounds newCap = some (b1, t1) ∧
      capBounds c = some (b2, t2) ∧
      b2 ≤ b1 ∧ t1 ≤ t2 := by
  have hm_c : capIsMalformed c = false := hwf htag
  obtain ⟨b2, t2, hcb_c, _, _, hb2_dvd, ht2_dvd, _, ht2_lt, hb2_le_t2, _, hlen_ie_f, hlen_ie_t⟩ :=
    getCapBounds_canonical_spec c hcan hm_c
  have hgb_c : (getCapBounds c).run s = EStateM.Result.ok (some (b2, t2)) s := by
    unfold capBounds at hcb_c
    cases h : (getCapBounds c).run default with
    | error _ _ => rw [h] at hcb_c; cases hcb_c
    | ok opt s0 => rw [h] at hcb_c; subst hcb_c; exact (pureSail_getCapBounds c).transfer h s
  unfold inCapBoundsNoWrap at hin
  rw [esm_bind_ok hgb_c] at hin
  simp only [Pure.pure, EStateM.pure, EStateM.run, EStateM.Result.ok.injEq, Bool.and_eq_true] at hin
  have hge_b2 : b2 ≤ newBase.toNat := by
    have h1 : (newBase.toNat : Int) ≥ (b2 : Int) := by simpa [BitVec.toNatInt] using hin.1.1
    omega
  have hle_t2 : newBase.toNat + len.toNat ≤ t2 := by
    have h2 : (newBase.toNat : Int) + (len.toNat : Int) ≤ (t2 : Int) := by
      have h := hin.1.2
      unfold BitVec.toNatInt at h
      exact of_decide_eq_true h
    omega
  let newTop : BitVec 65 := (zero_extend (m := 65) newBase) + len
  have htop_nat : newTop.toNat = newBase.toNat + len.toNat := by
    unfold newTop zero_extend Sail.BitVec.zeroExtend
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans newBase.isLt (by decide))]
    exact Nat.mod_eq_of_lt (by omega)
  have hle_bt : newBase.toNat ≤ newTop.toNat := by omega
  have hspec := setCapBounds_spec c newBase newTop hle_bt
  rw [hset] at hspec; dsimp only at hspec
  obtain ⟨_, _, hie_new_iff, _, hnonneg_new, hok⟩ := hspec
  obtain ⟨hE_lo_new, _, hcb_new⟩ := hok hm_new
  obtain ⟨_, hband_new⟩ := hnonneg_new hE_lo_new
  let s_old : Nat := if c.internal_exponent then c.E.toNat + 3 else 0
  let s_new : Nat := if newCap.internal_exponent then newCap.E.toNat + 3 else 0
  have hs_le : s_new ≤ s_old := by
    unfold s_new s_old
    cases hie_new : newCap.internal_exponent
    · simp
    · simp only [↓reduceIte]
      have hlen_ge12 : 2 ^ 12 ≤ newTop.toNat - newBase.toNat := by
        rcases Nat.lt_or_ge (newTop.toNat - newBase.toNat) (2 ^ 12) with hlt | hge
        · exact absurd (hie_new_iff.mpr hlt) (by rw [hie_new]; decide)
        · exact hge
      have hie_old : c.internal_exponent = true := by
        cases hc : c.internal_exponent
        · have hlt12 := hlen_ie_f hc; omega
        · rfl
      simp only [hie_old, ↓reduceIte]
      have ⟨_, ht2_hi⟩ := hlen_ie_t hie_old
      rcases hband_new hie_new with ⟨hlo, _⟩ | ⟨hE1, hlo, _, hinc⟩
      · have hlt_pow : 2 ^ (newCap.E.toNat + 12) < 2 ^ (c.E.toNat + 13) := by omega
        have hlt_exp : newCap.E.toNat + 12 < c.E.toNat + 13 :=
          (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_pow
        omega
      · have hlt_pow : 2 ^ (newCap.E.toNat + 11) < 2 ^ (c.E.toNat + 13) := by omega
        have hlt_exp : newCap.E.toNat + 11 < c.E.toNat + 13 :=
          (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_pow
        by_cases heq : newCap.E.toNat = c.E.toNat + 1
        · exfalso
          have hs_eq : newCap.E.toNat + 2 = c.E.toNat + 3 := by omega
          rw [hs_eq] at hinc
          simp only [hie_old, ↓reduceIte] at hb2_dvd ht2_dvd
          obtain ⟨kB, hkB⟩ := hb2_dvd
          obtain ⟨kT, hkT⟩ := ht2_dvd
          have hpos := Nat.two_pow_pos (c.E.toNat + 3)
          have hqB : kB ≤ newBase.toNat / 2 ^ (c.E.toNat + 3) := by
            rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm]; omega
          have hqT : (newTop.toNat + 2 ^ (c.E.toNat + 3) - 1) / 2 ^ (c.E.toNat + 3) ≤ kT := by
            have hlt : newTop.toNat + 2 ^ (c.E.toNat + 3) - 1 < (kT + 1) * 2 ^ (c.E.toNat + 3) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm kT]; omega
            have hdiv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
            omega
          have hgap : (kT - kB) * 2 ^ (c.E.toNat + 3) < 1024 * 2 ^ (c.E.toNat + 3) := by
            rw [Nat.sub_mul, Nat.mul_comm kT, Nat.mul_comm kB, ← hkT, ← hkB]
            calc t2 - b2 < 2 ^ (c.E.toNat + 13) := ht2_hi
              _ = 1024 * 2 ^ (c.E.toNat + 3) := by
                    rw [show 1024 = 2 ^ 10 by decide, ← Nat.pow_add]; congr 1; omega
          have hk_lt := Nat.lt_of_mul_lt_mul_right hgap
          omega
        · omega
  have hdvd_pow : 2 ^ s_new ∣ 2 ^ s_old := Nat.pow_dvd_pow 2 hs_le
  have hb2_d : 2 ^ s_new ∣ b2 := Nat.dvd_trans hdvd_pow hb2_dvd
  have ht2_d : 2 ^ s_new ∣ t2 := Nat.dvd_trans hdvd_pow ht2_dvd
  obtain ⟨mB, hmB⟩ := hb2_d
  obtain ⟨mT, hmT⟩ := ht2_d
  have hpos := Nat.two_pow_pos s_new
  refine ⟨(newBase.toNat / 2 ^ s_new) * 2 ^ s_new,
          ((newTop.toNat + 2 ^ s_new - 1) / 2 ^ s_new) * 2 ^ s_new,
          b2, t2, hcb_new, hcb_c, ?_, ?_⟩
  · have hmB_le : mB ≤ newBase.toNat / 2 ^ s_new := by
      rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm]; omega
    calc b2 = mB * 2 ^ s_new := by rw [hmB, Nat.mul_comm]
      _ ≤ (newBase.toNat / 2 ^ s_new) * 2 ^ s_new := Nat.mul_le_mul_right _ hmB_le
  · have hmT_ge : (newTop.toNat + 2 ^ s_new - 1) / 2 ^ s_new ≤ mT := by
      have hlt : newTop.toNat + 2 ^ s_new - 1 < (mT + 1) * 2 ^ s_new := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm mT]; omega
      have hdiv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      omega
    calc ((newTop.toNat + 2 ^ s_new - 1) / 2 ^ s_new) * 2 ^ s_new
        ≤ mT * 2 ^ s_new := Nat.mul_le_mul_right _ hmT_ge
      _ = t2 := by rw [hmT, Nat.mul_comm]

/-! ### 4. `YAMASK` (`getRepresentableAlignmentMask`) & `getRepresentableLength` Exactness

We prove that `getRepresentableAlignmentMask` (`YAMASK`) never fails its internal
`sail_assert (e ≥b 0)` for any 64-bit length, returns the exact alignment mask `2^64 - 2^s`,
guarantees exact `setCapBounds` for every mask-aligned `(base, len)` pair, and that
`getRepresentableLength` computes the exact rounded-up representable length. -/

private theorem mask_not_ones_toNat (s : Nat) (hs : s ≤ 64) :
    (Complement.complement (zero_extend (m := 64) (ones (n := s)))).toNat = 2 ^ 64 - 2 ^ s := by
  rw [ones_eq_allOnes]
  unfold Complement.complement zero_extend Sail.BitVec.zeroExtend
  change (~~~(BitVec.setWidth 64 (BitVec.allOnes s))).toNat = 2 ^ 64 - 2 ^ s
  rw [BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  have hlt : 2 ^ s - 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos s) (by omega)) (Nat.pow_le_pow_right (by omega) hs)
  rw [Nat.mod_eq_of_lt hlt]
  have hle : 2 ^ s ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hs
  have hpos := Nat.two_pow_pos s
  omega

private theorem and_mask_eq_self_iff (x : BitVec 64) (s : Nat) (hs : s ≤ 64) :
    x &&& Complement.complement (zero_extend (m := 64) (ones (n := s))) = x ↔
      x.toNat % 2 ^ s = 0 := by
  have hget : ∀ i < 64, (Complement.complement (zero_extend (m := 64) (ones (n := s)))).getLsbD i = decide (s ≤ i) := by
    intro i hi
    rw [ones_eq_allOnes]
    unfold Complement.complement zero_extend Sail.BitVec.zeroExtend
    change (~~~(BitVec.setWidth 64 (BitVec.allOnes s))).getLsbD i = decide (s ≤ i)
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi,
               decide_true, Bool.true_and]
    by_cases hsi : i < s
    · simp [hsi, show ¬(s ≤ i) by omega]
    · simp [hsi, show s ≤ i by omega]
  constructor
  · intro heq
    have hlow : ∀ i < s, x.toNat.testBit i = false := by
      intro i hi
      have h := congrArg (fun v => v.getLsbD i) heq
      rw [BitVec.getLsbD_and, hget i (by omega), decide_eq_false (by omega), Bool.and_false] at h
      simpa [BitVec.getLsbD] using h.symm
    have hmod : x.toNat % 2 ^ s = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hi : i < s
      · simp [hi, hlow i hi]
      · simp [hi]
    exact hmod
  · intro hmod
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hget i hi]
    by_cases hsi : s ≤ i
    · simp [hsi]
    · simp only [hsi, decide_false, Bool.and_false]
      have htest := congrArg (fun n => n.testBit i) hmod
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit, decide_eq_true (by omega), Bool.true_and] at htest
      simpa [BitVec.getLsbD] using htest.symm

/-- **`YAMASK` (`getRepresentableAlignmentMask`) Complete Specification**:
    For EVERY 64-bit length `len`:
    1. `getRepresentableAlignmentMask len` always succeeds (never fails `sail_assert (e ≥b 0)`).
    2. It returns `m = ~~~(zero_extend 64 (ones s))` where `s ≤ 55` is the alignment shift of
       `setCapBounds root_cap 0 len`, so `x &&& m = x ↔ x.toNat % 2^s = 0`.
    3. For ANY capability `cap` and `base : BitVec 64`, if `base &&& m = base`, `len &&& m = len`,
       and `base.toNat + len.toNat ≤ 2^64`, then `setCapBounds cap base ((0#1 +++ base) + (0#1 +++ len))`
       is **EXACT** (`exact = true`). -/
theorem getRepresentableAlignmentMask_spec (len : BitVec 64) (st : State) :
    let c := (setCapBounds root_cap (zeros (n := 64)) (0#1 +++ len)).2
    let s : Nat := if c.internal_exponent then c.E.toNat + 3 else 0
    let m : BitVec 64 := Complement.complement (zero_extend (m := 64) (ones (n := s)))
    s ≤ 55 ∧
    (getRepresentableAlignmentMask len).run st = EStateM.Result.ok m st ∧
    (∀ x : BitVec 64, x &&& m = x ↔ x.toNat % 2 ^ s = 0) ∧
    (∀ (cap : Capability) (base : BitVec 64),
      base &&& m = base → len &&& m = len → base.toNat + len.toNat ≤ 2 ^ 64 →
      (setCapBounds cap base ((0#1 +++ base) + (0#1 +++ len))).1 = true) := by
  have hzero_nat : (zeros (n := 64)).toNat = 0 := by unfold zeros; rw [BitVec.zero_eq, BitVec.toNat_zero]
  have htop_nat : (0#1 +++ len).toNat = len.toNat := by rw [BitVec.toNat_append]; simp
  have hspec := setCapBounds_spec root_cap (zeros (n := 64)) (0#1 +++ len) (by omega)
  dsimp only at hspec
  obtain ⟨_, _, hie_c_iff, hlt64_c, hnonneg_c, _⟩ := hspec
  let c := (setCapBounds root_cap (zeros (n := 64)) (0#1 +++ len)).2
  have ⟨hE_lo, hE_hi⟩ : 0 ≤ c.E ∧ c.E ≤ 52 := hlt64_c (by have := len.isLt; omega)
  obtain ⟨_, hband_c⟩ := hnonneg_c hE_lo
  let s : Nat := if c.internal_exponent then c.E.toNat + 3 else 0
  have hs_le : s ≤ 55 := by unfold s; cases c.internal_exponent <;> simp <;> omega
  have hrun : (getRepresentableAlignmentMask len).run st =
      EStateM.Result.ok (Complement.complement (zero_extend (m := 64) (ones (n := s)))) st := by
    unfold getRepresentableAlignmentMask
    have hc_eq : (setCapBounds root_cap (zeros (n := 64)) (0#1 +++ len)).2 = c := rfl
    cases hie : c.internal_exponent
    · have hs0 : s = 0 := by simp [s, hie]
      rw [hs0]
      dsimp only
      rw [hc_eq, hie]
      simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, EStateM.run]
      congr 1
    · have hs1 : s = c.E.toNat + 3 := by simp [s, hie]
      have hassert : (c.E ≥b 0) = true := by show decide (c.E ≥ 0) = true; exact decide_eq_true hE_lo
      have hxe : Functions.cap_xe_width = 3 := rfl
      have hE_eq : (c.E + Functions.cap_xe_width).toNat = c.E.toNat + 3 := by
        rw [hxe]
        exact Int.toNat_add hE_lo (by decide)
      rw [hs1]
      dsimp only
      rw [hc_eq, hie]
      simp only [↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
                 sail_assert, PreSail.sail_assert, hassert, Pure.pure, EStateM.pure]
      congr 1
      exact congrArg (fun n => Complement.complement (zero_extend (m := 64) (ones (n := n)))) hE_eq
  refine ⟨hs_le, hrun, fun x => and_mask_eq_self_iff x s (by omega), ?_⟩
  intro cap base hbase_m hlen_m hsum_le
  have hbase_dvd : base.toNat % 2 ^ s = 0 := (and_mask_eq_self_iff base s (by omega)).mp hbase_m
  have hlen_dvd : len.toNat % 2 ^ s = 0 := (and_mask_eq_self_iff len s (by omega)).mp hlen_m
  let top : BitVec 65 := (0#1 +++ base) + (0#1 +++ len)
  have htop_eq : top.toNat = base.toNat + len.toNat := by
    unfold top; rw [BitVec.toNat_add, BitVec.toNat_append, BitVec.toNat_append]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    exact Nat.mod_eq_of_lt (by omega)
  have htop_dvd : top.toNat % 2 ^ s = 0 := by
    rw [htop_eq, Nat.add_mod, hbase_dvd, hlen_dvd]; simp
  have hspec2 := setCapBounds_spec cap base top (by omega)
  dsimp only at hspec2
  obtain ⟨_, _, hie2_iff, hlt64_2, hnonneg_2, _⟩ := hspec2
  have ⟨hE2_lo, _⟩ := hlt64_2 (by have := len.isLt; omega)
  obtain ⟨hexact2, hband2⟩ := hnonneg_2 hE2_lo
  let c2 := (setCapBounds cap base top).2
  let s2 : Nat := if c2.internal_exponent then c2.E.toNat + 3 else 0
  have hs2_eq : s2 = s := by
    unfold s2 s
    cases hie : c.internal_exponent
    · have hlt12 : len.toNat < 2 ^ 12 := by have := hie_c_iff.mp hie; omega
      have hie2 : c2.internal_exponent = false := hie2_iff.mpr (by omega)
      simp [hie2]
    · have hge12 : 2 ^ 12 ≤ len.toNat := by
        rcases Nat.lt_or_ge len.toNat (2 ^ 12) with hlt | hge
        · exact absurd (hie_c_iff.mpr (by omega)) (by rw [hie]; decide)
        · exact hge
      have hie2 : c2.internal_exponent = true := by
        cases h2 : c2.internal_exponent
        · have hlt := hie2_iff.mp h2; omega
        · rfl
      simp only [hie2, ↓reduceIte]
      have hs_eq : s = c.E.toNat + 3 := by simp [s, hie]
      have hc_dir : 2 ^ (c.E.toNat + 12) ≤ len.toNat ∧ len.toNat < 2 ^ (c.E.toNat + 13) := by
        rcases hband_c hie with hdir | ⟨_, _, hhi, hinc⟩
        · simpa [htop_nat, hzero_nat] using hdir
        · exfalso
          rw [htop_nat, hzero_nat] at hhi hinc
          have hdvd2 : len.toNat % 2 ^ (c.E.toNat + 2) = 0 :=
            Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : c.E.toNat + 2 ≤ s))
              (Nat.dvd_of_mod_eq_zero hlen_dvd))
          rw [← ceil_div_spec len.toNat (2 ^ (c.E.toNat + 2)) (Nat.two_pow_pos _), hdvd2] at hinc
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero, Nat.zero_div, Nat.sub_zero] at hinc
          have hpow : 2 ^ (c.E.toNat + 12) = 1024 * 2 ^ (c.E.toNat + 2) := by
            rw [show 1024 = 2 ^ 10 by decide, ← Nat.pow_add]; congr 1; omega
          have hlt1024 : len.toNat / 2 ^ (c.E.toNat + 2) < 1024 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; omega)
          omega
      have hc2_dir : 2 ^ (c2.E.toNat + 12) ≤ len.toNat ∧ len.toNat < 2 ^ (c2.E.toNat + 13) := by
        rcases hband2 hie2 with hdir | ⟨hE2_1, hlo2, hhi2, hinc2⟩
        · simpa [htop_eq] using hdir
        · exfalso
          have hlo2' : 2 ^ (c2.E.toNat + 11) ≤ len.toNat := by simpa [c2, htop_eq] using hlo2
          have hhi2' : len.toNat < 2 ^ (c2.E.toNat + 12) := by simpa [c2, htop_eq] using hhi2
          have hlt1 : c2.E.toNat + 11 < c.E.toNat + 13 :=
            (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt hlo2' hc_dir.2)
          have hlt2 : c.E.toNat + 12 < c2.E.toNat + 12 :=
            (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt hc_dir.1 hhi2')
          have hseq : c2.E.toNat + 2 = s := by omega
          change 1024 ≤ (top.toNat + 2 ^ (c2.E.toNat + 2) - 1) / 2 ^ (c2.E.toNat + 2) - base.toNat / 2 ^ (c2.E.toNat + 2) at hinc2
          rw [hseq, ← ceil_div_spec top.toNat (2 ^ s) (Nat.two_pow_pos s), htop_dvd] at hinc2
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero] at hinc2
          obtain ⟨kb, hkb⟩ := Nat.dvd_of_mod_eq_zero hbase_dvd
          obtain ⟨kl, hkl⟩ := Nat.dvd_of_mod_eq_zero hlen_dvd
          have hdiv_sub : top.toNat / 2 ^ s - base.toNat / 2 ^ s = len.toNat / 2 ^ s := by
            rw [htop_eq, hkb, hkl, ← Nat.mul_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos s),
                Nat.mul_div_cancel_left _ (Nat.two_pow_pos s), Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]
            omega
          have hpow : 2 ^ (c.E.toNat + 13) = 1024 * 2 ^ s := by
            rw [hs_eq, show 1024 = 2 ^ 10 by decide, ← Nat.pow_add]; congr 1; omega
          have hlt1024 : len.toNat / 2 ^ s < 1024 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact hc_dir.2)
          omega
      have h1 : c2.E.toNat + 12 < c.E.toNat + 13 :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt hc2_dir.1 hc_dir.2)
      have h2 : c.E.toNat + 12 < c2.E.toNat + 13 :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt hc_dir.1 hc2_dir.2)
      omega
  exact hexact2.mpr (by change base.toNat % 2 ^ s2 = 0 ∧ top.toNat % 2 ^ s2 = 0; rw [hs2_eq]; exact ⟨hbase_dvd, htop_dvd⟩)

/-- **`getRepresentableLength` (`YRL` / `CRRL`) Complete Specification**:
    For every 64-bit length `len`, `getRepresentableLength len` succeeds and returns
    `rep = (len + ~~~m) &&& m`. Whenever `len + (2^s - 1) < 2^64` (no 64-bit wraparound),
    `rep` equals the exact ceiling multiple `((len + 2^s - 1) / 2^s) * 2^s` and satisfies
    `len.toNat ≤ rep.toNat` and `rep &&& m = rep`. -/
theorem getRepresentableLength_spec (len : BitVec 64) (st : State) :
    let c := (setCapBounds root_cap (zeros (n := 64)) (0#1 +++ len)).2
    let s : Nat := if c.internal_exponent then c.E.toNat + 3 else 0
    let m : BitVec 64 := Complement.complement (zero_extend (m := 64) (ones (n := s)))
    let rep : BitVec 64 := (len + Complement.complement m) &&& m
    (getRepresentableLength len).run st = EStateM.Result.ok rep st ∧
    rep &&& m = rep ∧
    (len.toNat + 2 ^ s - 1 < 2 ^ 64 →
      rep.toNat = ((len.toNat + 2 ^ s - 1) / 2 ^ s) * 2 ^ s ∧
      len.toNat ≤ rep.toNat) := by
  obtain ⟨hs_le, hmask_run, _, _⟩ := getRepresentableAlignmentMask_spec len st
  let s : Nat := if (setCapBounds root_cap (zeros (n := 64)) (0#1 +++ len)).2.internal_exponent
                 then (setCapBounds root_cap (zeros (n := 64)) (0#1 +++ len)).2.E.toNat + 3 else 0
  let m : BitVec 64 := Complement.complement (zero_extend (m := 64) (ones (n := s)))
  let rep : BitVec 64 := (len + Complement.complement m) &&& m
  have hs_le' : s ≤ 55 := hs_le
  have hrun : (getRepresentableLength len).run st = EStateM.Result.ok rep st := by
    unfold getRepresentableLength
    rw [esm_bind_ok hmask_run]; rfl
  have hrep_m : rep &&& m = rep := by
    unfold rep; rw [BitVec.and_assoc, BitVec.and_self]
  refine ⟨hrun, hrep_m, ?_⟩
  intro hnowrap
  have hnowrap' : len.toNat + 2 ^ s - 1 < 2 ^ 64 := hnowrap
  have hm_nat : m.toNat = 2 ^ 64 - 2 ^ s := mask_not_ones_toNat s (by omega)
  have hnotm_nat : (Complement.complement m).toNat = 2 ^ s - 1 := by
    unfold Complement.complement
    change (~~~m).toNat = 2 ^ s - 1
    rw [BitVec.toNat_not, hm_nat]
    have hle : 2 ^ s ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos := Nat.two_pow_pos s
    omega
  have hadd_nat : (len + Complement.complement m).toNat = len.toNat + 2 ^ s - 1 := by
    rw [BitVec.toNat_add, hnotm_nat]
    have hpos := Nat.two_pow_pos s
    have : len.toNat + (2 ^ s - 1) = len.toNat + 2 ^ s - 1 := by omega
    rw [this, Nat.mod_eq_of_lt hnowrap']
  have hrep_nat : rep.toNat = ((len.toNat + 2 ^ s - 1) / 2 ^ s) * 2 ^ s := by
    have hx_and : ∀ x : BitVec 64, (x &&& m).toNat = (x.toNat / 2 ^ s) * 2 ^ s := by
      intro x
      have hlow : ∀ i < 64, (x &&& m).getLsbD i = (if s ≤ i then x.getLsbD i else false) := by
        intro i hi
        rw [BitVec.getLsbD_and]
        have hget : m.getLsbD i = decide (s ≤ i) := by
          unfold m
          rw [ones_eq_allOnes]
          unfold Complement.complement zero_extend Sail.BitVec.zeroExtend
          change (~~~(BitVec.setWidth 64 (BitVec.allOnes s))).getLsbD i = decide (s ≤ i)
          simp only [BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi,
                     decide_true, Bool.true_and]
          by_cases hsi : i < s <;> simp [hsi, show (s ≤ i) ↔ ¬(i < s) by omega]
        rw [hget]; by_cases hsi : s ≤ i <;> simp [hsi]
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 64
      · have hbi := hlow i hi
        simp only [BitVec.getLsbD] at hbi
        rw [hbi]
        by_cases hsi : s ≤ i
        · simp only [hsi, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hsplit : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hsi]
          rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
              Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
        · simp only [hsi, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (i + 1) ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨k, hk⟩ := hpow
          let q := x.toNat / 2 ^ s
          have hdiv : q * 2 ^ s / 2 ^ i = 2 * (q * k) := by
            rw [hk, Nat.pow_succ, show q * (2 ^ i * 2 * k) = 2 ^ i * (2 * (q * k)) by
              rw [Nat.mul_assoc (2 ^ i) 2 k, Nat.mul_left_comm q (2 ^ i), Nat.mul_left_comm q 2]]
            exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)
          show false = decide (q * 2 ^ s / 2 ^ i % 2 = 1)
          rw [hdiv]; simp
      · have hlt1 : (x &&& m).toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le (x &&& m).isLt (Nat.pow_le_pow_right (by omega) (by omega))
        have hlt2 : (x.toNat / 2 ^ s) * 2 ^ s < 2 ^ i :=
          Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    unfold rep
    rw [hx_and, hadd_nat]
  refine ⟨hrep_nat, ?_⟩
  rw [hrep_nat, ← ceil_div_spec len.toNat (2 ^ s) (Nat.two_pow_pos s)]
  have hdiv := Nat.div_add_mod len.toNat (2 ^ s)
  have hrem := Nat.mod_lt len.toNat (Nat.two_pow_pos s)
  split
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (len.toNat / 2 ^ s)]; omega
  · simp only [Nat.add_zero]; rw [Nat.mul_comm (len.toNat / 2 ^ s)]; omega

/-- **Requested-Range Containment of `setCapBounds`**:
    For every valid interval `base.toNat ≤ top.toNat`, whenever `setCapBounds` produces a
    non-malformed capability `newCap`, its decoded bounds `(b', t')` always contain the
    requested range: `b' ≤ base.toNat` and `top.toNat ≤ t'`. -/
theorem setCapBounds_contains_requested_range (cap : Capability) (base : BitVec 64) (top : BitVec 65)
    (hle : base.toNat ≤ top.toNat)
    (hnm : capIsMalformed (setCapBounds cap base top).2 = false) :
    ∃ b' t', capBounds (setCapBounds cap base top).2 = some (b', t') ∧
      b' ≤ base.toNat ∧ top.toNat ≤ t' := by
  have hspec := setCapBounds_spec cap base top hle
  dsimp only at hspec
  obtain ⟨_, _, _, _, _, hbounds_fn⟩ := hspec
  obtain ⟨_, _, hbounds⟩ := hbounds_fn hnm
  let newCap := (setCapBounds cap base top).2
  let s : Nat := if newCap.internal_exponent then newCap.E.toNat + 3 else 0
  refine ⟨(base.toNat / 2 ^ s) * 2 ^ s, ((top.toNat + 2 ^ s - 1) / 2 ^ s) * 2 ^ s, hbounds, ?_, ?_⟩
  · exact Nat.div_mul_le_self base.toNat (2 ^ s)
  · rw [← ceil_div_spec top.toNat (2 ^ s) (Nat.two_pow_pos s)]
    have hdiv := Nat.div_add_mod top.toNat (2 ^ s)
    have hrem := Nat.mod_lt top.toNat (Nat.two_pow_pos s)
    split
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (top.toNat / 2 ^ s)]; omega
    · simp only [Nat.add_zero]; rw [Nat.mul_comm (top.toNat / 2 ^ s)]; omega

/-- **Exactness Characterization of `setCapBounds`**:
    For every valid interval `base.toNat ≤ top.toNat`, whenever `setCapBounds` produces a
    non-malformed capability `newCap` with decoded bounds `(b', t')`, the returned `exact`
    flag is `true` if and only if the decoded bounds equal the requested `(base, top)`. -/
theorem setCapBounds_exact_iff_bounds_eq (cap : Capability) (base : BitVec 64) (top : BitVec 65)
    (hle : base.toNat ≤ top.toNat)
    (hnm : capIsMalformed (setCapBounds cap base top).2 = false) :
    ∀ b' t', capBounds (setCapBounds cap base top).2 = some (b', t') →
      ((setCapBounds cap base top).1 = true ↔ (b' = base.toNat ∧ t' = top.toNat)) := by
  intro b' t' hb
  have hspec := setCapBounds_spec cap base top hle
  dsimp only at hspec
  obtain ⟨_, _, _, _, hnonneg, hbounds_fn⟩ := hspec
  obtain ⟨hE_lo, _, hbounds⟩ := hbounds_fn hnm
  obtain ⟨hexact_mod, _⟩ := hnonneg hE_lo
  rw [hb] at hbounds
  injection hbounds with hpair
  injection hpair with hb_eq ht_eq
  let s : Nat := if (setCapBounds cap base top).2.internal_exponent then (setCapBounds cap base top).2.E.toNat + 3 else 0
  have hpos := Nat.two_pow_pos s
  change (setCapBounds cap base top).1 = true ↔ (base.toNat % 2 ^ s = 0 ∧ top.toNat % 2 ^ s = 0) at hexact_mod
  change b' = (base.toNat / 2 ^ s) * 2 ^ s at hb_eq
  change t' = ((top.toNat + 2 ^ s - 1) / 2 ^ s) * 2 ^ s at ht_eq
  subst hb_eq; subst ht_eq
  rw [hexact_mod]
  constructor
  · rintro ⟨hb_mod, ht_mod⟩
    constructor
    · have hdiv := Nat.div_add_mod base.toNat (2 ^ s)
      rw [Nat.mul_comm]; omega
    · rw [← ceil_div_spec top.toNat (2 ^ s) hpos, ht_mod]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
      have hdiv := Nat.div_add_mod top.toNat (2 ^ s)
      rw [Nat.mul_comm]; omega
  · rintro ⟨hb_eq', ht_eq'⟩
    constructor
    · have hdiv := Nat.div_add_mod base.toNat (2 ^ s)
      rw [Nat.mul_comm] at hb_eq'; omega
    · rw [← ceil_div_spec top.toNat (2 ^ s) hpos] at ht_eq'
      have hdiv := Nat.div_add_mod top.toNat (2 ^ s)
      have hrem := Nat.mod_lt top.toNat hpos
      split at ht_eq'
      · rename_i hne
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (top.toNat / 2 ^ s)] at ht_eq'
        omega
      · rename_i heq
        omega

end CheriProofs
