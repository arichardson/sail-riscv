/-
  CheriProofs.CapEncodingRoundtrip
  ================================
  129-bit capability serialization round-trip proof:
  `bitsToCap c.tag (capToMetadataBits c +++ c.address) = c` for every
  `CapCanonical` capability `c`, and exact characterization
  `capCanonical_iff_bitsToCap`.
-/

import CheriProofs.Core.Compression

namespace CheriProofs

open Sail
open LeanRV64D
open LeanRV64D.Functions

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

end CheriProofs
