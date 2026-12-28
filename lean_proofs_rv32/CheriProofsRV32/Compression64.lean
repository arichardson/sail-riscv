/-
  CheriProofsRV32.Compression64
  =============================
  Formal proofs of RV32 64-bit CHERI Concentrate capability compression
  (`cap_addr_width = 32`, `cap_mantissa_width = 10`, `cap_E_width = 5`,
   `cap_xe_width = 2`, `cap_max_E = 24`, `cap_use_LE = true`):

    1. `CapCanonical32`: canonical 65-bit capability invariant — note the RV32-specific
       `cap_use_LE = true` rule (`E = 0` allows `(T - B)[9..8] ∈ {0#2, 1#2}`,
       giving extra 1-bit precision via the `LE` bit compared to RV64).
    2. `capCanonical32_null_cap`, `capCanonical32_root_cap`, and `metadata_decode_canonical32`:
       decoding any 32-bit `EncMetadata_32` word yields a canonical RV32 bounds encoding.
    3. `metadata_roundtrip_rv32`: for every `CapCanonical32` capability `c`, encoding
       its metadata via `capToMetadataBits c` and decoding via `dec_EncMetadata`
       recovers `sd_perms`, `ap_p`, `g`, `sealed`, `internal_exponent`, `E`, `B`, `T`,
       `reserved_0`, and `reserved_1` exactly.
    4. `setCapBounds_rv32_preserves_fields`: `setCapBounds` preserves all non-bounds
       fields (`tag`, `sd_perms`, `ap_p`, `g`, `sealed`, `reserved_0`, `reserved_1`)
       and sets `address := base`.

  Note on `Lean_RV32D.CapBits`: Sail's Lean backend currently emits
  `abbrev CapBits := BitVec (8 * (if (32 = 32 : Bool) then 4 else 8 * 2))` without
  parentheses around the `if-then-else`, which parses as `BitVec 32` instead of
  `BitVec 64` on RV32. The proofs below therefore operate directly on `capToMetadataBits`
  and `dec_EncMetadata` (both `BitVec 32`), which are unaffected by that backend bug.
-/

import CheriProofsRV32.PermsAndEncoding

namespace CheriProofsRV32

open Sail
open LeanRV32D
open LeanRV32D.Functions

private theorem zopz0zI_u_eq_ult {n : Nat} (x y : BitVec n) :
    zopz0zI_u x y = BitVec.ult x y := by
  unfold zopz0zI_u BitVec.toNatInt BitVec.ult
  change decide ((x.toNat : Int) < (y.toNat : Int)) = decide (x.toNat < y.toNat)
  by_cases h : x.toNat < y.toNat <;> simp [h]

private theorem internal_exponent_encdec_backwards_eq (x : BitVec 1) :
    internal_exponent_encdec_backwards x = (x != 1#1) := by
  revert x; decide

private theorem internal_exponent_encdec_rt (b : Bool) :
    internal_exponent_encdec_backwards (internal_exponent_encdec_forwards b) = b := by
  cases b <;> rfl

private theorem bool_bits_rt (b : Bool) :
    bool_bits_backwards (bool_bits_forwards b) = b := by
  cases b <;> rfl

/-! ### 1. Canonical 65-Bit RV32 Capabilities (`CapCanonical32`) -/

/-- Canonical 65-bit RV32 capability invariant (matching `cap_use_LE = true`):
    - When `internal_exponent = false`: `E = 0` and `(T - B)[9..8] ∈ {0#2, 1#2}`
      (bit 8 is stored in the `LE` bit of `EncMetadata_32`).
    - When `internal_exponent = true`: `-7 ≤ E ≤ 24`, `B[1..0] = 0#2`, `T[1..0] = 0#2`,
      and `(T - B)[9..8] = 1#2`. -/
def CapCanonical32 (c : Capability) : Prop :=
  if c.internal_exponent then
    (-7 : Int) ≤ c.E ∧ c.E ≤ 24 ∧
    Sail.BitVec.extractLsb c.B 1 0 = 0#2 ∧
    Sail.BitVec.extractLsb c.T 1 0 = 0#2 ∧
    Sail.BitVec.extractLsb (c.T - c.B) 9 8 = 1#2
  else
    c.E = 0 ∧
    (Sail.BitVec.extractLsb (c.T - c.B) 9 8 = 0#2 ∨
     Sail.BitVec.extractLsb (c.T - c.B) 9 8 = 1#2)

theorem capCanonical32_null_cap : CapCanonical32 null_cap := by
  unfold CapCanonical32; decide

theorem capCanonical32_root_cap : CapCanonical32 root_cap := by
  unfold CapCanonical32; decide

private theorem join1_singleton (x : BitVec 1) :
    BitVec.join1 [x] = x := by
  revert x; decide

private theorem slice_32_eq (x : BitVec 32) :
    BitVec.slice x 0 32 = x := by
  unfold BitVec.slice; bv_decide

/-- Decoding any 32-bit `EncMetadata_32` word produces canonical RV32 bounds fields
    (`B`, `T`, `internal_exponent`). -/
theorem metadata_decode_canonical32 (meta_bits : BitVec 32) :
    let m := dec_EncMetadata meta_bits
    let ie := internal_exponent_encdec_backwards m.EF
    let LMSB : BitVec 2 := if ie then 0b01#2 else 0#1 +++ getMetadataLE m
    let T_low : BitVec 2 := if LeanRV32D.Functions.not ie then m.TE else zeros (n := 2)
    let B_low : BitVec 2 := if LeanRV32D.Functions.not ie then m.BE else zeros (n := 2)
    let T8 : BitVec 8 := m.Tm +++ T_low
    let B : BitVec 10 := m.Bm +++ B_low
    let LCout : BitVec 2 := if zopz0zI_u T8 (Sail.BitVec.extractLsb B 7 0) then 0b01#2 else 0b00#2
    let T : BitVec 10 := ((Sail.BitVec.extractLsb B 9 8 + LCout) + LMSB) +++ T8
    (ie = false →
      Sail.BitVec.extractLsb (T - B) 9 8 = 0#2 ∨
      Sail.BitVec.extractLsb (T - B) 9 8 = 1#2) ∧
    (ie = true →
      Sail.BitVec.extractLsb B 1 0 = 0#2 ∧
      Sail.BitVec.extractLsb T 1 0 = 0#2 ∧
      Sail.BitVec.extractLsb (T - B) 9 8 = 1#2) := by
  dsimp only
  rw [internal_exponent_encdec_backwards_eq, zopz0zI_u_eq_ult]
  unfold dec_EncMetadata Mk_EncMetadata_32
    _get_EncMetadata_32_SDP _get_EncMetadata_32_AP_P _get_EncMetadata_32_G
    _get_EncMetadata_32_CT _get_EncMetadata_32_EF _get_EncMetadata_32_LE
    _get_EncMetadata_32_Tm _get_EncMetadata_32_Bm _get_EncMetadata_32_TE _get_EncMetadata_32_BE
    _get_EncMetadata_32_reserved_1 _get_EncMetadata_32_reserved_0
    getMetadataLE LeanRV32D.Functions.not zeros Sail.BitVec.extractLsb
  simp only [slice_32_eq, BitVec.zero_eq]
  bv_decide

/-! ### 2. Exact 32-Bit Metadata Round-Trip (`dec_EncMetadata ∘ capToMetadataBits`) -/

/-- `dec_EncMetadata (enc_EncMetadata m) = m` for every 32-bit `EncMetadata_32`. -/
theorem dec_enc_EncMetadata_32
    (SDP : BitVec 2) (AP_P : BitVec 5) (G : BitVec 1) (r1 : BitVec 1) (r0 : BitVec 2)
    (CT EF LE : BitVec 1) (Tm : BitVec 6) (TE : BitVec 2) (Bm : BitVec 8) (BE : BitVec 2) :
    let m : EncMetadata :=
      { SDP := SDP, AP_P := AP_P, G := G, reserved_1 := r1, reserved_0 := r0,
        CT := CT, EF := EF, LE := LE, Tm := Tm, TE := TE, Bm := Bm, BE := BE }
    dec_EncMetadata (enc_EncMetadata m) = m := by
  unfold dec_EncMetadata enc_EncMetadata Mk_EncMetadata_32
    _get_EncMetadata_32_SDP _get_EncMetadata_32_AP_P _get_EncMetadata_32_G
    _get_EncMetadata_32_CT _get_EncMetadata_32_EF _get_EncMetadata_32_LE
    _get_EncMetadata_32_Tm _get_EncMetadata_32_Bm _get_EncMetadata_32_TE _get_EncMetadata_32_BE
    _get_EncMetadata_32_reserved_1 _get_EncMetadata_32_reserved_0
    _update_EncMetadata_32_SDP _update_EncMetadata_32_AP_P _update_EncMetadata_32_G
    _update_EncMetadata_32_CT _update_EncMetadata_32_EF _update_EncMetadata_32_LE
    _update_EncMetadata_32_Tm _update_EncMetadata_32_Bm _update_EncMetadata_32_TE _update_EncMetadata_32_BE
    _update_EncMetadata_32_reserved_1 _update_EncMetadata_32_reserved_0
    zeros Sail.BitVec.extractLsb BitVec.updateSubrange Sail.BitVec.updateSubrange'
  simp only [slice_32_eq, BitVec.zero_eq]
  congr 1 <;> bv_decide

private theorem access_eq_extractLsb' {n : Nat} (v : BitVec n) (i : Nat) (hi : i < n) :
    BitVec.access v i = BitVec.extractLsb' i 1 v := by
  unfold BitVec.access
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp [getElem!, decidableGetElem?, hi, BitVec.getLsbD_eq_getElem]

private theorem metadata_roundtrip_rv32_bv
    (ie : Bool) (B T : BitVec 10) (encE : BitVec 5)
    (h0 : ie = false →
      Sail.BitVec.extractLsb (T - B) 9 8 = 0#2 ∨
      Sail.BitVec.extractLsb (T - B) 9 8 = 1#2)
    (h1 : ie = true →
      Sail.BitVec.extractLsb B 1 0 = 0#2 ∧
      Sail.BitVec.extractLsb T 1 0 = 0#2 ∧
      Sail.BitVec.extractLsb (T - B) 9 8 = 1#2) :
    let le : BitVec 1 := if ie then BitVec.join1 [BitVec.access encE 4] else BitVec.join1 [BitVec.access (T - B) 8]
    let te : BitVec 2 := if ie then Sail.BitVec.extractLsb encE 3 2 else Sail.BitVec.extractLsb T 1 0
    let be : BitVec 2 := if ie then Sail.BitVec.extractLsb encE 1 0 else Sail.BitVec.extractLsb B 1 0
    let LMSB : BitVec 2 := if ie then 0b01#2 else 0#1 +++ le
    let T_low : BitVec 2 := if LeanRV32D.Functions.not ie then te else zeros (n := 2)
    let B_low : BitVec 2 := if LeanRV32D.Functions.not ie then be else zeros (n := 2)
    let T8 : BitVec 8 := Sail.BitVec.extractLsb T 7 2 +++ T_low
    let B' : BitVec 10 := Sail.BitVec.extractLsb B 9 2 +++ B_low
    let LCout : BitVec 2 := if zopz0zI_u T8 (Sail.BitVec.extractLsb B' 7 0) then 0b01#2 else 0b00#2
    let T' : BitVec 10 := ((Sail.BitVec.extractLsb B' 9 8 + LCout) + LMSB) +++ T8
    B' = B ∧ T' = T ∧ (ie = true → le +++ (te +++ be) = encE) := by
  dsimp only
  rw [zopz0zI_u_eq_ult]
  simp only [join1_singleton, access_eq_extractLsb' encE 4 (by omega), access_eq_extractLsb' (T - B) 8 (by omega)]
  unfold LeanRV32D.Functions.not zeros Sail.BitVec.extractLsb at *
  simp only [BitVec.zero_eq] at *
  cases ie <;> bv_decide

private theorem dec_capToMetadataBits_false
    (tag : Bool) (sd_perms : BitVec 2) (ap_p : BitVec 5) (g : BitVec 1) (sealed : Bool)
    (E : Int) (B T : BitVec 10) (r0 : BitVec 2) (r1 : BitVec 1) (addr : BitVec 32) :
    dec_EncMetadata (capToMetadataBits
      { tag := tag, sd_perms := sd_perms, ap_p := ap_p, g := g, sealed := sealed,
        internal_exponent := false, E := E, B := B, T := T,
        reserved_0 := r0, reserved_1 := r1, address := addr }) =
    { SDP := sd_perms, AP_P := ap_p, G := g, reserved_1 := r1, reserved_0 := r0,
      CT := bool_bits_forwards sealed, EF := internal_exponent_encdec_forwards false,
      LE := BitVec.join1 [BitVec.access (T - B) 8],
      Tm := Sail.BitVec.extractLsb T 7 2,
      TE := Sail.BitVec.extractLsb T 1 0,
      Bm := Sail.BitVec.extractLsb B 9 2,
      BE := Sail.BitVec.extractLsb B 1 0 } := by
  unfold capToMetadataBits setMetadataLE
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact dec_enc_EncMetadata_32 _ _ _ _ _ _ _ _ _ _ _ _

private theorem dec_capToMetadataBits_true
    (tag : Bool) (sd_perms : BitVec 2) (ap_p : BitVec 5) (g : BitVec 1) (sealed : Bool)
    (E : Int) (B T : BitVec 10) (r0 : BitVec 2) (r1 : BitVec 1) (addr : BitVec 32) :
    let encE := to_bits (l := 5) ((24 : Int) - E).toNat
    dec_EncMetadata (capToMetadataBits
      { tag := tag, sd_perms := sd_perms, ap_p := ap_p, g := g, sealed := sealed,
        internal_exponent := true, E := E, B := B, T := T,
        reserved_0 := r0, reserved_1 := r1, address := addr }) =
    { SDP := sd_perms, AP_P := ap_p, G := g, reserved_1 := r1, reserved_0 := r0,
      CT := bool_bits_forwards sealed, EF := internal_exponent_encdec_forwards true,
      LE := BitVec.join1 [BitVec.access encE 4],
      Tm := Sail.BitVec.extractLsb T 7 2,
      TE := Sail.BitVec.extractLsb encE 3 2,
      Bm := Sail.BitVec.extractLsb B 9 2,
      BE := Sail.BitVec.extractLsb encE 1 0 } := by
  unfold capToMetadataBits setMetadataLE
  simp only [↓reduceIte]
  exact dec_enc_EncMetadata_32 _ _ _ _ _ _ _ _ _ _ _ _

private theorem to_bits_5_toNat (k : Nat) (hk : k < 32) :
    (to_bits (l := 5) k).toNat = k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

/-- **Exact 32-Bit Metadata Round-Trip on RV32**:
    For every canonical RV32 capability `c`, encoding its metadata via
    `capToMetadataBits c` and decoding via `dec_EncMetadata` recovers every
    metadata field (`SDP`, `AP_P`, `G`, `CT`, `EF`, `E`, `B`, `T`, `reserved_0`,
    `reserved_1`) losslessly. -/
theorem metadata_roundtrip_rv32 (c : Capability) (hcan : CapCanonical32 c) :
    let m := dec_EncMetadata (capToMetadataBits c)
    let ie := internal_exponent_encdec_backwards m.EF
    let E' : Int := if ie then (24 : Int) - BitVec.toNatInt (getMetadataInternalExponent m) else 0
    let LMSB : BitVec 2 := if ie then 0b01#2 else 0#1 +++ getMetadataLE m
    let T_low : BitVec 2 := if LeanRV32D.Functions.not ie then m.TE else zeros (n := 2)
    let B_low : BitVec 2 := if LeanRV32D.Functions.not ie then m.BE else zeros (n := 2)
    let T8 : BitVec 8 := m.Tm +++ T_low
    let B' : BitVec 10 := m.Bm +++ B_low
    let LCout : BitVec 2 := if zopz0zI_u T8 (Sail.BitVec.extractLsb B' 7 0) then 0b01#2 else 0b00#2
    let T' : BitVec 10 := ((Sail.BitVec.extractLsb B' 9 8 + LCout) + LMSB) +++ T8
    m.SDP = c.sd_perms ∧
    m.AP_P = c.ap_p ∧
    m.G = c.g ∧
    bool_bits_backwards m.CT = c.sealed ∧
    ie = c.internal_exponent ∧
    E' = c.E ∧
    B' = c.B ∧
    T' = c.T ∧
    m.reserved_0 = c.reserved_0 ∧
    m.reserved_1 = c.reserved_1 := by
  rcases c with ⟨tag, sd_perms, ap_p, g, sealed, ie, E, B, T, r0, r1, addr⟩
  unfold CapCanonical32 at hcan
  have hbv := metadata_roundtrip_rv32_bv ie B T (to_bits (l := 5) ((24 : Int) - E).toNat)
    (fun h => by simp [h] at hcan; exact hcan.2)
    (fun h => by simp [h] at hcan; exact hcan.2.2)
  dsimp only
  cases ie with
  | false =>
    simp only [↓reduceIte, Bool.false_eq_true] at hcan hbv
    rw [dec_capToMetadataBits_false]
    dsimp only
    rw [internal_exponent_encdec_rt, bool_bits_rt]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, hbv.1, hbv.2.1, rfl, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte]; exact hcan.1.symm
  | true =>
    simp only [↓reduceIte] at hcan hbv
    rw [dec_capToMetadataBits_true]
    dsimp only
    rw [internal_exponent_encdec_rt, bool_bits_rt]
    have hE_ge : (-7 : Int) ≤ E := hcan.1
    have hE_le : E ≤ 24 := hcan.2.1
    have hE_enc : getMetadataInternalExponent
        { SDP := sd_perms, AP_P := ap_p, G := g, reserved_1 := r1, reserved_0 := r0,
          CT := bool_bits_forwards sealed, EF := internal_exponent_encdec_forwards true,
          LE := BitVec.join1 [BitVec.access (to_bits (l := 5) ((24 : Int) - E).toNat) 4],
          Tm := Sail.BitVec.extractLsb T 7 2,
          TE := Sail.BitVec.extractLsb (to_bits (l := 5) ((24 : Int) - E).toNat) 3 2,
          Bm := Sail.BitVec.extractLsb B 9 2,
          BE := Sail.BitVec.extractLsb (to_bits (l := 5) ((24 : Int) - E).toNat) 1 0 } =
        to_bits (l := 5) ((24 : Int) - E).toNat := by
      unfold getMetadataInternalExponent
      exact hbv.2.2 trivial
    have hE_rt : (24 : Int) - BitVec.toNatInt (to_bits (l := 5) ((24 : Int) - E).toNat) = E := by
      unfold BitVec.toNatInt
      have hk : ((24 : Int) - E).toNat < 32 := by omega
      rw [to_bits_5_toNat _ hk]
      have hnn : (0 : Int) ≤ 24 - E := Int.sub_nonneg.mpr hE_le
      change (24 : Int) - ↑((24 : Int) - E).toNat = E
      rw [Int.toNat_of_nonneg hnn]
      omega
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, hbv.1, hbv.2.1, rfl, rfl⟩
    simp only [↓reduceIte]
    rw [hE_enc]; exact hE_rt

/-! ### 3. RV32 `setCapBounds` Field Preservation -/

/-- `setCapBounds` on RV32 preserves all non-bounds fields (`tag`, `sd_perms`, `ap_p`,
    `g`, `sealed`, `reserved_0`, `reserved_1`) and sets `address := base`. -/
theorem setCapBounds_rv32_preserves_fields (c : Capability) (base : BitVec 32) (top : BitVec 33) :
    let c' := (setCapBounds c base top).2
    c'.tag = c.tag ∧
    c'.sd_perms = c.sd_perms ∧
    c'.ap_p = c.ap_p ∧
    c'.g = c.g ∧
    c'.sealed = c.sealed ∧
    c'.reserved_0 = c.reserved_0 ∧
    c'.reserved_1 = c.reserved_1 ∧
    c'.address = base := by
  unfold setCapBounds
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CheriProofsRV32
