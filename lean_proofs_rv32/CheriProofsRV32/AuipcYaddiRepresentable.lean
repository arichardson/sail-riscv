/-
  CheriProofsRV32.AuipcYaddiRepresentable
  =======================================
  Formal proof that the RV32 RVY CHERI Concentrate correction factor
  (`R = B - 0b01 @ zeros(8)`, giving 1/4 of the representable region below
  `base` and at least 1/4 above `top`) makes EVERY `AUIPC` + `YADDI` sequence
  whose endpoints `pc` and `target` lie inside `[base, top]` remain
  representable at the intermediate `AUIPC` address `mid` and preserve the
  capability tag and bounds — for all canonical exponents `E ∈ {0, ..., 24}`.

  Also proves that ISAv9's representable range (`R = B - 0b001 @ zeros(7)` /
  `R = (B[9..7] - 1) @ zeros(7)`, giving only 1/8 below `base`) fails on a
  concrete 4-byte-aligned PC-relative `PCREL_HI20` / `PCREL_LO12_I` sequence
  inside a valid 3 KiB (`E = 3`) capability.
-/

import CheriProofsRV32.Compression64
import LeanRV32D.RiscvInstsEnd

namespace CheriProofsRV32

open Sail
open LeanRV32D
open LeanRV32D.Functions

open Sail.ConcurrencyInterfaceV1

private abbrev State32 := SequentialState RegisterType trivialChoiceSource

/-! ### 1. Pure Bitvector Bounds Decoders (RVY and ISAv9) -/

/-- Pure bitvector equivalent of RV32 `getCapBoundsBits` at fixed exponent `e : Nat`,
    using RVY's `R = B - (0b01#2 +++ zeros 8)`. -/
def decodeBoundsRV32 (e : Nat) (B T : BitVec 10) (a : BitVec 32) : BitVec 32 × BitVec 33 :=
  let a_mid : BitVec 10 := BitVec.setWidth 10 (a >>> e)
  let R : BitVec 10 := B - (0b01#2 +++ 0#8)
  let aHi : Int := if BitVec.ult a_mid R then 1 else 0
  let bHi : Int := if BitVec.ult B R then 1 else 0
  let tHi : Int := if BitVec.ult T R then 1 else 0
  let a_top : BitVec 32 := a >>> (e + 10)
  let baseRaw : BitVec 33 :=
    BitVec.setWidth 33 (BitVec.addInt a_top (bHi - aHi) +++ (B +++ zeros (n := e)))
  let topRaw : BitVec 33 :=
    BitVec.setWidth 33 (BitVec.addInt a_top (tHi - aHi) +++ (T +++ zeros (n := e)))
  let base2 : BitVec 2 := 0#1 +++ BitVec.extractLsb' 31 1 baseRaw
  let top2 : BitVec 2 := BitVec.extractLsb' 31 2 topRaw
  let top : BitVec 33 :=
    if e < 23 && BitVec.ult 0b01#2 (top2 - base2) then
      topRaw ^^^ (1#33 <<< 32)
    else topRaw
  let base : BitVec 32 := BitVec.extractLsb' 0 32 baseRaw
  (base, top)

/-- Pure bitvector variant using a parameterized `R : BitVec 10` (for comparing
    RVY against ISAv9 correction factors). -/
def decodeBoundsRV32WithR (R : BitVec 10) (e : Nat) (B T : BitVec 10) (a : BitVec 32) :
    BitVec 32 × BitVec 33 :=
  let a_mid : BitVec 10 := BitVec.setWidth 10 (a >>> e)
  let aHi : Int := if BitVec.ult a_mid R then 1 else 0
  let bHi : Int := if BitVec.ult B R then 1 else 0
  let tHi : Int := if BitVec.ult T R then 1 else 0
  let a_top : BitVec 32 := a >>> (e + 10)
  let baseRaw : BitVec 33 :=
    BitVec.setWidth 33 (BitVec.addInt a_top (bHi - aHi) +++ (B +++ zeros (n := e)))
  let topRaw : BitVec 33 :=
    BitVec.setWidth 33 (BitVec.addInt a_top (tHi - aHi) +++ (T +++ zeros (n := e)))
  let base2 : BitVec 2 := 0#1 +++ BitVec.extractLsb' 31 1 baseRaw
  let top2 : BitVec 2 := BitVec.extractLsb' 31 2 topRaw
  let top : BitVec 33 :=
    if e < 23 && BitVec.ult 0b01#2 (top2 - base2) then
      topRaw ^^^ (1#33 <<< 32)
    else topRaw
  let base : BitVec 32 := BitVec.extractLsb' 0 32 baseRaw
  (base, top)

/-- ISAv9 bounds decoder with `R = B - (0b001#3 +++ zeros 7)` (1/8 region below `base`). -/
def decodeBoundsISAv9_sub (e : Nat) (B T : BitVec 10) (a : BitVec 32) : BitVec 32 × BitVec 33 :=
  decodeBoundsRV32WithR (B - (0b001#3 +++ 0#7)) e B T a

/-- ISAv9 bounds decoder with `R = (B[9..7] - 1#3) +++ zeros 7` (ISAv9 3-bit `R`). -/
def decodeBoundsISAv9_top3 (e : Nat) (B T : BitVec 10) (a : BitVec 32) : BitVec 32 × BitVec 33 :=
  decodeBoundsRV32WithR ((BitVec.extractLsb' 7 3 B - 1#3) +++ 0#7) e B T a

private theorem zopz0zI_u_eq_ult {n : Nat} (x y : BitVec n) :
    zopz0zI_u x y = BitVec.ult x y := by
  unfold zopz0zI_u BitVec.toNatInt BitVec.ult
  change decide ((x.toNat : Int) < (y.toNat : Int)) = decide (x.toNat < y.toNat)
  by_cases h : x.toNat < y.toNat <;> simp [h]

private theorem zopz0zK_u_eq_ult {n : Nat} (x y : BitVec n) :
    zopz0zK_u x y = BitVec.ult y x := by
  unfold zopz0zK_u BitVec.toNatInt BitVec.ult
  change decide ((x.toNat : Int) > (y.toNat : Int)) = decide (y.toNat < x.toNat)
  by_cases h : y.toNat < x.toNat <;> simp [h]

private theorem join1_access_eq {n : Nat} (v : BitVec n) (i : Nat) (hi : i < n) :
    BitVec.join1 [BitVec.access v i] = BitVec.extractLsb' i 1 v := by
  unfold BitVec.access
  have h1 : ∀ x : BitVec 1, BitVec.join1 [x] = x := by decide
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp [getElem!, decidableGetElem?, hi, BitVec.getLsbD_eq_getElem]

private theorem update_msb_33_eq_xor (top : BitVec 33) :
    BitVec.update top 32 (Complement.complement (BitVec.access top 32)) =
      top ^^^ (1#33 <<< 32) := by
  have hacc : BitVec.access top 32 = BitVec.extractLsb' 32 1 top := by
    unfold BitVec.access
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [getElem!, decidableGetElem?, BitVec.getLsbD_eq_getElem]
  rw [hacc]
  unfold BitVec.update BitVec.updateSubrange' Complement.complement
  change BitVec.updateSubrange' top 32 1 (~~~BitVec.extractLsb' 32 1 top) = top ^^^ (1#33 <<< 32)
  unfold BitVec.updateSubrange'
  bv_decide

private theorem bitvec_addInt_ite_eq {n : Nat} (a : BitVec n) (b1 b2 : Bool) :
    BitVec.addInt a ((if b1 then (1 : Int) else 0) - (if b2 then (1 : Int) else 0)) =
      a + (if b1 then 1 else 0) - (if b2 then 1 else 0) := by
  cases b1 <;> cases b2 <;>
    simp [Sail.BitVec.addInt, BitVec.ofInt_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private def decodeBoundsBody
    (lt10 : BitVec 10 → BitVec 10 → Bool)
    (gt2 : BitVec 2 → BitVec 2 → Bool)
    (a_top : BitVec 32)
    (e : Nat) (B T : BitVec 10) (a_mid R : BitVec 10)
    (lt23 : Bool)
    (bit31 : BitVec 33 → BitVec 1)
    (flip32 : BitVec 33 → BitVec 33) : BitVec 32 × BitVec 33 :=
  let aHi : Int := if lt10 a_mid R then 1 else 0
  let bHi : Int := if lt10 B R then 1 else 0
  let tHi : Int := if lt10 T R then 1 else 0
  let baseRaw : BitVec 33 :=
    BitVec.setWidth 33 (BitVec.addInt a_top (bHi - aHi) +++ (B +++ zeros (n := e)))
  let topRaw : BitVec 33 :=
    BitVec.setWidth 33 (BitVec.addInt a_top (tHi - aHi) +++ (T +++ zeros (n := e)))
  let base2 : BitVec 2 := 0#1 +++ bit31 baseRaw
  let top2 : BitVec 2 := BitVec.extractLsb' 31 2 topRaw
  let top : BitVec 33 :=
    if lt23 && gt2 0b01#2 (top2 - base2) then flip32 topRaw else topRaw
  (BitVec.extractLsb' 0 32 baseRaw, top)

/-- `getCapBoundsBits` equals the pure bitvector decoder `decodeBoundsRV32` whenever
    `capBoundsCheckMalformed c = false` and `c.E ≥ 0`. -/
theorem getCapBoundsBits_eq_decodeBoundsRV32 (c : Capability) (s : State32)
    (hnm : capBoundsCheckMalformed c = false) (hE : 0 ≤ c.E) :
    (getCapBoundsBits c).run s = .ok (some (decodeBoundsRV32 c.E.toNat c.B c.T c.address)) s := by
  obtain ⟨e, he⟩ : ∃ e : Nat, c.E = (e : Int) := ⟨c.E.toNat, (Int.toNat_of_nonneg hE).symm⟩
  rcases c with ⟨tag, sd, ap, g, sealed, ie, E, B, T, r0, r1, addr⟩
  dsimp only at he hnm hE ⊢
  subst he
  have he_nat : Int.toNat (e : Int) = e := rfl
  rw [he_nat]
  unfold getCapBoundsBits
  simp only [hnm, Bool.false_eq_true, ↓reduceIte]
  have hEge : ((e : Int) ≥b 0) = true := by simp
  simp only [sail_assert, ConcurrencyInterfaceV1.PreSail.sail_assert, hEge, ↓reduceIte,
    Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
  have hsh2 : shiftr addr ((e : Int) +i Functions.cap_mantissa_width) = addr >>> (e + 10) := by
    change addr >>> Int.toNat ((e : Int) + 10) = addr >>> (e + 10); congr 1
  have hlt23 : ((e : Int) <b (Functions.cap_max_E -i 1)) = decide (e < 23) := by
    change decide ((e : Int) < 23) = decide (e < 23)
    by_cases h : e < 23 <;> simp [h] <;> omega
  have hlt10 : (fun x y : BitVec 10 => zopz0zI_u x y) = BitVec.ult :=
    funext fun x => funext fun y => zopz0zI_u_eq_ult x y
  have hgt2 : (fun x y : BitVec 2 => zopz0zK_u y x) = BitVec.ult :=
    funext fun x => funext fun y => zopz0zK_u_eq_ult y x
  have hbit31 : (fun x : BitVec 33 => BitVec.join1 [BitVec.access x 31]) = (fun x => BitVec.extractLsb' 31 1 x) :=
    funext fun x => join1_access_eq x 31 (by decide)
  have hflip32 : (fun x : BitVec 33 => BitVec.update x 32 (Complement.complement (BitVec.access x 32))) =
      (fun x => x ^^^ (1#33 <<< 32)) :=
    funext update_msb_33_eq_xor
  change EStateM.Result.ok (some (decodeBoundsBody
    (fun x y => zopz0zI_u x y) (fun x y => zopz0zK_u y x)
    (shiftr addr ((e : Int) +i Functions.cap_mantissa_width))
    e B T (BitVec.setWidth 10 (addr >>> e)) (B - (0b01#2 +++ 0#8))
    ((e : Int) <b (Functions.cap_max_E -i 1))
    (fun x => BitVec.join1 [BitVec.access x 31])
    (fun x => BitVec.update x 32 (Complement.complement (BitVec.access x 32))))) s =
    EStateM.Result.ok (some (decodeBoundsBody
    BitVec.ult BitVec.ult (addr >>> (e + 10))
    e B T (BitVec.setWidth 10 (addr >>> e)) (B - (0b01#2 +++ 0#8))
    (decide (e < 23))
    (fun x => BitVec.extractLsb' 31 1 x)
    (fun x => x ^^^ (1#33 <<< 32)))) s
  rw [hlt10, hgt2, hsh2, hlt23, hbit31, hflip32]

/-! ### 2. `bv_decide` Representability Proof for All Canonical Exponents `E ∈ {0..24}` -/

private theorem decodeBoundsRV32_norm (k : Nat) (B T : BitVec 10) (a : BitVec 32) :
    decodeBoundsRV32 k B T a =
    let a_mid : BitVec 10 := BitVec.setWidth 10 (a >>> k)
    let R : BitVec 10 := B - (0b01#2 +++ 0#8)
    let aHi : BitVec 32 := if BitVec.ult a_mid R then 1#32 else 0#32
    let bHi : BitVec 32 := if BitVec.ult B R then 1#32 else 0#32
    let tHi : BitVec 32 := if BitVec.ult T R then 1#32 else 0#32
    let a_top : BitVec 32 := a >>> (k + 10)
    let baseRaw : BitVec 33 :=
      BitVec.setWidth 33 ((a_top + bHi - aHi) +++ (B +++ (0#k)))
    let topRaw : BitVec 33 :=
      BitVec.setWidth 33 ((a_top + tHi - aHi) +++ (T +++ (0#k)))
    let base2 : BitVec 2 := 0#1 +++ BitVec.extractLsb' 31 1 baseRaw
    let top2 : BitVec 2 := BitVec.extractLsb' 31 2 topRaw
    let top : BitVec 33 :=
      if k < 23 && BitVec.ult 0b01#2 (top2 - base2) then topRaw ^^^ (1#33 <<< 32) else topRaw
    (BitVec.extractLsb' 0 32 baseRaw, top) := by
  unfold decodeBoundsRV32
  dsimp only
  rw [bitvec_addInt_ite_eq, bitvec_addInt_ite_eq]
  simp only [zeros, BitVec.zero_eq]
  have h1' : ∀ (b1 b2 : Bool),
      (a >>> (k + 10)) + (if b1 then (1 : BitVec 32) else 0) - (if b2 then (1 : BitVec 32) else 0) =
      (a >>> (k + 10)) + (if b1 then 1#32 else 0#32) - (if b2 then 1#32 else 0#32) := by
    intro b1 b2; cases b1 <;> cases b2 <;> rfl
  rw [h1', h1']

private abbrev DecodeStepGoal (e : Nat) (B T : BitVec 10) (pc : BitVec 32)
    (imm20 : BitVec 20) (imm12 : BitVec 12) : Prop :=
  let mid := pc + BitVec.signExtend 32 (imm20 +++ 0x000#12)
  let target := mid + BitVec.signExtend 32 imm12
  BitVec.ule (0#1 +++ (decodeBoundsRV32 e B T pc).1) (0#1 +++ pc) = true →
  BitVec.ule (0#1 +++ pc) (decodeBoundsRV32 e B T pc).2 = true →
  BitVec.ule (0#1 +++ (decodeBoundsRV32 e B T pc).1) (0#1 +++ target) = true →
  BitVec.ule (0#1 +++ target) (decodeBoundsRV32 e B T pc).2 = true →
  decodeBoundsRV32 e B T mid = decodeBoundsRV32 e B T pc ∧
  decodeBoundsRV32 e B T target = decodeBoundsRV32 e B T pc

private theorem decodeBoundsRV32_bv_e0 (B T : BitVec 10) (pc : BitVec 32)
    (imm20 : BitVec 20) (imm12 : BitVec 12)
    (hc : BitVec.extractLsb' 8 2 (T - B) = 0#2 ∨ BitVec.extractLsb' 8 2 (T - B) = 1#2) :
    DecodeStepGoal 0 B T pc imm20 imm12 := by
  intro hpc_lo hpc_hi htgt_lo htgt_hi
  simp only [decodeBoundsRV32_norm] at hpc_lo hpc_hi htgt_lo htgt_hi ⊢
  simp only [Prod.mk.injEq, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.zero_add] at *
  bv_decide

local macro "mk_bv_mid" id:ident k:num : command =>
  `(private theorem $id (B T : BitVec 10) (pc : BitVec 32)
      (imm20 : BitVec 20) (imm12 : BitVec 12)
      (hb : BitVec.extractLsb' 0 2 B = 0#2)
      (ht : BitVec.extractLsb' 0 2 T = 0#2)
      (hlen : BitVec.extractLsb' 8 2 (T - B) = 1#2) :
      DecodeStepGoal $k B T pc imm20 imm12 := by
    intro hpc_lo hpc_hi htgt_lo htgt_hi
    simp only [decodeBoundsRV32_norm] at hpc_lo hpc_hi htgt_lo htgt_hi ⊢
    simp only [Prod.mk.injEq, show ($k : Nat) < 23 by decide, decide_true, Bool.true_and] at *
    bv_decide)

mk_bv_mid decodeBoundsRV32_bv_e1  1
mk_bv_mid decodeBoundsRV32_bv_e2  2
mk_bv_mid decodeBoundsRV32_bv_e3  3
mk_bv_mid decodeBoundsRV32_bv_e4  4
mk_bv_mid decodeBoundsRV32_bv_e5  5
mk_bv_mid decodeBoundsRV32_bv_e6  6
mk_bv_mid decodeBoundsRV32_bv_e7  7
mk_bv_mid decodeBoundsRV32_bv_e8  8
mk_bv_mid decodeBoundsRV32_bv_e9  9
mk_bv_mid decodeBoundsRV32_bv_e10 10
mk_bv_mid decodeBoundsRV32_bv_e11 11
mk_bv_mid decodeBoundsRV32_bv_e12 12
mk_bv_mid decodeBoundsRV32_bv_e13 13
mk_bv_mid decodeBoundsRV32_bv_e14 14
mk_bv_mid decodeBoundsRV32_bv_e15 15
mk_bv_mid decodeBoundsRV32_bv_e16 16
mk_bv_mid decodeBoundsRV32_bv_e17 17
mk_bv_mid decodeBoundsRV32_bv_e18 18
mk_bv_mid decodeBoundsRV32_bv_e19 19
mk_bv_mid decodeBoundsRV32_bv_e20 20
mk_bv_mid decodeBoundsRV32_bv_e21 21
mk_bv_mid decodeBoundsRV32_bv_e22 22

private theorem decodeBoundsRV32_bv_e23 (B T : BitVec 10) (pc : BitVec 32)
    (imm20 : BitVec 20) (imm12 : BitVec 12)
    (_hb : BitVec.extractLsb' 0 2 B = 0#2)
    (_ht : BitVec.extractLsb' 0 2 T = 0#2)
    (_hlen : BitVec.extractLsb' 8 2 (T - B) = 1#2)
    (_hb23 : BitVec.extractLsb' 9 1 B = 0#1) :
    DecodeStepGoal 23 B T pc imm20 imm12 := by
  intro hpc_lo hpc_hi htgt_lo htgt_hi
  simp only [decodeBoundsRV32_norm] at hpc_lo hpc_hi htgt_lo htgt_hi ⊢
  simp only [Prod.mk.injEq, show ¬((23 : Nat) < 23) by decide, decide_false, Bool.false_and] at *
  bv_decide

private theorem decodeBoundsRV32_bv_e24 (B T : BitVec 10) (pc : BitVec 32)
    (imm20 : BitVec 20) (imm12 : BitVec 12)
    (_hb : BitVec.extractLsb' 0 2 B = 0#2)
    (_ht : BitVec.extractLsb' 0 2 T = 0#2)
    (_hlen : BitVec.extractLsb' 8 2 (T - B) = 1#2)
    (_hb24 : B = 0#10) :
    DecodeStepGoal 24 B T pc imm20 imm12 := by
  intro hpc_lo hpc_hi htgt_lo htgt_hi
  simp only [decodeBoundsRV32_norm] at hpc_lo hpc_hi htgt_lo htgt_hi ⊢
  simp only [Prod.mk.injEq, show ¬((24 : Nat) < 23) by decide, decide_false, Bool.false_and] at *
  bv_decide

private theorem decodeBoundsRV32_bv_step (e : Nat) (he : e ≤ 24)
    (B T : BitVec 10) (pc : BitVec 32) (imm20 : BitVec 20) (imm12 : BitVec 12)
    (h0 : e = 0 →
      BitVec.extractLsb' 8 2 (T - B) = 0#2 ∨ BitVec.extractLsb' 8 2 (T - B) = 1#2)
    (h1 : 1 ≤ e →
      BitVec.extractLsb' 0 2 B = 0#2 ∧
      BitVec.extractLsb' 0 2 T = 0#2 ∧
      BitVec.extractLsb' 8 2 (T - B) = 1#2)
    (h24 : e = 24 → B = 0#10)
    (h23 : e = 23 → BitVec.extractLsb' 9 1 B = 0#1) :
    DecodeStepGoal e B T pc imm20 imm12 := by
  match e, he with
  | 0, _  => exact decodeBoundsRV32_bv_e0  B T pc imm20 imm12 (h0 rfl)
  | 1, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e1  B T pc imm20 imm12 hb ht hl
  | 2, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e2  B T pc imm20 imm12 hb ht hl
  | 3, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e3  B T pc imm20 imm12 hb ht hl
  | 4, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e4  B T pc imm20 imm12 hb ht hl
  | 5, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e5  B T pc imm20 imm12 hb ht hl
  | 6, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e6  B T pc imm20 imm12 hb ht hl
  | 7, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e7  B T pc imm20 imm12 hb ht hl
  | 8, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e8  B T pc imm20 imm12 hb ht hl
  | 9, _  => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e9  B T pc imm20 imm12 hb ht hl
  | 10, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e10 B T pc imm20 imm12 hb ht hl
  | 11, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e11 B T pc imm20 imm12 hb ht hl
  | 12, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e12 B T pc imm20 imm12 hb ht hl
  | 13, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e13 B T pc imm20 imm12 hb ht hl
  | 14, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e14 B T pc imm20 imm12 hb ht hl
  | 15, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e15 B T pc imm20 imm12 hb ht hl
  | 16, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e16 B T pc imm20 imm12 hb ht hl
  | 17, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e17 B T pc imm20 imm12 hb ht hl
  | 18, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e18 B T pc imm20 imm12 hb ht hl
  | 19, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e19 B T pc imm20 imm12 hb ht hl
  | 20, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e20 B T pc imm20 imm12 hb ht hl
  | 21, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e21 B T pc imm20 imm12 hb ht hl
  | 22, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e22 B T pc imm20 imm12 hb ht hl
  | 23, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e23 B T pc imm20 imm12 hb ht hl (h23 rfl)
  | 24, _ => have ⟨hb, ht, hl⟩ := h1 (by omega); exact decodeBoundsRV32_bv_e24 B T pc imm20 imm12 hb ht hl (h24 rfl)
  | _ + 25, h => omega

/-! ### 3. RISC-V `PCREL_HI20` / `PCREL_LO12_I` Relocation Exactness -/

/-- The standard RISC-V `PCREL_HI20` / `PCREL_LO12_I` immediate split reproduces
    every 32-bit `target` from every 32-bit `pc` exactly. -/
theorem rv32_pcrel_hi20_lo12_exact (pc target : BitVec 32) :
    let d := target - pc
    let imm12 := Sail.BitVec.extractLsb d 11 0
    let imm20 := Sail.BitVec.extractLsb (d + 0x800#32) 31 12
    pc + sign_extend (m := 32) (imm20 +++ 0x000#12) + sign_extend (m := 32) imm12 = target := by
  dsimp only
  unfold sign_extend Sail.BitVec.signExtend Sail.BitVec.extractLsb BitVec.extractLsb
  bv_decide

/-! ### 4. Headline RV32 Theorems on Sail's `setCapAddr`, `incCapAddrChecked`, `AUIPC`, & `YADDI` -/

private theorem hesm_bind {α β : Type} {m : SailM α} {f : α → SailM β}
    {st st1 : State32} {a : α}
    (hm : m.run st = .ok a st1) : (m >>= f).run st = (f a).run st1 := by
  unfold EStateM.run at hm ⊢
  change EStateM.bind m f st = f a st1
  simp only [EStateM.bind, hm]

private theorem boundsMalformed_false_props (c : Capability) (hbm : boundsMalformed c = false) :
    (c.internal_exponent = true →
      0 ≤ c.E ∧ c.E ≠ 0 ∧
      (c.E = 24 → c.B = 0#10) ∧
      (c.E = 23 → BitVec.extractLsb' 9 1 c.B = 0#1)) := by
  intro hie
  unfold boundsMalformed at hbm
  rw [hie] at hbm
  simp only [Bool.true_and, Bool.or_eq_false_iff] at hbm
  obtain ⟨⟨h24, h23⟩, ⟨hneg, hzero⟩⟩ := hbm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hneg
  · intro he0
    have : cap_use_LE = true := rfl
    simp [he0, this] at hzero
  · intro he24
    have hm : Functions.cap_max_E = 24 := rfl
    simp only [he24, hm, beq_self_eq_true, Bool.true_and, zeros, BitVec.zero_eq] at h24
    change (c.B != 0#10) = false at h24
    simpa [bne_eq_false_iff_eq] using h24
  · intro he23
    have hm : Functions.cap_max_E = 24 := rfl
    have hmw : Functions.cap_mantissa_width = 10 := rfl
    simp [he23, hm, hmw, bne_eq_false_iff_eq] at h23
    have hacc : BitVec.access c.B 9 = BitVec.extractLsb' 9 1 c.B := by
      unfold BitVec.access
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [getElem!, decidableGetElem?, BitVec.getLsbD_eq_getElem]
    rw [← hacc]
    exact h23

private theorem capBoundsCheckMalformed_false_to_boundsMalformed (c : Capability)
    (hnm : capBoundsCheckMalformed c = false) :
    boundsMalformed c = false := by
  unfold capBoundsCheckMalformed at hnm
  split at hnm
  · exact hnm
  · unfold capIsMalformed at hnm
    simp only [Bool.or_eq_false_iff] at hnm
    exact hnm.2.2

private theorem capBoundsCheckMalformed_with_address (c : Capability) (a : BitVec 32) :
    capBoundsCheckMalformed { c with address := a } = capBoundsCheckMalformed c := rfl

private theorem capCanonical32_bounds_props (c : Capability)
    (hcan : CapCanonical32 c) (hnm : capBoundsCheckMalformed c = false) :
    0 ≤ c.E ∧ c.E.toNat ≤ 24 ∧
    (c.E.toNat = 0 →
      BitVec.extractLsb' 8 2 (c.T - c.B) = 0#2 ∨ BitVec.extractLsb' 8 2 (c.T - c.B) = 1#2) ∧
    (1 ≤ c.E.toNat →
      BitVec.extractLsb' 0 2 c.B = 0#2 ∧
      BitVec.extractLsb' 0 2 c.T = 0#2 ∧
      BitVec.extractLsb' 8 2 (c.T - c.B) = 1#2) ∧
    (c.E.toNat = 24 → c.B = 0#10) ∧
    (c.E.toNat = 23 → BitVec.extractLsb' 9 1 c.B = 0#1) := by
  have hbm_p := boundsMalformed_false_props c (capBoundsCheckMalformed_false_to_boundsMalformed c hnm)
  cases hie : c.internal_exponent with
  | false =>
    simp only [CapCanonical32, hie, Bool.false_eq_true, ↓reduceIte] at hcan
    have he0 : c.E = 0 := hcan.1
    have he0_nat : c.E.toNat = 0 := by rw [he0]; rfl
    refine ⟨by rw [he0]; decide, by rw [he0_nat]; decide, ?_, ?_, ?_, ?_⟩
    · intro _; simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using hcan.2
    · intro h1; omega
    · intro h24; omega
    · intro h23; omega
  | true =>
    simp only [CapCanonical32, hie, ↓reduceIte] at hcan
    obtain ⟨hE_ge, hE_ne0, h24, h23⟩ := hbm_p hie
    have hE_eq : (c.E.toNat : Int) = c.E := Int.toNat_of_nonneg hE_ge
    have hE_le : c.E.toNat ≤ 24 := Int.toNat_le.mpr hcan.2.1
    refine ⟨hE_ge, hE_le, ?_, ?_, ?_, ?_⟩
    · intro he0; exact absurd (by rw [← hE_eq, he0]; rfl) hE_ne0
    · intro _; simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using hcan.2.2
    · intro he24; exact h24 (by rw [← hE_eq, he24]; rfl)
    · intro he23; exact h23 (by rw [← hE_eq, he23]; rfl)

private theorem zext1_toNat (v : BitVec 32) : (0#1 +++ v).toNat = v.toNat := by
  rw [BitVec.toNat_append]
  simp

private theorem ule_zext_nat (x : BitVec 32) (y : BitVec 33) (h : x.toNat ≤ y.toNat) :
    BitVec.ule (0#1 +++ x) y = true := by
  simp only [BitVec.ule, decide_eq_true_eq, zext1_toNat]; exact h

private theorem ule_zext_nat32 (x y : BitVec 32) (h : x.toNat ≤ y.toNat) :
    BitVec.ule (0#1 +++ x) (0#1 +++ y) = true := by
  simp only [BitVec.ule, decide_eq_true_eq, zext1_toNat]; exact h

private theorem getCapBounds_of_bits (c : Capability) (s : State32)
    (base : BitVec 32) (top : BitVec 33)
    (hb : (getCapBoundsBits c).run s = .ok (some (base, top)) s) :
    (getCapBounds c).run s = .ok (some (base.toNat, top.toNat)) s := by
  unfold getCapBounds
  rw [hesm_bind hb]
  simp only [EStateM.run, pure, EStateM.pure, BitVec.toNatInt]
  rfl

private theorem readReg_run_ok {r : Register} {v : RegisterType r} {st : State32}
    (h : st.regs.get? r = some v) : (readReg r).run st = .ok v st := by
  simp [readReg, ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, h]

/-- **RV32 `AUIPC` + `YADDI` Representability Theorem**:
    For every canonical RV32 capability `c` with decoded bounds `[base, top]` and
    any `imm20 : BitVec 20`, `imm12 : BitVec 12` such that both `pc = c.address` and
    `target = pc + sign_extend(imm20 +++ 0x000) + sign_extend(imm12)` lie in `[base, top]`,
    the intermediate `AUIPC` address `mid` and final `target` are BOTH representable
    under Sail's `setCapAddr`. If `c` is unsealed, `incCapAddrChecked` preserves `tag`
    and bounds exactly. -/
theorem rv32_auipc_yaddi_representable (c : Capability) (s : State32)
    (base : BitVec 32) (top : BitVec 33)
    (imm20 : BitVec 20) (imm12 : BitVec 12)
    (hcan : CapCanonical32 c)
    (hnm : capBoundsCheckMalformed c = false)
    (hb : (getCapBoundsBits c).run s = .ok (some (base, top)) s)
    (hpc_lo : base.toNat ≤ c.address.toNat)
    (hpc_hi : c.address.toNat ≤ top.toNat)
    (htgt_lo : base.toNat ≤ (c.address + sign_extend (m := 32) (imm20 +++ 0x000#12) + sign_extend (m := 32) imm12).toNat)
    (htgt_hi : (c.address + sign_extend (m := 32) (imm20 +++ 0x000#12) + sign_extend (m := 32) imm12).toNat ≤ top.toNat) :
    let mid := c.address + sign_extend (m := 32) (imm20 +++ 0x000#12)
    let target := mid + sign_extend (m := 32) imm12
    (setCapAddr c mid).run s = .ok (true, { c with address := mid }) s ∧
    (setCapAddr { c with address := mid } target).run s = .ok (true, { c with address := target }) s ∧
    (c.sealed = false →
      (incCapAddrChecked { c with address := mid } (sign_extend (m := 32) imm12)).run s =
        .ok { c with address := target } s) := by
  obtain ⟨hE_ge, hE_le, h0_c, h1_c, h24_c, h23_c⟩ := capCanonical32_bounds_props c hcan hnm
  have hdec_c := getCapBoundsBits_eq_decodeBoundsRV32 c s hnm hE_ge
  rw [hb] at hdec_c
  have hbt : decodeBoundsRV32 c.E.toNat c.B c.T c.address = (base, top) := by
    cases hdec_c; rfl
  have ⟨hmid_eq, htgt_eq⟩ := decodeBoundsRV32_bv_step c.E.toNat hE_le c.B c.T c.address imm20 imm12
    h0_c h1_c h24_c h23_c
    (by rw [hbt]; exact ule_zext_nat32 base c.address hpc_lo)
    (by rw [hbt]; exact ule_zext_nat c.address top hpc_hi)
    (by rw [hbt]; exact ule_zext_nat32 base _ htgt_lo)
    (by rw [hbt]; exact ule_zext_nat _ top htgt_hi)
  dsimp only at hmid_eq htgt_eq ⊢
  let mid := c.address + sign_extend (m := 32) (imm20 +++ 0x000#12)
  let target := mid + sign_extend (m := 32) imm12
  change decodeBoundsRV32 c.E.toNat c.B c.T mid = _ at hmid_eq
  change decodeBoundsRV32 c.E.toNat c.B c.T target = _ at htgt_eq
  have hmid_eq' : decodeBoundsRV32 c.E.toNat c.B c.T mid = (base, top) := hmid_eq.trans hbt
  have htgt_eq' : decodeBoundsRV32 c.E.toNat c.B c.T target = (base, top) := htgt_eq.trans hbt
  have hb_mid_s : (getCapBoundsBits { c with address := mid }).run s = .ok (some (base, top)) s := by
    have := getCapBoundsBits_eq_decodeBoundsRV32 { c with address := mid } s
      (by rwa [capBoundsCheckMalformed_with_address]) hE_ge
    rwa [hmid_eq'] at this
  have hb_tgt_s : (getCapBoundsBits { c with address := target }).run s = .ok (some (base, top)) s := by
    have := getCapBoundsBits_eq_decodeBoundsRV32 { c with address := target } s
      (by rwa [capBoundsCheckMalformed_with_address]) hE_ge
    rwa [htgt_eq'] at this
  have hgb_c := getCapBounds_of_bits c s base top hb
  have hgb_mid := getCapBounds_of_bits { c with address := mid } s base top hb_mid_s
  have hgb_tgt := getCapBounds_of_bits { c with address := target } s base top hb_tgt_s
  have hset1 : (setCapAddr c mid).run s = .ok (true, { c with address := mid }) s := by
    unfold setCapAddr capBoundsEqual
    rw [hesm_bind (by rw [hesm_bind hgb_c, hesm_bind hgb_mid]; rfl)]
    simp [EStateM.run, pure, EStateM.pure]
  have hset2 : (setCapAddr { c with address := mid } target).run s = .ok (true, { c with address := target }) s := by
    unfold setCapAddr capBoundsEqual
    rw [hesm_bind (by rw [hesm_bind hgb_mid, hesm_bind hgb_tgt]; rfl)]
    simp [EStateM.run, pure, EStateM.pure]
  refine ⟨hset1, hset2, fun huns => ?_⟩
  unfold incCapAddrChecked setCapAddrChecked
  rw [hesm_bind hset2]
  have hnm_mid : capBoundsCheckMalformed { c with address := mid } = false := by
    rwa [capBoundsCheckMalformed_with_address]
  simp only [EStateM.run, pure, EStateM.pure, clearTagIf, capIsSealed, Functions.not]
  rw [hnm_mid, huns]
  simp
  rfl

/-- **End-to-End RV32 `execute_AUIPC_capmode` + `execute_YADDI` Tag Preservation**:
    Running `auipc rd, imm20` followed by `yaddi rd, rd, imm12` from any state
    with `PCC = c`, `PC = c.address`, `rd ≠ x0`, canonical unsealed non-malformed
    `c`, and both `pc` and `target` in `[base, top]` retires both instructions
    with `RETIRE_SUCCESS` and leaves `rd` holding `{ c with address := target }`
    with its tag preserved and identical decoded bounds `(base, top)`. -/
theorem rv32_execute_auipc_yaddi_preserves_tag
    (c : Capability) (s : State32) (rd : regidx) (hrd : rd ≠ regidx.Regidx 0#5)
    (base : BitVec 32) (top : BitVec 33)
    (imm20 : BitVec 20) (imm12 : BitVec 12)
    (hpcc : s.regs.get? Register.PCC = some c)
    (hpc : s.regs.get? Register.PC = some c.address)
    (hcan : CapCanonical32 c)
    (huns : c.sealed = false)
    (hnm : capBoundsCheckMalformed c = false)
    (hb : (getCapBoundsBits c).run s = .ok (some (base, top)) s)
    (hpc_lo : base.toNat ≤ c.address.toNat)
    (hpc_hi : c.address.toNat ≤ top.toNat)
    (htgt_lo : base.toNat ≤ (c.address + sign_extend (m := 32) (imm20 +++ 0x000#12) + sign_extend (m := 32) imm12).toNat)
    (htgt_hi : (c.address + sign_extend (m := 32) (imm20 +++ 0x000#12) + sign_extend (m := 32) imm12).toNat ≤ top.toNat) :
    let mid := c.address + sign_extend (m := 32) (imm20 +++ 0x000#12)
    let target := mid + sign_extend (m := 32) imm12
    ∃ s1 s2,
      (execute_AUIPC_capmode imm20 rd).run s = .ok RETIRE_SUCCESS s1 ∧
      (execute_YADDI rd rd imm12).run s1 = .ok RETIRE_SUCCESS s2 ∧
      (rY_bits rd).run s2 = .ok { c with address := target } s2 ∧
      (getCapBoundsBits { c with address := target }).run s2 = .ok (some (base, top)) s2 := by
  dsimp only
  let mid := c.address + sign_extend (m := 32) (imm20 +++ 0x000#12)
  let target := mid + sign_extend (m := 32) imm12
  obtain ⟨hE_ge, hE_le, h0_c, h1_c, h24_c, h23_c⟩ := capCanonical32_bounds_props c hcan hnm
  have hdec_c := getCapBoundsBits_eq_decodeBoundsRV32 c s hnm hE_ge
  rw [hb] at hdec_c
  have hbt : decodeBoundsRV32 c.E.toNat c.B c.T c.address = (base, top) := by cases hdec_c; rfl
  have ⟨_, htgt_eq⟩ := decodeBoundsRV32_bv_step c.E.toNat hE_le c.B c.T c.address imm20 imm12
    h0_c h1_c h24_c h23_c
    (by rw [hbt]; exact ule_zext_nat32 base c.address hpc_lo)
    (by rw [hbt]; exact ule_zext_nat c.address top hpc_hi)
    (by rw [hbt]; exact ule_zext_nat32 base _ htgt_lo)
    (by rw [hbt]; exact ule_zext_nat _ top htgt_hi)
  change decodeBoundsRV32 c.E.toNat c.B c.T target = _ at htgt_eq
  have htgt_eq' : decodeBoundsRV32 c.E.toNat c.B c.T target = (base, top) := htgt_eq.trans hbt
  obtain ⟨hset1, _, _⟩ := rv32_auipc_yaddi_representable c s base top imm20 imm12
    hcan hnm hb hpc_lo hpc_hi htgt_lo htgt_hi
  have hclear_noop : clearTagIf { c with address := mid } (Functions.not true) = { c with address := mid } := by
    cases c; simp [clearTagIf, Functions.not]
  have hr_pcc := readReg_run_ok hpcc
  have hr_pc := readReg_run_ok hpc
  have hcb : ∀ (r : regidx) (val : BitVec 32) (st0 : State32),
      (xreg_write_callback r val).run st0 = .ok () st0 := by
    intro r val st0
    unfold xreg_write_callback reg_name_forwards
    cases get_config_use_abi_names () <;>
      simp [Functions.not, EStateM.run, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
        xreg_full_write_callback]
  have hwr_reg : ∀ (reg : Register) (v : RegisterType reg) (st : State32),
      ∃ st', (writeReg reg v).run st = .ok () st' ∧ (readReg reg).run st' = .ok v st' := by
    intro reg v st
    exact ⟨{ st with regs := st.regs.insert reg v }, rfl,
      readReg_run_ok (by simp [Std.ExtDHashMap.get?_insert_self])⟩
  have hwr_x : ∀ (n : Nat), 1 ≤ n → n < 32 → ∀ (v : Capability) (st : State32),
      ∃ st', (wX_full (.Regno (n : Int)) v).run st = .ok () st' ∧
             (rX_full (.Regno (n : Int))).run st' = .ok v st' := by
    intro n hlo hhi v st
    match n, hlo, hhi with
    | 1, _, _  => exact hwr_reg Register.x1 v st
    | 2, _, _  => exact hwr_reg Register.x2 v st
    | 3, _, _  => exact hwr_reg Register.x3 v st
    | 4, _, _  => exact hwr_reg Register.x4 v st
    | 5, _, _  => exact hwr_reg Register.x5 v st
    | 6, _, _  => exact hwr_reg Register.x6 v st
    | 7, _, _  => exact hwr_reg Register.x7 v st
    | 8, _, _  => exact hwr_reg Register.x8 v st
    | 9, _, _  => exact hwr_reg Register.x9 v st
    | 10, _, _ => exact hwr_reg Register.x10 v st
    | 11, _, _ => exact hwr_reg Register.x11 v st
    | 12, _, _ => exact hwr_reg Register.x12 v st
    | 13, _, _ => exact hwr_reg Register.x13 v st
    | 14, _, _ => exact hwr_reg Register.x14 v st
    | 15, _, _ => exact hwr_reg Register.x15 v st
    | 16, _, _ => exact hwr_reg Register.x16 v st
    | 17, _, _ => exact hwr_reg Register.x17 v st
    | 18, _, _ => exact hwr_reg Register.x18 v st
    | 19, _, _ => exact hwr_reg Register.x19 v st
    | 20, _, _ => exact hwr_reg Register.x20 v st
    | 21, _, _ => exact hwr_reg Register.x21 v st
    | 22, _, _ => exact hwr_reg Register.x22 v st
    | 23, _, _ => exact hwr_reg Register.x23 v st
    | 24, _, _ => exact hwr_reg Register.x24 v st
    | 25, _, _ => exact hwr_reg Register.x25 v st
    | 26, _, _ => exact hwr_reg Register.x26 v st
    | 27, _, _ => exact hwr_reg Register.x27 v st
    | 28, _, _ => exact hwr_reg Register.x28 v st
    | 29, _, _ => exact hwr_reg Register.x29 v st
    | 30, _, _ => exact hwr_reg Register.x30 v st
    | 31, _, _ => exact hwr_reg Register.x31 v st
    | 0, _, _  => omega
    | _ + 32, _, _ => omega
  have hw_ry : ∀ (v : Capability) (st : State32),
      ∃ st', (wY_bits rd v).run st = .ok () st' ∧ (rY_bits rd).run st' = .ok v st' := by
    intro v st
    rcases rd with ⟨i⟩
    have hi_ne : i.toNat ≠ 0 := by
      intro h0; exact hrd (congrArg regidx.Regidx (BitVec.eq_of_toNat_eq h0))
    obtain ⟨st', hw, hr⟩ := hwr_x i.toNat (by omega) i.isLt v st
    refine ⟨st', ?_, hr⟩
    unfold wY_bits wY
    dsimp only
    have hti : BitVec.toNatInt i = (i.toNat : Int) := rfl
    rw [hti, hesm_bind hw]
    have hne_b : ((i.toNat : Int).toNat != 0) = true := by
      simp [hi_ne]
    simp only [hne_b, ↓reduceIte]
    exact hcb _ _ st'
  obtain ⟨s1, hw1, hr1⟩ := hw_ry { c with address := mid } s
  obtain ⟨s2, hw2, hr2⟩ := hw_ry { c with address := target } s1
  have hb_s1 : (getCapBoundsBits c).run s1 = .ok (some (base, top)) s1 := by
    have := getCapBoundsBits_eq_decodeBoundsRV32 c s1 hnm hE_ge
    rwa [hbt] at this
  have hinc_s1 : (incCapAddrChecked { c with address := mid } (sign_extend (m := 32) imm12)).run s1 =
      .ok { c with address := target } s1 :=
    (rv32_auipc_yaddi_representable c s1 base top imm20 imm12 hcan hnm hb_s1 hpc_lo hpc_hi htgt_lo htgt_hi).2.2 huns
  have hb_tgt_s2 : (getCapBoundsBits { c with address := target }).run s2 = .ok (some (base, top)) s2 := by
    have := getCapBoundsBits_eq_decodeBoundsRV32 { c with address := target } s2
      (by rwa [capBoundsCheckMalformed_with_address]) hE_ge
    rwa [htgt_eq'] at this
  refine ⟨s1, s2, ?_, ?_, hr2, hb_tgt_s2⟩
  · unfold execute_AUIPC_capmode
    rw [hesm_bind hr_pcc, hesm_bind hr_pc, hesm_bind hset1]
    dsimp only
    rw [hclear_noop, hesm_bind hw1]; rfl
  · unfold execute_YADDI
    rw [hesm_bind hr1, hesm_bind hinc_s1, hesm_bind hw2]; rfl

/-! ### 5. ISAv9 Representable Range Failure Witness -/

/-- **ISAv9 Failure Counterexample**:
    For the 3 KiB (`E = 3`) exact, canonical, tagged, unsealed RV32 capability
    `[0x00010000, 0x00010C00)` with 4-byte-aligned `pc = 0x00010804` and
    `target = 0x00010000` (both strictly inside `[base, top)`), the canonical
    RISC-V `PCREL_HI20` / `PCREL_LO12_I` pair `(imm20 = 0xFFFFF, imm12 = 0x7FC)`
    produces intermediate `AUIPC` address `mid = 0x0000F804`:
    - Under **RVY** (`R = B - 0b01 @ zeros(8)`), `mid` is representable and
      `incCapAddrChecked` restores `{ c with address := target }` with `tag = true`.
    - Under **ISAv9** (both `R = B - 0b001 @ zeros(7)` and 3-bit `R = (B[9..7] - 1) @ zeros(7)`),
      `mid` wraps out of the representable region, decoding `base = 0x0000E000 ≠ 0x00010000`
      and clearing the capability tag on `AUIPC`. -/
theorem isav9_auipc_yaddi_fails_witness :
    let res := setCapBounds root_cap 0x00010000#32 0x000010C00#33
    let c : Capability := { res.2 with address := 0x00010804#32 }
    let target : BitVec 32 := 0x00010000#32
    let d : BitVec 32 := target - c.address
    let imm12 : BitVec 12 := Sail.BitVec.extractLsb d 11 0
    let imm20 : BitVec 20 := Sail.BitVec.extractLsb (d + 0x800#32) 31 12
    let mid : BitVec 32 := c.address + sign_extend (m := 32) (imm20 +++ 0x000#12)
    res.1 = true ∧
    c.tag = true ∧
    c.sealed = false ∧
    c.E = 3 ∧
    c.B = 0#10 ∧
    c.T = 0x180#10 ∧
    CapCanonical32 c ∧
    capBoundsCheckMalformed c = false ∧
    imm20 = 0xFFFFF#20 ∧
    imm12 = 0x7FC#12 ∧
    mid = 0x0000F804#32 ∧
    mid + sign_extend (m := 32) imm12 = target ∧
    (0x00010000 : Nat) ≤ c.address.toNat ∧ c.address.toNat < 0x00010C00 ∧
    (0x00010000 : Nat) ≤ target.toNat ∧ target.toNat < 0x00010C00 ∧
    -- RVY succeeds:
    decodeBoundsRV32 3 c.B c.T c.address = (0x00010000#32, 0x000010C00#33) ∧
    decodeBoundsRV32 3 c.B c.T mid = (0x00010000#32, 0x000010C00#33) ∧
    (setCapAddr c mid).run default = .ok (true, { c with address := mid }) default ∧
    (incCapAddrChecked { c with address := mid } (sign_extend (m := 32) imm12)).run default =
      .ok { c with address := target } default ∧
    -- Both ISAv9 R definitions fail on `mid`:
    decodeBoundsISAv9_sub 3 c.B c.T c.address = (0x00010000#32, 0x000010C00#33) ∧
    decodeBoundsISAv9_sub 3 c.B c.T mid = (0x0000E000#32, 0x00000EC00#33) ∧
    decodeBoundsISAv9_sub 3 c.B c.T mid ≠ decodeBoundsISAv9_sub 3 c.B c.T c.address ∧
    decodeBoundsISAv9_top3 3 c.B c.T c.address = (0x00010000#32, 0x000010C00#33) ∧
    decodeBoundsISAv9_top3 3 c.B c.T mid = (0x0000E000#32, 0x00000EC00#33) ∧
    decodeBoundsISAv9_top3 3 c.B c.T mid ≠ decodeBoundsISAv9_top3 3 c.B c.T c.address := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide⟩
  unfold CapCanonical32; decide

end CheriProofsRV32
