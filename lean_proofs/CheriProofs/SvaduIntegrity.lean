/-
  CheriProofs.SvaduIntegrity
  ==========================
  Svadu (`plat_enable_dirty_update = true`) page-table integrity proofs.

  Unlike Svade (where `translateAddr` never writes memory), Svadu hardware page-table
  walks may update the `A`, `D`, and (for RVY 64-bit tagged writes when `YRGE = 1`)
  `YD` bits of a leaf PTE in place. This file proves:

  1. Bit-level A/D/YD-only monotonicity (`PteAdYdOnlyUpdate32`, `PteAdYdOnlyUpdate64`):
     - `update_pte_svadu_ad_yd_only`: `update_pte` under Svadu either performs no write
       or writes a PTE differing from the input only by `0 → 1` transitions in `{A, D}`
       (32-bit) or `{A, D, YD}` (64-bit).
     - Preserves `PPN_of_PTE`, `pte_is_ptr`, `PBMT`, `N`, `res_hi`, `res_lo`, all
       non-`YD` RVY bits (`YR`, `YRG`, `YW`, `_get_PTE_RVY_reserved`), `pte_is_invalid`
       (on leaves), and `get_pte_pbmt`.

  2. Physical memory locality (`write_pte_svadu_locality`):
     - `write_pte` preserves `CapRegsEq`, `ModeRegsEq`, `CtrlRegsEq`,
       all RAM bytes inside `SandboxPAddr`, monotonic hardware tag clearing (no tag
       forgery), and `RamCapsBoundedOn SandboxPAddr Auth`, and either leaves memory
       untouched or updates only the little-endian bytes inside
       `InByteRange paddr pte_size`.

  3. End-to-end page-table integrity (`translateAddr_svadu_pt_integrity`):
     - Under Svadu, `PtTreeProtected SandboxPAddr s`, and `TlbPteProtected SandboxPAddr s`,
       any succeeding `translateAddr` preserves `CapRegsEq`, `ModeRegsEq`, `CtrlRegsEq`,
       all RAM bytes inside `SandboxPAddr`, monotonic hardware tag clearing (no tag
       forgery), `RamCapsBoundedOn SandboxPAddr Auth`, `TlbPteProtected SandboxPAddr`,
       and `PtTreeProtected SandboxPAddr`, and either leaves `s'.mem = s.mem` or updates
       a single aligned leaf PTE slot outside `SandboxPAddr` per
       `PteAdYdOnlyUpdate32`/`64`.
-/

import CheriProofs.Basic
import CheriProofs.RamAndContracts
import CheriProofs.MemorySubsystem
import CheriProofs.VmemAndPte
import CheriProofs.VmemCongruence
import CheriProofs.VmemIsolation

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open physaddr

/-! ### 1. Bit-Level A/D/YD-Only Update Predicates & Preservation -/

/-- A 32-bit PTE update that only transitions `A` (bit 6) and/or `D` (bit 7) from `0` to `1`. -/
def PteAdYdOnlyUpdate32 (old new : BitVec 32) : Prop :=
  (new &&& ~~~old) &&& ~~~((1#32 <<< 6) ||| (1#32 <<< 7)) = 0#32 ∧
  (old &&& ~~~new) = 0#32

/-- A 64-bit PTE update that only transitions `A` (bit 6), `D` (bit 7), and/or `YD` (bit 58)
    from `0` to `1`. -/
def PteAdYdOnlyUpdate64 (old new : BitVec 64) : Prop :=
  (new &&& ~~~old) &&& ~~~((1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)) = 0#64 ∧
  (old &&& ~~~new) = 0#64

/-- Equality of two 32-bit PTEs on every bit outside `{A (6), D (7)}`. -/
def PteNonAdYdEq32 (a b : BitVec 32) : Prop :=
  (a ^^^ b) &&& ~~~((1#32 <<< 6) ||| (1#32 <<< 7)) = 0#32

/-- Equality of two 64-bit PTEs on every bit outside `{A (6), D (7), YD (58)}`. -/
def PteNonAdYdEq64 (a b : BitVec 64) : Prop :=
  (a ^^^ b) &&& ~~~((1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)) = 0#64

private theorem bv_getLsbD_of_and_not_eq_zero {n : Nat} {x mask : BitVec n}
    (h : x &&& ~~~mask = 0#n) (i : Nat) (hi : i < n) (hm : mask.getLsbD i = false) :
    x.getLsbD i = false := by
  have h0 := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, hm, decide_true, Bool.not_false, Bool.and_true] at h0
  exact h0

private theorem bv_getLsbD_eq_of_xor_mask {n : Nat} {a b mask : BitVec n}
    (h : (a ^^^ b) &&& ~~~mask = 0#n) (i : Nat) (hi : i < n) (hm : mask.getLsbD i = false) :
    a.getLsbD i = b.getLsbD i := by
  have h0 := bv_getLsbD_of_and_not_eq_zero h i hi hm
  simp only [BitVec.getLsbD_xor] at h0
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem bv_extractLsb_eq_of_xor_mask {n hi lo : Nat} {a b mask : BitVec n}
    (h : (a ^^^ b) &&& ~~~mask = 0#n)
    (hm : ∀ k, k < hi - lo + 1 → lo + k < n → mask.getLsbD (lo + k) = false) :
    BitVec.extractLsb hi lo a = BitVec.extractLsb hi lo b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.extractLsb, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  by_cases hlt : lo + k < n
  · exact bv_getLsbD_eq_of_xor_mask h (lo + k) hlt (hm k hk hlt)
  · have hge : n ≤ lo + k := Nat.le_of_not_lt hlt
    rw [BitVec.getLsbD_of_ge a (lo + k) hge, BitVec.getLsbD_of_ge b (lo + k) hge]

private theorem one_shiftLeft_getLsbD_false {n k i : Nat} (hne : i ≠ k) :
    (1#n <<< k).getLsbD i = false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hi : i < n
  · by_cases hik : i < k
    · simp [hik]
    · have hne0 : i - k ≠ 0 := by omega
      simp [hi, hik, BitVec.getLsbD_one, hne0]
  · simp [hi]

theorem PteNonAdYdEq32.refl (a : BitVec 32) : PteNonAdYdEq32 a a := by
  unfold PteNonAdYdEq32; simp [BitVec.xor_self]

theorem PteNonAdYdEq32.symm {a b : BitVec 32} (h : PteNonAdYdEq32 a b) : PteNonAdYdEq32 b a := by
  unfold PteNonAdYdEq32 at h ⊢; rwa [BitVec.xor_comm]

theorem PteNonAdYdEq32.trans {a b c : BitVec 32}
    (h1 : PteNonAdYdEq32 a b) (h2 : PteNonAdYdEq32 b c) : PteNonAdYdEq32 a c := by
  unfold PteNonAdYdEq32 at h1 h2 ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  cases hm : ((1#32 <<< 6) ||| (1#32 <<< 7)).getLsbD i
  · rw [bv_getLsbD_eq_of_xor_mask h1 i hi hm, bv_getLsbD_eq_of_xor_mask h2 i hi hm]; simp
  · simp

theorem PteNonAdYdEq64.refl (a : BitVec 64) : PteNonAdYdEq64 a a := by
  unfold PteNonAdYdEq64; simp [BitVec.xor_self]

theorem PteNonAdYdEq64.symm {a b : BitVec 64} (h : PteNonAdYdEq64 a b) : PteNonAdYdEq64 b a := by
  unfold PteNonAdYdEq64 at h ⊢; rwa [BitVec.xor_comm]

theorem PteNonAdYdEq64.trans {a b c : BitVec 64}
    (h1 : PteNonAdYdEq64 a b) (h2 : PteNonAdYdEq64 b c) : PteNonAdYdEq64 a c := by
  unfold PteNonAdYdEq64 at h1 h2 ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  cases hm : ((1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)).getLsbD i
  · rw [bv_getLsbD_eq_of_xor_mask h1 i hi hm, bv_getLsbD_eq_of_xor_mask h2 i hi hm]; simp
  · simp

private theorem bv_toNonAdYdEq {n : Nat} {a b mask : BitVec n}
    (h1 : (b &&& ~~~a) &&& ~~~mask = 0#n) (h2 : (a &&& ~~~b) = 0#n) :
    (a ^^^ b) &&& ~~~mask = 0#n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e1 := congrArg (fun v => v.getLsbD i) h1
  have e2 := congrArg (fun v => v.getLsbD i) h2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at e1 e2 ⊢
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hm : mask.getLsbD i <;> simp_all

theorem PteAdYdOnlyUpdate32.toNonAdYdEq {a b : BitVec 32}
    (h : PteAdYdOnlyUpdate32 a b) : PteNonAdYdEq32 a b :=
  bv_toNonAdYdEq h.1 h.2

theorem PteAdYdOnlyUpdate64.toNonAdYdEq {a b : BitVec 64}
    (h : PteAdYdOnlyUpdate64 a b) : PteNonAdYdEq64 a b :=
  bv_toNonAdYdEq h.1 h.2

private theorem mask32_getLsbD_false (i : Nat) (h6 : i ≠ 6) (h7 : i ≠ 7) :
    ((1#32 <<< 6) ||| (1#32 <<< 7)).getLsbD i = false := by
  simp only [BitVec.getLsbD_or, one_shiftLeft_getLsbD_false h6, one_shiftLeft_getLsbD_false h7, Bool.or_self]

private theorem mask64_getLsbD_false (i : Nat) (h6 : i ≠ 6) (h7 : i ≠ 7) (h58 : i ≠ 58) :
    ((1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)).getLsbD i = false := by
  simp only [BitVec.getLsbD_or, one_shiftLeft_getLsbD_false h6, one_shiftLeft_getLsbD_false h7,
             one_shiftLeft_getLsbD_false h58, Bool.or_self]

theorem PteNonAdYdEq32.ppn_eq {a b : BitVec 32} (h : PteNonAdYdEq32 a b) :
    PPN_of_PTE a = PPN_of_PTE b := by
  unfold PPN_of_PTE
  simp only [Sail.BitVec.length, show (32 == 32) = true from rfl, ↓reduceIte]
  congr 1
  exact bv_extractLsb_eq_of_xor_mask h (fun k hk _ => mask32_getLsbD_false (10 + k) (by omega) (by omega))

theorem PteNonAdYdEq64.ppn_eq {a b : BitVec 64} (h : PteNonAdYdEq64 a b) :
    PPN_of_PTE a = PPN_of_PTE b := by
  unfold PPN_of_PTE
  simp only [Sail.BitVec.length, show (64 == 32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact bv_extractLsb_eq_of_xor_mask h (fun k hk _ => mask64_getLsbD_false (10 + k) (by omega) (by omega) (by omega))

theorem PteNonAdYdEq32.is_ptr_eq {a b : BitVec 32} (h : PteNonAdYdEq32 a b) :
    pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
    pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) := by
  have hbit : ∀ i : Nat, i ≤ 3 → BitVec.extractLsb i i a = BitVec.extractLsb i i b := fun i hi =>
    bv_extractLsb_eq_of_xor_mask h (fun k hk _ => mask32_getLsbD_false (i + k) (by omega) (by omega))
  have hnest : ∀ (x : BitVec 32) (i : Nat), i ≤ 7 →
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb x 7 0) i i = BitVec.extractLsb i i x := fun x i hi => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [Sail.BitVec.extractLsb, hi]
  unfold pte_is_ptr Mk_PTE_Flags _get_PTE_Flags_X _get_PTE_Flags_W _get_PTE_Flags_R
  simp only [hnest a 1 (by omega), hnest b 1 (by omega), hnest a 2 (by omega), hnest b 2 (by omega),
             hnest a 3 (by omega), hnest b 3 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega)]

theorem PteNonAdYdEq64.is_ptr_eq {a b : BitVec 64} (h : PteNonAdYdEq64 a b) :
    pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
    pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) := by
  have hbit : ∀ i : Nat, i ≤ 3 → BitVec.extractLsb i i a = BitVec.extractLsb i i b := fun i hi =>
    bv_extractLsb_eq_of_xor_mask h (fun k hk _ => mask64_getLsbD_false (i + k) (by omega) (by omega) (by omega))
  have hnest : ∀ (x : BitVec 64) (i : Nat), i ≤ 7 →
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb x 7 0) i i = BitVec.extractLsb i i x := fun x i hi => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [Sail.BitVec.extractLsb, hi]
  unfold pte_is_ptr Mk_PTE_Flags _get_PTE_Flags_X _get_PTE_Flags_W _get_PTE_Flags_R
  simp only [hnest a 1 (by omega), hnest b 1 (by omega), hnest a 2 (by omega), hnest b 2 (by omega),
             hnest a 3 (by omega), hnest b 3 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega)]

theorem PteNonAdYdEq32.flags_vrwxu_eq {a b : BitVec 32} (h : PteNonAdYdEq32 a b) :
    let fa := Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)
    let fb := Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)
    _get_PTE_Flags_V fa = _get_PTE_Flags_V fb ∧
    _get_PTE_Flags_R fa = _get_PTE_Flags_R fb ∧
    _get_PTE_Flags_W fa = _get_PTE_Flags_W fb ∧
    _get_PTE_Flags_X fa = _get_PTE_Flags_X fb ∧
    _get_PTE_Flags_U fa = _get_PTE_Flags_U fb ∧
    _get_PTE_Flags_G fa = _get_PTE_Flags_G fb := by
  have hbit : ∀ i : Nat, i ≤ 5 →
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb a 7 0) i i =
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb b 7 0) i i := fun i hi => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hl : Sail.BitVec.extractLsb (Sail.BitVec.extractLsb a 7 0) i i = BitVec.extractLsb' i 1 a := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Sail.BitVec.extractLsb, show i < 8 by omega]
    have hr : Sail.BitVec.extractLsb (Sail.BitVec.extractLsb b 7 0) i i = BitVec.extractLsb' i 1 b := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Sail.BitVec.extractLsb, show i < 8 by omega]
    rw [hl, hr]
    change (BitVec.extractLsb' i 1 a).getLsbD 0 = (BitVec.extractLsb' i 1 b).getLsbD 0
    simp only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 1 by omega, decide_true, Bool.true_and, Nat.add_zero]
    exact bv_getLsbD_eq_of_xor_mask h i (by omega) (mask32_getLsbD_false i (by omega) (by omega))
  unfold Mk_PTE_Flags _get_PTE_Flags_V _get_PTE_Flags_R _get_PTE_Flags_W
         _get_PTE_Flags_X _get_PTE_Flags_U _get_PTE_Flags_G
  exact ⟨hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega), hbit 4 (by omega), hbit 5 (by omega)⟩

/-- Field-by-field equality of all Sv39/Sv48/Sv57 PTE flags and RVY extension fields outside `{A, D, YD}`. -/
structure Pte64StaticFieldsEq (a b : BitVec 64) : Prop where
  v : _get_PTE_Flags_V (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_V (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0))
  r : _get_PTE_Flags_R (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_R (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0))
  w : _get_PTE_Flags_W (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_W (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0))
  x : _get_PTE_Flags_X (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_X (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0))
  u : _get_PTE_Flags_U (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_U (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0))
  g : _get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0))
  pbmt : _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)) =
         _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54))
  n : _get_PTE_Ext_N (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)) =
      _get_PTE_Ext_N (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54))
  resHi : _get_PTE_Ext_res_hi (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)) =
          _get_PTE_Ext_res_hi (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54))
  resLo : _get_PTE_Ext_res_lo (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)) =
          _get_PTE_Ext_res_lo (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54))
  rvyReserved : _get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) =
                _get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54))))
  rvyYr : _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) =
          _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54))))
  rvyYrg : _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) =
           _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54))))
  rvyYw : _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) =
          _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54))))

theorem PteNonAdYdEq64.fields_eq {a b : BitVec 64} (h : PteNonAdYdEq64 a b) :
    Pte64StaticFieldsEq a b := by
  have hbit : ∀ i : Nat, i ≤ 5 →
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb a 7 0) i i =
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb b 7 0) i i := fun i hi => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hl : Sail.BitVec.extractLsb (Sail.BitVec.extractLsb a 7 0) i i = BitVec.extractLsb' i 1 a := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Sail.BitVec.extractLsb, show i < 8 by omega]
    have hr : Sail.BitVec.extractLsb (Sail.BitVec.extractLsb b 7 0) i i = BitVec.extractLsb' i 1 b := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Sail.BitVec.extractLsb, show i < 8 by omega]
    rw [hl, hr]
    change (BitVec.extractLsb' i 1 a).getLsbD 0 = (BitVec.extractLsb' i 1 b).getLsbD 0
    simp only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 1 by omega, decide_true, Bool.true_and, Nat.add_zero]
    exact bv_getLsbD_eq_of_xor_mask h i (by omega) (mask64_getLsbD_false i (by omega) (by omega) (by omega))
  have hext : ∀ (hi lo : Nat), lo ≤ hi → hi ≤ 9 → (∀ k, k < hi - lo + 1 → 54 + lo + k ≠ 58) →
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb a 63 54) hi lo =
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb b 63 54) hi lo := fun hi lo hlo hhi hne => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hlt10 : lo + k < 10 := by omega
    change (BitVec.extractLsb' lo (hi - lo + 1) (BitVec.extractLsb' 54 10 a)).getLsbD k =
           (BitVec.extractLsb' lo (hi - lo + 1) (BitVec.extractLsb' 54 10 b)).getLsbD k
    simp only [BitVec.getLsbD_extractLsb', hk, hlt10, decide_true, Bool.true_and]
    exact bv_getLsbD_eq_of_xor_mask h (54 + (lo + k)) (by omega)
      (mask64_getLsbD_false _ (by omega) (by omega) (by have := hne k hk; omega))
  have hrvy : ∀ (hi lo : Nat), lo ≤ hi → hi ≤ 3 → (∀ k, k < hi - lo + 1 → 55 + lo + k ≠ 58) →
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb a 63 54) 4 1) hi lo =
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb b 63 54) 4 1) hi lo := fun hi lo hlo hhi hne => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hlt4 : lo + k < 4 := by omega
    have hlt10 : 1 + (lo + k) < 10 := by omega
    change (BitVec.extractLsb' lo (hi - lo + 1) (BitVec.extractLsb' 1 4 (BitVec.extractLsb' 54 10 a))).getLsbD k =
           (BitVec.extractLsb' lo (hi - lo + 1) (BitVec.extractLsb' 1 4 (BitVec.extractLsb' 54 10 b))).getLsbD k
    simp only [BitVec.getLsbD_extractLsb', hk, hlt4, hlt10, decide_true, Bool.true_and]
    exact bv_getLsbD_eq_of_xor_mask h (54 + (1 + (lo + k))) (by omega)
      (mask64_getLsbD_false _ (by omega) (by omega) (by have := hne k hk; omega))
  refine ⟨hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
          hbit 4 (by omega), hbit 5 (by omega),
          hext 8 7 (by omega) (by omega) (fun k hk => by omega),
          hext 9 9 (by omega) (by omega) (fun k hk => by omega),
          hext 6 5 (by omega) (by omega) (fun k hk => by omega),
          hext 0 0 (by omega) (by omega) (fun k hk => by omega),
          hrvy 2 0 (by omega) (by omega) (fun k hk => by omega),
          hrvy 0 0 (by omega) (by omega) (fun k hk => by omega),
          hrvy 1 1 (by omega) (by omega) (fun k hk => by omega),
          hrvy 2 2 (by omega) (by omega) (fun k hk => by omega)⟩

theorem PteNonAdYdEq32.leaf_invalid_eq {a b : BitVec 32} (h : PteNonAdYdEq32 a b)
    (hleaf : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) = false) (s : State) :
    (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) (ext_bits_of_PTE b)).run s =
    (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) (ext_bits_of_PTE a)).run s := by
  have hleaf_b : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) = false :=
    h.is_ptr_eq.symm.trans hleaf
  obtain ⟨hv, hr, hw, _, _, _⟩ := h.flags_vrwxu_eq
  unfold pte_is_invalid ext_pte_is_invalid ext_bits_of_PTE
  simp only [Sail.BitVec.length, show (32 == 64) = false from rfl, Bool.false_eq_true, ↓reduceIte,
             hleaf, hleaf_b, hv, hr, hw, Bool.and_false]

theorem PteNonAdYdEq64.leaf_invalid_eq {a b : BitVec 64} (h : PteNonAdYdEq64 a b)
    (hleaf : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) = false) (s : State) :
    (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) (ext_bits_of_PTE b)).run s =
    (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) (ext_bits_of_PTE a)).run s := by
  have hleaf_b : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) = false :=
    h.is_ptr_eq.symm.trans hleaf
  obtain ⟨hv, hr, hw, _, _, _, hpbmt, hn, hrhi, hrlo, hres, _, _, _⟩ := h.fields_eq
  unfold pte_is_invalid ext_pte_is_invalid ext_bits_of_PTE
  simp only [Sail.BitVec.length, show (64 == 64) = true from rfl, ↓reduceIte,
             hleaf, hleaf_b, hv, hr, hw, hpbmt, hn, hrhi, hrlo, hres, Bool.and_false]

theorem PteNonAdYdEq64.get_pte_pbmt_eq {a b : BitVec 64} (h : PteNonAdYdEq64 a b) :
    get_pte_pbmt (ext_bits_of_PTE a) = get_pte_pbmt (ext_bits_of_PTE b) := by
  have hpbmt := h.fields_eq.pbmt
  unfold get_pte_pbmt ext_bits_of_PTE
  simp only [Sail.BitVec.length, show (64 == 64) = true from rfl, ↓reduceIte, hpbmt]

/-- Whether two PTEs of width `pte_width ∈ {4, 8}` agree on all bits outside `{A, D}`
    (32-bit) or `{A, D, YD}` (64-bit). -/
def PteNonAdYdEqW (pte_width : Nat) (a b : BitVec (pte_width * 8)) : Prop :=
  if h : pte_width = 4 then
    PteNonAdYdEq32 (a.cast (by rw [h])) (b.cast (by rw [h]))
  else if h8 : pte_width = 8 then
    PteNonAdYdEq64 (a.cast (by rw [h8])) (b.cast (by rw [h8]))
  else False

/-- Whether `newPte` is a valid Svadu update of `oldPte` at width `pte_width ∈ {4, 8}`
    (`0 → 1` transitions only in `{A, D}` for 32-bit or `{A, D, YD}` for 64-bit). -/
def PteAdYdOnlyUpdateW (pte_width : Nat) (oldPte newPte : BitVec (pte_width * 8)) : Prop :=
  if h : pte_width = 4 then
    PteAdYdOnlyUpdate32 (oldPte.cast (by rw [h])) (newPte.cast (by rw [h]))
  else if h8 : pte_width = 8 then
    PteAdYdOnlyUpdate64 (oldPte.cast (by rw [h8])) (newPte.cast (by rw [h8]))
  else False

theorem PteNonAdYdEqW.refl (w : Nat) (hw : w = 4 ∨ w = 8) (a : BitVec (w * 8)) :
    PteNonAdYdEqW w a a := by
  unfold PteNonAdYdEqW
  rcases hw with rfl | rfl
  · exact PteNonAdYdEq32.refl _
  · exact PteNonAdYdEq64.refl _

theorem PteNonAdYdEqW.symm {w : Nat} {a b : BitVec (w * 8)} (h : PteNonAdYdEqW w a b) :
    PteNonAdYdEqW w b a := by
  unfold PteNonAdYdEqW at h ⊢
  split at h
  · rename_i h4; simp only [h4, ↓reduceDIte] at h ⊢; exact h.symm
  · split at h
    · rename_i h4 h8; simp only [h8, ↓reduceDIte] at h ⊢; exact h.symm
    · exact False.elim h

theorem PteNonAdYdEqW.trans {w : Nat} {a b c : BitVec (w * 8)}
    (h1 : PteNonAdYdEqW w a b) (h2 : PteNonAdYdEqW w b c) : PteNonAdYdEqW w a c := by
  unfold PteNonAdYdEqW at h1 h2 ⊢
  split at h1
  · rename_i h4; simp only [h4, ↓reduceDIte] at h1 h2 ⊢; exact h1.trans h2
  · split at h1
    · rename_i h4 h8; simp only [h8, ↓reduceDIte] at h1 h2 ⊢; exact h1.trans h2
    · exact False.elim h1

theorem PteAdYdOnlyUpdateW.toNonAdYdEqW {w : Nat} {a b : BitVec (w * 8)}
    (h : PteAdYdOnlyUpdateW w a b) : PteNonAdYdEqW w a b := by
  unfold PteAdYdOnlyUpdateW at h
  unfold PteNonAdYdEqW
  split at h
  · rename_i h4; simp only [h4, ↓reduceDIte] at h ⊢; exact h.toNonAdYdEq
  · split at h
    · rename_i h4 h8; simp only [h8, ↓reduceDIte] at h ⊢; exact h.toNonAdYdEq
    · exact False.elim h

theorem PteNonAdYdEqW.is_ptr_eq {w : Nat} (hw : w = 4 ∨ w = 8) {a b : BitVec (w * 8)}
    (h : PteNonAdYdEqW w a b) :
    pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
    pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) := by
  rcases hw with rfl | rfl
  · simp [PteNonAdYdEqW] at h; exact h.is_ptr_eq
  · simp [PteNonAdYdEqW] at h; exact h.is_ptr_eq

private theorem pte_flags_set_ad (f : BitVec 8) (w : Bool) :
    _update_PTE_Flags_D (_update_PTE_Flags_A (Mk_PTE_Flags f) 1#1)
      (_get_PTE_Flags_D (Mk_PTE_Flags f) ||| bool_to_bits w) =
    if w then f ||| (1#8 <<< 6) ||| (1#8 <<< 7) else f ||| (1#8 <<< 6) := by
  cases w <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold Mk_PTE_Flags _update_PTE_Flags_D _update_PTE_Flags_A _get_PTE_Flags_D
           bool_to_bits bool_bits_forwards Sail.BitVec.updateSubrange Sail.BitVec.extractLsb BitVec.updateSubrange'
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp)

private theorem bv_ofNat_getLsbD_false_of_ge8 {n c i : Nat} (hc : c < 256) (h8 : 8 ≤ i) :
    (BitVec.ofNat n c).getLsbD i = false := by
  simp only [BitVec.getLsbD_ofNat]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) h8
    simpa using this)), Bool.and_false]

private theorem updateSubrange_7_0_or_bits {n : Nat} (_hn : 8 ≤ n) (x : BitVec n) (w : Bool) :
    Sail.BitVec.updateSubrange x 7 0
      (if w then Sail.BitVec.extractLsb x 7 0 ||| (1#8 <<< 6) ||| (1#8 <<< 7)
       else Sail.BitVec.extractLsb x 7 0 ||| (1#8 <<< 6)) =
    if w then x ||| (1#n <<< 6) ||| (1#n <<< 7) else x ||| (1#n <<< 6) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold Sail.BitVec.updateSubrange BitVec.updateSubrange' Sail.BitVec.extractLsb
  by_cases h8 : i < 8
  · match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      cases w <;> simp [hi]
  · have hge : 8 ≤ i := Nat.le_of_not_lt h8
    have h6 : i ≠ 6 := by omega
    have h7 : i ≠ 7 := by omega
    have hnot255 : (~~~(255#n)).getLsbD i = true := by
      rw [BitVec.getLsbD_not, bv_ofNat_getLsbD_false_of_ge8 (by omega) hge]
      simp [hi]
    have hmask : ((~~~((BitVec.allOnes (7 - 0 + 1)).setWidth n <<< 0))).getLsbD i = true := by
      have heq : (BitVec.allOnes (7 - 0 + 1)).setWidth n <<< 0 = (255#n) := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        by_cases hk8 : k < 8
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
            simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
                       BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
            decide
        · simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hk8),
                bv_ofNat_getLsbD_false_of_ge8 (c := 255) (by omega) (Nat.le_of_not_lt hk8)]
      rwa [heq]
    have hge_ext : ∀ (v : BitVec 8), (v.setWidth n <<< 0).getLsbD i = false := fun v => by
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge v i hge]
    cases w <;> (
      simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_or, BitVec.getLsbD_and,
                 hmask, hge_ext, one_shiftLeft_getLsbD_false h6, one_shiftLeft_getLsbD_false h7,
                 Bool.true_and, Bool.or_false])

private theorem pte_or_ad_update_32 (pte : BitVec 32) (w : Bool) :
    PteAdYdOnlyUpdate32 pte (if w then pte ||| (1#32 <<< 6) ||| (1#32 <<< 7) else pte ||| (1#32 <<< 6)) := by
  unfold PteAdYdOnlyUpdate32
  constructor <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases w <;> (
      simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 BitVec.getLsbD_or, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      by_cases h6 : i = 6
      · subst h6; simp
      · by_cases h7 : i = 7
        · subst h7; simp
        · rw [one_shiftLeft_getLsbD_false h6]
          try rw [one_shiftLeft_getLsbD_false h7]
          cases pte.getLsbD i <;> simp))

private theorem pte_or_ad_update_64 (pte : BitVec 64) (w : Bool) :
    PteAdYdOnlyUpdate64 pte (if w then pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) else pte ||| (1#64 <<< 6)) := by
  unfold PteAdYdOnlyUpdate64
  constructor <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases w <;> (
      simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 BitVec.getLsbD_or, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      by_cases h6 : i = 6
      · subst h6; simp
      · by_cases h7 : i = 7
        · subst h7; simp
        · rw [one_shiftLeft_getLsbD_false h6]
          try rw [one_shiftLeft_getLsbD_false h7]
          cases pte.getLsbD i <;> simp))

theorem updated_pte_bits_ad_only_32 (pte : BitVec 32) (ac : AccessType ext_access_type)
    (s : State) (pte1 : BitVec 32) (s' : State)
    (hrun : (updated_pte_bits pte ac).run s = .ok (some pte1) s') :
    s' = s ∧ PteAdYdOnlyUpdate32 pte pte1 := by
  unfold updated_pte_bits at hrun
  sail_step hrun => is_w, s1, hisw
  have hs1 : s1 = s := by
    cases ac with
    | InstructionFetch _ | Read _ | Write _ | ReadWrite _ => exact (pure_ok_iff.mp hisw).2.symm
    | Cache c =>
      cases c with
      | Zero => exact (pure_ok_iff.mp hisw).2.symm
      | Inval | CleanFlush => exact False.elim (internal_error_not_ok hisw)
  subst s1
  dsimp only at hrun
  rw [pte_flags_set_ad, updateSubrange_7_0_or_bits (by omega)] at hrun
  cases is_w <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hrun <;> split at hrun
  · obtain ⟨hval, hs'⟩ := pure_ok_iff.mp hrun
    exact ⟨hs'.symm, (Option.some.inj hval) ▸ pte_or_ad_update_32 pte false⟩
  · cases hrun
  · obtain ⟨hval, hs'⟩ := pure_ok_iff.mp hrun
    exact ⟨hs'.symm, (Option.some.inj hval) ▸ pte_or_ad_update_32 pte true⟩
  · cases hrun

theorem updated_pte_bits_ad_only_64 (pte : BitVec 64) (ac : AccessType ext_access_type)
    (s : State) (pte1 : BitVec 64) (s' : State)
    (hrun : (updated_pte_bits pte ac).run s = .ok (some pte1) s') :
    s' = s ∧ PteAdYdOnlyUpdate64 pte pte1 := by
  unfold updated_pte_bits at hrun
  sail_step hrun => is_w, s1, hisw
  have hs1 : s1 = s := by
    cases ac with
    | InstructionFetch _ | Read _ | Write _ | ReadWrite _ => exact (pure_ok_iff.mp hisw).2.symm
    | Cache c =>
      cases c with
      | Zero => exact (pure_ok_iff.mp hisw).2.symm
      | Inval | CleanFlush => exact False.elim (internal_error_not_ok hisw)
  subst s1
  dsimp only at hrun
  rw [pte_flags_set_ad, updateSubrange_7_0_or_bits (by omega)] at hrun
  cases is_w <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hrun <;> split at hrun
  · obtain ⟨hval, hs'⟩ := pure_ok_iff.mp hrun
    exact ⟨hs'.symm, (Option.some.inj hval) ▸ pte_or_ad_update_64 pte false⟩
  · cases hrun
  · obtain ⟨hval, hs'⟩ := pure_ok_iff.mp hrun
    exact ⟨hs'.symm, (Option.some.inj hval) ▸ pte_or_ad_update_64 pte true⟩
  · cases hrun

private theorem pte_or_ad_yd_update_64 (pte : BitVec 64) :
    PteAdYdOnlyUpdate64 pte (pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)) := by
  unfold PteAdYdOnlyUpdate64
  constructor <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
               BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    by_cases h6 : i = 6
    · subst h6; simp
    · by_cases h7 : i = 7
      · subst h7; simp
      · by_cases h58 : i = 58
        · subst h58; simp
        · simp only [one_shiftLeft_getLsbD_false h6, one_shiftLeft_getLsbD_false h7,
                     one_shiftLeft_getLsbD_false h58, Bool.or_false]
          cases pte.getLsbD i <;> simp)

private theorem updated_cheri_pte_bits_32_none (pte : BitVec 32)
    (ac : AccessType ext_access_type) (s : State) :
    (updated_cheri_pte_bits pte ac).run s = .ok none s := by
  unfold updated_cheri_pte_bits ext_bits_of_PTE
  simp only [Sail.BitVec.length, show (32 == 64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem sailME_lift_bind_run {α β : Type} (m : SailM α) (f : α → SailME β β)
    {s s1 : State} {a : α} (hm : m.run s = .ok a s1) :
    (SailME.run ((liftM m : SailME β α) >>= f)).run s = (SailME.run (f a)).run s1 := by
  unfold EStateM.run at hm
  unfold SailME.run PreSail.PreSailME.run EStateM.run
  simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
             Functor.map, EStateM.map, liftM, monadLift, MonadLiftT.monadLift,
             MonadLift.monadLift, ExceptT.lift, EStateM.bind, hm]

private theorem sailME_lift_bind_run_err {α β : Type} (m : SailM α) (f : α → SailME β β)
    {s s1 : State} {e : Error exception} (hm : m.run s = .error e s1) :
    (SailME.run ((liftM m : SailME β α) >>= f)).run s = .error e s1 := by
  unfold EStateM.run at hm
  unfold SailME.run PreSail.PreSailME.run EStateM.run
  simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk,
             Functor.map, EStateM.map, liftM, monadLift, MonadLiftT.monadLift,
             MonadLift.monadLift, ExceptT.lift, EStateM.bind, hm]

private theorem sailME_lift_bind_ok_elim {α β : Type} {m : SailM α} {f : α → SailME β β}
    {s s' : State} {b : β}
    (h : (SailME.run ((liftM m : SailME β α) >>= f)).run s = .ok b s') :
    ∃ a sa, m.run s = .ok a sa ∧ (SailME.run (f a)).run sa = .ok b s' := by
  cases hm : m.run s with
  | error e sa => rw [sailME_lift_bind_run_err _ _ hm] at h; cases h
  | ok a sa => exact ⟨a, sa, rfl, by rwa [sailME_lift_bind_run _ _ hm] at h⟩

private theorem stateEq_sail_assert (b : Bool) (msg : String) (s : State) (u : Unit) (s' : State)
    (h : (sail_assert b msg).run s = .ok u s') : s' = s := by
  unfold sail_assert PreSail.sail_assert at h
  split at h
  · exact (pure_ok_iff.mp h).2.symm
  · simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw, EStateM.run] at h

private theorem sailME_throw_bind_run {α β : Type} (e : β) (f : α → SailME β β) (s : State) :
    (SailME.run (SailME.throw e >>= f)).run s = .ok e s := rfl

private theorem sailME_pure_run {β : Type} (b : β) (s : State) :
    (SailME.run (Pure.pure b : SailME β β)).run s = .ok b s := rfl

private theorem extractLsb_63_54_or_bits67 (pte : BitVec 64) :
    Sail.BitVec.extractLsb (pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)) 63 54 =
    Sail.BitVec.extractLsb pte 63 54 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.extractLsb' 54 10 (pte ||| (1#64 <<< 6) ||| (1#64 <<< 7))).getLsbD i =
         (BitVec.extractLsb' 54 10 pte).getLsbD i
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
             BitVec.getLsbD_or, one_shiftLeft_getLsbD_false (show 54 + i ≠ 6 by omega),
             one_shiftLeft_getLsbD_false (show 54 + i ≠ 7 by omega), Bool.or_false]

private theorem pte_ad_only_preserves_yd (a b : BitVec 64) (h : PteAdYdOnlyUpdate64 a b) :
    _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) = 1#1 →
    _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)))) = 1#1 := by
  intro ha
  have h58 : b.getLsbD 58 = a.getLsbD 58 := by
    have h0 := congrArg (fun v => v.getLsbD 58) h.2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               show (58 : Nat) < 64 by omega, decide_true, Bool.true_and] at h0
    simp only [Mk_PTE_Ext, Mk_PTE_RVY_SVYRG, _get_PTE_Ext_rvy, _get_PTE_RVY_SVYRG_YD,
               Sail.BitVec.extractLsb] at ha
    have ha58 : a.getLsbD 58 = true := by
      have := congrArg (fun v => v.getLsbD 0) ha
      simpa using this
    cases hb : b.getLsbD 58 <;> simp_all
  simp only [Mk_PTE_Ext, Mk_PTE_RVY_SVYRG, _get_PTE_Ext_rvy, _get_PTE_RVY_SVYRG_YD,
             Sail.BitVec.extractLsb] at ha ⊢
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have ha0 : a.getLsbD 58 = true := by
    have := congrArg (fun v => v.getLsbD 0) ha
    simpa using this
  simp [BitVec.extractLsb, h58, ha0]

private theorem updated_pte_bits_64_tagged_write (pte : BitVec 64)
    (ac : AccessType ext_access_type) (s : State) (htw : isTaggedWrite ac = true) :
    let pte_ad := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)
    (pte_ad ≠ pte → (updated_pte_bits pte ac).run s = .ok (some pte_ad) s) ∧
    (pte_ad = pte → (updated_pte_bits pte ac).run s = .ok none s) := by
  have hbits : Sail.BitVec.updateSubrange pte 7 0
      (_update_PTE_Flags_D (_update_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) 1#1)
        (_get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) ||| bool_to_bits true)) =
      pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) := by
    rw [pte_flags_set_ad, updateSubrange_7_0_or_bits (by omega)]
    rfl
  cases ac with
  | Write _ | ReadWrite _ =>
    constructor <;> intro h <;> (unfold updated_pte_bits; simp only [pure_bind, hbits])
    · have hne : ((pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)) != pte) = true := bne_iff_ne.mpr h
      simp only [hne, ↓reduceIte]; rfl
    · have heq : ((pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)) != pte) = false := by
        rw [h]; exact bne_self_eq_false pte
      simp only [heq, Bool.false_eq_true, ↓reduceIte]; rfl
  | _ => simp [isTaggedWrite] at htw

/-- Svadu `update_pte` characterization for both 32-bit and 64-bit PTEs:
    either it performs no memory write (`s' = s`, returning `Ok none` or `Err`), or it
    invokes `write_pte pteAddr pte_width newPte` where `newPte` satisfies
    `PteAdYdOnlyUpdateW pte_width pte newPte`. -/
theorem update_pte_svadu_ad_yd_only (pte_width : Nat) (hpw : pte_width = 4 ∨ pte_width = 8)
    (pteAddr : physaddr) (pte : BitVec (pte_width * 8)) (ac : AccessType ext_access_type)
    (ep : ext_ptw) (s : State) (res : Result (Option (BitVec (pte_width * 8))) PTW_Error × ext_ptw)
    (s' : State)
    (hSvadu : Functions.plat_enable_dirty_update = true)
    (hrun : (update_pte pte_width pteAddr pte ac ep).run s = .ok res s') :
    (s' = s ∧ ∀ p', res.1 ≠ .Ok (some p')) ∨
    ∃ (newPte : BitVec (pte_width * 8)) (wr : Result Bool ExceptionType),
      PteAdYdOnlyUpdateW pte_width pte newPte ∧
      (write_pte pteAddr pte_width newPte).run s = .ok wr s' ∧
      (match wr with
       | .Ok _ => res.1 = .Ok (some newPte)
       | .Err _ => res.1 = .Err (.PTW_Access ())) := by
  rcases hpw with rfl | rfl
  · -- pte_width = 4 (32-bit PTE)
    unfold update_pte at hrun
    simp only [bind_assoc] at hrun
    cases hu : (updated_pte_bits pte ac).run s with
    | error e sa =>
      rw [sailME_lift_bind_run_err _ _ hu] at hrun
      cases hrun
    | ok u su =>
      cases u with
      | none =>
        have hsu : su = s := by
          unfold updated_pte_bits at hu
          sail_step hu => is_w, s1, hisw
          have hs1 : s1 = s := by
            cases ac with
            | InstructionFetch _ | Read _ | Write _ | ReadWrite _ => exact (pure_ok_iff.mp hisw).2.symm
            | Cache c =>
              cases c with
              | Zero => exact (pure_ok_iff.mp hisw).2.symm
              | Inval | CleanFlush => exact False.elim (internal_error_not_ok hisw)
          subst s1; dsimp only at hu; split at hu
          · simp [Pure.pure, pure, EStateM.run, EStateM.pure] at hu
          · exact (pure_ok_iff.mp hu).2.symm
        subst su
        rw [sailME_lift_bind_run _ _ hu] at hrun
        simp only [bind_assoc] at hrun
        rw [sailME_lift_bind_run _ _ (updated_cheri_pte_bits_32_none pte ac s)] at hrun
        rw [sailME_throw_bind_run] at hrun
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
        exact Or.inl ⟨rfl, fun _ h => by cases h⟩
      | some pte1 =>
        obtain ⟨hsu, hupd⟩ := updated_pte_bits_ad_only_32 pte ac s pte1 su hu
        subst su
        rw [sailME_lift_bind_run _ _ hu] at hrun
        simp only [bind_assoc] at hrun
        rw [sailME_lift_bind_run _ _ (updated_cheri_pte_bits_32_none pte1 ac s)] at hrun
        simp only [hSvadu, Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
        change (SailME.run (do
          match (← (write_pte pteAddr 4 pte1 : SailME _ _)) with
          | .Ok _ => pure ((Result.Ok (some pte1), ep))
          | .Err _ => pure ((Result.Err (PTW_Error.PTW_Access ()), { ep with cheri_page_fault := none })))).run s = .ok res s' at hrun
        cases hwr : (write_pte pteAddr 4 pte1).run s with
        | error e se =>
          rw [sailME_lift_bind_run_err _ _ hwr] at hrun
          cases hrun
        | ok wr sw =>
          rw [sailME_lift_bind_run _ _ hwr] at hrun
          cases wr with
          | Ok b =>
            rw [sailME_pure_run] at hrun
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
            exact Or.inr ⟨pte1, .Ok b, by simpa [PteAdYdOnlyUpdateW] using hupd, hwr, rfl⟩
          | Err e =>
            rw [sailME_pure_run] at hrun
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
            exact Or.inr ⟨pte1, .Err e, by simpa [PteAdYdOnlyUpdateW] using hupd, hwr, rfl⟩
  · -- pte_width = 8 (64-bit PTE): reuse `update_pte_svadu_spec`
    by_cases hms_ex : ∃ ms, s.regs.get? Register.mstatus = some ms
    · obtain ⟨ms, hms⟩ := hms_ex
      have hspec := update_pte_svadu_spec pteAddr pte ac ep s ms hms hSvadu
      dsimp only at hspec
      let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))
      let pte_new := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
      by_cases hcond : isTaggedWrite ac = true ∧ _get_Mstatus_YRGE ms = 1#1 ∧ yd = 0#1
      · obtain ⟨htw, hyrge1, hyd0⟩ := hcond
        have ⟨hok_s, herr_s⟩ := hspec.1 htw hyrge1 hyd0
        cases hwr : (write_pte pteAddr 8 pte_new).run s with
        | error e se =>
          unfold update_pte at hrun
          simp only [bind_assoc] at hrun
          -- fall back directly: when write_pte errors, update_pte errors (contradicting hrun)
          by_cases had : pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) = pte
          · have hopt := (updated_pte_bits_64_tagged_write pte ac s htw).2 had
            have hch := updated_cheri_pte_bits_preserves_other_bits pte ac s ms hms htw hyrge1 hyd0
            rw [sailME_lift_bind_run _ _ hopt] at hrun
            simp only [bind_assoc] at hrun
            rw [sailME_lift_bind_run _ _ hch] at hrun
            have hpeq : pte ||| (1#64 <<< 58) = pte_new := by dsimp only [pte_new]; rw [had]
            rw [hpeq] at hrun
            simp only [pure_bind, hSvadu, Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
            rw [sailME_lift_bind_run_err _ _ hwr] at hrun
            cases hrun
          · have hopt := (updated_pte_bits_64_tagged_write pte ac s htw).1 had
            have hyd0_ad : _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb (pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)) 63 54)))) = 0#1 := by
              rw [extractLsb_63_54_or_bits67]; exact hyd0
            have hch := updated_cheri_pte_bits_preserves_other_bits (pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)) ac s ms hms htw hyrge1 hyd0_ad
            rw [sailME_lift_bind_run _ _ hopt] at hrun
            simp only [bind_assoc] at hrun
            rw [sailME_lift_bind_run _ _ hch] at hrun
            simp only [pure_bind, hSvadu, Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
            rw [sailME_lift_bind_run_err _ _ hwr] at hrun
            cases hrun
        | ok wr sw =>
          cases wr with
          | Ok b =>
            have h1 := hok_s b sw hwr
            rw [h1] at hrun; cases hrun
            exact Or.inr ⟨pte_new, .Ok b, by simpa [PteAdYdOnlyUpdateW, pte_new] using pte_or_ad_yd_update_64 pte, hwr, rfl⟩
          | Err e =>
            have h1 := herr_s e sw hwr
            rw [h1] at hrun; cases hrun
            exact Or.inr ⟨pte_new, .Err e, by simpa [PteAdYdOnlyUpdateW, pte_new] using pte_or_ad_yd_update_64 pte, hwr, rfl⟩
      · have hnot : isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1 := by
          cases h1 : isTaggedWrite ac with
          | false => exact Or.inl rfl
          | true =>
            by_cases h2 : _get_Mstatus_YRGE ms = 1#1
            · right; right
              have hne : yd ≠ 0#1 := fun h3 => hcond ⟨h1, h2, h3⟩
              have hbv1 : ∀ x : BitVec 1, x ≠ 0#1 → x = 1#1 := by decide
              exact hbv1 yd hne
            · right; left
              have hbv1 : ∀ x : BitVec 1, x ≠ 1#1 → x = 0#1 := by decide
              exact hbv1 (_get_Mstatus_YRGE ms) h2
        have ⟨hsome, hnone⟩ := hspec.2 hnot
        cases hu : (updated_pte_bits pte ac).run s with
        | error e se =>
          unfold update_pte at hrun
          simp only [bind_assoc] at hrun
          rw [sailME_lift_bind_run_err _ _ hu] at hrun
          cases hrun
        | ok u su =>
          cases u with
          | none =>
            have hsu : su = s := by
              unfold updated_pte_bits at hu
              sail_step hu => is_w, s1, hisw
              have hs1 : s1 = s := by
                cases ac with
                | InstructionFetch _ | Read _ | Write _ | ReadWrite _ => exact (pure_ok_iff.mp hisw).2.symm
                | Cache c =>
                  cases c with
                  | Zero => exact (pure_ok_iff.mp hisw).2.symm
                  | Inval | CleanFlush => exact False.elim (internal_error_not_ok hisw)
              subst s1; dsimp only at hu; split at hu
              · simp [Pure.pure, pure, EStateM.run, EStateM.pure] at hu
              · exact (pure_ok_iff.mp hu).2.symm
            subst su
            have h1 := hnone hu
            rw [h1] at hrun; cases hrun
            exact Or.inl ⟨rfl, fun _ h => by cases h⟩
          | some pte1 =>
            obtain ⟨hsu, hupd⟩ := updated_pte_bits_ad_only_64 pte ac s pte1 su hu
            subst su
            have ⟨hok_s, herr_s⟩ := hsome pte1 hu
            cases hwr : (write_pte pteAddr 8 pte1).run s with
            | error e se =>
              unfold update_pte at hrun
              simp only [bind_assoc] at hrun
              rw [sailME_lift_bind_run _ _ hu] at hrun
              simp only [bind_assoc] at hrun
              have hchn : (updated_cheri_pte_bits pte1 ac).run s = .ok none s := by
                unfold updated_cheri_pte_bits ext_bits_of_PTE
                rcases hnot with htw0 | hyrge0 | hyd1
                · simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                             Sail.BitVec.length, beq_self_eq_true, htw0, Bool.false_eq_true, ↓reduceIte]
                · cases htw : isTaggedWrite ac with
                  | false =>
                    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                               Sail.BitVec.length, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  | true =>
                    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
                               Sail.BitVec.length, beq_self_eq_true, hms, hyrge0,
                               show (0#1 == 1#1) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                · have hyd1' := pte_ad_only_preserves_yd pte pte1 hupd hyd1
                  cases htw : isTaggedWrite ac with
                  | false =>
                    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                               Sail.BitVec.length, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  | true =>
                    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
                               Sail.BitVec.length, beq_self_eq_true, hms, hyd1',
                               show (1#1 == 0#1) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [sailME_lift_bind_run _ _ hchn] at hrun
              simp only [pure_bind, hSvadu, Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
              rw [sailME_lift_bind_run_err _ _ hwr] at hrun
              cases hrun
            | ok wr sw =>
              cases wr with
              | Ok b =>
                have h1 := hok_s b sw hwr
                rw [h1] at hrun; cases hrun
                exact Or.inr ⟨pte1, .Ok b, by simpa [PteAdYdOnlyUpdateW] using hupd, hwr, rfl⟩
              | Err e =>
                have h1 := herr_s e sw hwr
                rw [h1] at hrun; cases hrun
                exact Or.inr ⟨pte1, .Err e, by simpa [PteAdYdOnlyUpdateW] using hupd, hwr, rfl⟩
    · -- mstatus absent: if `updated_cheri_pte_bits` runs it throws, so `isTaggedWrite ac = false`
      unfold update_pte at hrun
      simp only [bind_assoc] at hrun
      cases hu : (updated_pte_bits pte ac).run s with
      | error e se =>
        rw [sailME_lift_bind_run_err _ _ hu] at hrun; cases hrun
      | ok u su =>
        have hch_none : ∀ (q : BitVec 64),
            (updated_cheri_pte_bits q ac).run s = .ok none s ∨
            ∀ r sr, (updated_cheri_pte_bits q ac).run s ≠ .ok r sr := by
          intro q
          unfold updated_cheri_pte_bits ext_bits_of_PTE
          cases htw : isTaggedWrite ac with
          | false =>
            left
            simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                       Sail.BitVec.length, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          | true =>
            right; intro r sr hr
            simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                       readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
                       Sail.BitVec.length, beq_self_eq_true, ↓reduceIte] at hr
            cases hg : s.regs.get? Register.mstatus with
            | none => simp [hg, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hr
            | some ms => exact hms_ex ⟨ms, hg⟩
        cases u with
        | none =>
          have hsu : su = s := by
            unfold updated_pte_bits at hu
            sail_step hu => is_w, s1, hisw
            have hs1 : s1 = s := by
              cases ac with
              | InstructionFetch _ | Read _ | Write _ | ReadWrite _ => exact (pure_ok_iff.mp hisw).2.symm
              | Cache c =>
                cases c with
                | Zero => exact (pure_ok_iff.mp hisw).2.symm
                | Inval | CleanFlush => exact False.elim (internal_error_not_ok hisw)
            subst s1; dsimp only at hu; split at hu
            · simp [Pure.pure, pure, EStateM.run, EStateM.pure] at hu
            · exact (pure_ok_iff.mp hu).2.symm
          subst su
          rw [sailME_lift_bind_run _ _ hu] at hrun
          simp only [bind_assoc] at hrun
          rcases hch_none pte with hchn | hcherr
          · rw [sailME_lift_bind_run _ _ hchn] at hrun
            rw [sailME_throw_bind_run] at hrun
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
            exact Or.inl ⟨rfl, fun _ h => by cases h⟩
          · cases hch : (updated_cheri_pte_bits pte ac).run s with
            | ok r sr => exact absurd hch (hcherr r sr)
            | error e sr => rw [sailME_lift_bind_run_err _ _ hch] at hrun; cases hrun
        | some pte1 =>
          obtain ⟨hsu, hupd⟩ := updated_pte_bits_ad_only_64 pte ac s pte1 su hu
          subst su
          rw [sailME_lift_bind_run _ _ hu] at hrun
          simp only [bind_assoc] at hrun
          rcases hch_none pte1 with hchn | hcherr
          · rw [sailME_lift_bind_run _ _ hchn] at hrun
            simp only [pure_bind, hSvadu, Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
            cases hwr : (write_pte pteAddr 8 pte1).run s with
            | error e se => rw [sailME_lift_bind_run_err _ _ hwr] at hrun; cases hrun
            | ok wr sw =>
              rw [sailME_lift_bind_run _ _ hwr] at hrun
              cases wr with
              | Ok b =>
                rw [sailME_pure_run] at hrun; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
                exact Or.inr ⟨pte1, .Ok b, by simpa [PteAdYdOnlyUpdateW] using hupd, hwr, rfl⟩
              | Err e =>
                rw [sailME_pure_run] at hrun; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
                exact Or.inr ⟨pte1, .Err e, by simpa [PteAdYdOnlyUpdateW] using hupd, hwr, rfl⟩
          · cases hch : (updated_cheri_pte_bits pte1 ac).run s with
            | ok r sr => exact absurd hch (hcherr r sr)
            | error e sr => rw [sailME_lift_bind_run_err _ _ hch] at hrun; cases hrun

/-! ### 2. Physical Memory Locality of `write_pte` -/

/-- Whether physical byte address `a` lies inside the half-open interval `[base, base + size)`. -/
def InByteRange (base : physaddr) (size : Nat) (a : Nat) : Prop :=
  (bits_of_physaddr base).toNat ≤ a ∧ a < (bits_of_physaddr base).toNat + size

/-- `write_pte` preserves capability/mode/control registers, all RAM bytes inside
    `SandboxPAddr`, monotonic hardware tag clearing (no tag forgery; note `__WriteRAM_Meta`
    clears the tag bit of the whole 16-byte aligned granule containing `paddr`), and
    `RamCapsBoundedOn SandboxPAddr Auth`. Either `s'.mem = s.mem` or only the little-endian
    bytes in `InByteRange paddr pte_size` are updated to `pte`. -/
theorem write_pte_svadu_locality
    {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pte_size : Nat) (hpw : pte_size = 4 ∨ pte_size = 8)
    (pte : BitVec (pte_size * 8)) (hout : PteOutside SandboxPAddr s paddr pte_size)
    (res : Result Bool ExceptionType) (s' : State)
    (hrun : (write_pte paddr pte_size pte).run s = .ok res s') :
    CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧ TlbEq s s' ∧
    (∀ a : BitVec 64, SandboxPAddr a → s'.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    (∀ ta : BitVec 64, (read_tag_bool ta).run s' = .ok true s' →
      (read_tag_bool ta).run s = .ok true s) ∧
    (∀ Auth, RamCapsBoundedOn SandboxPAddr Auth s → RamCapsBoundedOn SandboxPAddr Auth s') ∧
    (((match res with | .Ok _ => False | .Err _ => True) ∧ s'.mem = s.mem) ∨
      (∀ a : Nat, ¬ InByteRange paddr pte_size a → s'.mem[a]? = s.mem[a]?) ∧
      (∀ i : Fin pte_size,
        s'.mem[(bits_of_physaddr paddr).toNat + i.val]? =
          some ((pte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8))) := by
  have _ := hplat
  have hmem_on : ∀ {t : State},
      (∀ a : Nat, ¬ InByteRange paddr pte_size a → t.mem[a]? = s.mem[a]?) →
      ∀ a : BitVec 64, SandboxPAddr a → t.mem[a.toNat]? = s.mem[a.toNat]? := by
    intro t hkeep addr hsb
    apply hkeep
    rintro ⟨hlo, hhi⟩
    have hk : addr.toNat - (bits_of_physaddr paddr).toNat < pte_size := by omega
    have hno := hout.2.2 (addr.toNat - (bits_of_physaddr paddr).toNat) hk
    have hbv : BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + (addr.toNat - (bits_of_physaddr paddr).toNat)) = addr := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have := addr.isLt; omega
    rw [← hbv] at hsb
    exact hno hsb
  unfold write_pte mem_write_value_priv mem_write_value_priv_meta at hrun
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure] at hrun
  unfold checked_mem_write at hrun
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
  sail_step hrun => pac, spac, hpac
  have hspac : spac = s := stateEq_phys_access_check _ _ _ _ _ _ s pac spac hpac
  subst spac
  cases pac with
  | some _ =>
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
    exact ⟨fun _ _ => rfl, ModeRegsEq.refl s, CtrlRegsEq.refl s, rfl,
           fun _ _ => rfl, fun _ h => h, fun _ h => h, Or.inl ⟨trivial, rfl⟩⟩
  | none =>
    sail_step hrun => mmio, smmio, hmmio
    have hsmmio : smmio = s := stateEq_within_mmio_writable paddr pte_size s mmio smmio hmmio
    subst smmio
    cases mmio with
    | true =>
      exfalso
      have hnr := hout.1
      unfold within_mmio_readable get_config_rvfi at hnr
      unfold within_mmio_writable get_config_rvfi at hmmio
      simp only [Bool.false_eq_true, ↓reduceIte] at hnr hmmio
      sail_step hnr => cl1, scl1, hcl1
      have := stateEq_within_clint paddr pte_size s cl1 scl1 hcl1; subst scl1
      rw [esm_bind_ok hcl1] at hmmio
      have h1 := (pure_ok_iff.mp hnr).1
      have h2 := (pure_ok_iff.mp hmmio).1
      unfold within_htif_readable at h1
      unfold within_htif_writable at h2
      rcases hpw with rfl | rfl <;> simp at h1 h2 <;> simp_all
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      sail_step hrun => wk, swk, hwk
      have hswk : swk = s := stateEq_write_kind_of_flags false false false s wk swk hwk
      subst swk
      simp only [ext_check_phys_mem_write] at hrun
      unfold phys_mem_write at hrun
      by_cases hrvfi : ((get_config_rvfi ()) && (out_of_rvfi_dii_range paddr pte_size)) = true
      · simp only [hrvfi, ↓reduceIte] at hrun
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
        exact ⟨fun _ _ => rfl, ModeRegsEq.refl s, CtrlRegsEq.refl s, rfl,
               fun _ _ => rfl, fun _ h => h, fun _ h => h, Or.inl ⟨trivial, rfl⟩⟩
      · simp only [hrvfi, Bool.false_eq_true, ↓reduceIte] at hrun
        sail_step hrun => b, sb, hb
        obtain ⟨_, hs'eq⟩ := pure_ok_iff.mp hrun
        have hsb : sb = s' := hs'eq
        subst sb
        have hw_bound : pte_size ≤ 2 ^ 64 - 16 := by rcases hpw with rfl | rfl <;> omega
        have ⟨hregs_eff, hram_eff⟩ := write_ram_tag_false_effect htag wk paddr pte_size hw_bound _ s b s' hb
        have hmem_tags :
            (∀ ta : BitVec 64, (read_tag_bool ta).run s' = .ok true s' →
              (read_tag_bool ta).run s = .ok true s) ∧
            (∀ a : Nat, ¬ InByteRange paddr pte_size a → s'.mem[a]? = s.mem[a]?) ∧
            (∀ i : Fin pte_size,
              s'.mem[(bits_of_physaddr paddr).toNat + i.val]? =
                some ((pte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8)) := by
          cases paddr with | Physaddr waddr =>
          unfold write_ram at hb
          dsimp only at hb
          sail_step hb => smw, s1, hsmw
          unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write at hsmw
          dsimp only at hsmw
          have hcw : BitVec.setWidth (8 * pte_size) pte = pte.cast (Nat.mul_comm pte_size 8) := by
            rcases hpw with rfl | rfl <;> rfl
          rw [hcw] at hsmw
          obtain ⟨mem', hwb, hkeep, hset⟩ := writeBytes_spec waddr.toNat (pte.cast (Nat.mul_comm pte_size 8)) s
          rw [esm_bind_ok hwb] at hsmw
          obtain ⟨hsmw_val, hs1⟩ := pure_ok_iff.mp hsmw
          rw [← hsmw_val, ← hs1] at hb
          dsimp only at hb
          sail_step hb => u, sm, hmeta
          simp only [default_meta] at hmeta
          rw [WriteRAM_Meta_tag_false_eval] at hmeta
          obtain ⟨_, hmem_eq, htags⟩ := writeTagRange_false_spec htag _ _ _ _ sm hmeta
          obtain ⟨_, rfl⟩ := pure_ok_iff.mp hb
          refine ⟨fun ta hrt' => (htag.read_indep_regs_mem ta s s.regs mem' true).mp (htags ta hrt').1,
                  fun a ha => by rw [hmem_eq]; apply hkeep; unfold InByteRange bits_of_physaddr at ha; dsimp only at ha; omega,
                  fun i => by rw [hmem_eq]; exact hset i⟩
        refine ⟨fun r _ => by rw [hregs_eff], ModeRegsEq.of_regs_eq hregs_eff.symm,
                CtrlRegsEq.of_regs_eq hregs_eff, by unfold TlbEq; rw [hregs_eff],
                hmem_on hmem_tags.2.1,
                hmem_tags.1,
                fun Auth hbdd a v o hsb hal hrt hrb =>
                  let ⟨hrt_s, hrb_s⟩ := hram_eff a v o hal hrt hrb
                  hbdd a v o hsb hal hrt_s hrb_s,
                Or.inr hmem_tags.2⟩

/-! ### 3. Read-after-Write Helpers for Aligned PTE Slots -/

private theorem readBytes_congr_mem {n addr : Nat} {s s' : State}
    (h : ∀ k, addr ≤ k → k < addr + n → s'.mem[k]? = s.mem[k]?)
    {v : BitVec (8 * n)} {o : Option Bool}
    (hr : (PreSail.readBytes n addr : SailM (BitVec (8 * n) × Option Bool)).run s' = .ok (v, o) s') :
    (PreSail.readBytes n addr : SailM (BitVec (8 * n) × Option Bool)).run s = .ok (v, o) s :=
  (readBytes_congr n addr s' s (fun i hi => h (addr + i) (by omega) (by omega)) (v, o)).mp hr

private theorem read_pte_congr_mem
    {SandboxPAddr : BitVec 64 → Prop} {s s' : State}
    (hctrl : CtrlRegsEq s s')
    (pa : physaddr) (pte_size : Nat)
    (hout : PteOutside SandboxPAddr s pa pte_size)
    (hmem : ∀ k, (bits_of_physaddr pa).toNat ≤ k → k < (bits_of_physaddr pa).toNat + pte_size →
      s'.mem[k]? = s.mem[k]?)
    {res : Result (BitVec (8 * pte_size)) ExceptionType}
    (hrun : (read_pte pa pte_size).run s' = .ok res s') :
    (read_pte pa pte_size).run s = .ok res s := by
  cases pa with | Physaddr addr =>
  unfold read_pte mem_read_priv mem_read_priv_meta at hrun ⊢
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure] at hrun ⊢
  sail_step hrun => inner, si, hinner
  have hsi : si = s' := stateEq_checked_mem_read_no_meta _ _ _ _ _ _ _ _ s' inner si hinner
  subst si
  have hinner_s :
      (checked_mem_read (.Read .Data) .Supervisor .PMA (Physaddr addr) pte_size false false false false).run s =
        .ok inner s := by
    unfold checked_mem_read at hinner ⊢
    simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hinner ⊢
    sail_step hinner => pac, spac, hpac
    have hspac : spac = s' := stateEq_phys_access_check _ _ _ _ _ _ s' pac spac hpac
    subst spac
    rw [esm_bind_ok (phys_access_check_congr hctrl _ _ _ _ _ _ hpac)]
    cases pac with
    | some _ => exact (pure_ok_iff.mp hinner).1 ▸ rfl
    | none =>
      sail_step hinner => mr, smr, hmr
      have hsmr : smr = s' := stateEq_within_mmio_readable _ _ s' mr smr hmr
      subst smr
      have hmr_false : mr = false := by
        have h0 := within_mmio_readable_congr hctrl (Physaddr addr) pte_size hmr
        rw [hout.1] at h0; cases h0; rfl
      subst hmr_false
      simp only [esm_bind_ok hout.1, Bool.false_eq_true, ↓reduceIte] at hinner ⊢
      unfold ext_check_phys_mem_read phys_mem_read read_kind_of_flags read_ram
        LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hinner ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hinner ⊢
      sail_step hinner => rb, srb, hrb
      sail_step hrb => raw, sraw, hraw
      sail_step hraw => val, sval, hval
      have hsval : sval = s' := readBytes_stateEq pte_size addr.toNat s' val sval hval
      subst sval
      obtain ⟨hraw_val, hsraw_eq⟩ := pure_ok_iff.mp hraw
      subst hraw_val; subst hsraw_eq
      obtain ⟨hraw_eq, hsrb_eq⟩ := pure_ok_iff.mp hrb
      subst hraw_eq; subst hsrb_eq
      have hval_s : (PreSail.readBytes pte_size addr.toNat : SailM (BitVec (8 * pte_size) × Option Bool)).run s =
          .ok val s :=
        (readBytes_congr pte_size addr.toNat s' s
          (fun i hi => by simp only [bits_of_physaddr] at hmem; exact hmem (addr.toNat + i) (by omega) (by omega))
          val).mp hval
      simp only [bind_assoc, esm_bind_ok hval_s, pure_bind]
      exact (pure_ok_iff.mp hinner).1 ▸ rfl
  rw [esm_bind_ok hinner_s]
  exact (pure_ok_iff.mp hrun).1 ▸ rfl

private theorem read_pte_after_slot_write
    {SandboxPAddr : BitVec 64 → Prop} {s s' : State}
    (hctrl : CtrlRegsEq s s')
    (pa pa' : physaddr) (pte_size : Nat) (hpw : pte_size = 4 ∨ pte_size = 8)
    (halign : (bits_of_physaddr pa).toNat % pte_size = 0)
    (halign' : (bits_of_physaddr pa').toNat % pte_size = 0)
    (hout' : PteOutside SandboxPAddr s pa' pte_size)
    (newPte : BitVec (pte_size * 8))
    (hkeep : ∀ a : Nat, ¬ InByteRange pa pte_size a → s'.mem[a]? = s.mem[a]?)
    (hset : ∀ i : Fin pte_size,
      s'.mem[(bits_of_physaddr pa).toNat + i.val]? =
        some ((newPte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8))
    {v : BitVec (8 * pte_size)} {s1 : State}
    (hrun : (read_pte pa' pte_size).run s' = .ok (.Ok v) s1) :
    s1 = s' ∧
    (pa' ≠ pa → (read_pte pa' pte_size).run s = .ok (.Ok v) s) ∧
    (pa' = pa → v = newPte.cast (Nat.mul_comm pte_size 8)) := by
  have hs1 : s1 = s' := stateEq_read_pte pa' pte_size s' (.Ok v) s1 hrun
  subst s1
  refine ⟨rfl, fun hne => ?_, fun heq => ?_⟩
  · -- Disjoint aligned slots of width `pte_size`
    have hdisj : ∀ k, (bits_of_physaddr pa').toNat ≤ k →
        k < (bits_of_physaddr pa').toNat + pte_size →
        s'.mem[k]? = s.mem[k]? := by
      intro k hk1 hk2
      apply hkeep
      rintro ⟨hl, hh⟩
      apply hne
      cases pa with | Physaddr a =>
      cases pa' with | Physaddr a' =>
      simp only [bits_of_physaddr] at halign halign' hk1 hk2 hl hh
      have heq : a'.toNat = a.toNat := by rcases hpw with rfl | rfl <;> omega
      exact congrArg Physaddr (BitVec.eq_of_toNat_eq heq)
    exact read_pte_congr_mem hctrl pa' pte_size hout' hdisj hrun
  · -- Equal slot: read returns the newly written little-endian bytes of `newPte`
    cases pa with | Physaddr addr =>
    cases pa' with | Physaddr addr' =>
    injection heq with haddr_eq
    subst haddr_eq
    unfold read_pte mem_read_priv mem_read_priv_meta at hrun
    simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure] at hrun
    sail_step hrun => inner, si, hinner
    have hsi : si = s' := stateEq_checked_mem_read_no_meta _ _ _ _ _ _ _ _ s' inner si hinner
    subst si
    obtain ⟨hinner_val, _⟩ := pure_ok_iff.mp hrun
    unfold checked_mem_read at hinner
    simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hinner
    sail_step hinner => pac, spac, hpac
    have hspac : spac = s' := stateEq_phys_access_check _ _ _ _ _ _ s' pac spac hpac
    subst spac
    cases pac with
    | some _ => obtain ⟨rfl, _⟩ := pure_ok_iff.mp hinner; simp [MemoryOpResult_drop_meta] at hinner_val
    | none =>
      sail_step hinner => mmio, smmio, hmmio
      have hsmmio : smmio = s' := stateEq_within_mmio_readable _ _ s' mmio smmio hmmio
      subst smmio
      have hfalse := hout'.1
      rw [within_mmio_readable_congr hctrl _ _ hmmio] at hfalse
      cases mmio with
      | true => cases hfalse
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hinner
        unfold ext_check_phys_mem_read phys_mem_read read_kind_of_flags read_ram
          LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hinner
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hinner
        have hpos : 0 < pte_size := by rcases hpw with rfl | rfl <;> omega
        have hrb_new := readBytes_of_mem_bytes hpos addr'.toNat (newPte.cast (Nat.mul_comm pte_size 8)) s' hset
        simp only [bind_assoc, esm_bind_ok hrb_new, pure_bind] at hinner
        obtain ⟨rfl, _⟩ := pure_ok_iff.mp hinner
        simp [MemoryOpResult_drop_meta] at hinner_val
        exact hinner_val.symm

/-! ### 4. Page-Table & TLB Protection Invariants under Svadu -/

/-- Every populated TLB entry in `s` (for any active non-Bare translation mode) points to
    an aligned leaf PTE slot outside `SandboxPAddr` and readable MMIO/CLINT, agrees with
    any readable backing PTE in memory outside `{A, D, YD}`, and agrees with any other TLB
    entry caching the same `pteAddr` outside `{A, D, YD}`. -/
def TlbPteProtected (SandboxPAddr : BitVec 64 → Prop) (s : State) : Prop :=
  ∀ (ac : AccessType ext_access_type) (m : BitVec 64) (p effPriv : Privilege)
    (mode : SATPMode) (sv_width : Nat),
    s.regs.get? Register.mstatus = some m →
    (cur_privilege ()).run s = .ok p s →
    (effectivePrivilege ac m p).run s = .ok effPriv s →
    (translationMode effPriv).run s = .ok mode s →
    mode ≠ .Bare →
    (satp_mode_width_forwards mode).run s = .ok (sv_width : Int) s →
    let pte_width := if sv_width = 32 then 4 else 8
    ∀ tbl, s.regs.get? Register.tlb = some tbl →
      ∀ i : Nat, i < 64 →
      ∀ ent, GetElem?.getElem! tbl i = some ent →
        PteOutside SandboxPAddr s ent.pteAddr pte_width ∧
        (bits_of_physaddr ent.pteAddr).toNat % pte_width = 0 ∧
        pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb (tlb_get_pte pte_width ent) 7 0)) = false ∧
        (∀ (mem_pte : BitVec (8 * pte_width)),
          (read_pte ent.pteAddr pte_width).run s = .ok (.Ok mem_pte) s →
          PteNonAdYdEqW pte_width (mem_pte.cast (Nat.mul_comm 8 pte_width)) (tlb_get_pte pte_width ent)) ∧
        (∀ j : Nat, j < 64 → ∀ ent2, GetElem?.getElem! tbl j = some ent2 →
          ent2.pteAddr = ent.pteAddr →
          PteNonAdYdEqW pte_width (tlb_get_pte pte_width ent) (tlb_get_pte pte_width ent2))

private theorem pteEntryAddr_aligned (sv_width pt_base idx : Nat) :
    (bits_of_physaddr (pteEntryAddr sv_width pt_base idx)).toNat %
      (if sv_width = 32 then 4 else 8) = 0 := by
  unfold pteEntryAddr bits_of_physaddr
  by_cases h32 : sv_width = 32
  · simp only [h32, ↓reduceIte]
    change ((BitVec.ofNat 64 ((pt_base * 1024 + idx) * 4)).toNat) % 4 = 0
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
    exact Nat.mul_mod_left _ 4
  · simp only [h32, ↓reduceIte]
    change ((BitVec.ofNat 64 ((pt_base * 512 + idx) * 8)).toNat) % 8 = 0
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    exact Nat.mul_mod_left _ 8

private theorem pt_walk_pteAddr_eq (sv_width : Nat) (hsw : sv_width = 32 ∨ sv_width = 39 ∨ sv_width = 48 ∨ sv_width = 57)
    (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44))
    {w : Nat} (vpn_i : BitVec w) (hvw : w = if (sv_width == 32) = true then 10 else 9)
    (log_pte_size_bytes : Nat) (hw : log_pte_size_bytes = if (sv_width == 32) = true then 2 else 3) :
    Physaddr (zero_extend (m := 64) (pt_base +++ (vpn_i +++ zeros (n := log_pte_size_bytes)))) =
      pteEntryAddr sv_width pt_base.toNat vpn_i.toNat := by
  subst hvw; subst hw
  unfold pteEntryAddr
  rcases hsw with rfl | rfl | rfl | rfl
  all_goals
    have hb := pt_base.isLt
    have hv := vpn_i.isLt
    apply congrArg Physaddr
    apply BitVec.eq_of_toNat_eq
    simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [bv_happend_toNat, bv_happend_toNat]
    simp [zeros] at hb hv ⊢
    omega

private theorem pt_walk_leaf_slot_protected
    {SandboxPAddr : BitVec 64 → Prop} {s : State}
    (sv_width : Nat) (hsw : sv_width = 32 ∨ sv_width = 39 ∨ sv_width = 48 ∨ sv_width = 57) :
    ∀ (level : Nat) (vpn : BitVec (sv_width - 12)) (ac : AccessType ext_access_type)
      (priv : Privilege) (mxr do_sum : Bool)
      (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44)) (g : Bool) (ep : ext_ptw)
      (out : PTW_Output sv_width) (ep' : ext_ptw) (s1 : State),
      PtTreeProtectedAt SandboxPAddr s sv_width pt_base.toNat level →
      (pt_walk sv_width vpn ac priv mxr do_sum pt_base level g ep).run s = .ok (.Ok (out, ep')) s1 →
      let pte_width := if sv_width = 32 then 4 else 8
      s1 = s ∧
      PteOutside SandboxPAddr s out.pteAddr pte_width ∧
      (bits_of_physaddr out.pteAddr).toNat % pte_width = 0 ∧
      pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb out.pte 7 0)) = false ∧
      (read_pte out.pteAddr pte_width).run s = .ok (.Ok (out.pte.cast (by
        dsimp only [pte_width]; rcases hsw with rfl | rfl | rfl | rfl <;> decide))) s := by
  have hcast_eq : ∀ (pw : Nat) (h : pw * 8 = 8 * pw) (x : BitVec (8 * pw)),
      (x.cast h.symm).cast h = x := fun _ _ _ => by rfl
  have hstep_walk : ∀ (level : Nat) (ih : ∀ (vpn : BitVec (sv_width - 12))
      (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
      (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44)) (g : Bool) (ep : ext_ptw)
      (out : PTW_Output sv_width) (ep' : ext_ptw) (s1 : State),
      level > 0 →
      PtTreeProtectedAt SandboxPAddr s sv_width pt_base.toNat (level - 1) →
      (pt_walk sv_width vpn ac priv mxr do_sum pt_base (level - 1) g ep).run s = .ok (.Ok (out, ep')) s1 →
      let pte_width := if sv_width = 32 then 4 else 8
      s1 = s ∧
      PteOutside SandboxPAddr s out.pteAddr pte_width ∧
      (bits_of_physaddr out.pteAddr).toNat % pte_width = 0 ∧
      pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb out.pte 7 0)) = false ∧
      (read_pte out.pteAddr pte_width).run s = .ok (.Ok (out.pte.cast (by
        dsimp only [pte_width]; rcases hsw with rfl | rfl | rfl | rfl <;> decide))) s)
      (vpn : BitVec (sv_width - 12)) (ac : AccessType ext_access_type)
      (priv : Privilege) (mxr do_sum : Bool)
      (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44)) (g : Bool) (ep : ext_ptw)
      (out : PTW_Output sv_width) (ep' : ext_ptw) (s1 : State)
      (hprot : PtTreeProtectedAt SandboxPAddr s sv_width pt_base.toNat level)
      (hrun : (pt_walk sv_width vpn ac priv mxr do_sum pt_base level g ep).run s = .ok (.Ok (out, ep')) s1),
      s1 = s ∧
      PteOutside SandboxPAddr s out.pteAddr (if sv_width = 32 then 4 else 8) ∧
      (bits_of_physaddr out.pteAddr).toNat % (if sv_width = 32 then 4 else 8) = 0 ∧
      pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb out.pte 7 0)) = false ∧
      (read_pte out.pteAddr (if sv_width = 32 then 4 else 8)).run s = .ok (.Ok (out.pte.cast (by
        rcases hsw with rfl | rfl | rfl | rfl <;> decide))) s := by
    intro level ih vpn ac priv mxr do_sum pt_base g ep out ep' s1 hprot hrun
    have hs1 : s1 = s := stateEq_pt_walk sv_width vpn ac priv mxr do_sum pt_base level g ep s (.Ok (out, ep')) s1 hrun
    subst s1
    rw [pt_walk.eq_def] at hrun
    dsimp only at hrun
    obtain ⟨u, sa, ha, hrun⟩ := sailME_lift_bind_ok_elim hrun
    have hsa : sa = s := stateEq_sail_assert _ _ s u sa ha; subst sa
    obtain ⟨rr, sr, hr, hrun⟩ := sailME_lift_bind_ok_elim hrun
    have hsr : sr = s := stateEq_read_pte _ _ s rr sr hr; subst sr
    cases rr with
    | Err _ => rw [sailME_pure_run] at hrun; cases hrun
    | Ok pte =>
      obtain ⟨inv, si, hinv, hrun⟩ := sailME_lift_bind_ok_elim hrun
      have hsi : si = s := stateEq_pte_is_invalid _ _ s inv si hinv; subst si
      cases inv with
      | true => simp only [↓reduceIte] at hrun; rw [sailME_pure_run] at hrun; cases hrun
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        have hidx_lt : (Sail.BitVec.extractLsb vpn (((↑level + 1 : Int) * (if (sv_width == 32) = true then 10 else 9)) - 1).toNat
            ((↑level : Int) * (if (sv_width == 32) = true then 10 else 9)).toNat).toNat <
            (if sv_width = 32 then 1024 else 512) := by
          rcases hsw with rfl | rfl | rfl | rfl <;>
            exact Nat.lt_of_lt_of_eq (BitVec.isLt _) (by
              have h10 : 2 ^ ((((level : Int) + 1) * 10 - 1).toNat - ((level : Int) * 10).toNat + 1) = 1024 := by
                rw [show (((level : Int) + 1) * 10 - 1).toNat - ((level : Int) * 10).toNat + 1 = 10 by omega]
              have h9 : 2 ^ ((((level : Int) + 1) * 9 - 1).toNat - ((level : Int) * 9).toNat + 1) = 512 := by
                rw [show (((level : Int) + 1) * 9 - 1).toNat - ((level : Int) * 9).toNat + 1 = 9 by omega]
              first | exact h10 | exact h9)
        have haddr := pt_walk_pteAddr_eq sv_width hsw pt_base
          (Sail.BitVec.extractLsb vpn (((↑level + 1 : Int) * (if (sv_width == 32) = true then 10 else 9)) - 1).toNat
            ((↑level : Int) * (if (sv_width == 32) = true then 10 else 9)).toNat)
          (by rcases hsw with rfl | rfl | rfl | rfl <;> (simp; omega)) _ rfl
        cases hptr : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) with
        | true =>
          simp only [hptr, ↓reduceIte] at hrun
          cases level with
          | zero => simp at hrun; rw [sailME_pure_run] at hrun; cases hrun
          | succ l =>
            simp only [show ((l + 1 : Nat) >b 0) = true from by simp, ↓reduceIte] at hrun
            have hsub := (hprot _ hidx_lt).2 (pte.cast (by rcases hsw with rfl | rfl | rfl | rfl <;> rfl)) s
              (by rw [← haddr]; rcases hsw with rfl | rfl | rfl | rfl <;> exact hr)
              (by rcases hsw with rfl | rfl | rfl | rfl <;> exact hinv)
              (by rcases hsw with rfl | rfl | rfl | rfl <;> exact hptr)
            have hl_eq : ((↑(l + 1) : Int) - 1).toNat = l := by omega
            let g' := g || _get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) == 1#1
            have hrec : (pt_walk sv_width vpn ac priv mxr do_sum (BitVec.setWidth (if decide (sv_width = 32) = true then 22 else 44) (PPN_of_PTE pte)) l g' ep).run s = .ok (.Ok (out, ep')) s := by
              have h1 := hrun
              simp only [hl_eq, SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
                ExceptT.lift, ExceptT.run, ExceptT.mk, EStateM.run, EStateM.bind,
                Bind.bind, Pure.pure, Functor.map, EStateM.map] at h1
              cases hw : (pt_walk sv_width vpn ac priv mxr do_sum (BitVec.setWidth (if decide (sv_width = 32) = true then 22 else 44) (PPN_of_PTE pte)) l g' ep) s with
              | error _ _ => dsimp only [g'] at hw; rw [hw] at h1; cases h1
              | ok r' sr' =>
                dsimp only [g'] at hw; rw [hw] at h1
                simp only [EStateM.pure, EStateM.Result.ok.injEq] at h1
                change (pt_walk sv_width vpn ac priv mxr do_sum (BitVec.setWidth (if decide (sv_width = 32) = true then 22 else 44) (PPN_of_PTE pte)) l g' ep) s = .ok (.Ok (out, ep')) s
                dsimp only [g']; rw [hw, h1.1, h1.2]
            exact ih vpn ac priv mxr do_sum (BitVec.setWidth (if decide (sv_width = 32) = true then 22 else 44) (PPN_of_PTE pte)) g' ep out ep' s (by omega)
              (by rcases hsw with rfl | rfl | rfl | rfl <;> exact hsub) hrec
        | false =>
          simp only [hptr, Bool.false_eq_true, ↓reduceIte] at hrun
          have hout_leaf :
              out.pteAddr = Physaddr (zero_extend (m := 64) (pt_base +++ (Sail.BitVec.extractLsb vpn
                (((↑level + 1 : Int) * (if (sv_width == 32) = true then 10 else 9)) - 1).toNat
                ((↑level : Int) * (if (sv_width == 32) = true then 10 else 9)).toNat +++
                zeros (n := if (sv_width == 32) = true then 2 else 3)))) ∧
              out.pte = BitVec.setWidth (if decide (sv_width = 32) = true then 32 else 64) pte := by
            cases hlv : (level >b 0) with
            | false =>
              simp only [hlv, Bool.false_eq_true, ↓reduceIte, pure_bind] at hrun
              obtain ⟨pr, sp, hperm, hrun⟩ := sailME_lift_bind_ok_elim hrun
              have hsp := stateEq_pte_permission_ok ac priv mxr do_sum _ _ ep s pr sp hperm; subst sp
              cases hok : pr.1 with
              | false => simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; rw [sailME_pure_run] at hrun; cases hrun
              | true =>
                simp only [hok, ↓reduceIte] at hrun; rw [sailME_pure_run] at hrun
                obtain ⟨hout_eq, _⟩ := Prod.mk.inj (Result.Ok.inj (EStateM.Result.ok.inj hrun).1)
                subst hout_eq; exact ⟨rfl, rfl⟩
            | true =>
              simp only [hlv, ↓reduceIte] at hrun
              have hthrow_elim : ∀ {α : Type} (c : Bool) (e v : α) (k : Unit → SailME α α),
                  (SailME.run (Bind.bind (if c = true then SailME.throw e else pure ()) k)).run s = .ok v s →
                  v ≠ e → (SailME.run (k ())).run s = .ok v s := by
                intro α c e v k h hne
                cases c with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h; exact h
                | true =>
                  simp only [↓reduceIte, SailME.run, PreSail.PreSailME.run, SailME.throw, throw, throwThe,
                    MonadExceptOf.throw, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, EStateM.run,
                    EStateM.bind, Pure.pure] at h
                  exact absurd (EStateM.Result.ok.inj h).1.symm hne
              replace hrun := hthrow_elim _ _ _ _ hrun (by simp)
              obtain ⟨pr, sp, hperm, hrun⟩ := sailME_lift_bind_ok_elim hrun
              have hsp := stateEq_pte_permission_ok ac priv mxr do_sum _ _ ep s pr sp hperm; subst sp
              cases hok : pr.1 with
              | false => simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; rw [sailME_pure_run] at hrun; cases hrun
              | true =>
                simp only [hok, ↓reduceIte] at hrun; rw [sailME_pure_run] at hrun
                obtain ⟨hout_eq, _⟩ := Prod.mk.inj (Result.Ok.inj (EStateM.Result.ok.inj hrun).1)
                subst hout_eq; exact ⟨rfl, rfl⟩
          have hp_out : PteOutside SandboxPAddr s (pteEntryAddr sv_width pt_base.toNat
              (Sail.BitVec.extractLsb vpn (((↑level + 1 : Int) * (if (sv_width == 32) = true then 10 else 9)) - 1).toNat
                ((↑level : Int) * (if (sv_width == 32) = true then 10 else 9)).toNat).toNat)
              (if sv_width = 32 then 4 else 8) := by
            unfold PtTreeProtectedAt at hprot
            cases level with
            | zero => exact hprot _ hidx_lt
            | succ _ => exact (hprot _ hidx_lt).1
          have hp_al := pteEntryAddr_aligned sv_width pt_base.toNat
            (Sail.BitVec.extractLsb vpn (((↑level + 1 : Int) * (if (sv_width == 32) = true then 10 else 9)) - 1).toNat
              ((↑level : Int) * (if (sv_width == 32) = true then 10 else 9)).toNat).toNat
          refine ⟨rfl, ?_, ?_, ?_, ?_⟩
          · rw [hout_leaf.1, haddr]; exact hp_out
          · rw [hout_leaf.1, haddr]; exact hp_al
          · rw [hout_leaf.2]
            rcases hsw with rfl | rfl | rfl | rfl <;>
              exact (show pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb (BitVec.setWidth _ pte) 7 0)) =
                pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) from by
                  congr 3).trans hptr
          · rw [hout_leaf.1, hout_leaf.2]
            rcases hsw with rfl | rfl | rfl | rfl <;>
              (rw [show BitVec.cast _ (BitVec.setWidth _ pte) = pte from by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_cast, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt pte.isLt]
               exact hr)
  intro level
  induction level with
  | zero =>
    intro vpn ac priv mxr do_sum pt_base g ep out ep' s1 hprot hrun
    exact hstep_walk 0 (fun _ _ _ _ _ _ _ _ _ _ _ hgt => by omega) vpn ac priv mxr do_sum pt_base g ep out ep' s1 hprot hrun
  | succ l ih =>
    intro vpn ac priv mxr do_sum pt_base g ep out ep' s1 hprot hrun
    exact hstep_walk (l + 1) (fun vpn' ac' priv' mxr' do_sum' pb' g' ep1 out' ep2 s1' _ hp' hr' =>
      ih vpn' ac' priv' mxr' do_sum' pb' g' ep1 out' ep2 s1' hp' hr')
      vpn ac priv mxr do_sum pt_base g ep out ep' s1 hprot hrun

private theorem satp_mode_width_forwards_congr {s s' : State} {mode : SATPMode} {w : Int}
    (hne : mode ≠ .Bare) (hw : (satp_mode_width_forwards mode).run s' = .ok w s') :
    (satp_mode_width_forwards mode).run s = .ok w s := by
  cases mode with
  | Bare => exact absurd rfl hne
  | Sv32 | Sv39 | Sv48 | Sv57 =>
    simp only [satp_mode_width_forwards, pure_ok_iff, and_true] at hw ⊢
    exact hw

private theorem translationMode_sxl_eq_sv_width {s : State}
    {m : BitVec 64} {eff1 eff2 : Privilege} {mode1 mode2 : SATPMode} {w1 w2 : Int}
    (_hm : s.regs.get? Register.mstatus = some m)
    (h1 : (translationMode eff1).run s = .ok mode1 s) (hne1 : mode1 ≠ .Bare)
    (h2 : (translationMode eff2).run s = .ok mode2 s) (hne2 : mode2 ≠ .Bare)
    (hw1 : (satp_mode_width_forwards mode1).run s = .ok w1 s)
    (hw2 : (satp_mode_width_forwards mode2).run s = .ok w2 s) :
    mode1 = mode2 ∧ w1 = w2 := by
  have he1 : eff1 ≠ .Machine := by
    intro h; subst h; simp only [translationMode, show (Privilege.Machine == Privilege.Machine) = true from rfl, ↓reduceIte] at h1
    exact hne1 (pure_ok_iff.mp h1).1.symm
  have he2 : eff2 ≠ .Machine := by
    intro h; subst h; simp only [translationMode, show (Privilege.Machine == Privilege.Machine) = true from rfl, ↓reduceIte] at h2
    exact hne2 (pure_ok_iff.mp h2).1.symm
  unfold translationMode at h1 h2
  cases eff1 with
  | Machine => exact absurd rfl he1
  | Supervisor =>
    cases eff2 with
    | Machine => exact absurd rfl he2
    | Supervisor =>
      have hmode_eq : mode1 = mode2 := by rw [h1] at h2; exact (EStateM.Result.ok.inj h2).1
      subst hmode_eq; rw [hw1] at hw2; exact ⟨rfl, (EStateM.Result.ok.inj hw2).1⟩
    | User =>
      simp only [show (Privilege.Supervisor == Privilege.Machine) = false from rfl,
                 show (Privilege.User == Privilege.Machine) = false from rfl,
                 Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hmode_eq : mode1 = mode2 := by rw [h1] at h2; exact (EStateM.Result.ok.inj h2).1
      subst hmode_eq; rw [hw1] at hw2; exact ⟨rfl, (EStateM.Result.ok.inj hw2).1⟩
  | User =>
    cases eff2 with
    | Machine => exact absurd rfl he2
    | Supervisor =>
      simp only [show (Privilege.Supervisor == Privilege.Machine) = false from rfl,
                 show (Privilege.User == Privilege.Machine) = false from rfl,
                 Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hmode_eq : mode1 = mode2 := by rw [h1] at h2; exact (EStateM.Result.ok.inj h2).1
      subst hmode_eq; rw [hw1] at hw2; exact ⟨rfl, (EStateM.Result.ok.inj hw2).1⟩
    | User =>
      have hmode_eq : mode1 = mode2 := by rw [h1] at h2; exact (EStateM.Result.ok.inj h2).1
      subst hmode_eq; rw [hw1] at hw2; exact ⟨rfl, (EStateM.Result.ok.inj hw2).1⟩

private theorem ptTreeProtectedAt_preserve_leaf_update
    {SandboxPAddr : BitVec 64 → Prop} {s s' : State}
    (hctrl : CtrlRegsEq s s')
    (sv_width : Nat) (hsw : sv_width = 32 ∨ sv_width = 39 ∨ sv_width = 48 ∨ sv_width = 57)
    (pa : physaddr)
    (oldPte newPte : BitVec ((if sv_width = 32 then 4 else 8) * 8))
    (halign : (bits_of_physaddr pa).toNat % (if sv_width = 32 then 4 else 8) = 0)
    (hleaf : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb oldPte 7 0)) = false)
    (hupd : PteAdYdOnlyUpdateW (if sv_width = 32 then 4 else 8) oldPte newPte)
    (hkeep : ∀ a : Nat, ¬ InByteRange pa (if sv_width = 32 then 4 else 8) a → s'.mem[a]? = s.mem[a]?)
    (hset : ∀ i : Fin (if sv_width = 32 then 4 else 8),
      s'.mem[(bits_of_physaddr pa).toNat + i.val]? =
        some ((newPte.cast (Nat.mul_comm _ 8)).extractLsb' (8 * i.val) 8))
    (pt_base : Nat) (level : Nat)
    (hprot : PtTreeProtectedAt SandboxPAddr s sv_width pt_base level) :
    PtTreeProtectedAt SandboxPAddr s' sv_width pt_base level := by
  have hpte_out_congr : ∀ {q : physaddr} {sz : Nat},
      PteOutside SandboxPAddr s q sz → PteOutside SandboxPAddr s' q sz := fun ⟨hmm, hnw, hno⟩ =>
    ⟨within_mmio_readable_congr hctrl.symm _ _ hmm, hnw, hno⟩
  have hpw : (if sv_width = 32 then 4 else 8) = 4 ∨ (if sv_width = 32 then 4 else 8) = 8 := by
    by_cases h32 : sv_width = 32 <;> simp [h32]
  have hnew_leaf : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb newPte 7 0)) = false :=
    (hupd.toNonAdYdEqW.is_ptr_eq hpw).symm.trans hleaf
  induction level generalizing pt_base with
  | zero =>
    intro idx hidx
    exact hpte_out_congr (hprot idx hidx)
  | succ l ih =>
    intro idx hidx
    obtain ⟨hout, hsub⟩ := hprot idx hidx
    refine ⟨hpte_out_congr hout, fun pte s1 hread hinv hptr => ?_⟩
    have hread_res := read_pte_after_slot_write hctrl pa _ _ hpw halign
      (pteEntryAddr_aligned sv_width pt_base idx) hout newPte hkeep hset hread
    by_cases heq : pteEntryAddr sv_width pt_base idx = pa
    · have hp_eq := hread_res.2.2 heq
      subst hp_eq
      rcases hsw with rfl | rfl | rfl | rfl <;>
        (change pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb newPte 7 0)) = true at hptr
         rw [hnew_leaf] at hptr; cases hptr)
    · have hread_s := hread_res.2.1 heq
      have hinv_s := pte_is_invalid_congr hctrl _ _ hinv
      exact ih (PPN_of_PTE pte).toNat (hsub pte s hread_s hinv_s hptr)

private theorem write_TLB_effect (htag : TagRamContract) (idx : Nat) (ent : TLB_Entry) (s s' : State)
    (hrun : (write_TLB idx ent).run s = .ok () s') :
    ∃ tbl, s.regs.get? Register.tlb = some tbl ∧
      s' = { s with regs := s.regs.insert Register.tlb (vectorUpdate tbl idx (some ent)) } ∧
      CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧ s'.mem = s.mem ∧
      (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s) := by
  unfold write_TLB at hrun
  sail_step hrun => tbl, stbl, htbl
  obtain ⟨hgtbl, hstbl⟩ := readReg_ok_elim htbl
  subst stbl
  have hs' := writeReg_ok_elim hrun
  subst s'
  have hne_tlb : ∀ r : Register, r ≠ Register.tlb →
      s.regs.get? r = (s.regs.insert Register.tlb (vectorUpdate tbl idx (some ent))).get? r := fun r hr => by
    rw [Std.ExtDHashMap.get?_insert]
    simp [beq_eq_false_iff_ne.mpr hr.symm]
  refine ⟨tbl, hgtbl, rfl,
          fun r hr => hne_tlb r (by intro h; subst h; simp [isCapReg] at hr),
          ⟨hne_tlb Register.debug_mode_active (by decide),
           hne_tlb Register.true_cur_privilege (by decide),
           hne_tlb Register.hart_state (by decide)⟩,
          ⟨fun r hr => (hne_tlb r (by intro h; subst h; simp [isCtrlReg] at hr)).symm,
           by unfold MstatusCtrlEq; rw [hne_tlb Register.mstatus (by decide)]⟩,
          rfl,
          fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩

private theorem ptTreeProtected_preserve_tlb_only {SandboxPAddr : BitVec 64 → Prop} {s s' : State}
    (hctrl : CtrlRegsEq s s') (hmode_eq : ModeRegsEq s s') (hmem : s'.mem = s.mem)
    (hpt : PtTreeProtected SandboxPAddr s) : PtTreeProtected SandboxPAddr s' := by
  have hmode_congr : ∀ {eff : Privilege} {mode : SATPMode},
      (translationMode eff).run s' = .ok mode s' → (translationMode eff).run s = .ok mode s :=
    fun hm => translationMode_congr hctrl _ hm
  have hsatp_congr : ∀ {sw : Nat} {v : BitVec (if (sw = 32 : Bool) then 32 else 64)},
      (get_satp sw).run s' = .ok v s' → (get_satp sw).run s = .ok v s :=
    fun hs => get_satp_congr hctrl _ hs
  have htree_congr : ∀ sv_width pt_base level,
      PtTreeProtectedAt SandboxPAddr s sv_width pt_base level →
      PtTreeProtectedAt SandboxPAddr s' sv_width pt_base level := by
    intro sv_width pt_base level hp
    induction level generalizing pt_base with
    | zero =>
      intro idx hidx
      obtain ⟨hmm, hnw, hno⟩ := hp idx hidx
      exact ⟨within_mmio_readable_congr hctrl.symm _ _ hmm, hnw, hno⟩
    | succ l ih =>
      intro idx hidx
      obtain ⟨⟨hmm, hnw, hno⟩, hsub⟩ := hp idx hidx
      refine ⟨⟨within_mmio_readable_congr hctrl.symm _ _ hmm, hnw, hno⟩, fun pte s1 hread hinv hptr => ?_⟩
      have hs1 : s1 = s' := stateEq_read_pte _ _ s' (.Ok pte) s1 hread
      subst s1
      have hread_s := read_pte_congr_mem hctrl _ _ ⟨hmm, hnw, hno⟩ (fun _ _ _ => by rw [hmem]) hread
      exact ih _ (hsub pte s hread_s (pte_is_invalid_congr hctrl _ _ hinv) hptr)
  intro ac m p eff mode sw satp_v hm hp heff hmode hne hw hsatp
  obtain ⟨m0, hm0⟩ := mstatus_some_of_ctrl hctrl hm
  have hp0 := cur_privilege_ctrl_congr hmode_eq.debugModeEq.symm hmode_eq.privilegeEq.symm hp
  have heff0 := effectivePrivilege_congr hctrl ac p hm0 hm heff
  have hmode0 := hmode_congr hmode
  have hw0 : (satp_mode_width_forwards mode).run s = .ok (sw : Int) s := by
    cases mode <;> simp_all [satp_mode_width_forwards, Pure.pure, pure, EStateM.run, EStateM.pure]
  have hsatp0 := hsatp_congr hsatp
  exact htree_congr sw _ _ (hpt ac m0 p eff mode sw satp_v hm0 hp0 heff0 hmode0 hne hw0 hsatp0)

/-- **End-to-End Svadu Page-Table Integrity**:
    Under `plat_enable_dirty_update = true` (Svadu), `TagRamContract`, `PlatformExterns`,
    `PtTreeProtected SandboxPAddr s`, and `TlbPteProtected SandboxPAddr s`, any succeeding
    `translateAddr vAddr ac` preserves:
    - `CapRegsEq`, `ModeRegsEq`, and `CtrlRegsEq`,
    - all RAM bytes inside `SandboxPAddr`,
    - monotonic hardware tag clearing (no tag forgery),
    - `RamCapsBoundedOn SandboxPAddr Auth`,
    - `TlbPteProtected SandboxPAddr`, and
    - `PtTreeProtected SandboxPAddr`,
    and either leaves `s'.mem = s.mem` or updates a single aligned leaf PTE slot outside
    `SandboxPAddr` solely by `0 → 1` transitions in `{A, D}` (32-bit) or `{A, D, YD}` (64-bit). -/
theorem translateAddr_svadu_pt_integrity
    {SandboxPAddr : BitVec 64 → Prop}
    (hSvadu : Functions.plat_enable_dirty_update = true)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (s : State) (res : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s' : State)
    (hpt : PtTreeProtected SandboxPAddr s)
    (htlb : TlbPteProtected SandboxPAddr s)
    (hrun : (translateAddr vAddr ac).run s = .ok res s') :
    CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧
    (∀ a : BitVec 64, SandboxPAddr a → s'.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    (∀ ta : BitVec 64, (read_tag_bool ta).run s' = .ok true s' →
      (read_tag_bool ta).run s = .ok true s) ∧
    (∀ Auth, RamCapsBoundedOn SandboxPAddr Auth s → RamCapsBoundedOn SandboxPAddr Auth s') ∧
    TlbPteProtected SandboxPAddr s' ∧
    PtTreeProtected SandboxPAddr s' ∧
    (s'.mem = s.mem ∨
      ∃ (pte_size : Nat) (_ : pte_size = 4 ∨ pte_size = 8)
        (pa : physaddr) (oldPte newPte : BitVec (pte_size * 8)),
        PteOutside SandboxPAddr s pa pte_size ∧
        (bits_of_physaddr pa).toNat % pte_size = 0 ∧
        pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb oldPte 7 0)) = false ∧
        PteAdYdOnlyUpdateW pte_size oldPte newPte ∧
        (∀ a : Nat, ¬ InByteRange pa pte_size a → s'.mem[a]? = s.mem[a]?) ∧
        (∀ i : Fin pte_size,
          s'.mem[(bits_of_physaddr pa).toNat + i.val]? =
            some ((newPte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8))) := by
  have hnoop : s' = s →
      CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧
      (∀ a : BitVec 64, SandboxPAddr a → s'.mem[a.toNat]? = s.mem[a.toNat]?) ∧
      (∀ ta : BitVec 64, (read_tag_bool ta).run s' = .ok true s' →
        (read_tag_bool ta).run s = .ok true s) ∧
      (∀ Auth, RamCapsBoundedOn SandboxPAddr Auth s → RamCapsBoundedOn SandboxPAddr Auth s') ∧
      TlbPteProtected SandboxPAddr s' ∧
      PtTreeProtected SandboxPAddr s' ∧
      (s'.mem = s.mem ∨
        ∃ (pte_size : Nat) (hpw : pte_size = 4 ∨ pte_size = 8)
          (pa : physaddr) (oldPte newPte : BitVec (pte_size * 8)),
          PteOutside SandboxPAddr s pa pte_size ∧
          (bits_of_physaddr pa).toNat % pte_size = 0 ∧
          pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb oldPte 7 0)) = false ∧
          PteAdYdOnlyUpdateW pte_size oldPte newPte ∧
          (∀ a : Nat, ¬ InByteRange pa pte_size a → s'.mem[a]? = s.mem[a]?) ∧
          (∀ i : Fin pte_size,
            s'.mem[(bits_of_physaddr pa).toNat + i.val]? =
              some ((newPte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8))) := fun hs => by
    subst hs
    exact ⟨fun _ _ => rfl, ModeRegsEq.refl s', CtrlRegsEq.refl s',
           fun _ _ => rfl, fun _ h => h, fun _ h => h, htlb, hpt, Or.inl rfl⟩
  unfold translateAddr at hrun
  sail_step hrun => ms, sms, hms
  obtain ⟨hgms, hsms⟩ := readReg_ok_elim hms; subst sms
  sail_step hrun => p, sp, hp
  have hsp := stateEq_cur_privilege s p sp hp; subst sp
  sail_step hrun => eff, seff, heff
  have hseff := stateEq_effectivePrivilege ac ms p s eff seff heff; subst seff
  sail_step hrun => mode, smode, hmode
  have hsmode := stateEq_translationMode eff s mode smode hmode; subst smode
  cases mode with
  | Bare => exact hnoop (pure_ok_iff.mp hrun).2.symm
  | Sv32 | Sv39 | Sv48 | Sv57 =>
    sail_step hrun => sw_i, ssw, hsw_i
    have hssw : ssw = s := by cases hsw_i; rfl
    subst ssw
    obtain ⟨sw, hsw_eq, hsw_mem⟩ : ∃ sw : Nat, sw_i = (sw : Int) ∧ (sw = 32 ∨ sw = 39 ∨ sw = 48 ∨ sw = 57) := by
      first
      | (have := (pure_ok_iff.mp hsw_i).1; exact ⟨32, this.symm, Or.inl rfl⟩)
      | (have := (pure_ok_iff.mp hsw_i).1; exact ⟨39, this.symm, Or.inr (Or.inl rfl)⟩)
      | (have := (pure_ok_iff.mp hsw_i).1; exact ⟨48, this.symm, Or.inr (Or.inr (Or.inl rfl))⟩)
      | (have := (pure_ok_iff.mp hsw_i).1; exact ⟨57, this.symm, Or.inr (Or.inr (Or.inr rfl))⟩)
    subst hsw_eq
    sail_step hrun => satp_v, ssatp, hsatp
    have hssatp : ssatp = s := stateEq_get_satp _ s satp_v ssatp hsatp; subst ssatp
    have hassert_true : (((sw : Int) == 32) || (Functions.xlen == 64)) = true := by
      rcases hsw_mem with rfl | rfl | rfl | rfl <;> decide
    unfold sail_assert PreSail.sail_assert at hrun
    simp only [hassert_true, ↓reduceIte, pure_bind] at hrun
    split at hrun
    · sail_step hrun => te, ste, hte
      have hste := stateEq_translationException _ _ _ s te ste hte; subst ste
      exact hnoop (pure_ok_iff.mp hrun).2.symm
    · sail_step hrun => m1, sm1, hm1; obtain ⟨_, hs1⟩ := readReg_ok_elim hm1; subst sm1
      sail_step hrun => m2, sm2, hm2; obtain ⟨_, hs2⟩ := readReg_ok_elim hm2; subst sm2
      let mxr := _get_Mstatus_MXR m1 == 1#1
      let dsum := _get_Mstatus_SUM m2 == 1#1
      sail_step hrun => tr, str, htr
      have htail_eq : s' = str := by
        cases tr with
        | Ok _ => exact (pure_ok_iff.mp hrun).2.symm
        | Err p =>
          sail_step hrun => te, ste, hte
          have hste := stateEq_translationException _ _ _ str te ste hte; subst ste
          exact (pure_ok_iff.mp hrun).2.symm
      subst str
      have hpw_or : (if sw = 32 then 4 else 8) = 4 ∨ (if sw = 32 then 4 else 8) = 8 := by
        by_cases h32 : sw = 32 <;> simp [h32]
      have hfin : ∀ (pte_width : Nat) (hpw : pte_width = 4 ∨ pte_width = 8)
          (hsw_pw : pte_width = if sw = 32 then 4 else 8)
          (pa : physaddr) (oldPte newPte : BitVec (pte_width * 8))
          (hout : PteOutside SandboxPAddr s pa pte_width)
          (halign : (bits_of_physaddr pa).toNat % pte_width = 0)
          (hleaf : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb oldPte 7 0)) = false)
          (hupd : PteAdYdOnlyUpdateW pte_width oldPte newPte)
          (hrel_tlb : ∀ tbl, s.regs.get? Register.tlb = some tbl → ∀ j, j < 64 →
            ∀ ent, GetElem?.getElem! tbl j = some ent → ent.pteAddr = pa →
              PteNonAdYdEqW pte_width oldPte (tlb_get_pte pte_width ent))
          (s_wr : State)
          (hcap_w : CapRegsEq s s_wr) (hmode_w : ModeRegsEq s s_wr) (hctrl_w : CtrlRegsEq s s_wr)
          (htlb_eq_w : TlbEq s s_wr)
          (hmem_on_w : ∀ a : BitVec 64, SandboxPAddr a → s_wr.mem[a.toNat]? = s.mem[a.toNat]?)
          (htag_w : ∀ ta : BitVec 64, (read_tag_bool ta).run s_wr = .ok true s_wr →
            (read_tag_bool ta).run s = .ok true s)
          (hram_w : ∀ Auth, RamCapsBoundedOn SandboxPAddr Auth s → RamCapsBoundedOn SandboxPAddr Auth s_wr)
          (hloc_w : s_wr.mem = s.mem ∨
            (∀ a : Nat, ¬ InByteRange pa pte_width a → s_wr.mem[a]? = s.mem[a]?) ∧
            (∀ i : Fin pte_width, s_wr.mem[(bits_of_physaddr pa).toNat + i.val]? =
              some ((newPte.cast (Nat.mul_comm pte_width 8)).extractLsb' (8 * i.val) 8)))
          (htlb_w : s' = s_wr ∨
            ((∀ a : Nat, ¬ InByteRange pa pte_width a → s_wr.mem[a]? = s.mem[a]?) ∧
             (∀ i : Fin pte_width, s_wr.mem[(bits_of_physaddr pa).toNat + i.val]? =
               some ((newPte.cast (Nat.mul_comm pte_width 8)).extractLsb' (8 * i.val) 8)) ∧
             ∃ (idx : Nat) (ent : TLB_Entry), idx < 64 ∧ ent.pteAddr = pa ∧
               tlb_get_pte pte_width ent = newPte ∧
               ∃ tbl, s_wr.regs.get? Register.tlb = some tbl ∧
                 s' = { s_wr with regs := s_wr.regs.insert Register.tlb (vectorUpdate tbl idx (some ent)) })),
          CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧
          (∀ a : BitVec 64, SandboxPAddr a → s'.mem[a.toNat]? = s.mem[a.toNat]?) ∧
          (∀ ta : BitVec 64, (read_tag_bool ta).run s' = .ok true s' →
            (read_tag_bool ta).run s = .ok true s) ∧
          (∀ Auth, RamCapsBoundedOn SandboxPAddr Auth s → RamCapsBoundedOn SandboxPAddr Auth s') ∧
          TlbPteProtected SandboxPAddr s' ∧
          PtTreeProtected SandboxPAddr s' ∧
          (s'.mem = s.mem ∨
            ∃ (pte_size : Nat) (hpw : pte_size = 4 ∨ pte_size = 8)
              (pa : physaddr) (oldPte newPte : BitVec (pte_size * 8)),
              PteOutside SandboxPAddr s pa pte_size ∧
              (bits_of_physaddr pa).toNat % pte_size = 0 ∧
              pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb oldPte 7 0)) = false ∧
              PteAdYdOnlyUpdateW pte_size oldPte newPte ∧
              (∀ a : Nat, ¬ InByteRange pa pte_size a → s'.mem[a]? = s.mem[a]?) ∧
              (∀ i : Fin pte_size,
                s'.mem[(bits_of_physaddr pa).toNat + i.val]? =
                  some ((newPte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8))) := by
        intro pte_width hpw hsw_pw pa oldPte newPte hout halign hleaf hupd hrel_tlb
          s_wr hcap_w hmode_w hctrl_w htlb_eq_w hmem_on_w htag_w hram_w hloc_w htlb_w
        have ⟨hcap, hmode_eq, hctrl, hmem_eq, htag_eq⟩ :
            CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧ s'.mem = s_wr.mem ∧
            (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s_wr = .ok b s_wr) := by
          rcases htlb_w with rfl | ⟨_, _, idx, ent, _, _, _, tbl, hgt, hs'⟩
          · exact ⟨hcap_w, hmode_w, hctrl_w, rfl, fun _ _ => Iff.rfl⟩
          · subst hs'
            have hne : ∀ r, r ≠ Register.tlb →
                (s_wr.regs.insert Register.tlb (vectorUpdate tbl idx (some ent))).get? r = s_wr.regs.get? r :=
              fun r hr => by rw [Std.ExtDHashMap.get?_insert]; simp [beq_eq_false_iff_ne.mpr hr.symm]
            exact ⟨fun r hr => (hcap_w r hr).trans (hne r (by intro h; subst h; simp [isCapReg] at hr)).symm,
                   hmode_w.trans ⟨(hne Register.debug_mode_active (by decide)).symm,
                                  (hne Register.true_cur_privilege (by decide)).symm,
                                  (hne Register.hart_state (by decide)).symm⟩,
                   hctrl_w.trans ⟨fun r hr => hne r (by intro h; subst h; simp [isCtrlReg] at hr),
                     by unfold MstatusCtrlEq; rw [hne Register.mstatus (by decide)]⟩,
                   rfl,
                   fun ta b => htag.read_indep_regs_mem ta s_wr _ s_wr.mem b⟩
        have hloc' : s'.mem = s.mem ∨
            (∀ a : Nat, ¬ InByteRange pa pte_width a → s'.mem[a]? = s.mem[a]?) ∧
            (∀ i : Fin pte_width, s'.mem[(bits_of_physaddr pa).toNat + i.val]? =
              some ((newPte.cast (Nat.mul_comm pte_width 8)).extractLsb' (8 * i.val) 8)) := by
          rw [hmem_eq]; exact hloc_w
        have hpt' : PtTreeProtected SandboxPAddr s' := by
          rcases hloc' with hmeq | ⟨hkeep, hset⟩
          · exact ptTreeProtected_preserve_tlb_only hctrl hmode_eq hmeq hpt
          · intro ac' m' p' eff' mode' sw' satp' hm' hp' heff' hmode' hne' hw' hsatp'
            obtain ⟨m0, hm0⟩ := mstatus_some_of_ctrl hctrl hm'
            have hp0 := cur_privilege_ctrl_congr hmode_eq.debugModeEq.symm hmode_eq.privilegeEq.symm hp'
            have heff0 := effectivePrivilege_congr hctrl ac' p' hm0 hm' heff'
            have hmode0 := translationMode_congr hctrl eff' hmode'
            have hw0 := satp_mode_width_forwards_congr (s := s) hne' hw'
            have hsatp0 := get_satp_congr hctrl sw' hsatp'
            have hbase := hpt ac' m0 p' eff' mode' sw' satp' hm0 hp0 heff0 hmode0 hne' hw0 hsatp0
            have hms_eq : m0 = ms := by rw [hgms] at hm0; exact Option.some.inj hm0.symm
            subst hms_eq
            have ⟨_, hsw_eq'⟩ := translationMode_sxl_eq_sv_width hgms hmode (by intro h; cases h) hmode0 hne' hsw_i hw0
            have hsw_nat : sw' = sw := by omega
            subst sw'; subst hsw_pw
            exact ptTreeProtectedAt_preserve_leaf_update hctrl sw hsw_mem pa oldPte newPte halign hleaf hupd hkeep hset _ _ hbase
        have htlb' : TlbPteProtected SandboxPAddr s' := by
          intro ac' m' p' eff' mode' sw' hm' hp' heff' hmode' hne' hw' _ tbl' htbl' i hi ent' hent'
          obtain ⟨m0, hm0⟩ := mstatus_some_of_ctrl hctrl hm'
          have hp0 := cur_privilege_ctrl_congr hmode_eq.debugModeEq.symm hmode_eq.privilegeEq.symm hp'
          have heff0 := effectivePrivilege_congr hctrl ac' p' hm0 hm' heff'
          have hmode0 := translationMode_congr hctrl eff' hmode'
          have hw0 := satp_mode_width_forwards_congr (s := s) hne' hw'
          have hms_eq : m0 = ms := by rw [hgms] at hm0; exact Option.some.inj hm0.symm
          subst hms_eq
          have ⟨_, hsw_eq'⟩ := translationMode_sxl_eq_sv_width hgms hmode (by intro h; cases h) hmode0 hne' hsw_i hw0
          have hsw_nat : sw' = sw := by omega
          subst sw'; subst hsw_pw
          have hnew_leaf : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb newPte 7 0)) = false :=
            (hupd.toNonAdYdEqW.is_ptr_eq hpw).symm.trans hleaf
          have hpte_out_c : ∀ {q sz}, PteOutside SandboxPAddr s q sz → PteOutside SandboxPAddr s' q sz :=
            fun ⟨hmm, hnw, hno⟩ => ⟨within_mmio_readable_congr hctrl.symm _ _ hmm, hnw, hno⟩
          have hslot_rel : ∀ (k : Nat) (e : TLB_Entry), k < 64 → GetElem?.getElem! tbl' k = some e →
              (∃ tbl0, s.regs.get? Register.tlb = some tbl0 ∧ GetElem?.getElem! tbl0 k = some e) ∨
              (e.pteAddr = pa ∧ tlb_get_pte (if sw = 32 then 4 else 8) e = newPte ∧
                (∀ a : Nat, ¬ InByteRange pa (if sw = 32 then 4 else 8) a → s'.mem[a]? = s.mem[a]?) ∧
                (∀ m : Fin (if sw = 32 then 4 else 8),
                  s'.mem[(bits_of_physaddr pa).toNat + m.val]? =
                    some ((newPte.cast (Nat.mul_comm _ 8)).extractLsb' (8 * m.val) 8))) := by
            intro k e hk he
            rcases htlb_w with rfl | ⟨hkeep_w, hset_w, idx, ent_n, hidx, hpa_n, hpte_n, tbl0, hgt, hs'⟩
            · left; exact ⟨tbl', by unfold TlbEq at htlb_eq_w; rw [← htlb_eq_w]; exact htbl', he⟩
            · have htbl0 : s.regs.get? Register.tlb = some tbl0 := by unfold TlbEq at htlb_eq_w; rw [← htlb_eq_w]; exact hgt
              have hvec : tbl' = vectorUpdate tbl0 idx (some ent_n) := by
                have h1 : s'.regs.get? Register.tlb = some (vectorUpdate tbl0 idx (some ent_n)) := by
                  rw [hs']; dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp
                exact Option.some.inj (htbl'.symm.trans h1)
              rw [hvec] at he
              by_cases hki : k = idx
              · subst hki
                have hget_new : GetElem?.getElem! (vectorUpdate tbl0 k (some ent_n)) k = some ent_n := by
                  unfold vectorUpdate
                  simp [getElem!_pos, hk, Vector.set!]
                rw [hget_new] at he; cases he
                right; exact ⟨hpa_n, hpte_n, by rwa [hmem_eq], by rwa [hmem_eq]⟩
              · left
                have hget_old : GetElem?.getElem! (vectorUpdate tbl0 idx (some ent_n)) k = GetElem?.getElem! tbl0 k := by
                  unfold vectorUpdate
                  simp [getElem!_pos, hk, Vector.set!, Ne.symm hki]
                rw [hget_old] at he
                exact ⟨tbl0, htbl0, he⟩
          have hmem_read_rel : ∀ (q : physaddr) (old_cached : BitVec ((if sw = 32 then 4 else 8) * 8))
              (hout_q : PteOutside SandboxPAddr s q (if sw = 32 then 4 else 8))
              (hal_q : (bits_of_physaddr q).toNat % (if sw = 32 then 4 else 8) = 0)
              (h_old : ∀ mem_pte, (read_pte q (if sw = 32 then 4 else 8)).run s = .ok (.Ok mem_pte) s →
                PteNonAdYdEqW (if sw = 32 then 4 else 8) (mem_pte.cast (Nat.mul_comm 8 _)) old_cached)
              (h_same_pa : q = pa → PteNonAdYdEqW (if sw = 32 then 4 else 8) newPte old_cached)
              (mem_pte : BitVec (8 * (if sw = 32 then 4 else 8))),
              (read_pte q (if sw = 32 then 4 else 8)).run s' = .ok (.Ok mem_pte) s' →
              PteNonAdYdEqW (if sw = 32 then 4 else 8) (mem_pte.cast (Nat.mul_comm 8 _)) old_cached := by
            intro q old_cached hout_q hal_q h_old h_same_pa mem_pte hrm
            rcases hloc' with hmeq | ⟨hkeep, hset⟩
            · exact h_old mem_pte (read_pte_congr_mem hctrl q _ hout_q (fun _ _ _ => by rw [hmeq]) hrm)
            · have hrr := read_pte_after_slot_write hctrl pa q _ hpw halign hal_q hout_q newPte hkeep hset hrm
              by_cases hqp : q = pa
              · have hmv := hrr.2.2 hqp
                have hc : mem_pte.cast (Nat.mul_comm 8 _) = newPte := by rw [hmv]; rfl
                rw [hc]; exact h_same_pa hqp
              · exact h_old mem_pte (hrr.2.1 hqp)
          rcases hslot_rel i ent' hi hent' with ⟨tbl0, htbl0, hent0⟩ | ⟨hpa_i, hpte_i, hkeep_i, hset_i⟩
          · obtain ⟨hout_i, hal_i, hleaf_i, hmem_i, hpair_i⟩ :=
              htlb ac' m0 p' eff' mode' sw hm0 hp0 heff0 hmode0 hne' hw0 tbl0 htbl0 i hi ent' hent0
            refine ⟨hpte_out_c hout_i, hal_i, hleaf_i,
                    hmem_read_rel ent'.pteAddr (tlb_get_pte _ ent') hout_i hal_i hmem_i
                      (fun hqp => (hupd.toNonAdYdEqW.symm.trans (hrel_tlb tbl0 htbl0 i hi ent' hent0 hqp))),
                    fun j hj ent2 hent2 hpa_eq => ?_⟩
            rcases hslot_rel j ent2 hj hent2 with ⟨tbl0', htbl0', hent0'⟩ | ⟨hpa_j, hpte_j, _, _⟩
            · have : tbl0' = tbl0 := Option.some.inj (htbl0'.symm.trans htbl0)
              subst this; exact hpair_i j hj ent2 hent0' hpa_eq
            · rw [hpte_j]
              exact (hrel_tlb tbl0 htbl0 i hi ent' hent0 (hpa_eq.symm.trans hpa_j)).symm.trans hupd.toNonAdYdEqW
          · refine ⟨by rw [hpa_i]; exact hpte_out_c hout, by rw [hpa_i]; exact halign,
                    by rw [hpte_i]; exact hnew_leaf,
                    fun mem_pte hrm => ?_,
                    fun j hj ent2 hent2 hpa_eq => ?_⟩
            · have hrr := read_pte_after_slot_write hctrl pa ent'.pteAddr _ hpw halign (by rw [hpa_i]; exact halign)
                (by rw [hpa_i]; exact hout) newPte hkeep_i hset_i hrm
              have hmv := hrr.2.2 hpa_i
              have hc : mem_pte.cast (Nat.mul_comm 8 _) = newPte := by rw [hmv]; rfl
              rw [hc, hpte_i]; exact PteNonAdYdEqW.refl _ hpw _
            · rcases hslot_rel j ent2 hj hent2 with ⟨tbl0', htbl0', hent0'⟩ | ⟨_, hpte_j, _, _⟩
              · rw [hpte_i]
                exact hupd.toNonAdYdEqW.symm.trans (hrel_tlb tbl0' htbl0' j hj ent2 hent0' (hpa_eq.trans hpa_i))
              · rw [hpte_i, hpte_j]; exact PteNonAdYdEqW.refl _ hpw _
        exact ⟨hcap, hmode_eq, hctrl,
               fun a hsb => by rw [hmem_eq]; exact hmem_on_w a hsb,
               fun ta hrt => htag_w ta ((htag_eq ta true).mp hrt),
               fun Auth hbdd a v o hsb hal hrt hrb =>
                 hram_w Auth hbdd a v o hsb hal ((htag_eq _ true).mp hrt)
                   (readBytes_congr_mem (s := s_wr) (s' := s') (fun _ _ _ => by rw [hmem_eq]) hrb),
               htlb', hpt',
               match hloc' with
               | Or.inl hmeq => Or.inl hmeq
               | Or.inr ⟨hk, hs⟩ => Or.inr ⟨pte_width, hpw, pa, oldPte, newPte, hout, halign, hleaf, hupd, hk, hs⟩⟩
      unfold translate at htr
      sail_step htr => lk, slk, hlk
      have hslk := stateEq_lookup_TLB sw _ _ s lk slk hlk; subst slk
      cases lk with
      | some p_tlb =>
        rcases p_tlb with ⟨idx, ent⟩
        unfold translate_TLB_hit at htr
        sail_step htr => pbmt, spbmt, hpbmt
        have hspbmt := stateEq_get_pte_pbmt _ s pbmt spbmt hpbmt; subst spbmt
        sail_step htr => okp, sokp, hokp
        have hsokp := stateEq_pte_permission_ok ac eff mxr dsum _ _ _ s okp sokp hokp; subst sokp
        dsimp only at htr
        cases hok : okp.1 with
        | false =>
          simp only [hok, Bool.false_eq_true, ↓reduceIte] at htr
          exact hnoop (pure_ok_iff.mp htr).2.symm
        | true =>
          simp only [hok, ↓reduceIte] at htr
          sail_step htr => up, sup, hup
          have hpw_sw : (if (sw == 32) = true then 4 else 8) = if sw = 32 then 4 else 8 := by simp
          have ⟨tbl, htbl_g, hidx_lt, hent_g⟩ :
              ∃ tbl, s.regs.get? Register.tlb = some tbl ∧ idx < 64 ∧ GetElem?.getElem! tbl idx = some ent := by
            unfold lookup_TLB at hlk
            sail_step hlk => t, st, ht; obtain ⟨hgt, hst⟩ := readReg_ok_elim ht; subst st
            dsimp only at hlk
            split at hlk
            · cases (pure_ok_iff.mp hlk).1
            · rename_i e he
              split at hlk
              · obtain ⟨hval, _⟩ := pure_ok_iff.mp hlk
                obtain ⟨hidx_eq, hent_eq⟩ := Prod.mk.inj (Option.some.inj hval)
                subst hidx_eq; subst hent_eq
                exact ⟨t, hgt, by unfold tlb_hash; exact (Sail.BitVec.extractLsb _ 5 0).isLt, he⟩
              · cases (pure_ok_iff.mp hlk).1
          have htlb_ent := htlb ac ms p eff _ sw hgms hp heff hmode (by intro h; cases h) hsw_i tbl htbl_g idx hidx_lt ent hent_g
          have hup_res := update_pte_svadu_ad_yd_only (if (sw == 32) = true then 4 else 8)
            (by simpa [hpw_sw] using hpw_or) ent.pteAddr (tlb_get_pte _ ent) ac okp.2 s up sup hSvadu hup
          rcases hup_res with ⟨hsup, hno_some⟩ | ⟨newPte, wr, hupd, hwr, hwr_res⟩
          · subst sup
            cases h1 : up.1 with
            | Err _ => simp only [h1] at htr; exact hnoop (pure_ok_iff.mp htr).2.symm
            | Ok o =>
              cases o with
              | none => simp only [h1] at htr; exact hnoop (pure_ok_iff.mp htr).2.symm
              | some p' => exact absurd h1 (hno_some p')
          · obtain ⟨hcap_w, hmode_w, hctrl_w, htlb_eq_w, hmem_on_w, htag_w, hram_w, hloc_wr⟩ :=
              write_pte_svadu_locality htag hplat ent.pteAddr _ (by simpa [hpw_sw] using hpw_or) newPte
                (by simpa [hpw_sw] using htlb_ent.1) wr sup hwr
            cases wr with
            | Err _ =>
              simp only [hwr_res] at htr
              have hs_eq : s' = sup := (pure_ok_iff.mp htr).2.symm
              subst s'
              exact hfin _ (by simpa [hpw_sw] using hpw_or) hpw_sw ent.pteAddr (tlb_get_pte _ ent) newPte
                (by simpa [hpw_sw] using htlb_ent.1) (by simpa [hpw_sw] using htlb_ent.2.1)
                (by rcases hsw_mem with rfl | rfl | rfl | rfl <;> exact htlb_ent.2.2.1)
                (by simpa [PteAdYdOnlyUpdateW] using hupd)
                (fun t ht j hj e he hp_e => by
                  obtain rfl : t = tbl := Option.some.inj (ht.symm.trans htbl_g)
                  rcases hsw_mem with rfl | rfl | rfl | rfl <;> exact htlb_ent.2.2.2.2 j hj e he hp_e)
                sup hcap_w hmode_w hctrl_w htlb_eq_w hmem_on_w htag_w hram_w
                (hloc_wr.elim (fun h => Or.inl h.2) Or.inr) (Or.inl rfl)
            | Ok _ =>
              simp only [hwr_res] at htr
              sail_step htr => u, su, hu
              have hs_eq : s' = su := (pure_ok_iff.mp htr).2.symm
              subst s'
              have ⟨hk_w, hs_w⟩ := hloc_wr.resolve_left (fun h => h.1)
              obtain ⟨tbl_w, htbl_w, hsu_eq, _, _, _, _, _⟩ := write_TLB_effect htag idx (tlb_set_pte ent newPte) sup su hu
              exact hfin _ (by simpa [hpw_sw] using hpw_or) hpw_sw ent.pteAddr (tlb_get_pte _ ent) newPte
                (by simpa [hpw_sw] using htlb_ent.1) (by simpa [hpw_sw] using htlb_ent.2.1)
                (by rcases hsw_mem with rfl | rfl | rfl | rfl <;> exact htlb_ent.2.2.1)
                (by simpa [PteAdYdOnlyUpdateW] using hupd)
                (fun t ht j hj e he hp_e => by
                  obtain rfl : t = tbl := Option.some.inj (ht.symm.trans htbl_g)
                  rcases hsw_mem with rfl | rfl | rfl | rfl <;> exact htlb_ent.2.2.2.2 j hj e he hp_e)
                sup hcap_w hmode_w hctrl_w htlb_eq_w hmem_on_w htag_w hram_w
                (Or.inr ⟨hk_w, hs_w⟩)
                (Or.inr ⟨hk_w, hs_w, idx, tlb_set_pte ent newPte, hidx_lt, rfl, by
                  unfold tlb_get_pte tlb_set_pte zero_extend Sail.BitVec.zeroExtend
                  rcases hsw_mem with rfl | rfl | rfl | rfl <;>
                    (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [Sail.BitVec.extractLsb] at hk ⊢; intro _; omega),
                  tbl_w, htbl_w, hsu_eq⟩)
      | none =>
        unfold translate_TLB_miss at htr
        sail_step htr => wr, swr, hwr_walk
        cases wr with
        | Err _ => exact hnoop ((stateEq_pt_walk sw _ ac eff mxr dsum _ _ false _ s (.Err _) swr hwr_walk) ▸ (pure_ok_iff.mp htr).2.symm)
        | Ok pair =>
          rcases pair with ⟨out, ep_w⟩
          have htree_root := hpt ac ms p eff _ sw satp_v hgms hp heff hmode (by intro h; cases h) hsw_i hsatp
          have htree_root' : PtTreeProtectedAt SandboxPAddr s sw
              (BitVec.setWidth (if decide (sw = 32) = true then 22 else 44) (satp_to_ppn satp_v)).toNat
              (if (sw == 32) = true then 1 else if (sw == 39) = true then 2 else if (sw == 48) = true then 3 else 4) := by
            rcases hsw_mem with rfl | rfl | rfl | rfl <;> simpa [svInitialLevel] using htree_root
          obtain ⟨hswr, hout_p, hout_al, hout_leaf, hout_rd⟩ :=
            pt_walk_leaf_slot_protected sw hsw_mem _ _ ac eff mxr dsum _ false _ out ep_w swr htree_root' hwr_walk
          subst swr
          sail_step htr => pbmt, spbmt, hpbmt
          have hspbmt := stateEq_get_pte_pbmt _ s pbmt spbmt hpbmt; subst spbmt
          sail_step htr => up, sup, hup
          have hpw_sw : (if (sw == 32) = true then 4 else 8) = if sw = 32 then 4 else 8 := by simp
          have hup_res := update_pte_svadu_ad_yd_only (if (sw == 32) = true then 4 else 8)
            (by simpa [hpw_sw] using hpw_or) out.pteAddr out.pte ac ep_w s up sup hSvadu hup
          rcases hup_res with ⟨hsup, hno_some⟩ | ⟨newPte, wr, hupd, hwr, hwr_res⟩
          · subst sup
            rcases up with ⟨up1, up2⟩
            cases up1 with
            | Err _ => exact hnoop (pure_ok_iff.mp htr).2.symm
            | Ok o =>
              cases o with
              | none => exact hnoop (pure_ok_iff.mp htr).2.symm
              | some p' => exact absurd rfl (hno_some p')
          · obtain ⟨hcap_w, hmode_w, hctrl_w, htlb_eq_w, hmem_on_w, htag_w, hram_w, hloc_wr⟩ :=
              write_pte_svadu_locality htag hplat out.pteAddr _ (by simpa [hpw_sw] using hpw_or) newPte
                (by simpa [hpw_sw] using hout_p) wr sup hwr
            cases wr with
            | Err _ =>
              simp only [hwr_res] at htr
              have hs_eq : s' = sup := (pure_ok_iff.mp htr).2.symm
              subst s'
              exact hfin _ (by simpa [hpw_sw] using hpw_or) hpw_sw out.pteAddr (BitVec.setWidth _ out.pte) newPte
                (by simpa [hpw_sw] using hout_p) (by simpa [hpw_sw] using hout_al)
                (by rcases hsw_mem with rfl | rfl | rfl | rfl <;> exact hout_leaf)
                (by simpa [PteAdYdOnlyUpdateW] using hupd)
                (fun t ht j hj e he hp_e => by
                  have htm := (htlb ac ms p eff _ sw hgms hp heff hmode (by intro h; cases h) hsw_i t ht j hj e he).2.2.2.1
                  rcases hsw_mem with rfl | rfl | rfl | rfl <;>
                    exact htm out.pte (by simpa [hp_e] using hout_rd))
                sup hcap_w hmode_w hctrl_w htlb_eq_w hmem_on_w htag_w hram_w
                (hloc_wr.elim (fun h => Or.inl h.2) Or.inr) (Or.inl rfl)
            | Ok _ =>
              simp only [hwr_res] at htr
              sail_step htr => u, su, hu
              have hs_eq : s' = su := (pure_ok_iff.mp htr).2.symm
              subst s'
              have ⟨hk_w, hs_w⟩ := hloc_wr.resolve_left (fun h => h.1)
              unfold add_to_TLB at hu
              dsimp only at hu
              obtain ⟨tbl_w, htbl_w, hsu_eq, _, _, _, _, _⟩ := write_TLB_effect htag _ _ sup su hu
              exact hfin _ (by simpa [hpw_sw] using hpw_or) hpw_sw out.pteAddr (BitVec.setWidth _ out.pte) newPte
                (by simpa [hpw_sw] using hout_p) (by simpa [hpw_sw] using hout_al)
                (by rcases hsw_mem with rfl | rfl | rfl | rfl <;> exact hout_leaf)
                (by simpa [PteAdYdOnlyUpdateW] using hupd)
                (fun t ht j hj e he hp_e => by
                  have htm := (htlb ac ms p eff _ sw hgms hp heff hmode (by intro h; cases h) hsw_i t ht j hj e he).2.2.2.1
                  rcases hsw_mem with rfl | rfl | rfl | rfl <;>
                    exact htm out.pte (by simpa [hp_e] using hout_rd))
                sup hcap_w hmode_w hctrl_w htlb_eq_w hmem_on_w htag_w hram_w
                (Or.inr ⟨hk_w, hs_w⟩)
                (Or.inr ⟨hk_w, hs_w, _, _, by unfold tlb_hash; exact (Sail.BitVec.extractLsb _ 5 0).isLt, rfl, by
                  unfold tlb_get_pte zero_extend Sail.BitVec.zeroExtend
                  rcases hsw_mem with rfl | rfl | rfl | rfl <;>
                    (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [Sail.BitVec.extractLsb] at hk ⊢; intro _; omega),
                  tbl_w, htbl_w, hsu_eq⟩)

end CheriProofs
