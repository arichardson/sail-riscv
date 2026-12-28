/-
  CheriProofs.Tests.TestInvalidAddr
  =================================
  Tests for non-trivial Sv57 invalid virtual address conversion
  (`memory.translation.invalid_addr_conversion = true`,
  `extensions.Y.accurate_tag_clearing = false`):
    1. `validAddr` accepts canonical Sv57 addresses and rejects non-canonical ones.
    2. `convertInvalidAddrBits` maps `0x8000_0000_0000_0000` to `0xFE00_0000_0000_0000`,
       keeps invalid addresses invalid, and is idempotent.
    3. `validAddrRange` checks both endpoints at the Sv57 canonical boundary.
    4. `convertInvalidAddrCap` preserves the tag on `root_cap` (infinite bounds) while
       clearing the tag on a finite-bounds capability at `0x8000_0000_0000_0000`.
-/

import CheriProofs.TrapAndXret
import TestCommon

namespace CheriProofs.Tests.InvalidAddr

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

theorem validAddr_canonical_examples :
    validAddr 0x0000000080000000#64 = true ∧
    validAddr 0xFFFFFF8000000000#64 = true ∧
    validAddr 0x00FFFFFFFFFFFFFF#64 = true ∧
    validAddr 0xFF00000000000000#64 = true := by
  simp only [validAddr_eq_bv_test]; decide

theorem validAddr_noncanonical_examples :
    validAddr 0x0100000000000000#64 = false ∧
    validAddr 0x8000000000000000#64 = false ∧
    validAddr 0xFE00000000000000#64 = false := by
  simp only [validAddr_eq_bv_test]; decide

theorem convertInvalidAddrBits_examples :
    convertInvalidAddrBits 0x0000000080000000#64 = 0x0000000080000000#64 ∧
    convertInvalidAddrBits 0x8000000000000000#64 = 0xFE00000000000000#64 ∧
    validAddr (convertInvalidAddrBits 0x8000000000000000#64) = false ∧
    convertInvalidAddrBits (convertInvalidAddrBits 0x8000000000000000#64) =
      convertInvalidAddrBits 0x8000000000000000#64 := by
  simp only [validAddr_eq_bv_test, convertInvalidAddrBits_eq_bv_test]; decide

theorem validAddrRange_boundary_examples :
    validAddrRange 0x00FFFFFFFFFFFFFF#64 0 = true ∧
    validAddrRange 0x00FFFFFFFFFFFFFF#64 1 = true ∧
    validAddrRange 0x00FFFFFFFFFFFFFF#64 2 = false ∧
    validAddrRange 0xFEFFFFFFFFFFFFFF#64 1 = false := by
  unfold validAddrRange
  simp only [validAddr_eq_bv_test]
  decide

theorem convertInvalidAddrCap_root_preserves_tag (s : State) :
    (convertInvalidAddrCap { root_cap with address := 0x8000000000000000#64 }).run s =
      .ok { root_cap with address := 0xFE00000000000000#64 } s := by
  have hconv : convertInvalidAddrBits 0x8000000000000000#64 = 0xFE00000000000000#64 := by
    simp only [convertInvalidAddrBits_eq_bv_test]; decide
  simpa [hconv] using convertInvalidAddrCap_eval_root 0x8000000000000000#64 s

theorem convertInvalidAddrCap_finite_clears_tag (s : State) :
    let finiteCap : Capability :=
      { root_cap with internal_exponent := false, E := 0, B := 0#14, T := 0x100#14,
                      address := 0x8000000000000000#64 }
    (convertInvalidAddrCap finiteCap).run s =
      .ok { finiteCap with address := 0xFE00000000000000#64, tag := false } s := by
  intro finiteCap
  have hinv : validAddr 0x8000000000000000#64 = false := by
    simp only [validAddr_eq_bv_test]; decide
  have hconv : convertInvalidAddrBits 0x8000000000000000#64 = 0xFE00000000000000#64 := by
    simp only [convertInvalidAddrBits_eq_bv_test]; decide
  have hcb_opt : capBounds finiteCap = some (0x8000000000000000, 0x8000000000000100) := by decide
  have hcb_run : (getCapBounds finiteCap).run s = .ok (some (0x8000000000000000, 0x8000000000000100)) s := by
    have hm : capBoundsCheckMalformed finiteCap = false := by decide
    have hge : (finiteCap.E ≥b 0) = true := by decide
    unfold capBounds at hcb_opt
    unfold getCapBounds getCapBoundsBits at hcb_opt ⊢
    simp only [hm, Bool.false_eq_true, ↓reduceIte, hge, LeanRV64D.sail_assert,
               Sail.ConcurrencyInterfaceV1.PreSail.sail_assert,
               Bind.bind, EStateM.run, EStateM.bind, Pure.pure] at hcb_opt ⊢
    exact congrArg (fun r => EStateM.Result.ok r s) hcb_opt
  have hcb : (capBoundsInfinite finiteCap).run s = .ok false s := by
    unfold capBoundsInfinite
    rw [esm_bind_ok hcb_run]
    change (pure (decodedBoundsInfinite 0x8000000000000000 0x8000000000000100) : SailM Bool).run s = .ok false s
    rw [show decodedBoundsInfinite 0x8000000000000000 0x8000000000000100 = false by decide]; rfl
  have huns : capIsSealed finiteCap = false := by decide
  change (do
    let reducedAddr := convertInvalidAddrBits finiteCap.address
    let addrModified := reducedAddr != finiteCap.address
    let retainTag ← (pure (Functions.not (addrModified && capIsSealed finiteCap))) <&&>
      (do pure ((← capBoundsInfinite finiteCap) || (validAddr finiteCap.address || (sys_cheri_accurate_tag_clearing && Functions.not addrModified))))
    let cap := { finiteCap with address := reducedAddr }
    pure (clearTagIf cap (Functions.not retainTag))).run s =
    .ok { finiteCap with address := 0xFE00000000000000#64, tag := false } s
  dsimp only
  simp only [huns, Bool.and_false, Functions.not, Bool.not_false, sys_cheri_accurate_tag_clearing,
             Bool.false_and, Bool.or_false, _root_.andM, pure_bind, toBool, bind_assoc]
  rw [esm_bind_ok hcb]
  have hfa : finiteCap.address = 0x8000000000000000#64 := rfl
  simp [hfa, hinv, hconv, clearTagIf, Functions.not]

end CheriProofs.Tests.InvalidAddr
