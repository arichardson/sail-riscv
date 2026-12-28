/-
  Tests.TestCommon
  ================
  Shared exploit fixtures and symbolic evaluation helpers used across the
  per-theorem regression test suites (`tests/Test*.lean`).
-/

import CheriProofs.TrapAndXret

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

namespace CheriProofs.Tests

def pccCap : Capability := { root_cap with g := 0#1 }
def sentryAt (addr : BitVec 64) : Capability := sealCap { root_cap with address := addr }
def testAuth (addr : BitVec 64) : AuthoritySet := derivableFrom (fun c => c = pccCap ∨ c = sentryAt addr)
def malformedTaggedCap : Capability := { root_cap with reserved_0 := 1#15 }

/-- Concrete well-formed canonical capability with all permissions EXCEPT `ASR`
    (bit 5 of `ap_p` cleared: `0b111011111#9`). -/
def nonAsrCap : Capability := { root_cap with ap_p := 0b111011111#9 }

def singleRegState (r : Register) (v : RegisterType r) : State :=
  { (default : State) with regs := (∅ : Std.ExtDHashMap Register RegisterType).insert r v }

def testState (addr : BitVec 64) : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    ((((∅ : Std.ExtDHashMap Register RegisterType).insert Register.PCC pccCap).insert
      Register.nextPC 4#64).insert Register.x1 (sentryAt addr)).insert
      Register.x2 { null_cap with address := 0x2000#64 }
  { (default : State) with regs := regs }

theorem regs_get_insert_self (m : Std.ExtDHashMap Register RegisterType)
    (r : Register) (v : RegisterType r) : (m.insert r v).get? r = some v := by
  rw [Std.ExtDHashMap.get?_insert]; simp

theorem singleRegState_get (r : Register) (v : RegisterType r) :
    (singleRegState r v).regs.get? r = some v := regs_get_insert_self _ r v

theorem capWellFormed_pccCap : capWellFormed pccCap := fun _ => by decide

theorem capWellFormed_sentryAt (addr : BitVec 64) : capWellFormed (sentryAt addr) := fun _ => by
  simp [sentryAt, sealCap, root_cap, null_cap, capIsMalformed, boundsMalformed, permsMalformed,
        capReservedValid, ap_p_valid_bits, root_ap_p, Functions.cap_max_E,
        Functions.cap_mantissa_width, Functions.cap_use_LE]; decide

theorem testState_unprivInv (addr : BitVec 64) (hbt_s : capBounds (sentryAt addr) = some (0, 2 ^ 64)) :
    UnprivInv (testAuth addr) (testState addr) (testState addr) := by
  refine ⟨fun r v hget => ?_, fun r v hget => ?_, fun _ _ => rfl, ModeRegsEq.refl _⟩
  · unfold testState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; exact (testAuth addr).untagged _ rfl
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr := eq_of_beq h; subst hr; cases hget
        exact Or.inr ⟨sentryAt addr, Or.inr rfl, capLeq_refl_of_bounds (capWellFormed_sentryAt addr) (fun _ => ⟨0, 2 ^ 64, hbt_s⟩)⟩
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; trivial
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget
            exact ⟨Or.inr ⟨pccCap, Or.inl rfl,
              capLeq_refl_of_bounds capWellFormed_pccCap (fun _ => ⟨0, 2 ^ 64, show capBounds pccCap = some (0, 2 ^ 64) from rfl⟩)⟩,
              fun _ => rfl⟩
          · simp at hget
  · unfold testState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; exact capCanonical_null_cap
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; exact capCanonical_root_cap
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; trivial
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget; exact capCanonical_root_cap
          · simp at hget

theorem testAuth_global_must_keep_sentry {addr : BitVec 64} {v : Capability}
    (hv : (testAuth addr).holds v) (ht : v.tag = true) (hg : v.g = 1#1) :
    v.sealed = true ∧ v.address = addr := by
  rcases hv with h0 | ⟨s, hs, hle⟩
  · rw [h0] at ht; cases ht
  · rcases hs with rfl | rfl
    · have := (hle ht).2.2.2.2.2.1; simp [pccCap, hg] at this
    · have h := (hle ht).2.2.2.2.2.2 rfl
      rcases h with rfl | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem readReg_app {r : Register} {s : State} {v : RegisterType r}
    (h : s.regs.get? r = some v) : (readReg r) s = .ok v s := readReg_eval h

theorem rY_bits_x1_eval {s : State} {c : Capability} (h : s.regs.get? Register.x1 = some c) :
    (rY_bits (regidx.Regidx 1#5)) s = .ok c s := readReg_app h

theorem rY_bits_x2_eval {s : State} {c : Capability} (h : s.regs.get? Register.x2 = some c) :
    (rY_bits (regidx.Regidx 2#5)) s = .ok c s := readReg_app h

theorem rX_bits_x2_eval {s : State} {c : Capability} (h : s.regs.get? Register.x2 = some c) :
    (rX_bits (regidx.Regidx 2#5)) s = .ok c.address s := by
  change (EStateM.bind (readReg Register.x2) (fun a => EStateM.pure (regval_from_reg a))) s = _
  simp only [EStateM.bind, EStateM.pure]; rw [readReg_app h]; rfl

theorem validAddr_eq_bv_test (a : BitVec 64) :
    validAddr a = (a == (a.setWidth 57).signExtend 64) := by
  have h57 : hartSupports .Ext_Sv57 = true := by
    rw [hartSupports.eq_def]; simp [Functions.xlen]
  have hext : Sail.BitVec.extractLsb a 56 0 = a.setWidth 57 := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_setWidth]
  unfold validAddr
  simp only [sys_invalid_addr_conversion, h57, Functions.not,
             Bool.not_true, Bool.false_eq_true, ↓reduceIte, sign_extend,
             Sail.BitVec.signExtend, hext]

theorem convertInvalidAddrBits_eq_bv_test (a : BitVec 64) :
    convertInvalidAddrBits a =
      if a == (a.setWidth 57).signExtend 64 then a
      else (if (a >>> 56).setWidth 1 = 1#1 then 0x00#7 else 0x7F#7) +++ a.setWidth 57 := by
  have h57 : hartSupports .Ext_Sv57 = true := by
    rw [hartSupports.eq_def]; simp [Functions.xlen]
  have hrep : ∀ b : BitVec 1, BitVec.replicateBits b 7 = if b = 0#1 then 0x00#7 else 0x7F#7 := by
    decide +revert
  have hext56 : Sail.BitVec.extractLsb a 56 56 = (a >>> 56).setWidth 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
          BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have hext57 : Sail.BitVec.extractLsb a 56 0 = a.setWidth 57 := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_setWidth]
  unfold convertInvalidAddrBits
  rw [validAddr_eq_bv_test]
  simp only [sys_invalid_addr_conversion, h57, Functions.not,
             Bool.not_true, Bool.false_or, ↓reduceIte, hrep, hext56, hext57, Complement.complement]
  cases (a == (a.setWidth 57).signExtend 64) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  bv_decide

theorem set_next_pcc_eval {c : Capability} {b t : Nat} (s : State) (hb : capBounds c = some (b, t))
    (hv : validAddr c.address = true := by rw [validAddr_eq_bv_test]; decide) :
    (set_next_pcc c) s = .ok () { s with regs := s.regs.insert Register.nextPCC c } := by
  have hE : c.E ≥ 0 := by
    cases hge : (c.E ≥b 0) with
    | true => exact of_decide_eq_true hge
    | false =>
      unfold capBounds at hb
      cases hm : capBoundsCheckMalformed c with
      | true => simp [getCapBounds, getCapBoundsBits, hm] at hb
      | false =>
        have : (getCapBounds c).run default = .error (.Assertion "Cap is malformed if E<0") default := by
          simp [getCapBounds, getCapBoundsBits, hm, sail_assert, PreSail.sail_assert, hge]; rfl
        rw [this] at hb; cases hb
  exact CheriProofs.set_next_pcc_eval c hE hv s

theorem testState_get_x1 (addr : BitVec 64) : (testState addr).regs.get? Register.x1 = some (sentryAt addr) := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]
theorem testState_get_x2 (addr : BitVec 64) : (testState addr).regs.get? Register.x2 = some { null_cap with address := 0x2000#64 } :=
  regs_get_insert_self _ _ _
theorem testState_get_PCC (addr : BitVec 64) : (testState addr).regs.get? Register.PCC = some pccCap := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]
theorem testState_get_nextPC (addr : BitVec 64) : (testState addr).regs.get? Register.nextPC = some 4#64 := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]

end CheriProofs.Tests
