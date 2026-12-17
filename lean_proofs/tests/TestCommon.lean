/-
  Tests.TestCommon
  ================
  Shared exploit fixtures and symbolic evaluation helpers used across the
  per-theorem regression test suites (`tests/Test*.lean`).
-/

import CheriProofs.NoMalformedTag
import CheriProofs.CapMonotonicity
import CheriProofs.SentryDiscipline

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
  refine ⟨fun r v hget => ?_, fun r v hget => ?_, fun _ _ => rfl⟩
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
      exact ⟨h.1, h.2.1⟩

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

theorem set_next_pcc_eval {c : Capability} {b t : Nat} (s : State) (hb : capBounds c = some (b, t)) :
    (set_next_pcc c) s = .ok () { s with regs := s.regs.insert Register.nextPCC c } := by
  have hgb : (getCapBounds c).run s = .ok (some (b, t)) s := by
    unfold capBounds at hb
    cases h : (getCapBounds c).run default with
    | error _ _ => rw [h] at hb; cases hb
    | ok opt s' => rw [h] at hb; subst hb; exact (pureSail_getCapBounds c).transfer h s
  have hbi : (capBoundsInfinite c).run s = .ok (decodedBoundsInfinite b t) s := by
    unfold capBoundsInfinite; rw [esm_bind_ok hgb]; rfl
  have h1 : (Pure.pure (Functions.not ((c.address != c.address) && capIsSealed c)) <&&>
      (do Pure.pure ((← capBoundsInfinite c) || (true || (sys_cheri_accurate_tag_clearing && Functions.not (c.address != c.address)))))).run s =
      .ok true s := by
    simp only [bne_self_eq_false, Bool.false_and, Functions.not, Bool.not_false, andM, toBool,
               pure_bind, esm_bind_ok hbi, Bool.true_or, Bool.or_true]; rfl
  change (set_next_pcc c).run s = _
  unfold set_next_pcc convertInvalidAddrCap convertInvalidAddrBits validAddr
  simp only [bind_assoc]; rw [esm_bind_ok h1]
  simp only [Functions.not, Bool.not_true, clearTagIf, Bool.not_false, Bool.and_true, pure_bind]; rfl

theorem testState_get_x1 (addr : BitVec 64) : (testState addr).regs.get? Register.x1 = some (sentryAt addr) := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]
theorem testState_get_x2 (addr : BitVec 64) : (testState addr).regs.get? Register.x2 = some { null_cap with address := 0x2000#64 } :=
  regs_get_insert_self _ _ _
theorem testState_get_PCC (addr : BitVec 64) : (testState addr).regs.get? Register.PCC = some pccCap := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]
theorem testState_get_nextPC (addr : BitVec 64) : (testState addr).regs.get? Register.nextPC = some 4#64 := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]

end CheriProofs.Tests
