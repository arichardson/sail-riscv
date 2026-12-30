/-
  CheriProofs.ResetBaseCase
  =========================
  Formal proofs of the CHERI-Alliance Sail RISC-V (RV64D) architectural CHERI reset
  (`ext_reset_cheri ()`), keeping non-CHERI `init_model` / `reset_sys` / `reset_vmem`
  out of scope (assumed to initialize non-CHERI registers).

  Main theorems:
  1. `ext_reset_cheri_establishes_wf`: `ext_reset_cheri ()` establishes
     `StateWellFormed`, `PccUnsealed`, exact root values for `PCC`, `nextPCC`,
     `ddc`, `mepc_y`, `sepc_y`, `{ root_cap with address := mtvec/stvec }` for
     `mtvec_y`/`stvec_y`, untagged `mscratch_y`/`sscratch_y`/`mtidc`/`stidc`/`utidc`,
     `null_cap` in all 31 GPRs (`x1`–`x31`), and leaves `mem`/`tags` untouched.
  2. `ext_reset_cheri_preserves_canonical`: preserves `StateCanonical` whenever
     the five tag-cleared CSRs (`sscratch_y`, `mscratch_y`, `mtidc`, `stidc`,
     `utidc`) were already `CapCanonical`.
  3. `ext_reset_cheri_validTvec_iff`: `ValidTvec s'` holds iff the pre-reset
     `mtvec` and `stvec` values have mode `0b00#2` (`TV_Direct`) or `0b01#2`
     (`TV_Vector`).
  4. `ext_reset_cheri_coupled_iff`: `PcPccCoupled s'` holds iff `PC = 0#64`
     (matching `root_cap.address = 0#64`).
  5. `ext_reset_cheri_allow_disable_Y`: `ext_allow_disable_Y ()` returns `true`
     immediately after `ext_reset_cheri ()` (all six architectural capability CSRs
     satisfy `is_root`).
-/

import CheriProofs.StepAndDecode
import LeanRV64D
import Lean

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege HartState

/-! ### 1. Pure Helpers for `root_cap`, `is_root`, and Register-Only Transitions -/

/-- Two states differ only in their register file (`regs`). -/
private def RegsOnly (s1 s2 : State) : Prop :=
  s1.mem = s2.mem ∧ s1.tags = s2.tags ∧ s1.choiceState = s2.choiceState ∧
  s1.cycleCount = s2.cycleCount ∧ s1.sailOutput = s2.sailOutput

private theorem RegsOnly.refl (s : State) : RegsOnly s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem RegsOnly.trans {s1 s2 s3 : State} (h1 : RegsOnly s1 s2) (h2 : RegsOnly s2 s3) :
    RegsOnly s1 s3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

private theorem RegsOnly.read_tag_bool_iff (htag : TagRamContract) {s1 s2 : State}
    (h : RegsOnly s1 s2) (ta : BitVec 64) (b : Bool) :
    (read_tag_bool ta).run s1 = .ok b s1 ↔ (read_tag_bool ta).run s2 = .ok b s2 := by
  rcases s1 with ⟨r1, c1, m1, t1, cy1, o1⟩
  rcases s2 with ⟨r2, c2, m2, t2, cy2, o2⟩
  rcases h with ⟨hm, ht, hc, hcy, ho⟩
  dsimp only at hm ht hc hcy ho
  subst hm; subst ht; subst hc; subst hcy; subst ho
  exact htag.read_indep_regs_mem ta ⟨r2, c1, m1, t1, cy1, o1⟩ r1 m1 b

def setReg (s : State) (r : Register) (v : RegisterType r) : State :=
  { s with regs := s.regs.insert r v }

theorem writeReg_run_setReg (r : Register) (v : RegisterType r) (s : State) :
    (writeReg r v).run s = .ok () (setReg s r v) := rfl

theorem writeReg_ok_setReg {r : Register} {v : RegisterType r} {s s' : State}
    (h : (writeReg r v).run s = .ok () s') : s' = setReg s r v :=
  writeReg_ok_elim h

theorem setReg_get?_eq (s : State) (r : Register) (v : RegisterType r) :
    (setReg s r v).regs.get? r = some v := by
  exact Std.ExtDHashMap.get?_insert_self

@[simp] theorem setReg_mem (s : State) (r : Register) (v : RegisterType r) :
    (setReg s r v).mem = s.mem := rfl

theorem setReg_get?_ne (s : State) {r r' : Register} (v : RegisterType r) (hne : r' ≠ r) :
    (setReg s r v).regs.get? r' = s.regs.get? r' := by
  dsimp only [setReg]
  rw [Std.ExtDHashMap.get?_insert]; simp [hne.symm]

theorem setReg_get?_ne_b (s : State) {r r' : Register} (v : RegisterType r) (hne : (r' == r) = false) :
    (setReg s r v).regs.get? r' = s.regs.get? r' :=
  setReg_get?_ne s v (beq_eq_false_iff_ne.mp hne)

private theorem setReg_regsOnly (s : State) (r : Register) (v : RegisterType r) :
    RegsOnly (setReg s r v) s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem read_tag_bool_insert_iff (htag : TagRamContract) (s : State)
    (r : Register) (v : RegisterType r) (ta : BitVec 64) (b : Bool) :
    (read_tag_bool ta).run { s with regs := s.regs.insert r v } =
      .ok b { s with regs := s.regs.insert r v } ↔
    (read_tag_bool ta).run s = .ok b s :=
  RegsOnly.read_tag_bool_iff (s1 := { s with regs := s.regs.insert r v }) (s2 := s)
    htag ⟨rfl, rfl, rfl, rfl, rfl⟩ ta b

private theorem ramCapsPredOn_congr_mem_tags {R : BitVec 64 → Prop}
    {P : Capability → Prop} {s1 s2 : State}
    (hmem : s1.mem = s2.mem)
    (htags : ∀ ta b, (read_tag_bool ta).run s1 = .ok b s1 ↔ (read_tag_bool ta).run s2 = .ok b s2)
    (h : RamCapsPredOn R P s1) : RamCapsPredOn R P s2 := by
  intro addr v o hR halign ht hbytes
  exact h addr v o hR halign ((htags _ _).mpr ht)
    ((readBytes_congr 16 addr.toNat s1 s2 (fun _ _ => by rw [hmem]) (v, o)).mpr hbytes)

private theorem capBoundsCheckMalformed_root_cap :
    capBoundsCheckMalformed root_cap = false := by
  unfold capBoundsCheckMalformed boundsMalformed capIsMalformed capReservedValid
    permsMalformed root_cap null_cap Functions.cap_max_E Functions.cap_mantissa_width zeros
  cases sys_cheri_minimal_integrity_checks <;> cases sys_cheri_zylg <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> decide

private theorem getCapBounds_root_cap_with_addr (a : BitVec 64) (s : State) :
    (getCapBounds { root_cap with address := a }).run s = .ok (some (0, 2 ^ 64)) s := by
  have hsh66 : shiftr a 66 = 0#64 := by
    unfold shiftr; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_trans a.isLt (by decide))
  have hlt14 : zopz0zI_u (Sail.BitVec.truncate (shiftr a 52) 14) 0x3000#14 = true := by
    unfold zopz0zI_u Sail.BitVec.truncate shiftr BitVec.toNatInt
    simp only [decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
               BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have ha := a.isLt
    have hdiv : a.toNat / 2 ^ 52 < 4096 := Nat.div_lt_of_lt_mul (by omega)
    have hmod : (a.toNat / 2 ^ 52) % 2 ^ 14 = a.toNat / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; exact Int.ofNat_lt.mpr (Nat.lt_trans hdiv (by decide))
  have h0lt : zopz0zI_u (0#14 : BitVec 14) 0x3000#14 = true := by decide
  have h1lt : zopz0zI_u (0x1000#14 : BitVec 14) 0x3000#14 = true := by decide
  have hnot_mal : capBoundsCheckMalformed { root_cap with address := a } = false :=
    capBoundsCheckMalformed_root_cap
  unfold getCapBounds getCapBoundsBits
  rw [hnot_mal]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
             sail_assert, PreSail.sail_assert]
  unfold root_cap null_cap Functions.cap_max_E Functions.cap_mantissa_width
    Functions.cap_len_width Functions.cap_addr_width zeros
  have h52 : ((64 : Int) -i (14 : Int) +i (2 : Int)) = 52 := by decide
  have h52t : (52 : Int).toNat = 52 := rfl
  have h66t : ((52 : Int) +i ((14 : Nat) : Int)).toNat = 66 := by decide
  have hsub : (0#14 : BitVec 14) - (1#2 +++ BitVec.zero (((14 : Nat) : Int) - 2).toNat) = 0x3000#14 := by decide
  have ht14 : (1#2 +++ BitVec.zero (((14 : Nat) : Int) - 2).toNat) = (0x1000#14 : BitVec 14) := by decide
  have hzero14 : BitVec.zero 14 = (0#14 : BitVec 14) := rfl
  simp only [h52, h52t, h66t, hzero14, hsub, hsh66, hlt14, h0lt,
             show ((52 : Int) ≥b (0 : Int)) = true by decide,
             show ((52 : Int) <b (52 : Int) -i (1 : Int)) = false by decide,
             Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind,
             show (1 : Int) - (1 : Int) = 0 by omega,
             show (BitVec.addInt (0#64 : BitVec 64) 0) = 0#64 by decide]
  rw [ht14, h1lt]
  simp only [↓reduceIte, show (1 : Int) - (1 : Int) = 0 by omega,
             show (BitVec.addInt (0#64 : BitVec 64) 0) = 0#64 by decide]
  have h52' : ((64 : Int) - (14 : Int) + (2 : Int)).toNat = 52 := rfl
  have h0 : (BitVec.toNatInt
      (Sail.BitVec.extractLsb
        (Sail.BitVec.truncate (0#64 +++ (0#14 +++ BitVec.zero ((64 : Int) - (14 : Int) + (2 : Int)).toNat)) (64 + 1).toNat)
        (((64 : Nat) : Int) - 1).toNat 0)).toNat = 0 := by
    unfold BitVec.toNatInt Sail.BitVec.extractLsb Sail.BitVec.truncate BitVec.zero
    decide
  have h2 : (BitVec.toNatInt
      (Sail.BitVec.truncate (0#64 +++ (4096#14 +++ BitVec.zero ((64 : Int) - (14 : Int) + (2 : Int)).toNat)) (64 + 1).toNat)).toNat = 2 ^ 64 := by
    simp only [h52', BitVec.toNatInt, Sail.BitVec.truncate,
               BitVec.zero, BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat]
    decide
  show EStateM.Result.ok (some _) s = EStateM.Result.ok (some (0, 2 ^ 64)) s
  exact congrArg (fun p => EStateM.Result.ok (some p) s) (Prod.ext h0 h2)

theorem capBounds_root_cap_with_addr (a : BitVec 64) :
    capBounds { root_cap with address := a } = some (0, 2 ^ 64) :=
  ((pureSail_getCapBounds { root_cap with address := a }) default (some (0, 2 ^ 64)) default
    (getCapBounds_root_cap_with_addr a default)).2.1

theorem capBoundsInfinite_root_cap_with_addr (a : BitVec 64) (s : State) :
    (capBoundsInfinite { root_cap with address := a }).run s = .ok true s := by
  unfold capBoundsInfinite
  rw [esm_bind_ok (getCapBounds_root_cap_with_addr a s)]
  unfold decodedBoundsInfinite; rfl

theorem capReservedValid_root_cap_with_addr (a : BitVec 64) :
    capReservedValid { root_cap with address := a } = true := by
  have h : capReservedValid root_cap = true := by
    unfold capReservedValid root_cap null_cap zeros
    cases sys_cheri_zylg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  exact h

theorem capIsMalformed_root_cap_with_addr (a : BitVec 64) :
    capIsMalformed { root_cap with address := a } = false := by
  have h : capIsMalformed root_cap = false := by
    unfold capIsMalformed capReservedValid boundsMalformed permsMalformed
      root_cap null_cap Functions.cap_max_E Functions.cap_mantissa_width zeros
    cases sys_cheri_zylg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  exact h

theorem is_root_root_cap_with_addr (a : BitVec 64) (s : State) :
    (is_root { root_cap with address := a }).run s = .ok true s := by
  unfold is_root
  rw [show ({ root_cap with address := a } : Capability).tag = true from rfl,
      show ({ root_cap with address := a } : Capability).sealed = false from rfl]
  rw [andM_pure_true, show Functions.not false = true from rfl, andM_pure_true]
  rw [esm_bind_ok (capBoundsInfinite_root_cap_with_addr a s)]
  rw [capReservedValid_root_cap_with_addr a]
  have hrest :
      ((root_cap.sd_perms == ones (n := 4)) &&
        ((root_cap.g == if sys_cheri_zylg then ones (n := 1) else zeros (n := 1)) &&
          (root_cap.ap_p == root_ap_p))) = true := by
    unfold root_cap null_cap zeros
    cases sys_cheri_zylg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  show EStateM.run (pure (true && (true &&
    ((root_cap.sd_perms == ones (n := 4)) &&
      ((root_cap.g == if sys_cheri_zylg then ones (n := 1) else zeros (n := 1)) &&
        (root_cap.ap_p == root_ap_p)))))) s = .ok true s
  rw [hrest]; rfl

theorem capWellFormed_untagged (c : Capability) :
    capWellFormed { c with tag := false } := fun h => by cases h

theorem capCanonical_root_cap_with_addr (a : BitVec 64) :
    CapCanonical { root_cap with address := a } :=
  capCanonical_root_cap

theorem capWellFormed_root_cap_with_addr (a : BitVec 64) :
    capWellFormed { root_cap with address := a } :=
  fun _ => capIsMalformed_root_cap_with_addr a

theorem capLeq_root_cap_with_addr (a : BitVec 64) :
    capLeq { root_cap with address := a } root_cap := by
  intro _
  refine ⟨rfl, capWellFormed_root_cap_with_addr a, capWellFormed_root_cap, ?_, ?_, Nat.le_refl _, ?_⟩
  · exact ⟨0, 2 ^ 64, 0, 2 ^ 64,
      capBounds_root_cap_with_addr a, capBounds_root_cap_with_addr 0#64,
      Nat.le_refl 0, Nat.le_refl (2 ^ 64)⟩
  · obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf capWellFormed_root_cap rfl
    have heq : capPackedPerms { root_cap with address := a } = capPackedPerms root_cap := by
      unfold capPackedPerms getArchPerms getCapPermsAndMode
      rw [capIsMalformed_root_cap_with_addr a, show capIsMalformed root_cap = false from capIsMalformed_root_cap_with_addr 0#64]
    exact ⟨_, _, heq ▸ hp, hp, permsLeq_refl _⟩
  · intro h; cases h

theorem validTvecCap_root_cap_with_addr_iff (a : BitVec 64) :
    ValidTvecCap { root_cap with address := a } ↔
      (_get_Mtvec_Mode (Mk_Mtvec a) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec a) = 0b01#2) := by
  unfold ValidTvecCap
  have hb : ∀ x, capBounds { ({ root_cap with address := a }) with address := x } =
      capBounds { root_cap with address := a } := fun x => by
    rw [capBounds_root_cap_with_addr, capBounds_root_cap_with_addr]
  constructor
  · intro h; exact (h rfl).2.1
  · intro hm _; exact ⟨rfl, hm, hb _, fun _ => hb _⟩

/-! ### 2. Register Map Helpers & `wX_full` Loop -/

private theorem get?_insert_eq {r : Register} (v : RegisterType r)
    (m : Std.ExtDHashMap Register RegisterType) :
    (m.insert r v).get? r = some v := by
  rw [Std.ExtDHashMap.get?_insert]; simp

private theorem get?_insert_ne {r r' : Register} (v : RegisterType r)
    (m : Std.ExtDHashMap Register RegisterType) (hne : r' ≠ r) :
    (m.insert r v).get? r' = m.get? r' := by
  rw [Std.ExtDHashMap.get?_insert]; simp [hne.symm]

private theorem get?_insert_ne_b {r r' : Register} (v : RegisterType r)
    (m : Std.ExtDHashMap Register RegisterType) (hne : (r' == r) = false) :
    (m.insert r v).get? r' = m.get? r' :=
  get?_insert_ne v m (beq_eq_false_iff_ne.mp hne)

private def gprIdx : Register → Nat
  | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5 | .x6 => 6
  | .x7 => 7 | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11 | .x12 => 12
  | .x13 => 13 | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17 | .x18 => 18
  | .x19 => 19 | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24
  | .x25 => 25 | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29 | .x30 => 30
  | .x31 => 31 | _ => 0

private theorem gprIdx_eq_zero_of_not_capReg {r : Register} (h : isCapReg r = false) :
    gprIdx r = 0 := by
  cases r <;> first | rfl | cases h

/-- Read the `Capability` stored in GPR `i` (`1 ≤ i ≤ 31`). -/
def gprCap (i : Nat) (s : State) : Option Capability :=
  match i with
  | 1 => s.regs.get? .x1 | 2 => s.regs.get? .x2 | 3 => s.regs.get? .x3 | 4 => s.regs.get? .x4
  | 5 => s.regs.get? .x5 | 6 => s.regs.get? .x6 | 7 => s.regs.get? .x7 | 8 => s.regs.get? .x8
  | 9 => s.regs.get? .x9 | 10 => s.regs.get? .x10 | 11 => s.regs.get? .x11 | 12 => s.regs.get? .x12
  | 13 => s.regs.get? .x13 | 14 => s.regs.get? .x14 | 15 => s.regs.get? .x15 | 16 => s.regs.get? .x16
  | 17 => s.regs.get? .x17 | 18 => s.regs.get? .x18 | 19 => s.regs.get? .x19 | 20 => s.regs.get? .x20
  | 21 => s.regs.get? .x21 | 22 => s.regs.get? .x22 | 23 => s.regs.get? .x23 | 24 => s.regs.get? .x24
  | 25 => s.regs.get? .x25 | 26 => s.regs.get? .x26 | 27 => s.regs.get? .x27 | 28 => s.regs.get? .x28
  | 29 => s.regs.get? .x29 | 30 => s.regs.get? .x30 | 31 => s.regs.get? .x31
  | _ => none

private theorem gprCap_insert_ne {r : Register} {v : RegisterType r} {st : State} {j : Nat}
    (h : gprIdx r ≠ j) :
    gprCap j { st with regs := st.regs.insert r v } = gprCap j st := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
  | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    exact get?_insert_ne _ _ (fun heq => h (by subst heq; rfl))
  | 0 | _ + 32 => rfl

private theorem regPredInv_of_cap_regs {P : Capability → Prop} {s : State}
    (hpcc : ∀ c, s.regs.get? .PCC = some c → P c)
    (hnpcc : ∀ c, s.regs.get? .nextPCC = some c → P c)
    (hddc : ∀ c, s.regs.get? .ddc = some c → P c)
    (hmepc : ∀ c, s.regs.get? .mepc_y = some c → P c)
    (hsepc : ∀ c, s.regs.get? .sepc_y = some c → P c)
    (hmtvec : ∀ c, s.regs.get? .mtvec_y = some c → P c)
    (hstvec : ∀ c, s.regs.get? .stvec_y = some c → P c)
    (hmscr : ∀ c, s.regs.get? .mscratch_y = some c → P c)
    (hsscr : ∀ c, s.regs.get? .sscratch_y = some c → P c)
    (hmtidc : ∀ c, s.regs.get? .mtidc = some c → P c)
    (hstidc : ∀ c, s.regs.get? .stidc = some c → P c)
    (hutidc : ∀ c, s.regs.get? .utidc = some c → P c)
    (hgpr : ∀ i, 1 ≤ i → i ≤ 31 → ∀ c, gprCap i s = some c → P c) :
    RegPredInv (RegCapProp P P) s := by
  intro r v hget
  cases r
  all_goals
    first
    | exact trivial
    | exact hpcc v hget | exact hnpcc v hget | exact hddc v hget
    | exact hmepc v hget | exact hsepc v hget | exact hmtvec v hget | exact hstvec v hget
    | exact hmscr v hget | exact hsscr v hget | exact hmtidc v hget
    | exact hstidc v hget | exact hutidc v hget
    | exact hgpr 1 (by omega) (by omega) v hget | exact hgpr 2 (by omega) (by omega) v hget
    | exact hgpr 3 (by omega) (by omega) v hget | exact hgpr 4 (by omega) (by omega) v hget
    | exact hgpr 5 (by omega) (by omega) v hget | exact hgpr 6 (by omega) (by omega) v hget
    | exact hgpr 7 (by omega) (by omega) v hget | exact hgpr 8 (by omega) (by omega) v hget
    | exact hgpr 9 (by omega) (by omega) v hget | exact hgpr 10 (by omega) (by omega) v hget
    | exact hgpr 11 (by omega) (by omega) v hget | exact hgpr 12 (by omega) (by omega) v hget
    | exact hgpr 13 (by omega) (by omega) v hget | exact hgpr 14 (by omega) (by omega) v hget
    | exact hgpr 15 (by omega) (by omega) v hget | exact hgpr 16 (by omega) (by omega) v hget
    | exact hgpr 17 (by omega) (by omega) v hget | exact hgpr 18 (by omega) (by omega) v hget
    | exact hgpr 19 (by omega) (by omega) v hget | exact hgpr 20 (by omega) (by omega) v hget
    | exact hgpr 21 (by omega) (by omega) v hget | exact hgpr 22 (by omega) (by omega) v hget
    | exact hgpr 23 (by omega) (by omega) v hget | exact hgpr 24 (by omega) (by omega) v hget
    | exact hgpr 25 (by omega) (by omega) v hget | exact hgpr 26 (by omega) (by omega) v hget
    | exact hgpr 27 (by omega) (by omega) v hget | exact hgpr 28 (by omega) (by omega) v hget
    | exact hgpr 29 (by omega) (by omega) v hget | exact hgpr 30 (by omega) (by omega) v hget
    | exact hgpr 31 (by omega) (by omega) v hget

private theorem wX_full_step_spec (c : Capability) (i : Nat) (s0 s1 : State)
    (h1 : 1 ≤ i) (h31 : i ≤ 31) (hr : (wX_full (regno.Regno i) c).run s0 = .ok () s1) :
    RegsOnly s1 s0 ∧
    gprCap i s1 = some c ∧
    (∀ j, 1 ≤ j → j ≤ 31 → j ≠ i → gprCap j s1 = gprCap j s0) ∧
    (∀ r, gprIdx r ≠ i → s1.regs.get? r = s0.regs.get? r) := by
  have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
      i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨
      i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hs1 := writeReg_ok_elim hr
    subst hs1
    exact ⟨RegsOnly.refl _, get?_insert_eq _ _,
      fun j _ _ hjne => gprCap_insert_ne (Ne.symm hjne),
      fun r hr' => get?_insert_ne _ _ (fun heq => hr' (by subst heq; rfl))⟩

/-- Exact postcondition of running `forIn (IntRange 1..31) () (fun i _ => wX_full (Regno i.toNat) c; yield ())`. -/
private theorem wX_full_loop_spec (c : Capability) (s s' : State)
    (hstep_pos : (1 : Int) ≠ 0)
    (hrun :
      (forIn (IntRange.mk (1 : Int) (31 : Int) (1 : Int) hstep_pos) ()
        (fun (i : Int) _ => do let _ ← wX_full (regno.Regno i.toNat) c; pure (ForInStep.yield ()))).run s = .ok () s') :
    RegsOnly s' s ∧
    (∀ i, 1 ≤ i → i ≤ 31 → gprCap i s' = some c) ∧
    (∀ r, gprIdx r = 0 → s'.regs.get? r = s.regs.get? r) := by
  let rng : _root_.IntRange := { start := (1 : Int), stop := (31 : Int), step := (1 : Int), step_pos := hstep_pos }
  let f : (i : Int) → i ∈ rng → Unit → SailM (ForInStep Unit) :=
    fun i _ _ => do let _ ← wX_full (regno.Regno i.toNat) c; pure (ForInStep.yield ())
  have go : ∀ (k : Nat) (i : Int) (hs : (i - rng.start) % rng.step = 0),
      (rng.stop - i + 1).toNat = k →
      ∀ (s1 s2 : State),
        1 ≤ i →
        (_root_.IntRange.forIn'.loop rng f () i hs).run s1 = .ok () s2 →
        RegsOnly s2 s1 ∧
        (∀ j, i.toNat ≤ j → j ≤ 31 → gprCap j s2 = some c) ∧
        (∀ j, 1 ≤ j → j < i.toNat → gprCap j s2 = gprCap j s1) ∧
        (∀ r, gprIdx r = 0 → s2.regs.get? r = s1.regs.get? r) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hs hk s1 s2 hi1 hl
      unfold _root_.IntRange.forIn'.loop at hl
      by_cases hmem : i ∈ rng
      · simp only [hmem, ↓reduceDIte] at hl
        have hle : i ≤ 31 := by
          have : rng.start ≤ i ∧ i ≤ rng.stop := by
            simpa [Membership.mem, rng] using hmem.1
          exact this.2
        sail_step hl => step, sm, hsm
        dsimp only [f] at hsm
        sail_step hsm => u, sm1, hw
        obtain ⟨hstep_eq, rfl⟩ := pure_ok_iff.mp hsm
        have hnat_lo : 1 ≤ i.toNat := by omega
        have hnat_hi : i.toNat ≤ 31 := by omega
        obtain ⟨hro1, hset1, hkeepc1, hkeepr1⟩ := wX_full_step_spec c i.toNat s1 sm1 hnat_lo hnat_hi hw
        cases hstep_eq
        have hlt : (rng.stop - (i + rng.step) + 1).toNat < k := by
          change (31 - (i + 1) + 1).toNat < k
          have : k = (31 - i + 1).toNat := hk.symm
          omega
        obtain ⟨hro2, hset2, hkeepc2, hkeepr2⟩ := ih _ hlt (i + rng.step) _ rfl sm1 s2 (by change 1 ≤ i + 1; omega) hl
        refine ⟨hro2.trans hro1, ?_, ?_, ?_⟩
        · intro j hj1 hj2
          by_cases heq : j = i.toNat
          · subst heq
            rw [hkeepc2 i.toNat hnat_lo (by change i.toNat < (i + 1).toNat; omega)]
            exact hset1
          · exact hset2 j (by change (i + 1).toNat ≤ j; omega) hj2
        · intro j hj1 hj2
          rw [hkeepc2 j hj1 (by change j < (i + 1).toNat; omega)]
          exact hkeepc1 j hj1 (by omega) (by omega)
        · intro r hr0
          rw [hkeepr2 r hr0]
          exact hkeepr1 r (by omega)
      · simp only [hmem, ↓reduceDIte] at hl
        have hgt : 31 < i := by
          by_cases h : i ≤ 31
          · exfalso; exact hmem ⟨by simp [rng]; omega, by simp [rng]⟩
          · omega
        obtain ⟨_, rfl⟩ := pure_ok_iff.mp hl
        exact ⟨RegsOnly.refl _, fun j hj1 hj2 => by omega, fun _ _ _ => rfl, fun _ _ => rfl⟩
  have hres := go (rng.stop - rng.start + 1).toNat rng.start (by simp) rfl s s' (by dsimp [rng]; omega)
    (by simpa [rng, f, ForIn.forIn, ForIn'.forIn', _root_.IntRange.forIn', bind_assoc, pure_bind] using hrun)
  exact ⟨hres.1, hres.2.1, hres.2.2.2⟩

/-! ### 3. `ext_reset_cheri` Theorems -/

/-- Postcondition established by `ext_reset_cheri ()`. -/
structure ExtResetCheriPost (s s' : State) : Prop where
  regsOnly : RegsOnly s' s
  stateWF : StateWellFormed s'
  pccUnsealed : PccUnsealed s'
  pccRoot : s'.regs.get? .PCC = some root_cap
  nextPccRoot : s'.regs.get? .nextPCC = some root_cap
  ddcRoot : s'.regs.get? .ddc = some root_cap
  mepcRoot : s'.regs.get? .mepc_y = some root_cap
  sepcRoot : s'.regs.get? .sepc_y = some root_cap
  mtvecRoot : ∃ a, s.regs.get? .mtvec = some a ∧
    s'.regs.get? .mtvec_y = some { root_cap with address := a }
  stvecRoot : ∃ a, s.regs.get? .stvec = some a ∧
    s'.regs.get? .stvec_y = some { root_cap with address := a }
  sscratchUntagged : ∃ old a, s.regs.get? .sscratch_y = some old ∧
    s.regs.get? .sscratch = some a ∧
    s'.regs.get? .sscratch_y = some { old with tag := false, address := a }
  mscratchUntagged : ∃ old a, s.regs.get? .mscratch_y = some old ∧
    s.regs.get? .mscratch = some a ∧
    s'.regs.get? .mscratch_y = some { old with tag := false, address := a }
  mtidcUntagged : ∃ old, s.regs.get? .mtidc = some old ∧
    s'.regs.get? .mtidc = some { old with tag := false }
  stidcUntagged : ∃ old, s.regs.get? .stidc = some old ∧
    s'.regs.get? .stidc = some { old with tag := false }
  utidcUntagged : ∃ old, s.regs.get? .utidc = some old ∧
    s'.regs.get? .utidc = some { old with tag := false }
  gprsNull : ∀ i, 1 ≤ i → i ≤ 31 → gprCap i s' = some null_cap
  otherRegsEq : ∀ r, isCapReg r = false → s'.regs.get? r = s.regs.get? r

/-- **Main Theorem 1**: `ext_reset_cheri ()` establishes `StateWellFormed`,
    `PccUnsealed`, exact root capability CSRs, untagged scratch/TID CSRs,
    `null_cap` in all 31 GPRs, and leaves `mem`, `tags`, and all non-capability
    registers untouched. -/
theorem ext_reset_cheri_establishes_wf (s s' : State)
    (hrun : (ext_reset_cheri ()).run s = .ok () s') :
    ExtResetCheriPost s s' := by
  unfold ext_reset_cheri at hrun
  sail_step hrun => _, s1, h1; obtain rfl := writeReg_ok_setReg h1
  sail_step hrun => _, s2, h2; obtain rfl := writeReg_ok_setReg h2
  sail_step hrun => _, s3, h3; obtain rfl := writeReg_ok_setReg h3
  sail_step hrun => a_stvec, sa1, hsa1; obtain ⟨hg_stvec, h_sa1⟩ := readReg_ok_elim hsa1; subst sa1
  sail_step hrun => _, s4, h4; obtain rfl := writeReg_ok_setReg h4
  sail_step hrun => old_sscr, sa2, hsa2; obtain ⟨hg_sscr, h_sa2⟩ := readReg_ok_elim hsa2; subst sa2
  sail_step hrun => a_sscr, sa3, hsa3; obtain ⟨hg_ascr, h_sa3⟩ := readReg_ok_elim hsa3; subst sa3
  sail_step hrun => _, s5, h5; obtain rfl := writeReg_ok_setReg h5
  sail_step hrun => _, s6, h6; obtain rfl := writeReg_ok_setReg h6
  sail_step hrun => old_mtidc, sa4, hsa4; obtain ⟨hg_mtidc, h_sa4⟩ := readReg_ok_elim hsa4; subst sa4
  sail_step hrun => _, s7, h7; obtain rfl := writeReg_ok_setReg h7
  sail_step hrun => old_stidc, sa5, hsa5; obtain ⟨hg_stidc, h_sa5⟩ := readReg_ok_elim hsa5; subst sa5
  sail_step hrun => _, s8, h8; obtain rfl := writeReg_ok_setReg h8
  sail_step hrun => old_utidc, sa6, hsa6; obtain ⟨hg_utidc, h_sa6⟩ := readReg_ok_elim hsa6; subst sa6
  sail_step hrun => _, s9, h9; obtain rfl := writeReg_ok_setReg h9
  sail_step hrun => a_mtvec, sa7, hsa7; obtain ⟨hg_mtvec, h_sa7⟩ := readReg_ok_elim hsa7; subst sa7
  sail_step hrun => _, s10, h10; obtain rfl := writeReg_ok_setReg h10
  sail_step hrun => old_mscr, sa8, hsa8; obtain ⟨hg_mscr, h_sa8⟩ := readReg_ok_elim hsa8; subst sa8
  sail_step hrun => a_mscr, sa9, hsa9; obtain ⟨hg_amscr, h_sa9⟩ := readReg_ok_elim hsa9; subst sa9
  sail_step hrun => _, s11, h11; obtain rfl := writeReg_ok_setReg h11
  sail_step hrun => _, s12, h12; obtain rfl := writeReg_ok_setReg h12
  obtain ⟨hro, hgprs, hkeep⟩ := wX_full_loop_spec null_cap _ s' (by decide)
    (by simpa [bind_assoc, pure_bind] using hrun)
  have ha_stvec : s.regs.get? .stvec = some a_stvec := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_stvec
    exact hg_stvec
  have h_old_sscr : s.regs.get? .sscratch_y = some old_sscr := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_sscr
    exact hg_sscr
  have ha_sscr : s.regs.get? .sscratch = some a_sscr := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_ascr
    exact hg_ascr
  have h_old_mtidc : s.regs.get? .mtidc = some old_mtidc := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_mtidc
    exact hg_mtidc
  have h_old_stidc : s.regs.get? .stidc = some old_stidc := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_stidc
    exact hg_stidc
  have h_old_utidc : s.regs.get? .utidc = some old_utidc := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_utidc
    exact hg_utidc
  have ha_mtvec : s.regs.get? .mtvec = some a_mtvec := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_mtvec
    exact hg_mtvec
  have h_old_mscr : s.regs.get? .mscratch_y = some old_mscr := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_mscr
    exact hg_mscr
  have ha_mscr : s.regs.get? .mscratch = some a_mscr := by
    repeat' rw [setReg_get?_ne_b _ _ rfl] at hg_amscr
    exact hg_amscr
  have hpcc : s'.regs.get? .PCC = some root_cap := by
    rw [hkeep .PCC rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hnpcc : s'.regs.get? .nextPCC = some root_cap := by
    rw [hkeep .nextPCC rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hddc : s'.regs.get? .ddc = some root_cap := by
    rw [hkeep .ddc rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hmepc : s'.regs.get? .mepc_y = some root_cap := by
    rw [hkeep .mepc_y rfl]; exact setReg_get?_eq _ _ _
  have hsepc : s'.regs.get? .sepc_y = some root_cap := by
    rw [hkeep .sepc_y rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hmtvec : s'.regs.get? .mtvec_y = some { root_cap with address := a_mtvec } := by
    rw [hkeep .mtvec_y rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hstvec : s'.regs.get? .stvec_y = some { root_cap with address := a_stvec } := by
    rw [hkeep .stvec_y rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hsscr : s'.regs.get? .sscratch_y = some { old_sscr with tag := false, address := a_sscr } := by
    rw [hkeep .sscratch_y rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hmscr : s'.regs.get? .mscratch_y = some { old_mscr with tag := false, address := a_mscr } := by
    rw [hkeep .mscratch_y rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hmtidc : s'.regs.get? .mtidc = some { old_mtidc with tag := false } := by
    rw [hkeep .mtidc rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hstidc : s'.regs.get? .stidc = some { old_stidc with tag := false } := by
    rw [hkeep .stidc rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hutidc : s'.regs.get? .utidc = some { old_utidc with tag := false } := by
    rw [hkeep .utidc rfl]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  have hother : ∀ r, isCapReg r = false → s'.regs.get? r = s.regs.get? r := by
    intro r hr
    rw [hkeep r (gprIdx_eq_zero_of_not_capReg hr)]
    have hne : ∀ c : Register, isCapReg c = true → r ≠ c := fun c hc heq => by
      subst heq; simp [hc] at hr
    repeat' rw [setReg_get?_ne _ _ (hne _ rfl)]
  have hwf : StateWellFormed s' := regPredInv_of_cap_regs
    (fun c h => by rw [hpcc] at h; cases h; exact capWellFormed_root_cap)
    (fun c h => by rw [hnpcc] at h; cases h; exact capWellFormed_root_cap)
    (fun c h => by rw [hddc] at h; cases h; exact capWellFormed_root_cap)
    (fun c h => by rw [hmepc] at h; cases h; exact capWellFormed_root_cap)
    (fun c h => by rw [hsepc] at h; cases h; exact capWellFormed_root_cap)
    (fun c h => by rw [hmtvec] at h; cases h; exact capWellFormed_root_cap_with_addr a_mtvec)
    (fun c h => by rw [hstvec] at h; cases h; exact capWellFormed_root_cap_with_addr a_stvec)
    (fun c h => by rw [hmscr] at h; cases h; exact capWellFormed_untagged _)
    (fun c h => by rw [hsscr] at h; cases h; exact capWellFormed_untagged _)
    (fun c h => by rw [hmtidc] at h; cases h; exact capWellFormed_untagged _)
    (fun c h => by rw [hstidc] at h; cases h; exact capWellFormed_untagged _)
    (fun c h => by rw [hutidc] at h; cases h; exact capWellFormed_untagged _)
    (fun i h1 h31 c h => by rw [hgprs i h1 h31] at h; cases h; exact capWellFormed_null_cap)
  refine ⟨hro, hwf, ?_, hpcc, hnpcc, hddc, hmepc, hsepc,
          ⟨a_mtvec, ha_mtvec, hmtvec⟩, ⟨a_stvec, ha_stvec, hstvec⟩,
          ⟨old_sscr, a_sscr, h_old_sscr, ha_sscr, hsscr⟩,
          ⟨old_mscr, a_mscr, h_old_mscr, ha_mscr, hmscr⟩,
          ⟨old_mtidc, h_old_mtidc, hmtidc⟩,
          ⟨old_stidc, h_old_stidc, hstidc⟩,
          ⟨old_utidc, h_old_utidc, hutidc⟩,
          hgprs, hother⟩
  intro c hget; rw [hpcc] at hget; cases hget; intro _; rfl

/-- **Main Theorem 2**: `ext_reset_cheri ()` establishes `StateCanonical` whenever
    the five tag-cleared CSRs (`sscratch_y`, `mscratch_y`, `mtidc`, `stidc`, `utidc`)
    were already `CapCanonical`. -/
theorem ext_reset_cheri_preserves_canonical {s s' : State}
    (hpost : ExtResetCheriPost s s')
    (h_sscr : ∀ c, s.regs.get? .sscratch_y = some c → CapCanonical c)
    (h_mscr : ∀ c, s.regs.get? .mscratch_y = some c → CapCanonical c)
    (h_mtidc : ∀ c, s.regs.get? .mtidc = some c → CapCanonical c)
    (h_stidc : ∀ c, s.regs.get? .stidc = some c → CapCanonical c)
    (h_utidc : ∀ c, s.regs.get? .utidc = some c → CapCanonical c) :
    StateCanonical s' :=
  regPredInv_of_cap_regs
    (fun c h => by rw [hpost.pccRoot] at h; cases h; exact capCanonical_root_cap)
    (fun c h => by rw [hpost.nextPccRoot] at h; cases h; exact capCanonical_root_cap)
    (fun c h => by rw [hpost.ddcRoot] at h; cases h; exact capCanonical_root_cap)
    (fun c h => by rw [hpost.mepcRoot] at h; cases h; exact capCanonical_root_cap)
    (fun c h => by rw [hpost.sepcRoot] at h; cases h; exact capCanonical_root_cap)
    (fun c h => by obtain ⟨a, _, ha⟩ := hpost.mtvecRoot; rw [ha] at h; cases h; exact capCanonical_root_cap_with_addr a)
    (fun c h => by obtain ⟨a, _, ha⟩ := hpost.stvecRoot; rw [ha] at h; cases h; exact capCanonical_root_cap_with_addr a)
    (fun c h => by obtain ⟨old, _, hold, _, ha⟩ := hpost.mscratchUntagged; rw [ha] at h; cases h; exact h_mscr old hold)
    (fun c h => by obtain ⟨old, _, hold, _, ha⟩ := hpost.sscratchUntagged; rw [ha] at h; cases h; exact h_sscr old hold)
    (fun c h => by obtain ⟨old, hold, ha⟩ := hpost.mtidcUntagged; rw [ha] at h; cases h; exact h_mtidc old hold)
    (fun c h => by obtain ⟨old, hold, ha⟩ := hpost.stidcUntagged; rw [ha] at h; cases h; exact h_stidc old hold)
    (fun c h => by obtain ⟨old, hold, ha⟩ := hpost.utidcUntagged; rw [ha] at h; cases h; exact h_utidc old hold)
    (fun i h1 h31 c h => by rw [hpost.gprsNull i h1 h31] at h; cases h; exact capCanonical_null_cap)

/-- After `ext_reset_cheri ()`, every stored capability register is bounded by
    `root_cap` (in `derivableFrom (fun c => c = root_cap)`). -/
theorem ext_reset_cheri_regs_bounded_by_root {s s' : State}
    (hpost : ExtResetCheriPost s s') :
    let Auth := derivableFrom (fun c => c = root_cap)
    RegPredInv (RegCapProp Auth.holds Auth.holds) s' := by
  intro Auth
  have hroot : Auth.holds root_cap := Or.inr ⟨root_cap, rfl, capLeq_root_cap_with_addr 0#64⟩
  have hroot_addr : ∀ a, Auth.holds { root_cap with address := a } :=
    fun a => Or.inr ⟨root_cap, rfl, capLeq_root_cap_with_addr a⟩
  have hnull : Auth.holds null_cap := Or.inl rfl
  exact regPredInv_of_cap_regs
    (fun c h => by rw [hpost.pccRoot] at h; cases h; exact hroot)
    (fun c h => by rw [hpost.nextPccRoot] at h; cases h; exact hroot)
    (fun c h => by rw [hpost.ddcRoot] at h; cases h; exact hroot)
    (fun c h => by rw [hpost.mepcRoot] at h; cases h; exact hroot)
    (fun c h => by rw [hpost.sepcRoot] at h; cases h; exact hroot)
    (fun c h => by obtain ⟨a, _, ha⟩ := hpost.mtvecRoot; rw [ha] at h; cases h; exact hroot_addr a)
    (fun c h => by obtain ⟨a, _, ha⟩ := hpost.stvecRoot; rw [ha] at h; cases h; exact hroot_addr a)
    (fun c h => by obtain ⟨_, _, _, _, ha⟩ := hpost.mscratchUntagged; rw [ha] at h; cases h; exact Or.inl rfl)
    (fun c h => by obtain ⟨_, _, _, _, ha⟩ := hpost.sscratchUntagged; rw [ha] at h; cases h; exact Or.inl rfl)
    (fun c h => by obtain ⟨_, _, ha⟩ := hpost.mtidcUntagged; rw [ha] at h; cases h; exact Or.inl rfl)
    (fun c h => by obtain ⟨_, _, ha⟩ := hpost.stidcUntagged; rw [ha] at h; cases h; exact Or.inl rfl)
    (fun c h => by obtain ⟨_, _, ha⟩ := hpost.utidcUntagged; rw [ha] at h; cases h; exact Or.inl rfl)
    (fun i h1 h31 c h => by rw [hpost.gprsNull i h1 h31] at h; cases h; exact hnull)

/-- **Main Theorem 3**: After `ext_reset_cheri ()`, `ValidTvec s'` holds iff the
    pre-reset `mtvec` and `stvec` values had mode `0b00#2` or `0b01#2`. -/
theorem ext_reset_cheri_validTvec_iff {s s' : State}
    (hpost : ExtResetCheriPost s s') :
    ValidTvec s' ↔
      (∃ am ast, s.regs.get? .mtvec = some am ∧ s.regs.get? .stvec = some ast ∧
        (_get_Mtvec_Mode (Mk_Mtvec am) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec am) = 0b01#2) ∧
        (_get_Mtvec_Mode (Mk_Mtvec ast) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec ast) = 0b01#2)) := by
  obtain ⟨am, ham, hm⟩ := hpost.mtvecRoot
  obtain ⟨ast, hast, hst⟩ := hpost.stvecRoot
  constructor
  · intro hv
    exact ⟨am, ast, ham, hast,
      (validTvecCap_root_cap_with_addr_iff am).mp (hv.mtvec _ hm),
      (validTvecCap_root_cap_with_addr_iff ast).mp (hv.stvec _ hst)⟩
  · rintro ⟨am', ast', ham', hast', hm_ok, hst_ok⟩
    rw [ham] at ham'; cases ham'
    rw [hast] at hast'; cases hast'
    exact ⟨fun v hv => by rw [hm] at hv; cases hv; exact (validTvecCap_root_cap_with_addr_iff am).mpr hm_ok,
           fun v hv => by rw [hst] at hv; cases hv; exact (validTvecCap_root_cap_with_addr_iff ast).mpr hst_ok⟩

/-- **Main Theorem 4**: After `ext_reset_cheri ()`, `PcPccCoupled s'` holds iff
    `PC = 0#64` (since `PCC` is reset to `root_cap`, whose address is `0#64`). -/
theorem ext_reset_cheri_coupled_iff {s s' : State}
    (hpost : ExtResetCheriPost s s') :
    PcPccCoupled s' ↔ (∀ pc, s.regs.get? .PC = some pc → pc = 0#64) := by
  have hpc_eq : s'.regs.get? .PC = s.regs.get? .PC := hpost.otherRegsEq .PC rfl
  constructor
  · intro hc pc hpc; exact (hc pc root_cap (hpc_eq ▸ hpc) hpost.pccRoot).symm
  · intro h0 pc pcc hpc hpcc
    rw [hpost.pccRoot] at hpcc; cases hpcc
    rw [h0 pc (hpc_eq.symm ▸ hpc)]; rfl

/-- **Main Theorem 5**: Immediately after `ext_reset_cheri ()`, all six
    architectural capability CSRs satisfy `is_root`, so `ext_allow_disable_Y ()`
    returns `true`. -/
theorem ext_reset_cheri_allow_disable_Y {s s' : State}
    (hpost : ExtResetCheriPost s s') :
    (ext_allow_disable_Y ()).run s' = .ok true s' := by
  have hroot0 : (is_root root_cap).run s' = .ok true s' := is_root_root_cap_with_addr 0#64 s'
  obtain ⟨am, _, hm⟩ := hpost.mtvecRoot
  obtain ⟨ast, _, hst⟩ := hpost.stvecRoot
  unfold ext_allow_disable_Y
  rw [esm_bind_ok (readReg_eval hpost.pccRoot), andM_run_true hroot0]
  rw [esm_bind_ok (readReg_eval hpost.ddcRoot), andM_run_true hroot0]
  rw [esm_bind_ok (readReg_eval hpost.mepcRoot), andM_run_true hroot0]
  rw [esm_bind_ok (readReg_eval hm), andM_run_true (is_root_root_cap_with_addr am s')]
  rw [esm_bind_ok (readReg_eval hpost.sepcRoot), andM_run_true hroot0]
  rw [esm_bind_ok (readReg_eval hst)]
  exact is_root_root_cap_with_addr ast s'


end CheriProofs
