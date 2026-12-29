/-
  CheriProofs.ResetBaseCase
  =========================
  Formal proofs of the CHERI-Alliance Sail RISC-V (RV64D) architectural reset
  and cold-boot base case, closing the induction base case for
  `StepAndDecode.try_step_trace_full_wf` and
  `StepAndDecode.try_step_trace_monotonicity`.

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
  6. `reset_establishes_wf`: lifts all of the above through full `reset ()`
     (including `reset_sys`, `reset_vmem`, `ext_reset_misa`, and `ext_reset`,
     covering both `get_config_rvfi () = false` and `true`).
  7. `cold_boot_establishes_invariants`: from any state `s0`, any `.ok () s_boot`
     execution of `sail_model_init () >>= fun _ => init_model ""` establishes
     `StateWellFormed`, `StateCanonical`, `ValidTvec`, `PcPccCoupled`,
     `PccUnsealed`, `debug_mode_active = false`, `true_cur_privilege = Machine`,
     `hart_state = HART_ACTIVE ()`, `ext_allow_disable_Y = true`,
     `FullWellFormed` (when `RamCapsWellFormed s0`), and
     `FullCapStateInv (derivableFrom (fun c => c = root_cap))` (when RAM is
     bounded by `root_cap`).
  8. `try_step_trace_full_wf_from_cold_boot` and
     `try_step_trace_monotonicity_from_cold_boot`: end-to-end closed-loop
     theorems composing cold boot directly with `try_step_trace_*`.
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

/-! ### 4. Full `ext_reset`, `reset`, and Cold-Boot Lifting -/

/-- `ext_reset ()` preserves `StateWellFormed`, `PccUnsealed`, root-bounded
    registers, `StateCanonical`, `ValidTvec`, `PcPccCoupled`, and
    `ext_allow_disable_Y = true` (covering both `get_config_rvfi () = false`
    and `true`). -/
theorem ext_reset_establishes_invariants (s s' : State)
    (hrun : (ext_reset ()).run s = .ok () s') :
    RegsOnly s' s ∧
    StateWellFormed s' ∧ PccUnsealed s' ∧
    RegPredInv (RegCapProp (derivableFrom (fun c => c = root_cap)).holds
                           (derivableFrom (fun c => c = root_cap)).holds) s' ∧
    (ext_allow_disable_Y ()).run s' = .ok true s' ∧
    (∀ r, isCapReg r = false → r ≠ .menvcfg → r ≠ .senvcfg → s'.regs.get? r = s.regs.get? r) ∧
    ((∀ c, s.regs.get? .sscratch_y = some c → CapCanonical c) →
     (∀ c, s.regs.get? .mscratch_y = some c → CapCanonical c) →
     (∀ c, s.regs.get? .mtidc = some c → CapCanonical c) →
     (∀ c, s.regs.get? .stidc = some c → CapCanonical c) →
     (∀ c, s.regs.get? .utidc = some c → CapCanonical c) →
     StateCanonical s') ∧
    (ValidTvec s' ↔
      (∃ am ast, s.regs.get? .mtvec = some am ∧ s.regs.get? .stvec = some ast ∧
        (_get_Mtvec_Mode (Mk_Mtvec am) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec am) = 0b01#2) ∧
        (_get_Mtvec_Mode (Mk_Mtvec ast) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec ast) = 0b01#2))) ∧
    (PcPccCoupled s' ↔ (∀ pc, s.regs.get? .PC = some pc → pc = 0#64)) := by
  unfold ext_reset at hrun
  sail_step hrun => _, s1, h1
  have hp := ext_reset_cheri_establishes_wf s s1 h1
  cases hrvfi : get_config_rvfi () with
  | false =>
    simp only [hrvfi, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
    exact ⟨hp.regsOnly, hp.stateWF, hp.pccUnsealed,
      ext_reset_cheri_regs_bounded_by_root hp,
      ext_reset_cheri_allow_disable_Y hp,
      fun r hnc _ _ => hp.otherRegsEq r hnc,
      ext_reset_cheri_preserves_canonical hp,
      ext_reset_cheri_validTvec_iff hp,
      ext_reset_cheri_coupled_iff hp⟩
  | true =>
    simp only [hrvfi, ↓reduceIte] at hrun
    unfold ext_rvfi_reset at hrun
    sail_step hrun => _, sa1, ha1; obtain ⟨_, h_sa1⟩ := readReg_ok_elim ha1; subst sa1
    sail_step hrun => _, sb1, hb1; obtain rfl := writeReg_ok_elim hb1
    sail_step hrun => _, sa2, ha2; obtain ⟨_, h_sa2⟩ := readReg_ok_elim ha2; subst sa2
    sail_step hrun => _, sb2, hb2; obtain rfl := writeReg_ok_elim hb2
    obtain ⟨hro, hgprs, hkeep⟩ := wX_full_loop_spec root_cap _ s' (by decide)
      (by simpa [bind_assoc, pure_bind] using hrun)
    have hnot_cfg : ∀ r, r ≠ .menvcfg → r ≠ .senvcfg → gprIdx r = 0 →
        s'.regs.get? r = s1.regs.get? r := by
      intro r hmne hsne hng
      rw [hkeep r hng, get?_insert_ne _ _ hsne, get?_insert_ne _ _ hmne]
    have hpcc_eq := hnot_cfg .PCC (by decide) (by decide) rfl
    have hnpcc_eq := hnot_cfg .nextPCC (by decide) (by decide) rfl
    have hddc_eq := hnot_cfg .ddc (by decide) (by decide) rfl
    have hmepc_eq := hnot_cfg .mepc_y (by decide) (by decide) rfl
    have hsepc_eq := hnot_cfg .sepc_y (by decide) (by decide) rfl
    have hmtvec_eq := hnot_cfg .mtvec_y (by decide) (by decide) rfl
    have hstvec_eq := hnot_cfg .stvec_y (by decide) (by decide) rfl
    have hmscr_eq := hnot_cfg .mscratch_y (by decide) (by decide) rfl
    have hsscr_eq := hnot_cfg .sscratch_y (by decide) (by decide) rfl
    have hmtidc_eq := hnot_cfg .mtidc (by decide) (by decide) rfl
    have hstidc_eq := hnot_cfg .stidc (by decide) (by decide) rfl
    have hutidc_eq := hnot_cfg .utidc (by decide) (by decide) rfl
    have hpc_eq := hnot_cfg .PC (by decide) (by decide) rfl
    have hcap_lift : ∀ (P : Capability → Prop), P root_cap →
        RegPredInv (RegCapProp P P) s1 → RegPredInv (RegCapProp P P) s' :=
      fun _ hPr hP1 => regPredInv_of_cap_regs
        (fun c h => hP1 .PCC c (hpcc_eq ▸ h))
        (fun c h => hP1 .nextPCC c (hnpcc_eq ▸ h))
        (fun c h => hP1 .ddc c (hddc_eq ▸ h))
        (fun c h => hP1 .mepc_y c (hmepc_eq ▸ h))
        (fun c h => hP1 .sepc_y c (hsepc_eq ▸ h))
        (fun c h => hP1 .mtvec_y c (hmtvec_eq ▸ h))
        (fun c h => hP1 .stvec_y c (hstvec_eq ▸ h))
        (fun c h => hP1 .mscratch_y c (hmscr_eq ▸ h))
        (fun c h => hP1 .sscratch_y c (hsscr_eq ▸ h))
        (fun c h => hP1 .mtidc c (hmtidc_eq ▸ h))
        (fun c h => hP1 .stidc c (hstidc_eq ▸ h))
        (fun c h => hP1 .utidc c (hutidc_eq ▸ h))
        (fun i h1i h31i c h => by rw [hgprs i h1i h31i] at h; cases h; exact hPr)
    have hroot_auth : (derivableFrom (fun c => c = root_cap)).holds root_cap :=
      Or.inr ⟨root_cap, rfl, capLeq_root_cap_with_addr 0#64⟩
    refine ⟨hro.trans hp.regsOnly,
      hcap_lift capWellFormed capWellFormed_root_cap hp.stateWF,
      fun c hget => hp.pccUnsealed c (hpcc_eq ▸ hget),
      hcap_lift _ hroot_auth (ext_reset_cheri_regs_bounded_by_root hp),
      ?_, ?_, ?_, ?_, ?_⟩
    · have hroot0 : (is_root root_cap).run s' = .ok true s' := is_root_root_cap_with_addr 0#64 s'
      obtain ⟨am, _, hmt⟩ := hp.mtvecRoot
      obtain ⟨ast, _, hst⟩ := hp.stvecRoot
      unfold ext_allow_disable_Y
      rw [esm_bind_ok (readReg_eval (hpcc_eq ▸ hp.pccRoot)), andM_run_true hroot0]
      rw [esm_bind_ok (readReg_eval (hddc_eq ▸ hp.ddcRoot)), andM_run_true hroot0]
      rw [esm_bind_ok (readReg_eval (hmepc_eq ▸ hp.mepcRoot)), andM_run_true hroot0]
      rw [esm_bind_ok (readReg_eval (hmtvec_eq ▸ hmt)), andM_run_true (is_root_root_cap_with_addr am s')]
      rw [esm_bind_ok (readReg_eval (hsepc_eq ▸ hp.sepcRoot)), andM_run_true hroot0]
      rw [esm_bind_ok (readReg_eval (hstvec_eq ▸ hst))]
      exact is_root_root_cap_with_addr ast s'
    · intro r hnc hmne hsne
      rw [hnot_cfg r hmne hsne (gprIdx_eq_zero_of_not_capReg hnc)]
      exact hp.otherRegsEq r hnc
    · intro h1 h2 h3 h4 h5
      exact hcap_lift CapCanonical capCanonical_root_cap
        (ext_reset_cheri_preserves_canonical hp h1 h2 h3 h4 h5)
    · exact Iff.trans
        ⟨fun h => ⟨fun v hv => h.mtvec v (hmtvec_eq ▸ hv), fun v hv => h.stvec v (hstvec_eq ▸ hv)⟩,
         fun h => ⟨fun v hv => h.mtvec v (hmtvec_eq.symm ▸ hv), fun v hv => h.stvec v (hstvec_eq.symm ▸ hv)⟩⟩
        (ext_reset_cheri_validTvec_iff hp)
    · exact Iff.trans
        ⟨fun h pc pcc h1 h2 => h pc pcc (hpc_eq ▸ h1) (hpcc_eq ▸ h2),
         fun h pc pcc h1 h2 => h pc pcc (hpc_eq.symm ▸ h1) (hpcc_eq.symm ▸ h2)⟩
        (ext_reset_cheri_coupled_iff hp)

private theorem reset_pmp_preserves (s s' : State)
    (hrun : (reset_pmp ()).run s = .ok () s') :
    RegsOnly s' s ∧ ∀ r, r ≠ .pmpcfg_n → s'.regs.get? r = s.regs.get? r := by
  unfold reset_pmp at hrun
  dsimp only at hrun
  sail_step hrun => _, s_loop, hloop
  have hpure : s' = s_loop := (pure_ok_iff.mp hrun).2.symm
  subst s'
  have hstep_pos : (1 : Int) ≠ 0 := by decide
  exact intRange_forIn'_rel
    (R := fun a b => RegsOnly b a ∧ ∀ r : Register, r ≠ .pmpcfg_n → b.regs.get? r = a.regs.get? r)
    (fun _ => ⟨RegsOnly.refl _, fun _ _ => rfl⟩)
    (fun h1 h2 => ⟨h2.1.trans h1.1, fun r hr => (h2.2 r hr).trans (h1.2 r hr)⟩)
    { start := 0, stop := 63, step := 1, step_pos := hstep_pos } () _
    (fun (i : Int) _ _ s0 _ s1 hb => by
      dsimp only at hb
      sail_step hb => _, sa1, ha1; obtain ⟨_, h_sa1⟩ := readReg_ok_elim ha1; subst sa1
      sail_step hb => _, sa2, ha2; obtain ⟨_, h_sa2⟩ := readReg_ok_elim ha2; subst sa2
      sail_step hb => _, s2, hw; obtain rfl := writeReg_ok_elim hw
      sail_step hb => _, s3, hp; have := (pure_ok_iff.mp hp).2.symm; subst s3
      have := (pure_ok_iff.mp hb).2.symm; subst s1
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr => get?_insert_ne _ _ hr⟩)
    hloop

private theorem reset_misa_preserves (s s' : State)
    (hrun : (reset_misa ()).run s = .ok () s') :
    RegsOnly s' s ∧ ∀ r, r ≠ .misa → s'.regs.get? r = s.regs.get? r := by
  unfold reset_misa at hrun
  sail_step hrun => _, sa1, ha1; obtain ⟨_, h_sa1⟩ := readReg_ok_elim ha1; subst sa1
  sail_step hrun => _, s1, h1; obtain rfl := writeReg_ok_setReg h1
  sail_step hrun => _, sa2, ha2; obtain ⟨_, h_sa2⟩ := readReg_ok_elim ha2; subst sa2
  sail_step hrun => _, s2, h2; obtain rfl := writeReg_ok_setReg h2
  sail_step hrun => _, sa3, ha3; obtain ⟨_, h_sa3⟩ := readReg_ok_elim ha3; subst sa3
  sail_step hrun => _, s3, h3; obtain rfl := writeReg_ok_setReg h3
  sail_step hrun => _, sa4, ha4; obtain ⟨_, h_sa4⟩ := readReg_ok_elim ha4; subst sa4
  sail_step hrun => _, s4, h4; obtain rfl := writeReg_ok_setReg h4
  sail_step hrun => _, sa5, ha5; obtain ⟨_, h_sa5⟩ := readReg_ok_elim ha5; subst sa5
  sail_step hrun => _, s5, h5; obtain rfl := writeReg_ok_setReg h5
  sail_step hrun => _, sa6, ha6; obtain ⟨_, h_sa6⟩ := readReg_ok_elim ha6; subst sa6
  sail_step hrun => _, s6, h6; obtain rfl := writeReg_ok_setReg h6
  sail_step hrun => _, sa7, ha7; obtain ⟨_, h_sa7⟩ := readReg_ok_elim ha7; subst sa7
  sail_step hrun => _, s7, h7; obtain rfl := writeReg_ok_setReg h7
  sail_step hrun => _, sa8, ha8; obtain ⟨_, h_sa8⟩ := readReg_ok_elim ha8; subst sa8
  sail_step hrun => _, s8, h8; obtain rfl := writeReg_ok_setReg h8
  sail_step hrun => _, sa9, ha9; obtain ⟨_, h_sa9⟩ := readReg_ok_elim ha9; subst sa9
  sail_step hrun => _, s9, h9; obtain rfl := writeReg_ok_setReg h9
  sail_step hrun => _, sa10, ha10; obtain ⟨_, h_sa10⟩ := readReg_ok_elim ha10; subst sa10
  sail_step hrun => _, s10, h10; obtain rfl := writeReg_ok_setReg h10
  sail_step hrun => _, s11, h11
  have hfz : ((hartSupports extension.Ext_F) && (hartSupports extension.Ext_Zfinx)) = false := by
    by_cases h : ((hartSupports extension.Ext_F) && (hartSupports extension.Ext_Zfinx)) = true
    · simp only [h, ↓reduceIte, internal_error, sail_assert, PreSail.sail_assert] at h11
      cases h11
    · exact Bool.eq_false_iff.mpr h
  simp only [hfz, Bool.false_eq_true, ↓reduceIte] at h11
  obtain ⟨_, rfl⟩ := pure_ok_iff.mp h11
  sail_step hrun => _, sa11, ha11; obtain ⟨_, h_sa11⟩ := readReg_ok_elim ha11; subst sa11
  sail_step hrun => _, s12, h12; obtain rfl := writeReg_ok_setReg h12
  sail_step hrun => _, sa12, ha12; obtain ⟨_, h_sa12⟩ := readReg_ok_elim ha12; subst sa12
  sail_step hrun => _, s13, h13; obtain rfl := writeReg_ok_setReg h13
  sail_step hrun => _, sa13, ha13; obtain ⟨_, h_sa13⟩ := readReg_ok_elim ha13; subst sa13
  simp [csr_name_write_callback] at hrun; obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
  exact ⟨RegsOnly.refl _, fun r hr => by repeat' rw [setReg_get?_ne _ _ hr]⟩

private theorem reset_sys_preserves (htag : TagRamContract) (hplat : PlatformExterns)
    (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
      s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
    (s s' : State) (hrun : (reset_sys ()).run s = .ok () s') :
    s'.mem = s.mem ∧
    (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s) ∧
    s'.regs.get? .true_cur_privilege = some Privilege.Machine ∧
    CapRegsEq s' s ∧
    s'.regs.get? .PC = s.regs.get? .PC ∧
    s'.regs.get? .mtvec = s.regs.get? .mtvec ∧
    s'.regs.get? .stvec = s.regs.get? .stvec ∧
    s'.regs.get? .debug_mode_active = s.regs.get? .debug_mode_active ∧
    s'.regs.get? .hart_state = s.regs.get? .hart_state := by
  unfold reset_sys set_cur_privilege at hrun
  sail_step hrun => _, s1, h1; obtain rfl := writeReg_ok_setReg h1
  sail_step hrun => _, sa1, ha1; obtain ⟨_, h_sa1⟩ := readReg_ok_elim ha1; subst sa1
  sail_step hrun => _, s2, h2; obtain rfl := writeReg_ok_setReg h2
  sail_step hrun => _, sa2, ha2; obtain ⟨_, h_sa2⟩ := readReg_ok_elim ha2; subst sa2
  sail_step hrun => _, s3, h3; obtain rfl := writeReg_ok_setReg h3
  sail_step hrun => _, sa3, ha3; obtain ⟨_, h_sa3⟩ := readReg_ok_elim ha3; subst sa3
  sail_step hrun => _, s4, h4
  simp [long_csr_write_callback] at h4; obtain ⟨_, rfl⟩ := pure_ok_iff.mp h4
  sail_step hrun => _, s5, h5
  obtain ⟨hro5, hreg5⟩ := reset_misa_preserves _ s5 h5
  sail_step hrun => _, s6, h6
  obtain ⟨hcap6, hpc6, hmode6, _, hmem6, htags6⟩ := hplat.cancel_reservation_capState _ _ _ h6
  obtain ⟨hmtvec6, hstvec6⟩ := htvec _ _ h6
  sail_step hrun => _, s7, h7; obtain rfl := writeReg_ok_setReg h7
  sail_step hrun => _, sa4, ha4; obtain ⟨_, h_sa4⟩ := readReg_ok_elim ha4; subst sa4
  sail_step hrun => _, s8, h8
  simp [csr_name_write_callback] at h8; obtain ⟨_, rfl⟩ := pure_ok_iff.mp h8
  sail_step hrun => _, s9, h9
  obtain ⟨hro9, hreg9⟩ := reset_pmp_preserves _ s9 h9
  sail_step hrun => _, sa5, ha5; obtain ⟨_, h_sa5⟩ := readReg_ok_elim ha5; subst sa5
  sail_step hrun => _, s10, h10; obtain rfl := writeReg_ok_setReg h10
  sail_step hrun => _, sa6, ha6; obtain ⟨_, h_sa6⟩ := readReg_ok_elim ha6; subst sa6
  sail_step hrun => _, s11, h11; obtain rfl := writeReg_ok_setReg h11
  sail_step hrun => _, s12, h12; obtain rfl := writeReg_ok_setReg h12
  sail_step hrun => _, s13, h13; obtain rfl := writeReg_ok_setReg h13
  sail_step hrun => _, sa7, ha7; obtain ⟨_, h_sa7⟩ := readReg_ok_elim ha7; subst sa7
  sail_step hrun => _, s14, h14; obtain rfl := writeReg_ok_setReg h14
  sail_step hrun => _, sa8, ha8; obtain ⟨_, h_sa8⟩ := readReg_ok_elim ha8; subst sa8
  sail_step hrun => _, s15, h15; obtain rfl := writeReg_ok_setReg h15
  sail_step hrun => _, sa9, ha9; obtain ⟨_, h_sa9⟩ := readReg_ok_elim ha9; subst sa9
  sail_step hrun => _, s16, h16; obtain rfl := writeReg_ok_setReg h16
  sail_step hrun => _, sa10, ha10; obtain ⟨_, h_sa10⟩ := readReg_ok_elim ha10; subst sa10
  sail_step hrun => _, s17, h17; obtain rfl := writeReg_ok_setReg h17
  sail_step hrun => _, sa11, ha11; obtain ⟨_, h_sa11⟩ := readReg_ok_elim ha11; subst sa11
  sail_step hrun => _, s18, h18; obtain rfl := writeReg_ok_setReg h18
  sail_step hrun => _, sa12, ha12; obtain ⟨_, h_sa12⟩ := readReg_ok_elim ha12; subst sa12
  sail_step hrun => _, s19, h19; obtain rfl := writeReg_ok_setReg h19
  sail_step hrun => _, sa13, ha13; obtain ⟨_, h_sa13⟩ := readReg_ok_elim ha13; subst sa13
  sail_step hrun => _, s20, h20; obtain rfl := writeReg_ok_setReg h20
  sail_step hrun => _, sa14, ha14; obtain ⟨_, h_sa14⟩ := readReg_ok_elim ha14; subst sa14
  obtain rfl := writeReg_ok_setReg hrun
  refine ⟨by simp only [setReg_mem, hro9.1, hmem6, hro5.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ta b
    refine Iff.trans ?_ (Iff.trans (hro9.read_tag_bool_iff htag ta b)
      (Iff.trans ?_ (Iff.trans (htags6 ta b)
        (Iff.trans (hro5.read_tag_bool_iff htag ta b) ?_))))
    all_goals
      apply RegsOnly.read_tag_bool_iff htag
      repeat' (first | exact RegsOnly.refl _ | exact setReg_regsOnly _ _ _ | refine (setReg_regsOnly _ _ _).trans ?_)
  · repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hreg9 .true_cur_privilege (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [← hmode6.privilegeEq, hreg5 .true_cur_privilege (by decide)]
    repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _
  · intro r hr
    have hne : ∀ c : Register, isCapReg c = false → r ≠ c := fun c hc e => by
      subst e; rw [hc] at hr; cases hr
    repeat' rw [setReg_get?_ne _ _ (hne _ rfl)]
    rw [hreg9 r (hne .pmpcfg_n rfl)]; rw [setReg_get?_ne _ _ (hne .mcause rfl)]
    rw [← hcap6 r hr, hreg5 r (hne .misa rfl)]
    repeat' rw [setReg_get?_ne _ _ (hne _ rfl)]
  · repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hreg9 .PC (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hpc6, hreg5 .PC (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
  · repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hreg9 .mtvec (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hmtvec6, hreg5 .mtvec (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
  · repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hreg9 .stvec (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hstvec6, hreg5 .stvec (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
  · repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hreg9 .debug_mode_active (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [← hmode6.debugModeEq, hreg5 .debug_mode_active (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
  · repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [hreg9 .hart_state (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]
    rw [← hmode6.hartStateEq, hreg5 .hart_state (by decide)]; repeat' rw [setReg_get?_ne_b _ _ rfl]

/-- **Main Theorem 6**: Full architectural `reset ()` establishes
    `StateWellFormed`, `PccUnsealed`, `true_cur_privilege = Machine`,
    `ext_allow_disable_Y = true`, `StateCanonical` (from canonical scratch/TID CSRs),
    `ValidTvec` (from valid `mtvec`/`stvec` modes), and `PcPccCoupled` (from `PC = 0`),
    while preserving `mem`, `read_tag_bool`, `debug_mode_active`, and `hart_state`. -/
theorem reset_establishes_wf (htag : TagRamContract) (hplat : PlatformExterns)
    (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
      s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
    (s s' : State) (hrun : (reset ()).run s = .ok () s') :
    s'.mem = s.mem ∧
    (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s) ∧
    StateWellFormed s' ∧ PccUnsealed s' ∧
    RegPredInv (RegCapProp (derivableFrom (fun c => c = root_cap)).holds
                           (derivableFrom (fun c => c = root_cap)).holds) s' ∧
    (ext_allow_disable_Y ()).run s' = .ok true s' ∧
    s'.regs.get? .true_cur_privilege = some Privilege.Machine ∧
    s'.regs.get? .debug_mode_active = s.regs.get? .debug_mode_active ∧
    s'.regs.get? .hart_state = s.regs.get? .hart_state ∧
    ((∀ c, s.regs.get? .sscratch_y = some c → CapCanonical c) →
     (∀ c, s.regs.get? .mscratch_y = some c → CapCanonical c) →
     (∀ c, s.regs.get? .mtidc = some c → CapCanonical c) →
     (∀ c, s.regs.get? .stidc = some c → CapCanonical c) →
     (∀ c, s.regs.get? .utidc = some c → CapCanonical c) →
     StateCanonical s') ∧
    (ValidTvec s' ↔
      (∃ am ast, s.regs.get? .mtvec = some am ∧ s.regs.get? .stvec = some ast ∧
        (_get_Mtvec_Mode (Mk_Mtvec am) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec am) = 0b01#2) ∧
        (_get_Mtvec_Mode (Mk_Mtvec ast) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec ast) = 0b01#2))) ∧
    (PcPccCoupled s' ↔ (∀ pc, s.regs.get? .PC = some pc → pc = 0#64)) := by
  unfold reset at hrun
  sail_step hrun => _, s1, h1
  obtain ⟨hm1, htags1, hpriv1, hcap1, hpc1, hmt1, hst1, hdbg1, hhart1⟩ :=
    reset_sys_preserves htag hplat htvec s s1 h1
  sail_step hrun => _, s2, h2
  unfold reset_vmem reset_TLB at h2; obtain rfl := writeReg_ok_elim h2
  obtain ⟨hro3, hwf3, hpu3, hbdd3, hdis3, hoth3, hcan3, htv3, hcpl3⟩ :=
    ext_reset_establishes_invariants _ s' hrun
  refine ⟨hro3.1.trans hm1,
    fun ta b => (hro3.read_tag_bool_iff htag ta b).trans
      ((show RegsOnly { s1 with regs := s1.regs.insert .tlb (vectorInit none) } s1 from ⟨rfl, rfl, rfl, rfl, rfl⟩).read_tag_bool_iff htag ta b |>.trans (htags1 ta b)),
    hwf3, hpu3, hbdd3, hdis3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hoth3 .true_cur_privilege rfl (by decide) (by decide), get?_insert_ne_b _ _ rfl]
    exact hpriv1
  · rw [hoth3 .debug_mode_active rfl (by decide) (by decide), get?_insert_ne_b _ _ rfl]
    exact hdbg1
  · rw [hoth3 .hart_state rfl (by decide) (by decide), get?_insert_ne_b _ _ rfl]
    exact hhart1
  · intro hsscr hmscr hmtidc hstidc hutidc
    exact hcan3
      (fun c hg => hsscr c (by rw [← hcap1 .sscratch_y rfl]; rw [get?_insert_ne_b _ _ rfl] at hg; exact hg))
      (fun c hg => hmscr c (by rw [← hcap1 .mscratch_y rfl]; rw [get?_insert_ne_b _ _ rfl] at hg; exact hg))
      (fun c hg => hmtidc c (by rw [← hcap1 .mtidc rfl]; rw [get?_insert_ne_b _ _ rfl] at hg; exact hg))
      (fun c hg => hstidc c (by rw [← hcap1 .stidc rfl]; rw [get?_insert_ne_b _ _ rfl] at hg; exact hg))
      (fun c hg => hutidc c (by rw [← hcap1 .utidc rfl]; rw [get?_insert_ne_b _ _ rfl] at hg; exact hg))
  · rw [htv3]
    simp only [get?_insert_ne _ _ (show Register.mtvec ≠ .tlb by decide),
               get?_insert_ne _ _ (show Register.stvec ≠ .tlb by decide), hmt1, hst1]
  · rw [hcpl3]
    simp only [get?_insert_ne _ _ (show Register.PC ≠ .tlb by decide), hpc1]

/-! ### 5. Cold-Boot Sequence (`sail_model_init` + `init_model`) & Trace Closure -/

private theorem init_pma_regions_preserves (s s' : State)
    (hrun : (init_pma_regions ()).run s = .ok () s') :
    RegsOnly s' s ∧ ∀ r, r ≠ .pma_regions → s'.regs.get? r = s.regs.get? r := by
  unfold init_pma_regions at hrun
  sail_step hrun => _, s1, h1; obtain rfl := writeReg_ok_elim h1
  dsimp only at hrun
  sail_step hrun => _, s_loop, hloop
  have hpure : s' = s_loop := (pure_ok_iff.mp hrun).2.symm
  subst s'
  have hstep_pos : (-1 : Int) ≠ 0 := by decide
  have hres := intRange_forIn'_rel
    (R := fun a b => RegsOnly b a ∧ ∀ r : Register, r ≠ .pma_regions → b.regs.get? r = a.regs.get? r)
    (fun _ => ⟨RegsOnly.refl _, fun _ _ => rfl⟩)
    (fun h1 h2 => ⟨h2.1.trans h1.1, fun r hr => (h2.2 r hr).trans (h1.2 r hr)⟩)
    { start := (plat_pma_count () : Int) - 1, stop := 0, step := -1, step_pos := hstep_pos } () _
    (fun (i : Int) _ _ s0 _ s2 hb => by
      dsimp only at hb
      sail_step hb => _, sa1, ha1
      have hsa1 : sa1 = s0 := by
        unfold sail_assert PreSail.sail_assert at ha1
        split at ha1
        · exact (pure_ok_iff.mp ha1).2.symm
        · cases ha1
      subst sa1
      sail_step hb => _, sa2, ha2; obtain ⟨_, h_sa2⟩ := readReg_ok_elim ha2; subst sa2
      sail_step hb => _, sa3, hw; obtain rfl := writeReg_ok_elim hw
      sail_step hb => _, s3, hp; have := (pure_ok_iff.mp hp).2.symm; subst s3
      have := (pure_ok_iff.mp hb).2.symm; subst s2
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr => get?_insert_ne _ _ hr⟩)
    hloop
  exact ⟨hres.1, fun r hr => (hres.2 r hr).trans (get?_insert_ne _ _ hr)⟩

private theorem init_platform_preserves (s s' : State)
    (hrun : (init_platform ()).run s = .ok () s') :
    RegsOnly s' s ∧
    ∀ r, r ∉ [Register.htif_tohost, .htif_done, .htif_exit_code,
              .htif_cmd_write, .htif_payload_writes, .pma_regions] →
      s'.regs.get? r = s.regs.get? r := by
  unfold init_platform at hrun
  sail_step hrun => _, s1, h1; obtain rfl := writeReg_ok_setReg h1
  sail_step hrun => _, s2, h2; obtain rfl := writeReg_ok_setReg h2
  sail_step hrun => _, s3, h3; obtain rfl := writeReg_ok_setReg h3
  sail_step hrun => _, s4, h4; obtain rfl := writeReg_ok_setReg h4
  sail_step hrun => _, s5, h5; obtain rfl := writeReg_ok_setReg h5
  obtain ⟨hro, hreg⟩ := init_pma_regions_preserves _ s' hrun
  refine ⟨hro, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [hreg r hr.2.2.2.2.2]
  repeat' rw [setReg_get?_ne _ _ (by first | exact hr.1 | exact hr.2.1 | exact hr.2.2.1 | exact hr.2.2.2.1 | exact hr.2.2.2.2.1)]

private theorem choose_state_eq (p : Sail.Primitive) :
    StateEq (PreSail.choose p : SailM p.reflect) := by
  intro st v st' h
  change EStateM.Result.ok _ st = EStateM.Result.ok v st' at h
  exact (EStateM.Result.ok.inj h).2.symm

private theorem undef_bv_stateEq (n : Nat) :
    StateEq (PreSail.undefined_bitvector n : SailM (BitVec n)) :=
  choose_state_eq (.bitvector n)

private theorem undef_bv64_eval (s : State) :
    (PreSail.undefined_bitvector 64 : SailM (BitVec 64)).run s = .ok 0#64 s := rfl

private theorem undef_bool_stateEq :
    StateEq (PreSail.undefined_bool () : SailM Bool) :=
  choose_state_eq .bool

private theorem undef_range_stateEq (l h : Int) :
    StateEq (PreSail.undefined_range l h : SailM Int) :=
  StateEq.bind (choose_state_eq .int) fun _ => StateEq.pure _

private theorem undef_vec_stateEq {α : Type} (n : Nat) (a : α) :
    StateEq (PreSail.undefined_vector n a : SailM (Vector α n)) :=
  StateEq.pure _

private theorem undef_pick_stateEq {α : Type} (xs : List α) :
    StateEq (PreSail.internal_pick xs : SailM α) := by
  cases xs with
  | nil => intro _ _ _ h; cases h
  | cons a as => exact StateEq.bind (choose_state_eq (.fin as.length)) fun _ => StateEq.pure _

private theorem undef_cap_stateEq : StateEq (undefined_Capability ()) := by
  unfold undefined_Capability
  exact StateEq.bind undef_bool_stateEq fun _ => StateEq.bind (undef_bv_stateEq _) fun _ =>
    StateEq.bind (undef_bv_stateEq _) fun _ => StateEq.bind (undef_bv_stateEq _) fun _ =>
    StateEq.bind undef_bool_stateEq fun _ => StateEq.bind undef_bool_stateEq fun _ =>
    StateEq.bind (undef_range_stateEq _ _) fun _ => StateEq.bind (undef_bv_stateEq _) fun _ =>
    StateEq.bind (undef_bv_stateEq _) fun _ => StateEq.bind (undef_bv_stateEq _) fun _ =>
    StateEq.bind (undef_bv_stateEq _) fun _ => StateEq.bind (undef_bv_stateEq _) fun _ =>
    StateEq.pure _

private theorem undef_Mtvec_eval (s : State) :
    (undefined_Mtvec ()).run s = .ok 0#64 s := rfl

private theorem undef_Mcause_stateEq : StateEq (undefined_Mcause ()) := undef_bv_stateEq 64
private theorem undef_Minterrupts_stateEq : StateEq (undefined_Minterrupts ()) := undef_bv_stateEq 64
private theorem undef_Medeleg_stateEq : StateEq (undefined_Medeleg ()) := undef_bv_stateEq 64
private theorem undef_Counteren_stateEq : StateEq (undefined_Counteren ()) := undef_bv_stateEq 32
private theorem undef_Counterin_stateEq : StateEq (undefined_Counterin ()) := undef_bv_stateEq 32
private theorem undef_Pmpcfg_ent_stateEq : StateEq (undefined_Pmpcfg_ent ()) := undef_bv_stateEq 8
private theorem undef_Vtype_stateEq : StateEq (undefined_Vtype ()) := undef_bv_stateEq 64
private theorem undef_Vcsr_stateEq : StateEq (undefined_Vcsr ()) := undef_bv_stateEq 3
private theorem undef_HpmEvent_stateEq : StateEq (undefined_HpmEvent ()) := undef_bv_stateEq 64
private theorem undef_Fcsr_stateEq : StateEq (undefined_Fcsr ()) := undef_bv_stateEq 32
private theorem undef_CountSmcntrpmf_stateEq : StateEq (undefined_CountSmcntrpmf ()) := undef_bv_stateEq 64

/-- Registers that `initialize_registers ()` must leave untouched. -/
private def initKeepSet (r : Register) : Bool :=
  r == .debug_mode_active || r == .sscratch_y || r == .mscratch_y ||
  r == .mtidc || r == .stidc || r == .utidc

/-- Registers that `initialize_registers ()` writes and neither keeps nor zeroes as PC/tvec. -/
private def initOtherReg (r : Register) : Bool :=
  !(initKeepSet r || r == .PC || r == .mtvec || r == .stvec)

/-- Compositional right-associated invariant for `initialize_registers ()`. -/
private def InitAction (wPC wMt wSt : Bool) (m : SailM Unit) : Prop :=
  ∀ s s', m.run s = .ok () s' →
    RegsOnly s' s ∧
    (∀ r, initKeepSet r = true → s'.regs.get? r = s.regs.get? r) ∧
    (if wPC then s'.regs.get? .PC = some 0#64
     else s.regs.get? .PC = some 0#64 → s'.regs.get? .PC = some 0#64) ∧
    (if wMt then s'.regs.get? .mtvec = some 0#64
     else s.regs.get? .mtvec = some 0#64 → s'.regs.get? .mtvec = some 0#64) ∧
    (if wSt then s'.regs.get? .stvec = some 0#64
     else s.regs.get? .stvec = some 0#64 → s'.regs.get? .stvec = some 0#64)

private theorem InitAction.bind_stateEq {α : Type} {m : SailM α} {f : α → SailM Unit}
    {a b c : Bool} (hse : StateEq m) (hf : ∀ x, InitAction a b c (f x)) :
    InitAction a b c (m >>= f) := by
  intro s s' h
  sail_step h => x, s1, hx
  rw [hse s x s1 hx] at h
  exact hf x s s' h

private theorem InitAction.writeReg_other {r : Register} {v : RegisterType r}
    {k : SailM Unit} {a b c : Bool}
    (ho : initOtherReg r = true) (hk : InitAction a b c k) :
    InitAction a b c (writeReg r v >>= fun _ => k) := by
  intro s s' h
  sail_step h => _, s1, hw
  obtain rfl := writeReg_ok_elim hw
  obtain ⟨hro, hkeep, hpc, hmt, hst⟩ := hk _ s' h
  simp only [initOtherReg, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at ho
  rcases ho with ⟨⟨⟨hkeep_f, hpc_ne⟩, hmt_ne⟩, hst_ne⟩
  refine ⟨hro, ?_, ?_, ?_, ?_⟩
  · intro r' hr'
    rw [hkeep r' hr']
    exact get?_insert_ne _ _ (fun e => by subst e; rw [hkeep_f] at hr'; cases hr')
  · cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    · intro h0; exact hpc (by rwa [get?_insert_ne _ _ hpc_ne.symm])
    · exact hpc
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmt ⊢
    · intro h0; exact hmt (by rwa [get?_insert_ne _ _ hmt_ne.symm])
    · exact hmt
  · cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hst ⊢
    · intro h0; exact hst (by rwa [get?_insert_ne _ _ hst_ne.symm])
    · exact hst

private theorem InitAction.writeReg_other_last {r : Register} {v : RegisterType r}
    (ho : initOtherReg r = true) :
    InitAction false false false (writeReg r v) := by
  intro s s' h
  obtain rfl := writeReg_ok_elim h
  simp only [initOtherReg, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at ho
  rcases ho with ⟨⟨⟨hkeep_f, hpc_ne⟩, hmt_ne⟩, hst_ne⟩
  refine ⟨RegsOnly.refl _, ?_, ?_, ?_, ?_⟩
  · intro r' hr'; exact get?_insert_ne _ _ (fun e => by subst e; rw [hkeep_f] at hr'; cases hr')
  · intro h0; rwa [get?_insert_ne _ _ hpc_ne.symm]
  · intro h0; rwa [get?_insert_ne _ _ hmt_ne.symm]
  · intro h0; rwa [get?_insert_ne _ _ hst_ne.symm]

private theorem InitAction.step_PC {k : SailM Unit} {b c : Bool}
    (hk : InitAction false b c k) :
    InitAction true b c
      ((PreSail.undefined_bitvector 64 : SailM (BitVec 64)) >>= fun x =>
        writeReg Register.PC x >>= fun _ => k) := by
  intro s s' h
  rw [esm_bind_ok (undef_bv64_eval s)] at h
  sail_step h => _, s1, hw
  obtain rfl := writeReg_ok_elim hw
  obtain ⟨hro, hkeep, hpc, hmt, hst⟩ := hk _ s' h
  refine ⟨hro, ?_, ?_, ?_, ?_⟩
  · intro r' hr'; rw [hkeep r' hr']; exact get?_insert_ne _ _ (by intro e; subst e; cases hr')
  · exact hpc (get?_insert_eq _ _)
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmt ⊢
    · intro h0; exact hmt (by rwa [get?_insert_ne _ _ (by decide)])
    · exact hmt
  · cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hst ⊢
    · intro h0; exact hst (by rwa [get?_insert_ne _ _ (by decide)])
    · exact hst

private theorem InitAction.step_mtvec {k : SailM Unit} {a c : Bool}
    (hk : InitAction a false c k) :
    InitAction a true c
      (undefined_Mtvec () >>= fun x => writeReg Register.mtvec x >>= fun _ => k) := by
  intro s s' h
  rw [esm_bind_ok (undef_Mtvec_eval s)] at h
  sail_step h => _, s1, hw
  obtain rfl := writeReg_ok_elim hw
  obtain ⟨hro, hkeep, hpc, hmt, hst⟩ := hk _ s' h
  refine ⟨hro, ?_, ?_, ?_, ?_⟩
  · intro r' hr'; rw [hkeep r' hr']; exact get?_insert_ne _ _ (by intro e; subst e; cases hr')
  · cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    · intro h0; exact hpc (by rwa [get?_insert_ne _ _ (by decide)])
    · exact hpc
  · exact hmt (get?_insert_eq _ _)
  · cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hst ⊢
    · intro h0; exact hst (by rwa [get?_insert_ne _ _ (by decide)])
    · exact hst

private theorem InitAction.step_stvec {k : SailM Unit} {a b : Bool}
    (hk : InitAction a b false k) :
    InitAction a b true
      (undefined_Mtvec () >>= fun x => writeReg Register.stvec x >>= fun _ => k) := by
  intro s s' h
  rw [esm_bind_ok (undef_Mtvec_eval s)] at h
  sail_step h => _, s1, hw
  obtain rfl := writeReg_ok_elim hw
  obtain ⟨hro, hkeep, hpc, hmt, hst⟩ := hk _ s' h
  refine ⟨hro, ?_, ?_, ?_, ?_⟩
  · intro r' hr'; rw [hkeep r' hr']; exact get?_insert_ne _ _ (by intro e; subst e; cases hr')
  · cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    · intro h0; exact hpc (by rwa [get?_insert_ne _ _ (by decide)])
    · exact hpc
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmt ⊢
    · intro h0; exact hmt (by rwa [get?_insert_ne _ _ (by decide)])
    · exact hmt
  · exact hst (get?_insert_eq _ _)

private theorem undef_RVFI_pkt_stateEq : StateEq (undefined_RVFI_DII_Instruction_Packet ()) := undef_bv_stateEq 64
private theorem undef_RVFI_meta_stateEq : StateEq (undefined_RVFI_DII_Execution_Packet_InstMetaData ()) := undef_bv_stateEq 192
private theorem undef_RVFI_pc_stateEq : StateEq (undefined_RVFI_DII_Execution_Packet_PC ()) := undef_bv_stateEq 128
private theorem undef_RVFI_int_stateEq : StateEq (undefined_RVFI_DII_Execution_Packet_Ext_Integer ()) := undef_bv_stateEq 320
private theorem undef_RVFI_mem_stateEq : StateEq (undefined_RVFI_DII_Execution_Packet_Ext_MemAccess ()) := undef_bv_stateEq 704

private theorem undef_Privilege_stateEq : StateEq (undefined_Privilege ()) := by
  unfold undefined_Privilege; exact undef_pick_stateEq _

section InitActionAuto
open Lean Meta Elab Tactic

private def stateEqForUndef (lhs : Expr) : MetaM Expr := do
  let fn := lhs.getAppFn
  let args := lhs.getAppArgs
  let some name := fn.constName? | throwError "init_action_auto: non-const head {lhs}"
  match name with
  | ``LeanRV64D.Functions.undefined_RVFI_DII_Instruction_Packet => pure (mkConst ``undef_RVFI_pkt_stateEq)
  | ``LeanRV64D.Functions.undefined_RVFI_DII_Execution_Packet_InstMetaData => pure (mkConst ``undef_RVFI_meta_stateEq)
  | ``LeanRV64D.Functions.undefined_RVFI_DII_Execution_Packet_PC => pure (mkConst ``undef_RVFI_pc_stateEq)
  | ``LeanRV64D.Functions.undefined_RVFI_DII_Execution_Packet_Ext_Integer => pure (mkConst ``undef_RVFI_int_stateEq)
  | ``LeanRV64D.Functions.undefined_RVFI_DII_Execution_Packet_Ext_MemAccess => pure (mkConst ``undef_RVFI_mem_stateEq)
  | ``LeanRV64D.Functions.undefined_Privilege => pure (mkConst ``undef_Privilege_stateEq)
  | ``LeanRV64D.Functions.undefined_Capability => pure (mkConst ``undef_cap_stateEq)
  | ``LeanRV64D.Functions.undefined_Mcause => pure (mkConst ``undef_Mcause_stateEq)
  | ``LeanRV64D.Functions.undefined_Minterrupts => pure (mkConst ``undef_Minterrupts_stateEq)
  | ``LeanRV64D.Functions.undefined_Medeleg => pure (mkConst ``undef_Medeleg_stateEq)
  | ``LeanRV64D.Functions.undefined_Counteren => pure (mkConst ``undef_Counteren_stateEq)
  | ``LeanRV64D.Functions.undefined_Counterin => pure (mkConst ``undef_Counterin_stateEq)
  | ``LeanRV64D.Functions.undefined_Pmpcfg_ent => pure (mkConst ``undef_Pmpcfg_ent_stateEq)
  | ``LeanRV64D.Functions.undefined_Vtype => pure (mkConst ``undef_Vtype_stateEq)
  | ``LeanRV64D.Functions.undefined_Vcsr => pure (mkConst ``undef_Vcsr_stateEq)
  | ``LeanRV64D.Functions.undefined_HpmEvent => pure (mkConst ``undef_HpmEvent_stateEq)
  | ``LeanRV64D.Functions.undefined_Fcsr => pure (mkConst ``undef_Fcsr_stateEq)
  | ``LeanRV64D.Functions.undefined_CountSmcntrpmf => pure (mkConst ``undef_CountSmcntrpmf_stateEq)
  | ``Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool
  | ``LeanRV64D.undefined_bool => pure (mkConst ``undef_bool_stateEq)
  | ``Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector
  | ``LeanRV64D.undefined_bitvector =>
    mkAppM ``undef_bv_stateEq #[args.back!]
  | ``Sail.ConcurrencyInterfaceV1.PreSail.undefined_vector
  | ``LeanRV64D.undefined_vector =>
    mkAppM ``undef_vec_stateEq #[args[args.size - 2]!, args.back!]
  | _ => throwError "init_action_auto: unhandled undef head `{name}` in {lhs}"

private partial def buildInitAction (e : Expr) : MetaM Expr := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Bind.bind && args.size == 6 then
    let lhs := args[4]!
    let rhs := args[5]!
    let lfn := lhs.getAppFn
    let largs := lhs.getAppArgs
    -- Special case: PC / mtvec / stvec assignment
    if let .lam _ _ body _ := rhs then
      if body.getAppFn.isConstOf ``Bind.bind && body.getAppArgs.size == 6 then
        let blhs := body.getAppArgs[4]!
        let brhs := body.getAppArgs[5]!
        if blhs.getAppFn.isConstOf ``LeanRV64D.writeReg && blhs.getAppArgs.size >= 2 then
          let regName := blhs.getAppArgs[0]!.constName?.getD .anonymous
          if let .lam _ _ k _ := brhs then
            if regName == ``LeanRV64D.Register.PC &&
               (lfn.isConstOf ``Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector ||
                lfn.isConstOf ``LeanRV64D.undefined_bitvector) then
              let hk ← buildInitAction k
              return ← mkAppM ``InitAction.step_PC #[hk]
            if regName == ``LeanRV64D.Register.mtvec &&
               lfn.isConstOf ``LeanRV64D.Functions.undefined_Mtvec then
              let hk ← buildInitAction k
              return ← mkAppM ``InitAction.step_mtvec #[hk]
            if regName == ``LeanRV64D.Register.stvec &&
               lfn.isConstOf ``LeanRV64D.Functions.undefined_Mtvec then
              let hk ← buildInitAction k
              return ← mkAppM ``InitAction.step_stvec #[hk]
    -- Normal `writeReg r v >>= fun _ => k`
    if lfn.isConstOf ``LeanRV64D.writeReg && largs.size >= 2 then
      if let .lam _ _ k _ := rhs then
        let hk ← buildInitAction k
        let hother ← mkEqRefl (mkConst ``Bool.true)
        return ← mkAppOptM ``InitAction.writeReg_other #[some largs[0]!, some largs[1]!, some k, none, none, none, some hother, some hk]
    -- Normal `undef >>= fun x => ...`
    if let .lam xName xTy body xBi := rhs then
      let hse ← stateEqForUndef lhs
      let hf ← withLocalDecl xName xBi xTy fun x => do
        let hbody ← buildInitAction (body.instantiate1 x)
        mkLambdaFVars #[x] hbody
      return ← mkAppM ``InitAction.bind_stateEq #[hse, hf]
    throwError "init_action_auto: unexpected rhs lambda in {e}"
  if fn.isConstOf ``LeanRV64D.writeReg && args.size >= 2 then
    let hother ← mkEqRefl (mkConst ``Bool.true)
    return ← mkAppOptM ``InitAction.writeReg_other_last #[some args[0]!, some args[1]!, some hother]
  throwError "init_action_auto: unexpected expression {e}"

elab "init_action_auto" : tactic => do
  let goal ← getMainTarget
  let some m := goal.getAppArgs[3]? | throwError "init_action_auto: unexpected goal {goal}"
  let some body := (← unfoldDefinition? m) | throwError "init_action_auto: cannot unfold {m}"
  let pf ← buildInitAction body
  closeMainGoal `init_action_auto pf
end InitActionAuto

private theorem initialize_registers_initAction :
    InitAction true true true (initialize_registers ()) := by
  init_action_auto

private theorem initialize_registers_preserves (s s' : State)
    (hrun : (initialize_registers ()).run s = .ok () s') :
    RegsOnly s' s ∧
    s'.regs.get? .PC = some 0#64 ∧
    s'.regs.get? .mtvec = some 0#64 ∧
    s'.regs.get? .stvec = some 0#64 ∧
    (∀ r, r ∈ [Register.debug_mode_active, .sscratch_y, .mscratch_y,
               .mtidc, .stidc, .utidc] → s'.regs.get? r = s.regs.get? r) := by
  obtain ⟨hro, hkeep, hpc, hmt, hst⟩ := initialize_registers_initAction s s' hrun
  refine ⟨hro, hpc, hmt, hst, fun r hr => hkeep r ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem to_bits_checked_stateEq {l : Int} (n : Int) :
    StateEq (to_bits_checked (l := l) n) := by
  intro s v s' h
  unfold to_bits_checked at h
  sail_step h => _, s1, h1
  have hs1 : s1 = s := by
    unfold sail_assert PreSail.sail_assert at h1
    split at h1
    · exact (pure_ok_iff.mp h1).2.symm
    · cases h1
  subst s1
  exact (pure_ok_iff.mp h).2.symm

/-- Any `.ok () s_mid` execution of `sail_model_init ()` initializes
    `debug_mode_active = false`, `PC = 0#64`, `mtvec = 0#64`, `stvec = 0#64`,
    and sets all five tag-cleared CSRs (`sscratch_y`, `mscratch_y`, `mtidc`,
    `stidc`, `utidc`) to `null_cap`, while preserving `RegsOnly`. -/
theorem sail_model_init_establishes_pre_reset (s s_mid : State)
    (hrun : (sail_model_init ()).run s = .ok () s_mid) :
    RegsOnly s_mid s ∧
    s_mid.regs.get? .debug_mode_active = some false ∧
    s_mid.regs.get? .sscratch_y = some null_cap ∧
    s_mid.regs.get? .mscratch_y = some null_cap ∧
    s_mid.regs.get? .mtidc = some null_cap ∧
    s_mid.regs.get? .stidc = some null_cap ∧
    s_mid.regs.get? .utidc = some null_cap ∧
    s_mid.regs.get? .PC = some 0#64 ∧
    s_mid.regs.get? .mtvec = some 0#64 ∧
    s_mid.regs.get? .stvec = some 0#64 := by
  unfold sail_model_init at hrun
  sail_step hrun => _, s1, h1; obtain rfl := writeReg_ok_setReg h1
  sail_step hrun => _, s2, h2; obtain rfl := writeReg_ok_setReg h2
  sail_step hrun => _, s3, h3; obtain rfl := writeReg_ok_setReg h3
  sail_step hrun => _, s4, h4; obtain rfl := writeReg_ok_setReg h4
  sail_step hrun => _, s5, h5
  sail_step hrun => _, s6, h6; obtain rfl := writeReg_ok_setReg h6
  sail_step hrun => _, s7, h7
  sail_step hrun => _, s8, h8; obtain rfl := writeReg_ok_setReg h8
  sail_step hrun => _, s9, h9
  sail_step hrun => _, s10, h10; obtain rfl := writeReg_ok_setReg h10
  sail_step hrun => _, s11, h11; rw [to_bits_checked_stateEq (l := 32) _ _ _ _ h11] at hrun
  sail_step hrun => _, s12, h12; obtain rfl := writeReg_ok_setReg h12
  sail_step hrun => _, s13, h13; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h13] at hrun
  sail_step hrun => _, s14, h14; obtain rfl := writeReg_ok_setReg h14
  sail_step hrun => _, s15, h15; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h15] at hrun
  sail_step hrun => _, s16, h16; obtain rfl := writeReg_ok_setReg h16
  sail_step hrun => _, s17, h17; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h17] at hrun
  sail_step hrun => _, s18, h18; obtain rfl := writeReg_ok_setReg h18
  sail_step hrun => _, s19, h19; obtain rfl := writeReg_ok_setReg h19
  sail_step hrun => _, s20, h20; obtain rfl := writeReg_ok_setReg h20
  sail_step hrun => _, s21, h21; obtain rfl := writeReg_ok_setReg h21
  sail_step hrun => _, s22, h22; obtain rfl := writeReg_ok_setReg h22
  sail_step hrun => _, s23, h23; obtain rfl := writeReg_ok_setReg h23
  sail_step hrun => _, s24, h24; obtain rfl := writeReg_ok_setReg h24
  sail_step hrun => _, s25, h25; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h25] at hrun
  sail_step hrun => _, s26, h26; obtain rfl := writeReg_ok_setReg h26
  sail_step hrun => _, s27, h27; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h27] at hrun
  sail_step hrun => _, s28, h28; obtain rfl := writeReg_ok_setReg h28
  sail_step hrun => _, s29, h29; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h29] at hrun
  sail_step hrun => _, s30, h30; obtain rfl := writeReg_ok_setReg h30
  sail_step hrun => _, s31, h31; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h31] at hrun
  sail_step hrun => _, s32, h32; obtain rfl := writeReg_ok_setReg h32
  sail_step hrun => _, s33, h33; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h33] at hrun
  sail_step hrun => _, s34, h34; obtain rfl := writeReg_ok_setReg h34
  sail_step hrun => _, s35, h35; rw [to_bits_checked_stateEq (l := 64) _ _ _ _ h35] at hrun
  sail_step hrun => _, s36, h36; obtain rfl := writeReg_ok_setReg h36
  sail_step hrun => _, s37, h37; obtain rfl := writeReg_ok_setReg h37
  sail_step hrun => _, s38, h38; obtain rfl := writeReg_ok_setReg h38
  obtain ⟨hro_ir, hpc, hmt, hst, hkeep⟩ := initialize_registers_preserves _ s_mid hrun
  have hse_menvcfg : StateEq (legalize_menvcfg (Mk_MEnvcfg (zeros (n := 64))) (zeros (n := 64))) := by
    unfold legalize_menvcfg
    repeat' first
      | exact StateEq.pure _
      | exact stateEq_currentlyEnabled _
      | (refine StateEq.bind ?_ (fun _ => ?_))
      | (split; all_goals exact StateEq.pure _)
  have hse_senvcfg : StateEq (legalize_senvcfg (Mk_SEnvcfg (zeros (n := 64))) (zeros (n := 64))) := by
    unfold legalize_senvcfg
    repeat' first
      | exact StateEq.pure _
      | exact stateEq_currentlyEnabled _
      | (refine StateEq.bind ?_ (fun _ => ?_))
      | (split; all_goals exact StateEq.pure _)
  have hse_mseccfg : StateEq (legalize_mseccfg (Mk_Seccfg (zeros (n := 64))) (zeros (n := 64))) := by
    unfold legalize_mseccfg
    repeat' first
      | exact StateEq.pure _
      | exact stateEq_currentlyEnabled _
      | (refine StateEq.orM ?_ ?_)
      | (refine StateEq.bind ?_ (fun _ => ?_))
      | (split; all_goals exact StateEq.pure _)
  have hs5 := hse_menvcfg _ _ _ h5; subst s5
  have hs7 := hse_mseccfg _ _ _ h7; subst s7
  have hs9 := hse_senvcfg _ _ _ h9; subst s9
  refine ⟨hro_ir, ?_, ?_, ?_, ?_, ?_, ?_, hpc, hmt, hst⟩
  all_goals
    rw [hkeep _ (by decide)]
    repeat' rw [setReg_get?_ne_b _ _ rfl]
    exact setReg_get?_eq _ _ _

private theorem config_is_valid_stateEq : StateEq (config_is_valid ()) := by
  unfold config_is_valid check_mem_layout
  refine StateEq.andM (StateEq.pure _) (StateEq.andM (StateEq.pure _) ?_)
  refine StateEq.bind ?_ fun _ => StateEq.pure _
  dsimp only
  repeat' first
    | exact StateEq.pure _
    | exact StateEq.readReg _
    | (split; all_goals exact StateEq.pure _)
    | (refine StateEq.bind ?_ (fun _ => ?_))

/-- **Main Theorem 7**: Cold boot (`sail_model_init () >>= fun _ => init_model ""`)
    closes the induction base case for ALL security proofs:
    - `FullWellFormed s_boot` (when `s0` satisfies `RamCapsWellFormed`)
    - `StateCanonical s_boot`
    - `ValidTvec s_boot`
    - `PcPccCoupled s_boot`
    - `PccUnsealed s_boot`
    - `debug_mode_active = false`, `true_cur_privilege = Machine`, `hart_state = HART_ACTIVE ()`
    - `ext_allow_disable_Y () = true`
    - `FullCapStateInv (derivableFrom (fun c => c = root_cap)) s_boot`
      (when `s0` has RAM bounded by `root_cap`). -/
theorem cold_boot_establishes_invariants (htag : TagRamContract) (hplat : PlatformExterns)
    (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
      s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
    (s0 s_boot : State)
    (hboot : (sail_model_init () >>= fun _ => init_model "").run s0 = .ok () s_boot) :
    s_boot.mem = s0.mem ∧
    (∀ ta b, (read_tag_bool ta).run s_boot = .ok b s_boot ↔ (read_tag_bool ta).run s0 = .ok b s0) ∧
    StateWellFormed s_boot ∧ StateCanonical s_boot ∧ ValidTvec s_boot ∧
    PcPccCoupled s_boot ∧ PccUnsealed s_boot ∧
    (ext_allow_disable_Y ()).run s_boot = .ok true s_boot ∧
    s_boot.regs.get? .debug_mode_active = some false ∧
    s_boot.regs.get? .true_cur_privilege = some Privilege.Machine ∧
    s_boot.regs.get? .hart_state = some (HART_ACTIVE ()) ∧
    (RamCapsWellFormed s0 → FullWellFormed s_boot) ∧
    (RamCapsPredOn (fun _ => True) (derivableFrom (fun c => c = root_cap)).holds s0 →
      FullCapStateInv (derivableFrom (fun c => c = root_cap)) s_boot) := by
  sail_step hboot => _, s_mid, hinit
  have hpre := sail_model_init_establishes_pre_reset s0 s_mid hinit
  unfold init_model at hboot
  sail_step hboot => ok_cfg, s1, hcfg
  have hs1 := config_is_valid_stateEq s_mid ok_cfg s1 hcfg; subst s1
  sail_step hboot => _, s1a, hs1a
  have hs1a_eq : s1a = s_mid := by
    simp only [sail_assert, PreSail.sail_assert] at hs1a
    cases ok_cfg with
    | true => exact (pure_ok_iff.mp hs1a).2.symm
    | false => cases hs1a
  subst s1a
  sail_step hboot => _, s2, hhart; obtain rfl := writeReg_ok_elim hhart
  sail_step hboot => _, s3, hplat_init
  have hpi := init_platform_preserves _ s3 hplat_init
  obtain ⟨hm_r, htags_r, hwf_r, hpu_r, hbdd_r, hdis_r, hpriv_r, hdbg_r, hhart_r, hcan_r, htv_r, hcpl_r⟩ :=
    reset_establishes_wf htag hplat htvec s3 s_boot hboot
  have hmem_eq : s_boot.mem = s0.mem := by rw [hm_r, hpi.1.1, hpre.1.1]
  have htags_eq : ∀ ta b, (read_tag_bool ta).run s_boot = .ok b s_boot ↔ (read_tag_bool ta).run s0 = .ok b s0 := by
    intro ta b
    exact (htags_r ta b).trans
      ((hpi.1.read_tag_bool_iff htag ta b).trans
        ((read_tag_bool_insert_iff htag s_mid _ _ ta b).trans
          (hpre.1.read_tag_bool_iff htag ta b)))
  have hcan : StateCanonical s_boot := hcan_r
    (fun c hg => by rw [hpi.2 .sscratch_y (by decide), get?_insert_ne _ _ (by decide), hpre.2.2.1] at hg; cases hg; exact capCanonical_null_cap)
    (fun c hg => by rw [hpi.2 .mscratch_y (by decide), get?_insert_ne _ _ (by decide), hpre.2.2.2.1] at hg; cases hg; exact capCanonical_null_cap)
    (fun c hg => by rw [hpi.2 .mtidc (by decide), get?_insert_ne _ _ (by decide), hpre.2.2.2.2.1] at hg; cases hg; exact capCanonical_null_cap)
    (fun c hg => by rw [hpi.2 .stidc (by decide), get?_insert_ne _ _ (by decide), hpre.2.2.2.2.2.1] at hg; cases hg; exact capCanonical_null_cap)
    (fun c hg => by rw [hpi.2 .utidc (by decide), get?_insert_ne _ _ (by decide), hpre.2.2.2.2.2.2.1] at hg; cases hg; exact capCanonical_null_cap)
  have htv : ValidTvec s_boot := htv_r.mpr ⟨0#64, 0#64,
    by rw [hpi.2 .mtvec (by decide), get?_insert_ne _ _ (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1,
    by rw [hpi.2 .stvec (by decide), get?_insert_ne _ _ (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2,
    Or.inl (by decide), Or.inl (by decide)⟩
  have hcpl : PcPccCoupled s_boot := hcpl_r.mpr fun pc hpc => by
    rw [hpi.2 .PC (by decide), get?_insert_ne _ _ (by decide), hpre.2.2.2.2.2.2.2.1] at hpc
    cases hpc; rfl
  have hdbg : s_boot.regs.get? .debug_mode_active = some false := by
    rw [hdbg_r, hpi.2 .debug_mode_active (by decide), get?_insert_ne _ _ (by decide)]
    exact hpre.2.1
  have hhart : s_boot.regs.get? .hart_state = some (HART_ACTIVE ()) := by
    rw [hhart_r, hpi.2 .hart_state (by decide)]; simp
  refine ⟨hmem_eq, htags_eq, hwf_r, hcan, htv, hcpl, hpu_r, hdis_r, hdbg, hpriv_r, hhart,
    fun hram => ⟨hwf_r, ramCapsPredOn_congr_mem_tags hmem_eq.symm (fun ta b => (htags_eq ta b).symm) hram⟩,
    fun hram => ⟨hbdd_r, hcan, ramCapsPredOn_congr_mem_tags hmem_eq.symm (fun ta b => (htags_eq ta b).symm) hram, htv, hcpl, hpu_r⟩⟩

/-- **Main Theorem 8a**: End-to-end closed-loop `FullWellFormed` preservation
    across any finite `try_step` trace starting from cold boot. -/
theorem try_step_trace_full_wf_from_cold_boot (htag : TagRamContract) (hplat : PlatformExterns)
    (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
      s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
    {s0 s_boot s' : State}
    (hboot : (sail_model_init () >>= fun _ => init_model "").run s0 = .ok () s_boot)
    (hram : RamCapsWellFormed s0)
    (htr : TryStepTrace s_boot s') :
    FullWellFormed s' :=
  try_step_trace_full_wf htag hplat htr
    ((cold_boot_establishes_invariants htag hplat htvec s0 s_boot hboot).2.2.2.2.2.2.2.2.2.2.2.1 hram)

/-- **Main Theorem 8b**: End-to-end closed-loop capability monotonicity across
    any finite `try_step` trace starting from cold boot, for any `AuthoritySet`
    containing `root_cap` and closed under sentry unsealing (`hUnsealClosed`). -/
theorem try_step_trace_monotonicity_from_cold_boot (Auth : AuthoritySet)
    (hroot : Auth.holds root_cap)
    (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (htag : TagRamContract) (hplat : PlatformExterns)
    (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
      s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
    {s0 s_boot s' : State}
    (hboot : (sail_model_init () >>= fun _ => init_model "").run s0 = .ok () s_boot)
    (hram : RamCapsPredOn (fun _ => True) Auth.holds s0)
    (htr : TryStepTrace s_boot s') :
    FullCapStateInv Auth s' := by
  have hcb := cold_boot_establishes_invariants htag hplat htvec s0 s_boot hboot
  have hsub : ∀ c, (derivableFrom (fun x => x = root_cap)).holds c → Auth.holds c := by
    rintro c (h0 | ⟨r, hr, hle⟩)
    · exact Auth.untagged c h0
    · subst hr; exact Auth.downward c root_cap hroot hle
  have hcb_inv : FullCapStateInv Auth s_boot := by
    refine ⟨?_, hcb.2.2.2.1,
      ramCapsPredOn_congr_mem_tags hcb.1.symm (fun ta b => (hcb.2.1 ta b).symm) hram,
      hcb.2.2.2.2.1, hcb.2.2.2.2.2.1, hcb.2.2.2.2.2.2.1⟩
    sail_step hboot => _, s_mid, hinit
    unfold init_model at hboot
    sail_step hboot => _, _, _; sail_step hboot => _, _, _
    sail_step hboot => _, _, _; sail_step hboot => _, s3, _
    have hr := reset_establishes_wf htag hplat htvec s3 s_boot hboot
    intro r v hget
    have hb := hr.2.2.2.2.1 r v hget
    cases hc : isCapReg r with
    | false => cases r <;> simp [isCapReg] at hc <;> exact trivial
    | true => cases r <;> simp [isCapReg] at hc <;> exact hsub v hb
  exact try_step_trace_monotonicity Auth htag hplat hUnsealClosed htr hcb_inv

end CheriProofs
