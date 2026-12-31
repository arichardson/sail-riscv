/-
  CheriProofs.YbldSpec
  ====================
  Complete if-and-only-if architectural specification of `capIsSubset` and
  `YBLD` (`execute_YBLD`), down to individual permission bits (`R`, `W`, `C`,
  `X`, `LM`, `SL`, `LG`, `ASR`), global bit `g`, software-defined permissions
  `sd_perms`, reserved bits (`reserved_0`, `reserved_1`), bounds containment,
  and edge cases (sealed `rs2`, zero-length capabilities, malformed inputs).
-/

import CheriProofs.Core.CapOps
import LeanRV64D.RiscvInstsEnd

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Exact Field-Level Unpacking of `packPerms` Subset -/

/-- Field-by-field permission implication on `ArchPerms`. -/
def archPermsSubset (p0 p1 : ArchPerms) : Prop :=
  (p0.R = true → p1.R = true) ∧
  (p0.W = true → p1.W = true) ∧
  (p0.C = true → p1.C = true) ∧
  (p0.X = true → p1.X = true) ∧
  (p0.LM = true → p1.LM = true) ∧
  (p0.SL = true → p1.SL = true) ∧
  (p0.LG = true → p1.LG = true) ∧
  (p0.ASR = true → p1.ASR = true)

private theorem bool_to_bits_eq (b : Bool) : bool_bits_forwards b = if b then 1#1 else 0#1 := by
  cases b <;> rfl

private theorem packPerms_eq_concat (p : ArchPerms) (g : BitVec 1) (sd : BitVec 4) :
    packPerms p g sd =
      0#40 +++ 31#5 +++ BitVec.ofBool p.R +++ BitVec.ofBool p.X +++ BitVec.ofBool p.ASR +++
      63#6 +++ sd +++ BitVec.ofBool p.C +++ g +++ BitVec.ofBool p.SL +++
      BitVec.ofBool p.LG +++ BitVec.ofBool p.LM +++ BitVec.ofBool p.W := by
  cases p with | mk r w c x lm sl lg asr =>
  unfold packPerms
  simp [_update_BitPerms_G, _update_BitPerms_LG, _update_BitPerms_SL,
    _update_BitPerms_LM, _update_BitPerms_C, _update_BitPerms_W, _update_BitPerms_R,
    _update_BitPerms_X, _update_BitPerms_ASR, _update_BitPerms_SDP,
    _update_BitPerms_reserved_1_0, _update_BitPerms_reserved_1_1, Mk_BitPerms,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', bool_to_bits_eq,
    zeros, ones, sail_ones]
  have h1 : ∀ b : Bool, (if b then 1#1 else 0#1) = BitVec.ofBool b := fun b => by cases b <;> rfl
  simp only [h1]
  generalize BitVec.ofBool r = br; generalize BitVec.ofBool w = bw
  generalize BitVec.ofBool c = bc; generalize BitVec.ofBool x = bx
  generalize BitVec.ofBool lm = blm; generalize BitVec.ofBool sl = bsl
  generalize BitVec.ofBool lg = blg; generalize BitVec.ofBool asr = basr
  rw [show sys_cheri_zylg = true from rfl]
  simp only [↓reduceIte]
  bv_decide

private theorem packPerms_concat_subset_iff
    (r0 r1 w0 w1 c0 c1 x0 x1 lm0 lm1 sl0 sl1 lg0 lg1 asr0 asr1 g0 g1 : BitVec 1)
    (sd0 sd1 : BitVec 4) :
    let w (r w c x lm sl lg asr g : BitVec 1) (sd : BitVec 4) : BitVec 64 :=
      0#40 +++ 31#5 +++ r +++ x +++ asr +++ 63#6 +++ sd +++ c +++ g +++ sl +++ lg +++ lm +++ w
    ((w r0 w0 c0 x0 lm0 sl0 lg0 asr0 g0 sd0 &&& w r1 w1 c1 x1 lm1 sl1 lg1 asr1 g1 sd1) ==
      w r0 w0 c0 x0 lm0 sl0 lg0 asr0 g0 sd0) =
      (((r0 &&& r1) == r0) && ((w0 &&& w1) == w0) && ((c0 &&& c1) == c0) && ((x0 &&& x1) == x0) &&
       ((lm0 &&& lm1) == lm0) && ((sl0 &&& sl1) == sl0) && ((lg0 &&& lg1) == lg0) &&
       ((asr0 &&& asr1) == asr0) && ((g0 &&& g1) == g0) && ((sd0 &&& sd1) == sd0)) := by
  dsimp only
  bv_decide

/-- **Exact `packPerms` Subset Equivalence**:
    `(packPerms p0 g0 sd0 &&& packPerms p1 g1 sd1) = packPerms p0 g0 sd0`
    if and only if every architectural permission bit in `p0` is present in `p1`,
    `g0 = 1 → g1 = 1`, and `(sd0 &&& sd1) = sd0`. -/
theorem packPerms_subset_iff (p0 p1 : ArchPerms) (g0 g1 : BitVec 1) (sd0 sd1 : BitVec 4) :
    (packPerms p0 g0 sd0 &&& packPerms p1 g1 sd1) = packPerms p0 g0 sd0 ↔
      archPermsSubset p0 p1 ∧ (g0 = 1#1 → g1 = 1#1) ∧ (sd0 &&& sd1) = sd0 := by
  rw [packPerms_eq_concat p0 g0 sd0, packPerms_eq_concat p1 g1 sd1, ← beq_iff_eq]
  rw [packPerms_concat_subset_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, archPermsSubset]
  have hbit : ∀ a b : Bool, (BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool a) ↔ (a = true → b = true) := by
    decide
  have hbv1 : (g0 &&& g1) = g0 ↔ (g0 = 1#1 → g1 = 1#1) := by revert g0 g1; decide
  simp only [hbit, hbv1]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hw⟩, hc⟩, hx⟩, hlm⟩, hsl⟩, hlg⟩, hasr⟩, hg⟩, hsd⟩
    exact ⟨⟨hr, hw, hc, hx, hlm, hsl, hlg, hasr⟩, hg, hsd⟩
  · intro ⟨⟨hr, hw, hc, hx, hlm, hsl, hlg, hasr⟩, hg, hsd⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hw⟩, hc⟩, hx⟩, hlm⟩, hsl⟩, hlg⟩, hasr⟩, hg⟩, hsd⟩

/-! ### 2. Complete If-and-Only-If Specification of `capIsSubset` -/

private theorem capReservedValid_eq_true_iff (c : Capability) :
    capReservedValid c = true ↔ c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 := by
  unfold capReservedValid
  have hz15 : zeros (n := 15) = 0#15 := BitVec.zero_eq (n := 15)
  have hz7 : zeros (n := 7) = 0#7 := BitVec.zero_eq (n := 7)
  rw [show sys_cheri_zylg = true from rfl]
  simp [hz15, hz7]

/-- **Complete Field-Level Iff Specification of `capIsSubset`**:
    For any two capabilities `c0`, `c1` and state `s`, `(capIsSubset c0 c1).run s = .ok res s`
    where `res = true` if and only if:
    1. Both `c0` and `c1` have valid bounds `[b0, t0)` and `[b1, t1)` with `b1 ≤ b0 ∧ t0 ≤ t1`,
    2. Both `c0` and `c1` have valid architectural permissions `p0`, `p1` with `archPermsSubset p0 p1`,
    3. `c0.g = 1#1 → c1.g = 1#1`,
    4. `(c0.sd_perms &&& c1.sd_perms) = c0.sd_perms`, and
    5. Both `c0` and `c1` have zero reserved bits (`reserved_0 = 0#15`, `reserved_1 = 0#7`). -/
theorem capIsSubset_iff (c0 c1 : Capability) (s : State) (res : Bool) (s' : State)
    (hrun : (capIsSubset c0 c1).run s = .ok res s') :
    s' = s ∧
    (res = true ↔
      (∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧
        b1 ≤ b0 ∧ t0 ≤ t1) ∧
      (∃ p0 p1, (getArchPerms c0).run s = .ok (some p0) s ∧
        (getArchPerms c1).run s = .ok (some p1) s ∧
        archPermsSubset p0 p1) ∧
      (c0.g = 1#1 → c1.g = 1#1) ∧
      (c0.sd_perms &&& c1.sd_perms) = c0.sd_perms ∧
      c0.reserved_0 = 0#15 ∧ c0.reserved_1 = 0#7 ∧
      c1.reserved_0 = 0#15 ∧ c1.reserved_1 = 0#7) := by
  have hs' : s' = s := (pureSail_capIsSubset c0 c1).stateEq hrun
  rw [hs'] at hrun ⊢
  refine ⟨rfl, ?_⟩
  unfold capIsSubset at hrun
  sail_step hrun => bsub, s1, hbsub
  sail_step hrun => psub, s2, hpsub
  have h1 : s1 = s ∧ (bsub = true ↔
      ∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧
        b1 ≤ b0 ∧ t0 ≤ t1) := by
    sail_step hbsub => ob0, sa, hob0
    have hsa := (pureSail_getCapBounds c0).stateEq hob0
    rw [hsa] at hob0 hbsub
    have hcb0 : capBounds c0 = ob0 := by
      unfold capBounds
      rw [(pureSail_getCapBounds c0).transfer hob0 default]
    sail_step hbsub => ob1, sb, hob1
    have hsb := (pureSail_getCapBounds c1).stateEq hob1
    rw [hsb] at hob1 hbsub
    have hcb1 : capBounds c1 = ob1 := by
      unfold capBounds
      rw [(pureSail_getCapBounds c1).transfer hob1 default]
    cases ob0 with
    | none =>
      obtain ⟨rfl, hs1⟩ := pure_ok_iff.mp hbsub
      refine ⟨hs1.symm, ⟨(fun h => by cases h), ?_⟩⟩
      intro ⟨_, _, _, _, h0, _⟩; rw [hcb0] at h0; cases h0
    | some bt0 =>
      rcases bt0 with ⟨b0, t0⟩
      cases ob1 with
      | none =>
        obtain ⟨rfl, hs1⟩ := pure_ok_iff.mp hbsub
        refine ⟨hs1.symm, ⟨(fun h => by cases h), ?_⟩⟩
        intro ⟨_, _, _, _, _, h1, _⟩; rw [hcb1] at h1; cases h1
      | some bt1 =>
        rcases bt1 with ⟨b1, t1⟩
        obtain ⟨rfl, hs1⟩ := pure_ok_iff.mp hbsub
        refine ⟨hs1.symm, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro ⟨hb, ht⟩; exact ⟨b0, t0, b1, t1, hcb0, hcb1, hb, ht⟩
        · intro ⟨b0', t0', b1', t1', h0, h1, hb, ht⟩
          rw [hcb0] at h0; rw [hcb1] at h1; cases h0; cases h1; exact ⟨hb, ht⟩
  obtain ⟨hs1, hbsub_iff⟩ := h1
  rw [hs1] at hpsub
  have h2 : s2 = s ∧ (psub = true ↔
      ∃ p0 p1, (getArchPerms c0).run s = .ok (some p0) s ∧
        (getArchPerms c1).run s = .ok (some p1) s ∧
        archPermsSubset p0 p1 ∧ (c0.g = 1#1 → c1.g = 1#1) ∧
        (c0.sd_perms &&& c1.sd_perms) = c0.sd_perms) := by
    sail_step hpsub => op0, sa, hop0
    have hsa := (pureSail_getArchPerms c0).stateEq hop0
    rw [hsa] at hop0 hpsub
    sail_step hpsub => op1, sb, hop1
    have hsb := (pureSail_getArchPerms c1).stateEq hop1
    rw [hsb] at hop1 hpsub
    cases op0 with
    | none =>
      obtain ⟨rfl, hs2⟩ := pure_ok_iff.mp hpsub
      refine ⟨hs2.symm, ⟨(fun h => by cases h), ?_⟩⟩
      intro ⟨_, _, h0, _⟩; rw [hop0] at h0; cases h0
    | some p0 =>
      cases op1 with
      | none =>
        obtain ⟨rfl, hs2⟩ := pure_ok_iff.mp hpsub
        refine ⟨hs2.symm, ⟨(fun h => by cases h), ?_⟩⟩
        intro ⟨_, _, _, h1, _⟩; rw [hop1] at h1; cases h1
      | some p1 =>
        obtain ⟨rfl, hs2⟩ := pure_ok_iff.mp hpsub
        refine ⟨hs2.symm, ?_⟩
        rw [beq_iff_eq, packPerms_subset_iff]
        constructor
        · intro h; exact ⟨p0, p1, hop0, hop1, h⟩
        · intro ⟨p0', p1', h0, h1, h⟩
          rw [hop0] at h0; rw [hop1] at h1; cases h0; cases h1; exact h
  obtain ⟨hs2, hpsub_iff⟩ := h2
  rw [hs2] at hrun
  obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
  rw [← hres]
  simp only [Bool.and_eq_true, hbsub_iff, hpsub_iff, capReservedValid_eq_true_iff]
  have hlv : zopz0zIzJ_u c0.g c1.g = true ↔ (c0.g = 1#1 → c1.g = 1#1) :=
    (by decide : ∀ g0 g1 : BitVec 1, zopz0zIzJ_u g0 g1 = true ↔ (g0 = 1#1 → g1 = 1#1)) c0.g c1.g
  rw [hlv]
  constructor
  · intro ⟨hb, ⟨p0, p1, hp0, hp1, hple, hg, hsd⟩, _, ⟨hr0, hr1⟩, ⟨hr0', hr1'⟩⟩
    exact ⟨hb, ⟨p0, p1, hp0, hp1, hple⟩, hg, hsd, hr0, hr1, hr0', hr1'⟩
  · intro ⟨hb, ⟨p0, p1, hp0, hp1, hple⟩, hg, hsd, hr0, hr1, hr0', hr1'⟩
    exact ⟨hb, ⟨p0, p1, hp0, hp1, hple, hg, hsd⟩, hg, ⟨hr0, hr1⟩, ⟨hr0', hr1'⟩⟩

/-! ### 3. Exact `execute_YBLD` Specification & Edge-Case Corollaries -/

/-- **Complete Architectural Specification of `YBLD` (`execute_YBLD`)**:
    When `execute_YBLD rd rs1 rs2` executes from state `s` with `rs1 = rs1_cap`
    and `rs2 = rs2_cap` and returns `RETIRE_SUCCESS`, it writes `{ rs2_cap with tag := t }`
    to `rd`, and `t = true` **if and only if**:
    1. `rs1_cap` is tagged and unsealed (`rs1_cap.tag = true ∧ rs1_cap.sealed = false`),
    2. Both `rs1_cap` and `rs2_cap` have valid bounds `[b1, t1)` and `[b2, t2)` with
       `b1 ≤ b2 ∧ t2 ≤ t1` (bounds containment),
    3. Both have valid architectural permissions `p1`, `p2` with `archPermsSubset p2 p1`,
    4. `rs2_cap.g = 1#1 → rs1_cap.g = 1#1` (global bit subset),
    5. `(rs2_cap.sd_perms &&& rs1_cap.sd_perms) = rs2_cap.sd_perms`, and
    6. Both have zero reserved bits (`reserved_0 = 0#15`, `reserved_1 = 0#7`). -/
theorem execute_YBLD_tag_iff (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability)
    (hrs1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrs2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hrun : (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    ∃ t : Bool,
      (wY_bits rd { rs2_cap with tag := t }).run s = .ok () s' ∧
      (t = true ↔
        rs1_cap.tag = true ∧
        rs1_cap.sealed = false ∧
        (∃ b2 t2 b1 t1, capBounds rs2_cap = some (b2, t2) ∧ capBounds rs1_cap = some (b1, t1) ∧
          b1 ≤ b2 ∧ t2 ≤ t1) ∧
        (∃ p2 p1, (getArchPerms rs2_cap).run s = .ok (some p2) s ∧
          (getArchPerms rs1_cap).run s = .ok (some p1) s ∧
          archPermsSubset p2 p1) ∧
        (rs2_cap.g = 1#1 → rs1_cap.g = 1#1) ∧
        (rs2_cap.sd_perms &&& rs1_cap.sd_perms) = rs2_cap.sd_perms ∧
        rs2_cap.reserved_0 = 0#15 ∧ rs2_cap.reserved_1 = 0#7 ∧
        rs1_cap.reserved_0 = 0#15 ∧ rs1_cap.reserved_1 = 0#7) := by
  unfold execute_YBLD at hrun
  rw [esm_bind_ok hrs1, esm_bind_ok hrs2] at hrun
  sail_step hrun => t, st, ht
  sail_step hrun => u, sw, hw
  have hs' : s' = sw := (pure_ok_iff.mp hrun).2.symm
  rw [hs']
  cases htag1 : rs1_cap.tag with
  | false =>
    rw [htag1, andM_pure_false] at ht; cases ht
    refine ⟨false, hw, ⟨(fun h => by cases h), (fun h => by cases h.1)⟩⟩
  | true =>
    rw [htag1, andM_pure_true] at ht
    cases hseal1 : rs1_cap.sealed with
    | true =>
      have hns : Functions.not (capIsSealed rs1_cap) = false := by simp [capIsSealed, Functions.not, hseal1]
      rw [hns, andM_pure_false] at ht; cases ht
      refine ⟨false, hw, ⟨(fun h => by cases h), (fun h => by cases h.2.1)⟩⟩
    | false =>
      have hns : Functions.not (capIsSealed rs1_cap) = true := by simp [capIsSealed, Functions.not, hseal1]
      rw [hns, andM_pure_true] at ht
      obtain ⟨hst, hiff⟩ := capIsSubset_iff rs2_cap rs1_cap s t st ht
      rw [hst] at hw
      refine ⟨t, hw, ?_⟩
      rw [hiff]
      exact ⟨fun h => ⟨rfl, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- **Edge Case 1 — Malformed or Non-Zero Reserved Bits Clear Tag**:
    If either `rs1_cap` or `rs2_cap` is malformed (including non-zero `reserved_0`
    or `reserved_1`), `YBLD` ALWAYS clears the tag (`t = false`). -/
theorem execute_YBLD_malformed_clears_tag (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability)
    (hrs1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrs2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hmal : capIsMalformed rs1_cap = true ∨ capIsMalformed rs2_cap = true)
    (hrun : (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    (wY_bits rd { rs2_cap with tag := false }).run s = .ok () s' := by
  obtain ⟨t, hw, hiff⟩ := execute_YBLD_tag_iff rd rs1 rs2 s s' rs1_cap rs2_cap hrs1 hrs2 hrun
  cases t with
  | false => exact hw
  | true =>
    obtain ⟨_, _, _, ⟨p2, p1, hp2, hp1, _⟩, _⟩ := hiff.mp rfl
    rcases hmal with hm1 | hm2
    · rw [(pureSail_getArchPerms rs1_cap s (some p1) s hp1).2.1.1] at hm1; cases hm1
    · rw [(pureSail_getArchPerms rs2_cap s (some p2) s hp2).2.1.1] at hm2; cases hm2

/-- **Edge Case 2 — Zero-Length Capability Outside Bounds Clears Tag**:
    If `rs2_cap` is a zero-length capability `[b, b)` with `b < b1 ∨ t1 < b`,
    `YBLD` ALWAYS clears the tag (`t = false`). -/
theorem execute_YBLD_zero_len_outside_clears_tag (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability) (b b1 t1 : Nat)
    (hrs1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrs2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hb1 : capBounds rs1_cap = some (b1, t1))
    (hb2 : capBounds rs2_cap = some (b, b))
    (hout : b < b1 ∨ t1 < b)
    (hrun : (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    (wY_bits rd { rs2_cap with tag := false }).run s = .ok () s' := by
  obtain ⟨t, hw, hiff⟩ := execute_YBLD_tag_iff rd rs1 rs2 s s' rs1_cap rs2_cap hrs1 hrs2 hrun
  cases t with
  | false => exact hw
  | true =>
    obtain ⟨_, _, ⟨_, _, _, _, h2, h1, hle1, hle2⟩, _⟩ := hiff.mp rfl
    rw [hb2] at h2; rw [hb1] at h1; cases h2; cases h1; omega

/-- **Edge Case 3 — Extra Software-Defined Permission (`sd_perms`) Clears Tag**:
    If `rs2_cap.sd_perms` has any bit set that `rs1_cap.sd_perms` does not,
    `YBLD` ALWAYS clears the tag (`t = false`). -/
theorem execute_YBLD_sd_perms_superset_clears_tag (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability)
    (hrs1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrs2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hsd : (rs2_cap.sd_perms &&& rs1_cap.sd_perms) ≠ rs2_cap.sd_perms)
    (hrun : (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    (wY_bits rd { rs2_cap with tag := false }).run s = .ok () s' := by
  obtain ⟨t, hw, hiff⟩ := execute_YBLD_tag_iff rd rs1 rs2 s s' rs1_cap rs2_cap hrs1 hrs2 hrun
  cases t with
  | false => exact hw
  | true => exact absurd (hiff.mp rfl).2.2.2.2.2.1 hsd

/-- **Edge Case 4 — `YBLD` Preserves `rs2_cap.sealed` (Can Rebuild a Sealed Sentry)**:
    When `rs1_cap` is a valid unsealed superset and `rs2_cap` is a valid sealed
    subset (e.g., an untagged sealed sentry), `YBLD` produces a tagged sealed
    capability `{ rs2_cap with tag := true }`. -/
theorem execute_YBLD_can_build_sealed_sentry (rd rs1 rs2 : regidx) (s : State)
    (rs1_cap rs2_cap : Capability) (s' : State)
    (hrs1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (hrs2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (htag1 : rs1_cap.tag = true) (huns1 : rs1_cap.sealed = false)
    (hseal2 : rs2_cap.sealed = true)
    (hsub : (capIsSubset rs2_cap rs1_cap).run s = .ok true s)
    (hw : (wY_bits rd { rs2_cap with tag := true }).run s = .ok () s') :
    (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧
    ({ rs2_cap with tag := true }).sealed = true := by
  refine ⟨?_, hseal2⟩
  have hcond : ((pure rs1_cap.tag : SailM Bool) <&&>
      ((pure (Functions.not (capIsSealed rs1_cap)) : SailM Bool) <&&> capIsSubset rs2_cap rs1_cap)).run s =
      .ok true s := by
    rw [htag1, andM_pure_true, show Functions.not (capIsSealed rs1_cap) = true by simp [capIsSealed, Functions.not, huns1],
        andM_pure_true, hsub]
  unfold execute_YBLD
  rw [esm_bind_ok hrs1, esm_bind_ok hrs2, esm_bind_ok hcond, esm_bind_ok hw]
  rfl

end CheriProofs
