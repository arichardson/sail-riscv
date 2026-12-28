/-
  CheriProofs.VmemCongruence
  ==========================
  Concrete virtual-memory, PMP, PMA, and CLINT/MMIO isolation proofs under Svade
  (`plat_enable_dirty_update = false`).

  Main results:
    1. `InitialVmemSafe` and `InitialSharedVmemSafe`: initial translation soundness on `s0`
       and `emptyTlbState s0` plus `PtTreeProtected` (every reachable page-table entry lies
       outside `SandboxPAddr` and outside readable MMIO/CLINT).
    2. `mstatus` / `CtrlRegsEq` congruence helpers (`MstatusControlFieldsEq`),
       PMP/PMA/CLINT/MMIO/PTE, and `pt_walk` congruence proofs under Svade.
    3. Main `translateAddr` congruence and sub-page soundness theorems build on
       these helpers in `CheriProofs.VmemIsolation`.
-/

import CheriProofs.CtrlAndMemSafety
import CheriProofs.LocalCapNonLeakage

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open virtaddr physaddr

/-! ### 1. Initial Virtual-Memory Safety Predicates -/

/-- Copy of `s0` with an all-empty hardware TLB (representing post-flush translation walks). -/
def emptyTlbState (s0 : State) : State :=
  { s0 with regs := s0.regs.insert Register.tlb (Vector.replicate 64 none) }

/-- A PTE slot `[pteAddr, pteAddr + pteSize)` lies outside readable CLINT/HTIF MMIO, does not
    wrap mod `2^64`, and has all bytes outside `SandboxPAddr`. -/
def PteOutside (SandboxPAddr : BitVec 64 → Prop) (s0 : State)
    (pteAddr : physaddr) (pteSize : Nat) : Prop :=
  (within_mmio_readable pteAddr pteSize).run s0 = .ok false s0 ∧
  (bits_of_physaddr pteAddr).toNat + pteSize ≤ 2 ^ 64 ∧
  ∀ k < pteSize, ¬ SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr pteAddr).toNat + k))

/-- Byte-level PTE physical address formula matching `pt_walk` (encoded purely over `Nat`
    to avoid dependent `BitVec` casts across `sv_width = 32` vs `sv_width ∈ {39, 48, 57}`). -/
def pteEntryAddr (sv_width pt_base idx : Nat) : physaddr :=
  let entries := if sv_width = 32 then 1024 else 512
  let pte_size := if sv_width = 32 then 4 else 8
  Physaddr (BitVec.ofNat 64 ((pt_base * entries + idx) * pte_size))

/-- Recursive protection invariant over every PTE reachable from `(sv_width, pt_base, level)`
    in `s0`: every entry at the current level satisfies `PteOutside`, and every valid pointer
    entry leads to a protected subtree at `level - 1`. -/
def PtTreeProtectedAt (SandboxPAddr : BitVec 64 → Prop) (s0 : State)
    (sv_width : Nat) (pt_base : Nat) : Nat → Prop
  | 0 =>
    let entries := if sv_width = 32 then 1024 else 512
    let pte_size := if sv_width = 32 then 4 else 8
    ∀ idx < entries, PteOutside SandboxPAddr s0 (pteEntryAddr sv_width pt_base idx) pte_size
  | level + 1 =>
    let entries := if sv_width = 32 then 1024 else 512
    let pte_size := if sv_width = 32 then 4 else 8
    ∀ idx < entries,
      let pa := pteEntryAddr sv_width pt_base idx
      PteOutside SandboxPAddr s0 pa pte_size ∧
      ∀ (pte : BitVec (8 * pte_size)) (s1 : State),
        (read_pte pa pte_size).run s0 = .ok (.Ok pte) s1 →
        (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0))
          (ext_bits_of_PTE pte)).run s0 = .ok false s0 →
        pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = true →
        PtTreeProtectedAt SandboxPAddr s0 sv_width (PPN_of_PTE pte).toNat level

/-- Initial paging level for `sv_width ∈ {32, 39, 48, 57}`. -/
def svInitialLevel (sv_width : Nat) : Nat :=
  if sv_width == 32 then 1 else if sv_width == 39 then 2 else if sv_width == 48 then 3 else 4

/-- Every paged translation mode reachable under `effectivePrivilege` and `translationMode` in `s0`
    has a page-table tree completely outside `SandboxPAddr` and readable MMIO/CLINT. -/
def PtTreeProtected (SandboxPAddr : BitVec 64 → Prop) (s0 : State) : Prop :=
  ∀ (ac : AccessType ext_access_type) (m : BitVec 64) (p effPriv : Privilege)
    (mode : SATPMode) (sv_width : Nat)
    (satp_sxlen : BitVec (if (sv_width = 32 : Bool) then 32 else 64)),
    s0.regs.get? Register.mstatus = some m →
    (cur_privilege ()).run s0 = .ok p s0 →
    (effectivePrivilege ac m p).run s0 = .ok effPriv s0 →
    (translationMode effPriv).run s0 = .ok mode s0 →
    mode ≠ .Bare →
    (satp_mode_width_forwards mode).run s0 = .ok (sv_width : Int) s0 →
    (get_satp sv_width).run s0 = .ok satp_sxlen s0 →
    PtTreeProtectedAt SandboxPAddr s0 sv_width (satp_to_ppn satp_sxlen).toNat (svInitialLevel sv_width)

/-- Pointwise translation soundness: every succeeding `translateAddr` from `V` lands in `P`. -/
def PointwiseTranslateOk (V P : BitVec 64 → Prop) (s : State) : Prop :=
  ∀ (va : BitVec 64) (ac : AccessType ext_access_type)
    (pa : BitVec 64) (pbmt : PBMT) (ep : ext_ptw) (s' : State),
    V va →
    (translateAddr (Virtaddr va) ac).run s = .ok (.Ok (Physaddr pa, pbmt, ep)) s' →
    P pa

/-- Reverse pointwise translation soundness: every succeeding `translateAddr` landing in `P`
    originates from `V`. -/
def ReverseTranslateOk (V P : BitVec 64 → Prop) (s : State) : Prop :=
  ∀ (va : BitVec 64) (ac : AccessType ext_access_type)
    (pa : BitVec 64) (pbmt : PBMT) (ep : ext_ptw) (s' : State),
    (translateAddr (Virtaddr va) ac).run s = .ok (.Ok (Physaddr pa, pbmt, ep)) s' →
    P pa →
    V va

/-- Concrete initial virtual-memory safety assumption for sandbox isolation:
    the page-table tree lies outside `SandboxPAddr` and readable MMIO/CLINT, and both `s0`
    (warm TLB) and `emptyTlbState s0` (post-flush walk) map `SandboxVAddr` into `SandboxPAddr`. -/
structure InitialVmemSafe (SandboxVAddr SandboxPAddr : BitVec 64 → Prop) (s0 : State) : Prop where
  ptTreeProtected : PtTreeProtected SandboxPAddr s0
  translateOk : PointwiseTranslateOk SandboxVAddr SandboxPAddr s0
  emptyTlbTranslateOk : PointwiseTranslateOk SandboxVAddr SandboxPAddr (emptyTlbState s0)

/-- Concrete initial virtual-memory safety assumption for shared non-leakage regions. -/
structure InitialSharedVmemSafe (SharedVAddr SharedPAddr : BitVec 64 → Prop) (s0 : State) : Prop where
  reverseTranslateOk : ReverseTranslateOk SharedVAddr SharedPAddr s0
  emptyTlbReverseTranslateOk : ReverseTranslateOk SharedVAddr SharedPAddr (emptyTlbState s0)

/-! ### 2. Local `StateEq` & `PureSail` Helpers -/

private theorem pureSail_architecture_backwards (b : BitVec 2) :
    PureSail (architecture_backwards b) := by
  intro s a s' hr
  unfold architecture_backwards at hr
  split at hr
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
    | exact False.elim (internal_error_not_ok hr)

private theorem pureSail_privLevel_of_bits (b : BitVec 2) :
    PureSail (privLevel_of_bits b) := by
  intro s a s' hr
  unfold privLevel_of_bits privLevel_bits_backwards at hr
  split at hr
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
    | exact False.elim (internal_error_not_ok hr)

private theorem pureSail_pte_rwxu_permission_ok (ac : AccessType ext_access_type)
    (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) :
    PureSail (pte_rwxu_permission_ok ac priv mxr do_sum pte) := by
  intro s a s' hr
  unfold pte_rwxu_permission_ok at hr ⊢
  cases ac <;> cases priv <;> dsimp only at hr ⊢
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
    | exact False.elim (internal_error_not_ok hr)
    | (cases ‹ext_access_type› <;> first
        | (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
        | exact False.elim (internal_error_not_ok hr))
    | (cases ‹CacheAccessType› <;> first
        | (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
        | exact False.elim (internal_error_not_ok hr))

private theorem pureSail_pmpCheckRWX (ent : BitVec 8) (acc : AccessType ext_access_type) :
    PureSail (pmpCheckRWX ent acc) := by
  intro s a s' hr
  unfold pmpCheckRWX at hr ⊢
  cases acc with
  | Cache c =>
    cases c with
    | Zero => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩
    | _ => exact False.elim (internal_error_not_ok hr)
  | _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩

private theorem pureSail_accessToFault (acc : AccessType ext_access_type) :
    PureSail (accessToFault acc) := by
  intro s a s' hr
  unfold accessToFault at hr ⊢
  cases acc with
  | Cache c =>
    cases c with
    | Zero => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩
    | _ => exact False.elim (internal_error_not_ok hr)
  | _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩

private theorem pureSail_pmpMatchAddr (paddr : physaddr) (width : BitVec 64)
    (ent : BitVec 8) (pmpaddr prev_pmpaddr : BitVec 64) :
    PureSail (pmpMatchAddr paddr width ent pmpaddr prev_pmpaddr) := by
  intro s a s' hr
  cases paddr with | Physaddr addr =>
  unfold pmpMatchAddr at hr ⊢
  dsimp only at hr ⊢
  cases hmt : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A ent) with
  | OFF =>
    rw [hmt] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩
  | TOR =>
    rw [hmt] at hr
    by_cases hcmp : zopz0zKzJ_u prev_pmpaddr pmpaddr = true
    · simp only [hcmp, ↓reduceIte] at hr ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩
  | NA4 =>
    rw [hmt] at hr
    sail_step hr => _, sa, ha
    obtain ⟨hcond, hsa⟩ := sail_assert_ok_elim ha
    rw [hsa] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr
    refine ⟨rfl, trivial, fun s2 => ?_⟩
    have hz : Functions.sys_pmp_grain = 0 := by simpa using hcond
    simp [sail_assert, PreSail.sail_assert, hz, EStateM.run, pure, Bind.bind, EStateM.bind, EStateM.pure]
  | NAPOT =>
    rw [hmt] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩

theorem pureSail_satp_mode_width_forwards (m : SATPMode) :
    PureSail (satp_mode_width_forwards m) (fun w => w = 32 ∨ w = 39 ∨ w = 48 ∨ w = 57) := by
  intro s a s' hr
  unfold satp_mode_width_forwards at hr ⊢
  cases m with
  | Sv32 => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, Or.inl rfl, fun _ => rfl⟩
  | Sv39 => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, Or.inr (Or.inl rfl), fun _ => rfl⟩
  | Sv48 => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl)), fun _ => rfl⟩
  | Sv57 => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, Or.inr (Or.inr (Or.inr rfl)), fun _ => rfl⟩
  | Bare =>
    sail_step hr => _, _, ha
    exact False.elim (by cases (sail_assert_ok_elim ha).1)

theorem tlb_hash_lt (sv_width : Nat) (vpn : BitVec (sv_width - 12)) :
    tlb_hash sv_width vpn < 64 := by
  unfold tlb_hash
  have hlt := (Sail.BitVec.extractLsb vpn 5 0).isLt
  have : ((5 : Int) - 0 + 1).toNat = 6 := by decide
  simpa [BitVec.toNatInt] using hlt

/-! ### 3. `mstatus` Control-Bit & `CtrlRegsEq` Congruence Helpers -/

private theorem mstatusCtrlMask_testBit (i : Nat) (hi : i < 64)
    (h1 : i ≠ 9) (h2 : i ≠ 10) (h3 : i ≠ 13) (h4 : i ≠ 14) (h5 : i ≠ 63) :
    mstatusCtrlMask.getLsbD i = true := by
  have hcheck : ∀ (k : Fin 64), k.val ≠ 9 → k.val ≠ 10 → k.val ≠ 13 → k.val ≠ 14 → k.val ≠ 63 →
      mstatusCtrlMask.getLsbD k.val = true := by
    decide
  exact hcheck ⟨i, hi⟩ h1 h2 h3 h4 h5

private theorem mstatus_ctrl_bit_eq {s0 s : State} {m0 m : BitVec 64}
    (hms : MstatusCtrlEq s0 s)
    (h0 : s0.regs.get? Register.mstatus = some m0)
    (h1 : s.regs.get? Register.mstatus = some m)
    (i : Nat) (hi : i < 64)
    (hne9 : i ≠ 9) (hne10 : i ≠ 10) (hne13 : i ≠ 13) (hne14 : i ≠ 14) (hne63 : i ≠ 63) :
    m.getLsbD i = m0.getLsbD i := by
  unfold MstatusCtrlEq at hms
  rw [h0, h1] at hms
  have heq : m0 &&& mstatusCtrlMask = m &&& mstatusCtrlMask := Option.some.inj hms
  have hb := congrArg (fun bv => bv.getLsbD i) heq
  simp only [BitVec.getLsbD_and, mstatusCtrlMask_testBit i hi hne9 hne10 hne13 hne14 hne63,
             Bool.and_true] at hb
  exact hb.symm

private theorem mstatus_extract_eq_of_ctrl {s0 s : State} {m0 m : BitVec 64}
    (hms : MstatusCtrlEq s0 s)
    (h0 : s0.regs.get? Register.mstatus = some m0)
    (h1 : s.regs.get? Register.mstatus = some m)
    (hi lo : Nat)
    (hdisj : ∀ i, i < hi - lo + 1 →
      lo + i < 64 ∧ lo + i ≠ 9 ∧ lo + i ≠ 10 ∧ lo + i ≠ 13 ∧ lo + i ≠ 14 ∧ lo + i ≠ 63) :
    Sail.BitVec.extractLsb m hi lo = Sail.BitVec.extractLsb m0 hi lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have ⟨hlt, h9, h10, h13, h14, h63⟩ := hdisj i hi'
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, hi', decide_true, Bool.true_and]
  exact mstatus_ctrl_bit_eq hms h0 h1 (lo + i) hlt h9 h10 h13 h14 h63

/-- Equality of all `mstatus` control fields that affect address translation, privilege, and CHERI virtual-memory gating. -/
structure MstatusControlFieldsEq (m m0 : BitVec 64) : Prop where
  mprv : _get_Mstatus_MPRV m = _get_Mstatus_MPRV m0
  mpp  : _get_Mstatus_MPP m = _get_Mstatus_MPP m0
  mxr  : _get_Mstatus_MXR m = _get_Mstatus_MXR m0
  sum  : _get_Mstatus_SUM m = _get_Mstatus_SUM m0
  sxl  : _get_Mstatus_SXL m = _get_Mstatus_SXL m0
  yrge : _get_Mstatus_YRGE m = _get_Mstatus_YRGE m0
  uyrg : _get_Mstatus_UYRG m = _get_Mstatus_UYRG m0
  syrg : _get_Mstatus_SYRG m = _get_Mstatus_SYRG m0

theorem mstatus_get_fields_eq {s0 s : State} {m0 m : BitVec 64}
    (hms : MstatusCtrlEq s0 s)
    (h0 : s0.regs.get? Register.mstatus = some m0)
    (h1 : s.regs.get? Register.mstatus = some m) :
    MstatusControlFieldsEq m m0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mstatus_extract_eq_of_ctrl hms h0 h1 17 17 (by decide)
  · exact mstatus_extract_eq_of_ctrl hms h0 h1 12 11 (by decide)
  · exact mstatus_extract_eq_of_ctrl hms h0 h1 19 19 (by decide)
  · exact mstatus_extract_eq_of_ctrl hms h0 h1 18 18 (by decide)
  · exact mstatus_extract_eq_of_ctrl hms h0 h1 35 34 (by decide)
  · exact mstatus_extract_eq_of_ctrl hms h0 h1 (64 - 5) (64 - 5) (by decide)
  · exact mstatus_extract_eq_of_ctrl hms h0 h1 (64 - 3) (64 - 3) (by decide)
  · exact mstatus_extract_eq_of_ctrl hms h0 h1 (64 - 4) (64 - 4) (by decide)

private theorem pure_andM_congr {s s0 : State} {c : Bool} {m : SailM Bool}
    (hm : ∀ b, m.run s = .ok b s → m.run s0 = .ok b s0) {b : Bool}
    (hr : ((pure c : SailM Bool) <&&> m).run s = .ok b s) :
    ((pure c : SailM Bool) <&&> m).run s0 = .ok b s0 := by
  cases c with
  | false =>
    rcases andM_ok_elim hr with ⟨_, rfl⟩ | ⟨_, h1, _⟩
    · simp [andM, toBool, Pure.pure, Bind.bind, EStateM.run, EStateM.bind, EStateM.pure]
    · cases (pure_ok_iff.mp h1).1
  | true =>
    rcases andM_ok_elim hr with ⟨h1, _⟩ | ⟨sa, h1, h2⟩
    · cases (pure_ok_iff.mp h1).1
    · rw [(pure_ok_iff.mp h1).2.symm] at h2
      have h20 := hm b h2
      simp only [andM, toBool, Pure.pure, Bind.bind, EStateM.run, EStateM.bind, EStateM.pure]
      exact h20

private theorem pure_orM_congr {s s0 : State} {c : Bool} {m : SailM Bool}
    (hm : ∀ b, m.run s = .ok b s → m.run s0 = .ok b s0) {b : Bool}
    (hr : ((pure c : SailM Bool) <||> m).run s = .ok b s) :
    ((pure c : SailM Bool) <||> m).run s0 = .ok b s0 := by
  cases c with
  | true =>
    rcases orM_ok_elim hr with ⟨_, rfl⟩ | ⟨_, h1, _⟩
    · simp [orM, toBool, Pure.pure, Bind.bind, EStateM.run, EStateM.bind, EStateM.pure]
    · cases (pure_ok_iff.mp h1).1
  | false =>
    rcases orM_ok_elim hr with ⟨h1, _⟩ | ⟨sa, h1, h2⟩
    · cases (pure_ok_iff.mp h1).1
    · rw [(pure_ok_iff.mp h1).2.symm] at h2
      have h20 := hm b h2
      simp only [orM, toBool, Pure.pure, Bind.bind, EStateM.run, EStateM.bind, EStateM.pure]
      exact h20

private theorem readReg_ctrl_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (r : Register) (hr : isCtrlReg r = true) {v : RegisterType r} {s1 : State}
    (hrun : (readReg r).run s = .ok v s1) :
    s1 = s ∧ (readReg r).run s0 = .ok v s0 := by
  obtain ⟨hget, hs1⟩ := readReg_ok_elim hrun
  rw [hctrl.regs r hr] at hget
  exact ⟨hs1, readReg_eval hget⟩

theorem mstatus_some_of_ctrl {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    {m : BitVec 64} (h : s.regs.get? Register.mstatus = some m) :
    ∃ m0, s0.regs.get? Register.mstatus = some m0 := by
  have hm := hctrl.2; unfold MstatusCtrlEq at hm; rw [h] at hm
  cases hg0 : s0.regs.get? Register.mstatus with
  | none => rw [hg0] at hm; cases hm
  | some m0 => exact ⟨m0, rfl⟩

theorem cur_privilege_ctrl_congr {s0 s : State}
    (hdbg : s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    {p : Privilege} (hrun : (cur_privilege ()).run s = .ok p s) :
    (cur_privilege ()).run s0 = .ok p s0 := by
  unfold cur_privilege at hrun ⊢
  sail_step hrun => dbg, s1, hdbg_r
  obtain ⟨hgd, hs1⟩ := readReg_ok_elim hdbg_r; rw [hs1] at hrun
  rw [hdbg] at hgd
  simp only [esm_bind_ok (readReg_eval hgd)]
  cases dbg with
  | true => exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | false =>
    obtain ⟨hgp, _⟩ := readReg_ok_elim hrun
    rw [hpriv] at hgp
    exact readReg_eval hgp

theorem effectivePrivilege_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (ac : AccessType ext_access_type) {m0 m : BitVec 64} (p : Privilege)
    (h0 : s0.regs.get? Register.mstatus = some m0)
    (h1 : s.regs.get? Register.mstatus = some m)
    {ep : Privilege} (hrun : (effectivePrivilege ac m p).run s = .ok ep s) :
    (effectivePrivilege ac m0 p).run s0 = .ok ep s0 := by
  obtain ⟨hmprv, hmpp, _⟩ := mstatus_get_fields_eq hctrl.2 h0 h1
  unfold effectivePrivilege at hrun ⊢
  rw [hmprv, hmpp] at hrun
  by_cases hc1 : (ac != AccessType.InstructionFetch () && _get_Mstatus_MPRV m0 == 1#1) = true
  · simp only [hc1, ↓reduceIte] at hrun ⊢
    exact (pureSail_privLevel_of_bits _).transfer hrun s0
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    exact (pure_ok_iff.mp hrun).1 ▸ rfl

private theorem currentlyEnabled_vmem_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (ext : extension)
    (hext : ext = .Ext_Zicsr ∨ ext = .Ext_S ∨ ext = .Ext_Svbare ∨ ext = .Ext_Sv32 ∨
            ext = .Ext_Sv39 ∨ ext = .Ext_Sv48 ∨ ext = .Ext_Sv57 ∨
            ext = .Ext_Svnapot ∨ ext = .Ext_Svpbmt)
    {b : Bool} (hrun : (currentlyEnabled ext).run s = .ok b s) :
    (currentlyEnabled ext).run s0 = .ok b s0 := by
  have hz : ∀ bv, (currentlyEnabled .Ext_Zicsr).run s = .ok bv s →
      (currentlyEnabled .Ext_Zicsr).run s0 = .ok bv s0 := by
    intro bv h; rw [currentlyEnabled.eq_def] at h ⊢; exact (pure_ok_iff.mp h).1 ▸ rfl
  have hs : ∀ bv, (currentlyEnabled .Ext_S).run s = .ok bv s →
      (currentlyEnabled .Ext_S).run s0 = .ok bv s0 := by
    intro bv h; rw [currentlyEnabled.eq_def] at h ⊢
    dsimp only at h ⊢
    refine pure_andM_congr (fun b' h' => ?_) h
    sail_step h' => mi, smi, hmi
    obtain ⟨hsmi, hmi0⟩ := readReg_ctrl_congr hctrl Register.misa (by decide) hmi
    rw [hsmi] at h'
    simp only [esm_bind_ok hmi0]
    exact pure_andM_congr (fun b'' hb'' => hz b'' hb'') h'
  have hsv39 : ∀ bv, (currentlyEnabled .Ext_Sv39).run s = .ok bv s →
      (currentlyEnabled .Ext_Sv39).run s0 = .ok bv s0 := by
    intro bv h; rw [currentlyEnabled.eq_def] at h ⊢; dsimp only at h ⊢
    exact pure_andM_congr (fun b' hb => hs b' hb) h
  rcases hext with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hz b hrun
  · exact hs b hrun
  · rw [currentlyEnabled.eq_def] at hrun ⊢; dsimp only at hrun ⊢; exact hs b hrun
  · rw [currentlyEnabled.eq_def] at hrun ⊢; dsimp only at hrun ⊢; exact pure_andM_congr (fun b' hb => hs b' hb) hrun
  · exact hsv39 b hrun
  · rw [currentlyEnabled.eq_def] at hrun ⊢; dsimp only at hrun ⊢; exact pure_andM_congr (fun b' hb => hs b' hb) hrun
  · rw [currentlyEnabled.eq_def] at hrun ⊢; dsimp only at hrun ⊢; exact pure_andM_congr (fun b' hb => hs b' hb) hrun
  · rw [currentlyEnabled.eq_def] at hrun ⊢; dsimp only at hrun ⊢; exact pure_andM_congr (fun b' hb => hsv39 b' hb) hrun
  · rw [currentlyEnabled.eq_def] at hrun ⊢; dsimp only at hrun ⊢
    sail_step hrun => me, sme, hme
    obtain ⟨hsme, hme0⟩ := readReg_ctrl_congr hctrl Register.menvcfg (by decide) hme
    rw [hsme] at hrun
    simp only [esm_bind_ok hme0]; exact (pure_ok_iff.mp hrun).1 ▸ rfl

theorem translationMode_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (priv : Privilege) {mode : SATPMode} (hrun : (translationMode priv).run s = .ok mode s) :
    (translationMode priv).run s0 = .ok mode s0 := by
  unfold translationMode at hrun ⊢
  cases priv with
  | Machine => exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | Supervisor | User =>
    dsimp only at hrun ⊢
    rw [ite_eq_right (by decide)] at hrun ⊢
    sail_step hrun => m, sm, hm
    obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; rw [hsm] at hrun
    obtain ⟨m0, hgm0⟩ := mstatus_some_of_ctrl hctrl hgm
    have hm0 : (readReg Register.mstatus).run s0 = .ok m0 s0 := readReg_eval hgm0
    have hsxl := (mstatus_get_fields_eq hctrl.2 hgm0 hgm).sxl
    rw [esm_bind_ok hm0]
    unfold get_mstatus_SXL at hrun ⊢
    rw [hsxl] at hrun
    sail_step hrun => arch, sarch, harch
    rw [(pureSail_architecture_backwards _).stateEq harch] at hrun
    simp only [esm_bind_ok ((pureSail_architecture_backwards _).transfer harch s0)]
    cases arch with
    | RV64 =>
      dsimp only at hrun ⊢
      simp only [bind_assoc] at hrun ⊢
      sail_step hrun => _, sa, ha; have hsa := (sail_assert_ok_elim ha).2; subst sa
      have ha0 : (sail_assert (Functions.xlen ≥b 64) "riscv_vmem.sail:178.25-178.26").run s0 = .ok () s0 := by
        unfold sail_assert PreSail.sail_assert
        simp only [(sail_assert_ok_elim ha).1, ↓reduceIte]; rfl
      sail_step hrun => satp_v, ssatp, hsatp
      obtain ⟨hss, hsatp0⟩ := readReg_ctrl_congr hctrl Register.satp (by decide) hsatp
      subst ssatp
      simp only [pure_bind] at hrun
      simp only [esm_bind_ok ha0, esm_bind_ok hsatp0, pure_bind]
      cases hsm : satpMode_of_bits .RV64 (_get_Satp64_Mode (Mk_Satp64 satp_v)) with
      | some _ => simp only [hsm] at hrun; exact (pure_ok_iff.mp hrun).1 ▸ rfl
      | none => simp only [hsm] at hrun; exact False.elim (internal_error_not_ok hrun)
    | RV32 =>
      dsimp only at hrun ⊢
      simp only [bind_assoc] at hrun ⊢
      sail_step hrun => satp_v, ssatp, hsatp
      obtain ⟨hss, hsatp0⟩ := readReg_ctrl_congr hctrl Register.satp (by decide) hsatp
      subst ssatp
      simp only [pure_bind] at hrun
      simp only [esm_bind_ok hsatp0, pure_bind]
      cases hsm : satpMode_of_bits .RV32 (0b000#3 +++ _get_Satp32_Mode (Mk_Satp32 (Sail.BitVec.extractLsb satp_v 31 0))) with
      | some _ => simp only [hsm] at hrun; exact (pure_ok_iff.mp hrun).1 ▸ rfl
      | none => simp only [hsm] at hrun; exact False.elim (internal_error_not_ok hrun)
    | RV128 =>
      dsimp only at hrun
      sail_step hrun => _, _, herr
      exact False.elim (internal_error_not_ok herr)

theorem get_satp_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (sv_width : Nat) {v : BitVec (if (sv_width = 32 : Bool) then 32 else 64)}
    (hrun : (get_satp sv_width).run s = .ok v s) :
    (get_satp sv_width).run s0 = .ok v s0 := by
  unfold get_satp at hrun ⊢
  sail_step hrun => _, sa, ha
  obtain ⟨hcond, hsa⟩ := sail_assert_ok_elim ha
  rw [hsa] at hrun
  have ha0 : (sail_assert (sv_width == 32 || Functions.xlen == 64) "riscv_vmem.sail:329.30-329.31").run s0 = .ok () s0 := by
    have hcond_b : (sv_width == 32 || Functions.xlen == 64) = true := hcond
    unfold sail_assert PreSail.sail_assert
    simp only [hcond_b, ↓reduceIte]; rfl
  simp only [esm_bind_ok ha0]
  by_cases h32 : (sv_width == 32) = true
  · simp only [h32, ↓reduceIte] at hrun ⊢
    sail_step hrun => sv, ssv, hsv
    obtain ⟨hssv, hsv0⟩ := readReg_ctrl_congr hctrl Register.satp (by decide) hsv
    rw [hssv] at hrun
    simp only [esm_bind_ok hsv0]
    exact (pure_ok_iff.mp hrun).1 ▸ rfl
  · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    sail_step hrun => sv, ssv, hsv
    obtain ⟨hssv, hsv0⟩ := readReg_ctrl_congr hctrl Register.satp (by decide) hsv
    rw [hssv] at hrun
    simp only [esm_bind_ok hsv0]
    exact (pure_ok_iff.mp hrun).1 ▸ rfl

/-! ### 4. PMP, PMA, CLINT/MMIO, PTE, and `pt_walk` Congruence -/

private theorem pmpReadAddrReg_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (n : Nat) {v : BitVec 64} (hrun : (pmpReadAddrReg n).run s = .ok v s) :
    (pmpReadAddrReg n).run s0 = .ok v s0 := by
  unfold pmpReadAddrReg at hrun ⊢
  sail_step hrun => cfg, scfg, hcfg
  obtain ⟨hscfg, hcfg0⟩ := readReg_ctrl_congr hctrl Register.pmpcfg_n (by decide) hcfg
  rw [hscfg] at hrun
  sail_step hrun => mt, smt, hmt; rw [(pure_ok_iff.mp hmt).2.symm] at hrun
  sail_step hrun => arr, sarr, harr
  obtain ⟨hsarr, harr0⟩ := readReg_ctrl_congr hctrl Register.pmpaddr_n (by decide) harr
  rw [hsarr] at hrun
  sail_step hrun => pa, spa, hpa; rw [(pure_ok_iff.mp hpa).2.symm] at hrun
  have hmt0 : (pure (_get_Pmpcfg_ent_A cfg[n]!) : SailM _).run s0 = .ok mt s0 := (pure_ok_iff.mp hmt).1 ▸ rfl
  have hpa0 : (pure arr[n]! : SailM _).run s0 = .ok pa s0 := (pure_ok_iff.mp hpa).1 ▸ rfl
  simp only [esm_bind_ok hcfg0, esm_bind_ok hmt0, esm_bind_ok harr0, esm_bind_ok hpa0]
  dsimp only at hrun ⊢
  have hb : ∀ (b : BitVec 1), b = 0#1 ∨ b = 1#1 := fun b => by
    have hlt : b.toNat < 2 := b.isLt
    by_cases h : b.toNat = 0
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq (by change b.toNat = 1; omega)
  rcases hb (BitVec.access mt 1) with hmt1 | hmt1 <;> simp only [hmt1] at hrun ⊢
  · by_cases hg : (Functions.sys_pmp_grain ≥b 1) = true <;>
      simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun ⊢ <;>
      exact (pure_ok_iff.mp hrun).1 ▸ rfl
  · by_cases hg : (Functions.sys_pmp_grain ≥b 2) = true <;>
      simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun ⊢ <;>
      exact (pure_ok_iff.mp hrun).1 ▸ rfl

theorem exceptT_bind_ok {ε α β : Type} {m : SailME ε α} {k : α → SailME ε β}
    {a : α} {s : State} (h : (ExceptT.run m).run s = .ok (.ok a) s) :
    (ExceptT.run (m >>= k)).run s = (ExceptT.run (k a)).run s := by
  change EStateM.bind m (ExceptT.bindCont k) s = k a s
  simp only [EStateM.bind, show m s = .ok (.ok a) s from h, ExceptT.bindCont]

theorem exceptT_bind_err {ε α β : Type} {m : SailME ε α} {k : α → SailME ε β}
    {e : Sail.Error exception ⊕ ε} {s : State} (h : (ExceptT.run m).run s = .ok (.error e) s) :
    (ExceptT.run (m >>= k)).run s = .ok (.error e) s := by
  change EStateM.bind m (ExceptT.bindCont k) s = .ok (.error e) s
  simp only [EStateM.bind, show m s = .ok (.error e) s from h, ExceptT.bindCont]; rfl

private theorem stateEq_ite_throw_pure {ε : Type} (c : Bool) (e : ε) {s sm : State}
    {em : Except (Sail.Error exception ⊕ ε) Unit}
    (hm : (ExceptT.run (if c = true then (SailME.throw e : SailME ε Unit) else pure ())).run s = .ok em sm) :
    sm = s := by
  cases c <;> exact (pure_ok_iff.mp hm).2.symm

private theorem ite_throw_pure_split {ε : Type} (c : Bool) (e : ε) {s sm : State}
    {em : Except (Sail.Error exception ⊕ ε) Unit}
    (hm : (ExceptT.run (if c = true then (SailME.throw e : SailME ε Unit) else pure ())).run s = .ok em sm) :
    sm = s ∧ ((c = true ∧ em = .error (.inr e)) ∨ (c = false ∧ em = .ok ())) := by
  cases c <;> (obtain ⟨he, hs⟩ := pure_ok_iff.mp hm; exact ⟨hs.symm, by simp [he]⟩)

private theorem esm_bind_step {α β : Type} {m : SailM α} {k : α → SailM β}
    {s s0 s1 : State} {a : α} {b : β}
    (hm : s1 = s ∧ m.run s0 = .ok a s0)
    (hk : s1 = s → (k a).run s0 = .ok b s0) :
    (m >>= k).run s0 = .ok b s0 := by
  rw [esm_bind_ok hm.2]
  exact hk hm.1

private theorem sailME_run_congr {α : Type} {m : SailME α α} {s0 s : State} {res : α}
    (hst : ∀ e s', (ExceptT.run m).run s = .ok e s' → s' = s)
    (hcongr : ∀ e, (ExceptT.run m).run s = .ok e s → (ExceptT.run m).run s0 = .ok e s0)
    (hrun : (SailME.run m).run s = .ok res s) :
    (SailME.run m).run s0 = .ok res s0 := by
  unfold SailME.run PreSail.PreSailME.run at hrun ⊢
  sail_step hrun => e, s', he
  have hs' : s' = s := hst e s' he; subst s'
  rw [esm_bind_ok (hcongr e he)]
  cases e with
  | ok _ => exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | error err => cases err with | inl _ => cases hrun | inr _ => exact (pure_ok_iff.mp hrun).1 ▸ rfl

private theorem intRange_forIn_congr_ME {ε β : Type} {s s0 : State}
    (r : _root_.IntRange) (init : β) (f : Int → β → SailME ε (ForInStep β))
    (hstep_eq : ∀ i, i ∈ r → ∀ b step s', (ExceptT.run (f i b)).run s = .ok step s' → s' = s)
    (hcongr : ∀ i, i ∈ r → ∀ b step,
      (ExceptT.run (f i b)).run s = .ok step s →
      (ExceptT.run (f i b)).run s0 = .ok step s0)
    {out : Except (Sail.Error exception ⊕ ε) β}
    (hrun : (ExceptT.run (ForIn.forIn r init f)).run s = .ok out s) :
    (ExceptT.run (ForIn.forIn r init f)).run s0 = .ok out s0 := by
  have go : ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      (ExceptT.run (_root_.IntRange.forIn'.loop r (fun j _ acc => f j acc) b i hs)).run s = .ok out s →
      (ExceptT.run (_root_.IntRange.forIn'.loop r (fun j _ acc => f j acc) b i hs)).run s0 = .ok out s0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b i hs hk hl
      unfold _root_.IntRange.forIn'.loop at hl ⊢
      by_cases hmem : i ∈ r
      · simp only [hmem, ↓reduceDIte] at hl ⊢
        sail_step hl => e1, s1, h1
        have hs1 : s1 = s := hstep_eq i hmem b e1 s1 h1
        subst s1
        have h10 := hcongr i hmem b e1 h1
        cases e1 with
        | error e =>
          rw [exceptT_bind_err h10]
          exact (pure_ok_iff.mp hl).1 ▸ rfl
        | ok st =>
          rw [exceptT_bind_ok h10]
          dsimp only [ExceptT.bindCont] at hl
          cases st with
          | done _ => exact (pure_ok_iff.mp hl).1 ▸ rfl
          | yield b' =>
            have hpos := r.step_pos
            have hlt : (if r.step > 0 then (r.stop - (i + r.step) + 1).toNat else (i + r.step - r.stop + 1).toNat) < k := by
              rw [← hk]; split
              · rename_i hgt; have hm : r.start ≤ i ∧ i ≤ r.stop := by simpa [Membership.mem, hgt] using hmem.1
                omega
              · rename_i hle; have hm : r.stop ≤ i ∧ i ≤ r.start := by simpa [Membership.mem, hle] using hmem.1
                omega
            exact ih _ hlt b' (i + r.step) _ rfl hl
      · simp only [hmem, ↓reduceDIte] at hl ⊢
        exact (pure_ok_iff.mp hl).1 ▸ rfl
  exact go _ init r.start (by simp) rfl hrun

private theorem intRange_forIn_stateEq_ME {ε β : Type} {s : State}
    (r : _root_.IntRange) (init : β) (f : Int → β → SailME ε (ForInStep β))
    (hstep_eq : ∀ i, i ∈ r → ∀ b step s', (ExceptT.run (f i b)).run s = .ok step s' → s' = s)
    {out : Except (Sail.Error exception ⊕ ε) β} {s' : State}
    (hrun : (ExceptT.run (ForIn.forIn r init f)).run s = .ok out s') :
    s' = s := by
  have go : ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      (ExceptT.run (_root_.IntRange.forIn'.loop r (fun j _ acc => f j acc) b i hs)).run s = .ok out s' →
      s' = s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b i hs hk hl
      unfold _root_.IntRange.forIn'.loop at hl
      by_cases hmem : i ∈ r
      · simp only [hmem, ↓reduceDIte] at hl
        sail_step hl => e1, s1, h1
        have hs1 : s1 = s := hstep_eq i hmem b e1 s1 h1
        subst s1
        cases e1 with
        | error _ => exact (pure_ok_iff.mp hl).2.symm
        | ok st =>
          dsimp only [ExceptT.bindCont] at hl
          cases st with
          | done _ => exact (pure_ok_iff.mp hl).2.symm
          | yield b' =>
            have hpos := r.step_pos
            have hlt : (if r.step > 0 then (r.stop - (i + r.step) + 1).toNat else (i + r.step - r.stop + 1).toNat) < k := by
              rw [← hk]; split
              · rename_i hgt; have hm : r.start ≤ i ∧ i ≤ r.stop := by simpa [Membership.mem, hgt] using hmem.1
                omega
              · rename_i hle; have hm : r.stop ≤ i ∧ i ≤ r.start := by simpa [Membership.mem, hle] using hmem.1
                omega
            exact ih _ hlt b' (i + r.step) _ rfl hl
      · simp only [hmem, ↓reduceDIte] at hl
        exact (pure_ok_iff.mp hl).2.symm
  exact go _ init r.start (by simp) rfl hrun

private theorem liftM_sailME_stateEq {ε α : Type} {m : SailM α}
    {e : Except (Sail.Error exception ⊕ ε) α} {sa sb : State} (hst : StateEq m)
    (hr : (ExceptT.run (liftM m : SailME ε α)).run sa = .ok e sb) :
    ∃ a, sb = sa ∧ e = .ok a ∧ m.run sa = .ok a sa := by
  sail_step hr => a, s1, h1
  have hs1 := hst sa a s1 h1; subst s1
  obtain ⟨he, hsb⟩ := pure_ok_iff.mp hr
  exact ⟨a, hsb.symm, he.symm, h1⟩

private theorem liftM_sailME_ok {ε α : Type} {m : SailM α} {a : α} {s0 : State}
    (h : m.run s0 = .ok a s0) :
    (ExceptT.run (liftM m : SailME ε α)).run s0 = .ok (Except.ok a) s0 := by
  change (EStateM.bind m (fun x => EStateM.pure (Except.ok x))) s0 = .ok (Except.ok a) s0
  simp only [EStateM.bind, show m s0 = .ok a s0 from h]; rfl

private theorem pmpCheck_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (addr : physaddr) (width : Nat) (acc : AccessType ext_access_type) (priv : Privilege)
    {res : Option ExceptionType} (hrun : (pmpCheck addr width acc priv).run s = .ok res s) :
    (pmpCheck addr width acc priv).run s0 = .ok res s0 := by
  have htail_stateEq : ∀ (cfg : Pmpcfg_ent) (mt : pmpAddrMatch)
      (st : Except (Sail.Error exception ⊕ Option ExceptionType) (ForInStep Unit)) (sb : State),
      EStateM.run (ExceptT.run (match mt with
        | .PMP_NoMatch => pure (ForInStep.yield ())
        | .PMP_PartialMatch =>
          ((liftM (accessToFault acc) : SailME (Option ExceptionType) ExceptionType) >>= fun f =>
            pure (some f)) >>= fun e =>
          SailME.throw e >>= fun y => pure (ForInStep.yield y)
        | .PMP_Match =>
          ((liftM (pmpCheckRWX cfg acc) : SailME (Option ExceptionType) Bool) >>= fun rwx =>
            if (rwx || priv == Privilege.Machine && Functions.not (pmpLocked cfg)) = true then pure none
            else (liftM (accessToFault acc) : SailME (Option ExceptionType) ExceptionType) >>= fun f =>
              pure (some f)) >>= fun e =>
          SailME.throw e >>= fun y => pure (ForInStep.yield y) : SailME (Option ExceptionType) (ForInStep Unit))) s = .ok st sb →
      sb = s := by
    intro cfg mt st sb hr
    cases mt with
    | PMP_NoMatch => exact (pure_ok_iff.mp hr).2.symm
    | PMP_PartialMatch =>
      simp only [bind_assoc] at hr
      sail_step hr => ef, sf, hf
      obtain ⟨_, hsf, hef, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_accessToFault acc).toStateEq hf
      subst sf; subst hef; simp only [ExceptT.bindCont, pure_bind] at hr
      exact (pure_ok_iff.mp hr).2.symm
    | PMP_Match =>
      simp only [bind_assoc] at hr
      sail_step hr => erwx, srwx, hrwx
      obtain ⟨rwx, hsrwx, herwx, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpCheckRWX _ acc).toStateEq hrwx
      subst srwx; subst herwx; dsimp only [ExceptT.bindCont] at hr
      by_cases hcond : (rwx || priv == Privilege.Machine && Functions.not (pmpLocked cfg)) = true
      · simp only [hcond, ↓reduceIte, pure_bind] at hr
        exact (pure_ok_iff.mp hr).2.symm
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hr
        sail_step hr => ef, sf, hf
        obtain ⟨_, hsf, hef, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_accessToFault acc).toStateEq hf
        subst sf; subst hef; simp only [ExceptT.bindCont, pure_bind] at hr
        exact (pure_ok_iff.mp hr).2.symm
  have htail_congr : ∀ (cfg : Pmpcfg_ent) (mt : pmpAddrMatch)
      (st : Except (Sail.Error exception ⊕ Option ExceptionType) (ForInStep Unit)),
      EStateM.run (ExceptT.run (match mt with
        | .PMP_NoMatch => pure (ForInStep.yield ())
        | .PMP_PartialMatch =>
          ((liftM (accessToFault acc) : SailME (Option ExceptionType) ExceptionType) >>= fun f =>
            pure (some f)) >>= fun e =>
          SailME.throw e >>= fun y => pure (ForInStep.yield y)
        | .PMP_Match =>
          ((liftM (pmpCheckRWX cfg acc) : SailME (Option ExceptionType) Bool) >>= fun rwx =>
            if (rwx || priv == Privilege.Machine && Functions.not (pmpLocked cfg)) = true then pure none
            else (liftM (accessToFault acc) : SailME (Option ExceptionType) ExceptionType) >>= fun f =>
              pure (some f)) >>= fun e =>
          SailME.throw e >>= fun y => pure (ForInStep.yield y) : SailME (Option ExceptionType) (ForInStep Unit))) s = .ok st s →
      EStateM.run (ExceptT.run (match mt with
        | .PMP_NoMatch => pure (ForInStep.yield ())
        | .PMP_PartialMatch =>
          ((liftM (accessToFault acc) : SailME (Option ExceptionType) ExceptionType) >>= fun f =>
            pure (some f)) >>= fun e =>
          SailME.throw e >>= fun y => pure (ForInStep.yield y)
        | .PMP_Match =>
          ((liftM (pmpCheckRWX cfg acc) : SailME (Option ExceptionType) Bool) >>= fun rwx =>
            if (rwx || priv == Privilege.Machine && Functions.not (pmpLocked cfg)) = true then pure none
            else (liftM (accessToFault acc) : SailME (Option ExceptionType) ExceptionType) >>= fun f =>
              pure (some f)) >>= fun e =>
          SailME.throw e >>= fun y => pure (ForInStep.yield y) : SailME (Option ExceptionType) (ForInStep Unit))) s0 = .ok st s0 := by
    intro cfg mt st hr
    cases mt with
    | PMP_NoMatch => exact (pure_ok_iff.mp hr).1 ▸ rfl
    | PMP_PartialMatch =>
      simp only [bind_assoc] at hr ⊢
      sail_step hr => ef, sf, hf
      obtain ⟨f, hsf, hef, hfs⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_accessToFault acc).toStateEq hf
      subst sf; subst hef
      rw [exceptT_bind_ok (liftM_sailME_ok ((pureSail_accessToFault acc).transfer hfs s0))]
      simp only [ExceptT.bindCont, pure_bind] at hr ⊢
      exact (pure_ok_iff.mp hr).1 ▸ rfl
    | PMP_Match =>
      simp only [bind_assoc] at hr ⊢
      sail_step hr => erwx, srwx, hrwx
      obtain ⟨rwx, hsrwx, herwx, hrwxs⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpCheckRWX _ acc).toStateEq hrwx
      subst srwx; subst herwx
      rw [exceptT_bind_ok (liftM_sailME_ok ((pureSail_pmpCheckRWX _ acc).transfer hrwxs s0))]
      dsimp only [ExceptT.bindCont] at hr ⊢
      by_cases hcond : (rwx || priv == Privilege.Machine && Functions.not (pmpLocked cfg)) = true
      · simp only [hcond, ↓reduceIte, pure_bind] at hr ⊢
        exact (pure_ok_iff.mp hr).1 ▸ rfl
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hr ⊢
        sail_step hr => ef, sf, hf
        obtain ⟨f, hsf, hef, hfs⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_accessToFault acc).toStateEq hf
        subst sf; subst hef
        rw [exceptT_bind_ok (liftM_sailME_ok ((pureSail_accessToFault acc).transfer hfs s0))]
        simp only [ExceptT.bindCont, pure_bind] at hr ⊢
        exact (pure_ok_iff.mp hr).1 ▸ rfl
  unfold pmpCheck at hrun ⊢
  refine sailME_run_congr ?_ ?_ hrun
  · intro e_out s_out h_out
    sail_step h_out => e_loop, s_loop, h_loop
    have hs_loop : s_loop = s := intRange_forIn_stateEq_ME _ _ _ (fun i _ _ st sb hr => by
      dsimp only at hr
      by_cases hgt : (i >b 0) = true
      · simp only [hgt, ↓reduceIte] at hr
        sail_step hr => e1, s1, h1
        obtain ⟨prev, hs1, he1, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h1
        subst s1; subst he1; dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e2, s2, h2
        obtain ⟨arr, hs2, he2, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (StateEq.readReg _) h2
        subst s2; subst he2; simp only [ExceptT.bindCont, pure_bind] at hr
        sail_step hr => e3, s3, h3
        obtain ⟨pa, hs3, he3, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h3
        subst s3; subst he3; dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e4, s4, h4
        obtain ⟨mt, hs4, he4, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpMatchAddr _ _ _ _ _).toStateEq h4
        subst s4; subst he4; dsimp only [ExceptT.bindCont] at hr
        exact htail_stateEq arr[i]! mt st sb hr
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
        sail_step hr => e2, s2, h2
        obtain ⟨arr, hs2, he2, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (StateEq.readReg _) h2
        subst s2; subst he2; dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e3, s3, h3
        obtain ⟨pa, hs3, he3, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h3
        subst s3; subst he3; dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e4, s4, h4
        obtain ⟨mt, hs4, he4, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpMatchAddr _ _ _ _ _).toStateEq h4
        subst s4; subst he4; dsimp only [ExceptT.bindCont] at hr
        exact htail_stateEq arr[i]! mt st sb hr) h_loop
    subst s_loop
    cases e_loop with
    | error _ => exact (pure_ok_iff.mp h_out).2.symm
    | ok _ =>
      dsimp only [ExceptT.bindCont] at h_out
      by_cases hm : (priv == Privilege.Machine) = true
      · simp only [hm, ↓reduceIte] at h_out; exact (pure_ok_iff.mp h_out).2.symm
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h_out
        sail_step h_out => ef, sf, hf
        obtain ⟨_, hsf, _, _⟩ := liftM_sailME_stateEq (pureSail_accessToFault acc).toStateEq hf
        subst sf; cases ef <;> exact (pure_ok_iff.mp h_out).2.symm
  · intro e_out h_out
    sail_step h_out => e_loop, s_loop, h_loop
    have hs_loop : s_loop = s := intRange_forIn_stateEq_ME _ _ _ (fun i _ _ st sb hr => by
      dsimp only at hr
      by_cases hgt : (i >b 0) = true
      · simp only [hgt, ↓reduceIte] at hr
        sail_step hr => e1, s1, h1
        obtain ⟨prev, hs1, he1, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h1
        subst s1; subst he1; dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e2, s2, h2
        obtain ⟨arr, hs2, he2, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (StateEq.readReg _) h2
        subst s2; subst he2; simp only [ExceptT.bindCont, pure_bind] at hr
        sail_step hr => e3, s3, h3
        obtain ⟨pa, hs3, he3, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h3
        subst s3; subst he3; dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e4, s4, h4
        obtain ⟨mt, hs4, he4, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpMatchAddr _ _ _ _ _).toStateEq h4
        subst s4; subst he4; dsimp only [ExceptT.bindCont] at hr
        exact htail_stateEq arr[i]! mt st sb hr
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
        sail_step hr => e2, s2, h2
        obtain ⟨arr, hs2, he2, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (StateEq.readReg _) h2
        subst s2; subst he2; dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e3, s3, h3
        obtain ⟨pa, hs3, he3, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h3
        subst s3; subst he3; dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e4, s4, h4
        obtain ⟨mt, hs4, he4, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpMatchAddr _ _ _ _ _).toStateEq h4
        subst s4; subst he4; dsimp only [ExceptT.bindCont] at hr
        exact htail_stateEq arr[i]! mt st sb hr) h_loop
    subst s_loop
    have h_loop0 := intRange_forIn_congr_ME (s := s) (s0 := s0) _ _ _
      (fun i _ _ st sb hr => by
        dsimp only at hr
        by_cases hgt : (i >b 0) = true
        · simp only [hgt, ↓reduceIte] at hr
          sail_step hr => e1, s1, h1
          obtain ⟨prev, hs1, he1, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h1
          subst s1; subst he1; dsimp only [ExceptT.bindCont] at hr
          sail_step hr => e2, s2, h2
          obtain ⟨arr, hs2, he2, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (StateEq.readReg _) h2
          subst s2; subst he2; simp only [ExceptT.bindCont, pure_bind] at hr
          sail_step hr => e3, s3, h3
          obtain ⟨pa, hs3, he3, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h3
          subst s3; subst he3; dsimp only [ExceptT.bindCont] at hr
          sail_step hr => e4, s4, h4
          obtain ⟨mt, hs4, he4, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpMatchAddr _ _ _ _ _).toStateEq h4
          subst s4; subst he4; dsimp only [ExceptT.bindCont] at hr
          exact htail_stateEq arr[i]! mt st sb hr
        · simp only [hgt, Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
          sail_step hr => e2, s2, h2
          obtain ⟨arr, hs2, he2, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (StateEq.readReg _) h2
          subst s2; subst he2; dsimp only [ExceptT.bindCont] at hr
          sail_step hr => e3, s3, h3
          obtain ⟨pa, hs3, he3, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h3
          subst s3; subst he3; dsimp only [ExceptT.bindCont] at hr
          sail_step hr => e4, s4, h4
          obtain ⟨mt, hs4, he4, _⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpMatchAddr _ _ _ _ _).toStateEq h4
          subst s4; subst he4; dsimp only [ExceptT.bindCont] at hr
          exact htail_stateEq arr[i]! mt st sb hr)
      (fun i _ _ st hr => by
        dsimp only at hr ⊢
        by_cases hgt : (i >b 0) = true
        · simp only [hgt, ↓reduceIte] at hr ⊢
          sail_step hr => e1, s1, h1
          obtain ⟨prev, hs1, he1, h1s⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h1
          subst s1; subst he1
          rw [exceptT_bind_ok (liftM_sailME_ok (pmpReadAddrReg_congr hctrl _ h1s))]
          dsimp only [ExceptT.bindCont] at hr ⊢
          sail_step hr => e2, s2, h2
          obtain ⟨arr, hs2, he2, h2s⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (StateEq.readReg _) h2
          subst s2; subst he2
          rw [exceptT_bind_ok (liftM_sailME_ok (readReg_ctrl_congr hctrl Register.pmpcfg_n (by decide) h2s).2)]
          simp only [ExceptT.bindCont, pure_bind] at hr ⊢
          sail_step hr => e3, s3, h3
          obtain ⟨pa, hs3, he3, h3s⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h3
          subst s3; subst he3
          rw [exceptT_bind_ok (liftM_sailME_ok (pmpReadAddrReg_congr hctrl _ h3s))]
          dsimp only [ExceptT.bindCont] at hr ⊢
          sail_step hr => e4, s4, h4
          obtain ⟨mt, hs4, he4, h4s⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpMatchAddr _ _ _ _ _).toStateEq h4
          subst s4; subst he4
          rw [exceptT_bind_ok (liftM_sailME_ok ((pureSail_pmpMatchAddr _ _ _ _ _).transfer h4s s0))]
          dsimp only [ExceptT.bindCont] at hr ⊢
          exact htail_congr arr[i]! mt st hr
        · simp only [hgt, Bool.false_eq_true, ↓reduceIte, pure_bind] at hr ⊢
          sail_step hr => e2, s2, h2
          obtain ⟨arr, hs2, he2, h2s⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (StateEq.readReg _) h2
          subst s2; subst he2
          rw [exceptT_bind_ok (liftM_sailME_ok (readReg_ctrl_congr hctrl Register.pmpcfg_n (by decide) h2s).2)]
          dsimp only [ExceptT.bindCont] at hr ⊢
          sail_step hr => e3, s3, h3
          obtain ⟨pa, hs3, he3, h3s⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (stateEq_pmpReadAddrReg _) h3
          subst s3; subst he3
          rw [exceptT_bind_ok (liftM_sailME_ok (pmpReadAddrReg_congr hctrl _ h3s))]
          dsimp only [ExceptT.bindCont] at hr ⊢
          sail_step hr => e4, s4, h4
          obtain ⟨mt, hs4, he4, h4s⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_pmpMatchAddr _ _ _ _ _).toStateEq h4
          subst s4; subst he4
          rw [exceptT_bind_ok (liftM_sailME_ok ((pureSail_pmpMatchAddr _ _ _ _ _).transfer h4s s0))]
          dsimp only [ExceptT.bindCont] at hr ⊢
          exact htail_congr arr[i]! mt st hr)
      h_loop
    cases e_loop with
    | error _ =>
      rw [exceptT_bind_err h_loop0]
      exact (pure_ok_iff.mp h_out).1 ▸ rfl
    | ok _ =>
      rw [exceptT_bind_ok h_loop0]
      dsimp only [ExceptT.bindCont] at h_out ⊢
      by_cases hm : (priv == Privilege.Machine) = true
      · simp only [hm, ↓reduceIte] at h_out ⊢; exact (pure_ok_iff.mp h_out).1 ▸ rfl
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h_out ⊢
        sail_step h_out => ef, sf, hf
        obtain ⟨f, hsf, hef, hfs⟩ := liftM_sailME_stateEq (ε := Option ExceptionType) (pureSail_accessToFault acc).toStateEq hf
        subst sf; subst hef
        have hf_s0 := liftM_sailME_ok (ε := Option ExceptionType) ((pureSail_accessToFault acc).transfer hfs s0)
        simp only [pure_bind]
        rw [exceptT_bind_ok hf_s0]
        exact (pure_ok_iff.mp h_out).1 ▸ rfl

private theorem pmaCheck_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (accTy : AccessType ext_access_type) (res_or_con : Bool)
    {res : Option ExceptionType} (hrun : (pmaCheck pbmt paddr width accTy res_or_con).run s = .ok res s) :
    (pmaCheck pbmt paddr width accTy res_or_con).run s0 = .ok res s0 := by
  unfold pmaCheck at hrun ⊢
  sail_step hrun => pmas, sp, hp
  obtain ⟨hsp, hp0⟩ := readReg_ctrl_congr hctrl Register.pma_regions (by decide) hp
  rw [hsp] at hrun
  simp only [esm_bind_ok hp0]
  cases hmatch : matching_pma pmas paddr width with
  | none =>
    simp only [hmatch] at hrun ⊢; exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | some reg =>
    simp only [hmatch] at hrun ⊢
    by_cases h1 : (Functions.not (is_aligned_paddr paddr width) && (resolve_pma_pbmt reg.attributes pbmt).misalignmentCausesAccessFault) = true
    · simp only [h1, ↓reduceIte] at hrun ⊢; exact (pure_ok_iff.mp hrun).1 ▸ rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
      by_cases h2 : (Functions.not (is_aligned_paddr paddr width) && (resolve_pma_pbmt reg.attributes pbmt).misalignmentCausesAlignmentFault) = true
      · simp only [h2, ↓reduceIte] at hrun ⊢; exact (pure_ok_iff.mp hrun).1 ▸ rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        sail_step hrun => canA, sca, hca
        cases accTy with
        | Cache c =>
          cases c with
          | Zero =>
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hca
            simp only [pure_bind] at hrun ⊢
            split at hrun <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (pure_ok_iff.mp hrun).1 ▸ rfl
          | _ => exact False.elim (internal_error_not_ok hca)
        | _ =>
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hca
          simp only [pure_bind] at hrun ⊢
          split at hrun <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (pure_ok_iff.mp hrun).1 ▸ rfl

private theorem within_clint_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (pa : physaddr) (width : Nat) {b : Bool} (hrun : (within_clint pa width).run s = .ok b s) :
    (within_clint pa width).run s0 = .ok b s0 := by
  cases pa with | Physaddr addr =>
  unfold within_clint at hrun ⊢
  sail_step hrun => cb, scb, hcb
  obtain ⟨hscb, hcb0⟩ := readReg_ctrl_congr hctrl Register.plat_clint_base (by decide) hcb
  rw [hscb] at hrun
  sail_step hrun => cbi, scbi, hcbi; rw [(pure_ok_iff.mp hcbi).2.symm] at hrun
  sail_step hrun => cs, scs, hcs
  obtain ⟨hscs, hcs0⟩ := readReg_ctrl_congr hctrl Register.plat_clint_size (by decide) hcs
  rw [hscs] at hrun
  sail_step hrun => csi, scsi, hcsi; rw [(pure_ok_iff.mp hcsi).2.symm] at hrun
  simp only [esm_bind_ok hcb0,
             esm_bind_ok (show (pure (Sail.BitVec.toNatInt cb) : SailM Int).run s0 = .ok cbi s0 from (pure_ok_iff.mp hcbi).1 ▸ rfl),
             esm_bind_ok hcs0,
             esm_bind_ok (show (pure (Sail.BitVec.toNatInt cs) : SailM Int).run s0 = .ok csi s0 from (pure_ok_iff.mp hcsi).1 ▸ rfl)]
  exact (pure_ok_iff.mp hrun).1 ▸ rfl

theorem within_mmio_readable_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (pa : physaddr) (width : Nat) {b : Bool} (hrun : (within_mmio_readable pa width).run s = .ok b s) :
    (within_mmio_readable pa width).run s0 = .ok b s0 := by
  unfold within_mmio_readable get_config_rvfi at hrun ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
  sail_step hrun => cl, scl, hcl
  have hscl : scl = s := stateEq_within_clint pa width s cl scl hcl
  subst scl
  rw [esm_bind_ok (within_clint_congr hctrl pa width hcl)]
  exact (pure_ok_iff.mp hrun).1 ▸ rfl

private theorem pureSail_alignmentOrAccessFaultPriority (e : ExceptionType) :
    PureSail (alignmentOrAccessFaultPriority e) := by
  intro s a s' hr
  unfold alignmentOrAccessFaultPriority at hr ⊢
  cases e <;> first
    | (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
    | exact False.elim (internal_error_not_ok hr)

private theorem pureSail_highestPriorityAlignmentOrAccessFault (e0 e1 : ExceptionType) :
    PureSail (highestPriorityAlignmentOrAccessFault e0 e1) := by
  intro s a s' hr
  unfold highestPriorityAlignmentOrAccessFault at hr ⊢
  sail_step hr => p0, s1, h1
  have ⟨hs1, _, h1t⟩ := pureSail_alignmentOrAccessFaultPriority e0 s p0 s1 h1
  rw [hs1] at hr
  sail_step hr => p1, s2, h2
  have ⟨hs2, _, h2t⟩ := pureSail_alignmentOrAccessFaultPriority e1 s p1 s2 h2
  rw [hs2] at hr
  by_cases hgt : (p0 >b p1) = true
  · simp only [hgt, ↓reduceIte] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr
    refine ⟨rfl, trivial, fun s' => ?_⟩
    simp only [esm_bind_ok (h1t s'), esm_bind_ok (h2t s'), hgt, ↓reduceIte]; rfl
  · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr
    refine ⟨rfl, trivial, fun s' => ?_⟩
    simp only [esm_bind_ok (h1t s'), esm_bind_ok (h2t s'), hgt, Bool.false_eq_true, ↓reduceIte]; rfl

theorem phys_access_check_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (typ : AccessType ext_access_type) (priv : Privilege) (pbmt : PBMT)
    (paddr : physaddr) (width : Nat) (res_or_con : Bool)
    {res : Option ExceptionType}
    (hrun : (phys_access_check typ priv pbmt paddr width res_or_con).run s = .ok res s) :
    (phys_access_check typ priv pbmt paddr width res_or_con).run s0 = .ok res s0 := by
  unfold phys_access_check at hrun ⊢
  sail_step hrun => pe, spe, hpe
  have hpe0 : spe = s ∧
      (if (Functions.sys_pmp_count == 0) = true then pure none else pmpCheck paddr width typ priv).run s0 = .ok pe s0 := by
    by_cases h0 : (Functions.sys_pmp_count == 0) = true
    · simp only [h0, ↓reduceIte] at hpe ⊢
      exact ⟨(pure_ok_iff.mp hpe).2.symm, (pure_ok_iff.mp hpe).1 ▸ rfl⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hpe ⊢
      have hspe : spe = s := stateEq_pmpCheck paddr width typ priv s pe spe hpe
      subst spe
      exact ⟨rfl, pmpCheck_congr hctrl paddr width typ priv hpe⟩
  rw [hpe0.1] at hrun
  sail_step hrun => ae, sae, hae
  have hsae : sae = s := stateEq_pmaCheck pbmt paddr width typ res_or_con s ae sae hae
  subst sae
  rw [esm_bind_ok hpe0.2, esm_bind_ok (pmaCheck_congr hctrl pbmt paddr width typ res_or_con hae)]
  cases pe with
  | none => cases ae <;> exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | some e0 =>
    cases ae with
    | none => exact (pure_ok_iff.mp hrun).1 ▸ rfl
    | some e1 =>
      sail_step hrun => hi, shi, hhi
      have ⟨hshi, _, hhit⟩ := pureSail_highestPriorityAlignmentOrAccessFault e0 e1 s hi shi hhi
      rw [hshi] at hrun
      rw [esm_bind_ok (hhit s0)]
      exact (pure_ok_iff.mp hrun).1 ▸ rfl

private theorem read_pte_congr {SandboxPAddr : BitVec 64 → Prop} {s0 s : State}
    (hctrl : CtrlRegsEq s0 s)
    (hbytes_eq : ∀ addr : BitVec 64, ¬ SandboxPAddr addr → s.mem[addr.toNat]? = s0.mem[addr.toNat]?)
    (pa : physaddr) (pteSize : Nat)
    (hout : PteOutside SandboxPAddr s0 pa pteSize)
    {res : Result (BitVec (8 * pteSize)) ExceptionType}
    (hrun : (read_pte pa pteSize).run s = .ok res s) :
    (read_pte pa pteSize).run s0 = .ok res s0 := by
  cases pa with | Physaddr addr =>
  obtain ⟨hmmio0, hnowrap, houtside⟩ := hout
  unfold read_pte mem_read_priv mem_read_priv_meta at hrun ⊢
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure] at hrun ⊢
  sail_step hrun => inner, si, hinner
  have hsi : si = s := stateEq_checked_mem_read_no_meta _ _ _ _ _ _ _ _ s inner si hinner
  subst si
  have hinner0 : (checked_mem_read (.Read .Data) .Supervisor .PMA (Physaddr addr) pteSize false false false false).run s0 =
      .ok inner s0 := by
    unfold checked_mem_read at hinner ⊢
    simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hinner ⊢
    sail_step hinner => pac, spac, hpac
    have hspac : spac = s := stateEq_phys_access_check _ _ _ _ _ _ s pac spac hpac
    subst spac
    rw [esm_bind_ok (phys_access_check_congr hctrl _ _ _ _ _ _ hpac)]
    cases pac with
    | some e => exact (pure_ok_iff.mp hinner).1 ▸ rfl
    | none =>
      sail_step hinner => mr, smr, hmr
      have hsmr : smr = s := stateEq_within_mmio_readable _ _ s mr smr hmr
      subst smr
      have hmr_false : mr = false := by
        have hmr0 := within_mmio_readable_congr hctrl (Physaddr addr) pteSize hmr
        rw [hmmio0] at hmr0; cases hmr0; rfl
      subst hmr_false
      simp only [esm_bind_ok hmmio0, Bool.false_eq_true, ↓reduceIte] at hinner ⊢
      unfold ext_check_phys_mem_read phys_mem_read read_kind_of_flags read_ram
        LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hinner ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hinner ⊢
      sail_step hinner => rb, srb, hrb
      sail_step hrb => raw, sraw, hraw
      sail_step hraw => val, sval, hval
      have hsval : sval = s := readBytes_stateEq pteSize addr.toNat s val sval hval
      subst sval
      obtain ⟨hraw_val, hsraw_eq⟩ := pure_ok_iff.mp hraw
      subst hraw_val; subst hsraw_eq
      obtain ⟨hraw_eq, hsrb_eq⟩ := pure_ok_iff.mp hrb
      subst hraw_eq; subst hsrb_eq
      have hbytes : ∀ k < pteSize, s.mem[addr.toNat + k]? = s0.mem[addr.toNat + k]? := by
        intro k hk
        have heq := hbytes_eq (BitVec.ofNat 64 (addr.toNat + k)) (houtside k hk)
        have hn : addr.toNat + pteSize ≤ 2 ^ 64 := by simpa [bits_of_physaddr] using hnowrap
        have hlt : addr.toNat + k < 2 ^ 64 := by omega
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using heq
      have hval0 : (PreSail.readBytes pteSize addr.toNat : SailM (BitVec (8 * pteSize) × Option Bool)).run s0 =
          .ok val s0 := (readBytes_congr pteSize addr.toNat s s0 hbytes val).mp hval
      simp only [bind_assoc, esm_bind_ok hval0, pure_bind]
      exact (pure_ok_iff.mp hinner).1 ▸ rfl
  rw [esm_bind_ok hinner0]
  exact (pure_ok_iff.mp hrun).1 ▸ rfl

theorem pte_is_invalid_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (pte_flags : BitVec 8) (pte_ext : Option (BitVec 10))
    {b : Bool} (hrun : (pte_is_invalid pte_flags pte_ext).run s = .ok b s) :
    (pte_is_invalid pte_flags pte_ext).run s0 = .ok b s0 := by
  have hext_congr : ∀ bv, (ext_pte_is_invalid pte_flags pte_ext).run s = .ok bv s →
      (ext_pte_is_invalid pte_flags pte_ext).run s0 = .ok bv s0 := by
    intro bv hr
    unfold ext_pte_is_invalid at hr ⊢
    cases pte_ext with
    | none => exact (pure_ok_iff.mp hr).1 ▸ rfl
    | some ext =>
      refine pure_orM_congr (fun bv' h2 => ?_) hr
      sail_step h2 => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; rw [hsm] at h2
      obtain ⟨m0, hgm0⟩ := mstatus_some_of_ctrl hctrl hgm
      have hyrge := (mstatus_get_fields_eq hctrl.2 hgm0 hgm).yrge
      rw [hyrge] at h2
      simp only [esm_bind_ok (readReg_eval hgm0)]
      exact (pure_ok_iff.mp h2).1 ▸ rfl
  have hand_cur : ∀ (c : Bool) (ext : extension),
      (ext = .Ext_Svnapot ∨ ext = .Ext_Svpbmt) →
      ∀ bv, ((pure c : SailM Bool) <&&> (do pure (Functions.not (← currentlyEnabled ext) || pte_is_ptr pte_flags))).run s = .ok bv s →
      ((pure c : SailM Bool) <&&> (do pure (Functions.not (← currentlyEnabled ext) || pte_is_ptr pte_flags))).run s0 = .ok bv s0 := by
    intro c ext he bv hr
    refine pure_andM_congr (fun bv' h2 => ?_) hr
    sail_step h2 => en, sen, hen
    have hsen : sen = s := stateEq_currentlyEnabled ext s en sen hen
    subst sen
    have hen0 := currentlyEnabled_vmem_congr hctrl ext (by rcases he with rfl | rfl <;> simp) hen
    simp only [esm_bind_ok hen0]
    exact (pure_ok_iff.mp h2).1 ▸ rfl
  have hst_cur : ∀ (c : Bool) (ext : extension),
      StateEq ((pure c : SailM Bool) <&&> (do pure (Functions.not (← currentlyEnabled ext) || pte_is_ptr pte_flags))) :=
    fun _ ext => StateEq.andM (StateEq.pure _) (StateEq.bind (stateEq_currentlyEnabled ext) fun _ => StateEq.pure _)
  let midOf : Option (BitVec 10) → SailM Bool := fun pe => match pe with
    | .some ext =>
      (((pure ((_get_PTE_Ext_N ext) != zeros)) <&&> (do pure (Functions.not (← currentlyEnabled .Ext_Svnapot) || pte_is_ptr pte_flags))) <||>
       (do pure ((← ((pure ((_get_PTE_Ext_PBMT ext) != zeros)) <&&> (do pure (Functions.not (← currentlyEnabled .Ext_Svpbmt) || pte_is_ptr pte_flags)))) ||
         ((_get_PTE_Ext_PBMT ext == 3#2) || ((_get_PTE_Ext_res_hi ext != zeros) || (_get_PTE_Ext_res_lo ext != zeros))))))
    | none => pure false
  have hst_mid : StateEq (midOf pte_ext) := by
    dsimp only [midOf]
    cases pte_ext with
    | none => exact StateEq.pure _
    | some _ => exact StateEq.orM (hst_cur _ _) (StateEq.bind (hst_cur _ _) fun _ => StateEq.pure _)
  have hmid : ∀ bv, (midOf pte_ext).run s = .ok bv s → (midOf pte_ext).run s0 = .ok bv s0 := by
    intro bv hr
    dsimp only [midOf] at hr ⊢
    cases pte_ext with
    | none => exact (pure_ok_iff.mp hr).1 ▸ rfl
    | some ext =>
      rcases orM_ok_elim hr with ⟨h1, rfl⟩ | ⟨sa, h1, h2⟩
      · exact orM_run_true (hand_cur _ .Ext_Svnapot (Or.inl rfl) true h1)
      · have hsa : sa = s := hst_cur _ _ s false sa h1
        subst sa
        rw [orM_run_false (hand_cur _ .Ext_Svnapot (Or.inl rfl) false h1)]
        sail_step h2 => pb, spb, hpb
        have hspb : spb = s := hst_cur _ _ s pb spb hpb
        subst spb
        have hpb0 := hand_cur _ .Ext_Svpbmt (Or.inr rfl) pb hpb
        simp only [esm_bind_ok hpb0]
        exact (pure_ok_iff.mp h2).1 ▸ rfl
  have htail : ∀ bv, (midOf pte_ext <||> ext_pte_is_invalid pte_flags pte_ext).run s = .ok bv s →
      (midOf pte_ext <||> ext_pte_is_invalid pte_flags pte_ext).run s0 = .ok bv s0 := by
    intro bv hr
    rcases orM_ok_elim hr with ⟨h1, rfl⟩ | ⟨sa, h1, h2⟩
    · exact orM_run_true (hmid true h1)
    · have hsa : sa = s := hst_mid s false sa h1
      subst sa
      rw [orM_run_false (hmid false h1)]
      exact hext_congr bv h2
  unfold pte_is_invalid at hrun ⊢
  refine pure_orM_congr (fun _ hr => ?_) hrun
  refine pure_orM_congr (fun _ hr => ?_) hr
  refine pure_orM_congr (fun _ hr => ?_) hr
  refine pure_orM_congr (fun _ hr => ?_) hr
  exact pure_orM_congr htail hr

theorem pte_permission_ok_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : Option (BitVec 10)) (ep : ext_ptw)
    {res : Bool × ext_ptw}
    (hrun : (pte_permission_ok ac priv mxr do_sum pte ext ep).run s = .ok res s) :
    (pte_permission_ok ac priv mxr do_sum pte ext ep).run s0 = .ok res s0 := by
  unfold pte_permission_ok at hrun ⊢
  sail_step hrun => rw, s1, h1
  have ⟨hs1, _, h1t⟩ := pureSail_pte_rwxu_permission_ok ac priv mxr do_sum pte s rw s1 h1
  subst s1
  sail_step hrun => ncp, s2, h2
  obtain ⟨hncp, hs2⟩ := pure_ok_iff.mp h2; subst s2
  sail_step hrun => pu, s3, h3
  have hs3 : s3 = s := by
    cases ac <;> cases priv <;> dsimp only at h3 <;>
      first | exact (pure_ok_iff.mp h3).2.symm | exact False.elim (internal_error_not_ok h3)
  subst s3
  let m_pu : SailM Bool := match (ac, priv) with
    | (_, .User) => pure (_get_PTE_Flags_U pte == 1#1)
    | (.InstructionFetch (), .Supervisor) => pure (_get_PTE_Flags_U pte == 0#1)
    | (_, .Supervisor) => pure (_get_PTE_Flags_U pte == 0#1 || do_sum)
    | (_, .Machine) => internal_error "cheri/cheri_vmem_pte_ext.sail" 27 "m-mode mem perm check"
  have h30 : m_pu.run s0 = .ok pu s0 := by
    dsimp only [m_pu]
    cases ac <;> cases priv <;> dsimp only at h3 ⊢ <;>
      first | exact (pure_ok_iff.mp h3).1 ▸ rfl | exact False.elim (internal_error_not_ok h3)
  have h20 : (pure (rw &&
      (Functions.plat_enable_dirty_update ||
        _get_PTE_Flags_A pte == 1#1 && (_get_PTE_Flags_D pte == 1#1 || Functions.not (isWriteAc ac)))) : SailM Bool).run s0 = .ok ncp s0 := by
    simp [hncp]
  rw [esm_bind_ok (h1t s0), esm_bind_ok h20]
  change (m_pu >>= _).run s0 = _
  rw [esm_bind_ok h30]
  cases ext with
  | none =>
    dsimp only at hrun ⊢
    exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | some e =>
    sail_step hrun => pair, s4, h4
    sail_step h4 => pair', s4', h4'
    dsimp only at h4' ⊢
    sail_step h4' => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; rw [hsm] at h4'
    obtain ⟨m0, hgm0⟩ := mstatus_some_of_ctrl hctrl hgm
    have hfs := mstatus_get_fields_eq hctrl.2 hgm0 hgm
    have hyrge := hfs.yrge
    have huyrg := hfs.uyrg
    have hsyrg := hfs.syrg
    have hm0 : (readReg Register.mstatus).run s0 = .ok m0 s0 := readReg_eval hgm0
    have hpair_eq : pair = pair' ∧ s4 = s4' := by
      obtain ⟨hpeq, hs4'⟩ := pure_ok_iff.mp h4
      exact ⟨hpeq.symm, hs4'.symm⟩
    rw [hpair_eq.1, hpair_eq.2] at hrun
    simp only [bind_assoc]
    rw [esm_bind_ok hm0]
    cases hy : (_get_Mstatus_YRGE m0 == 0#1) with
    | true =>
      simp only [hyrge ▸ hy, ↓reduceIte] at h4' ⊢
      obtain ⟨rfl, hs4'⟩ := pure_ok_iff.mp h4'; rw [hs4'] at hrun
      exact (pure_ok_iff.mp hrun).1 ▸ rfl
    | false =>
      simp only [hyrge ▸ hy, Bool.false_eq_true, ↓reduceIte] at h4' ⊢
      by_cases htr : isTaggedRead ac = true
      · simp only [htr, ↓reduceIte, bind_assoc] at h4' ⊢
        sail_step h4' => clb, sclb, hclb
        refine esm_bind_step (s := s) (s1 := sclb) (a := clb) ?_ (fun hsclb => ?_)
        · have hb1 : ∀ (b : BitVec 1), b = 0#1 ∨ b = 1#1 := fun b => by
            have := b.isLt; by_cases h : b.toNat = 0
            · left; exact BitVec.eq_of_toNat_eq h
            · right; exact BitVec.eq_of_toNat_eq (by change b.toNat = 1; omega)
          rcases hb1 (_get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy e))) with hyr | hyr <;>
          rcases hb1 (_get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy e))) with hyrg | hyrg <;>
          rw [hyr, hyrg] at hclb ⊢
          · obtain ⟨rfl, hs⟩ := pure_ok_iff.mp hclb; exact ⟨hs.symm, rfl⟩
          · obtain ⟨rfl, hs⟩ := pure_ok_iff.mp hclb; exact ⟨hs.symm, rfl⟩
          · change (if (_get_PTE_Flags_U pte == 1#1) = true then do
                let __do_lift ← readReg Register.mstatus
                let y ← pure (_get_Mstatus_UYRG __do_lift)
                if ((0#1 : BitVec 1) != y) = true then pure CapLoadBehaviour.CapLoadTrap
                else pure CapLoadBehaviour.CapLoadOk
              else do
                let __do_lift ← readReg Register.mstatus
                let y ← pure (_get_Mstatus_SYRG __do_lift)
                if ((0#1 : BitVec 1) != y) = true then pure CapLoadBehaviour.CapLoadTrap
                else pure CapLoadBehaviour.CapLoadOk).run s = .ok clb sclb at hclb
            change sclb = s ∧ (if (_get_PTE_Flags_U pte == 1#1) = true then do
                let __do_lift ← readReg Register.mstatus
                let y ← pure (_get_Mstatus_UYRG __do_lift)
                if ((0#1 : BitVec 1) != y) = true then pure CapLoadBehaviour.CapLoadTrap
                else pure CapLoadBehaviour.CapLoadOk
              else do
                let __do_lift ← readReg Register.mstatus
                let y ← pure (_get_Mstatus_SYRG __do_lift)
                if ((0#1 : BitVec 1) != y) = true then pure CapLoadBehaviour.CapLoadTrap
                else pure CapLoadBehaviour.CapLoadOk).run s0 = .ok clb s0
            by_cases hu : (_get_PTE_Flags_U pte == 1#1) = true
            · simp only [hu, ↓reduceIte] at hclb ⊢
              sail_step hclb => mx, smx, hmx
              obtain ⟨hgx, hsx⟩ := readReg_ok_elim hmx; subst smx
              rw [hgm] at hgx; cases hgx
              simp only [pure_bind, huyrg] at hclb
              rw [esm_bind_ok hm0]; simp only [pure_bind]
              by_cases hne : ((0#1 : BitVec 1) != _get_Mstatus_UYRG m0) = true <;>
                simp only [hne, Bool.false_eq_true, ↓reduceIte] at hclb ⊢ <;>
                (obtain ⟨rfl, hs⟩ := pure_ok_iff.mp hclb; exact ⟨hs.symm, rfl⟩)
            · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hclb ⊢
              sail_step hclb => mx, smx, hmx
              obtain ⟨hgx, hsx⟩ := readReg_ok_elim hmx; subst smx
              rw [hgm] at hgx; cases hgx
              simp only [pure_bind, hsyrg] at hclb
              rw [esm_bind_ok hm0]; simp only [pure_bind]
              by_cases hne : ((0#1 : BitVec 1) != _get_Mstatus_SYRG m0) = true <;>
                simp only [hne, Bool.false_eq_true, ↓reduceIte] at hclb ⊢ <;>
                (obtain ⟨rfl, hs⟩ := pure_ok_iff.mp hclb; exact ⟨hs.symm, rfl⟩)
          · change (if (_get_PTE_Flags_U pte == 1#1) = true then do
                let __do_lift ← readReg Register.mstatus
                let y ← pure (_get_Mstatus_UYRG __do_lift)
                if ((1#1 : BitVec 1) != y) = true then pure CapLoadBehaviour.CapLoadTrap
                else pure CapLoadBehaviour.CapLoadOk
              else do
                let __do_lift ← readReg Register.mstatus
                let y ← pure (_get_Mstatus_SYRG __do_lift)
                if ((1#1 : BitVec 1) != y) = true then pure CapLoadBehaviour.CapLoadTrap
                else pure CapLoadBehaviour.CapLoadOk).run s = .ok clb sclb at hclb
            change sclb = s ∧ (if (_get_PTE_Flags_U pte == 1#1) = true then do
                let __do_lift ← readReg Register.mstatus
                let y ← pure (_get_Mstatus_UYRG __do_lift)
                if ((1#1 : BitVec 1) != y) = true then pure CapLoadBehaviour.CapLoadTrap
                else pure CapLoadBehaviour.CapLoadOk
              else do
                let __do_lift ← readReg Register.mstatus
                let y ← pure (_get_Mstatus_SYRG __do_lift)
                if ((1#1 : BitVec 1) != y) = true then pure CapLoadBehaviour.CapLoadTrap
                else pure CapLoadBehaviour.CapLoadOk).run s0 = .ok clb s0
            by_cases hu : (_get_PTE_Flags_U pte == 1#1) = true
            · simp only [hu, ↓reduceIte] at hclb ⊢
              sail_step hclb => mx, smx, hmx
              obtain ⟨hgx, hsx⟩ := readReg_ok_elim hmx; subst smx
              rw [hgm] at hgx; cases hgx
              simp only [pure_bind, huyrg] at hclb
              rw [esm_bind_ok hm0]; simp only [pure_bind]
              by_cases hne : ((1#1 : BitVec 1) != _get_Mstatus_UYRG m0) = true <;>
                simp only [hne, Bool.false_eq_true, ↓reduceIte] at hclb ⊢ <;>
                (obtain ⟨rfl, hs⟩ := pure_ok_iff.mp hclb; exact ⟨hs.symm, rfl⟩)
            · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hclb ⊢
              sail_step hclb => mx, smx, hmx
              obtain ⟨hgx, hsx⟩ := readReg_ok_elim hmx; subst smx
              rw [hgm] at hgx; cases hgx
              simp only [pure_bind, hsyrg] at hclb
              rw [esm_bind_ok hm0]; simp only [pure_bind]
              by_cases hne : ((1#1 : BitVec 1) != _get_Mstatus_SYRG m0) = true <;>
                simp only [hne, Bool.false_eq_true, ↓reduceIte] at hclb ⊢ <;>
                (obtain ⟨rfl, hs⟩ := pure_ok_iff.mp hclb; exact ⟨hs.symm, rfl⟩)
        · rw [hsclb] at h4'
          obtain ⟨rfl, hs4'⟩ := pure_ok_iff.mp h4'; subst s4'
          simp only [pure_bind]
          exact (pure_ok_iff.mp hrun).1 ▸ rfl
      · simp only [htr, Bool.false_eq_true, ↓reduceIte] at h4' ⊢
        obtain ⟨rfl, hs4'⟩ := pure_ok_iff.mp h4'; rw [hs4'] at hrun
        exact (pure_ok_iff.mp hrun).1 ▸ rfl

theorem update_pte_svade_congr {s0 s : State}
    (hSvade : Functions.plat_enable_dirty_update = false) (hctrl : CtrlRegsEq s0 s)
    (pte_width : Nat) (pteAddr : physaddr) (pte : BitVec (pte_width * 8))
    (ac : AccessType ext_access_type) (ep : ext_ptw)
    {res : Result (Option (BitVec (pte_width * 8))) PTW_Error × ext_ptw}
    (hrun : (update_pte pte_width pteAddr pte ac ep).run s = .ok res s) :
    (update_pte pte_width pteAddr pte ac ep).run s0 = .ok res s0 := by
  have hcheri : ∀ (p : BitVec (pte_width * 8)) (opt : Option (BitVec (pte_width * 8))),
      (updated_cheri_pte_bits p ac).run s = .ok opt s →
      (updated_cheri_pte_bits p ac).run s0 = .ok opt s0 := by
    intro p opt hc
    unfold updated_cheri_pte_bits at hc ⊢
    cases hext : ext_bits_of_PTE p with
    | none =>
      simp only [hext] at hc ⊢
      exact (pure_ok_iff.mp hc).1 ▸ rfl
    | some ext =>
      simp only [hext] at hc ⊢
      sail_step hc => cond, scond, hcond
      have hscond : scond = s :=
        StateEq.andM (StateEq.pure _) (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _) s cond scond hcond
      rw [hscond] at hc
      rw [hscond] at hcond
      have hcond0 : ((pure (isTaggedWrite ac) : SailM Bool) <&&> do
          let __do_lift ← readReg Register.mstatus
          pure (_get_Mstatus_YRGE __do_lift == 1#1 &&
                _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) == 0#1)).run s0 = .ok cond s0 := by
        refine pure_andM_congr (fun bv h2 => ?_) hcond
        sail_step h2 => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; rw [hsm] at h2
        obtain ⟨m0, hgm0⟩ := mstatus_some_of_ctrl hctrl hgm
        have hyrge := (mstatus_get_fields_eq hctrl.2 hgm0 hgm).yrge
        rw [hyrge] at h2
        simp only [esm_bind_ok (readReg_eval hgm0)]
        exact (pure_ok_iff.mp h2).1 ▸ rfl
      simp only [esm_bind_ok hcond0]
      cases cond with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact (pure_ok_iff.mp hc).1 ▸ rfl
      | true =>
        simp only [↓reduceIte] at hc ⊢
        sail_step hc => _, sa, ha
        obtain ⟨hca, hsa⟩ := sail_assert_ok_elim ha
        rw [hsa] at hc
        have ha0 : (sail_assert (Sail.BitVec.length p == 64) "cheri/cheri_vmem_pte_ext.sail:91.28-91.29").run s0 = .ok () s0 := by
          cases h : (Sail.BitVec.length p == 64)
          · rw [h] at hca; cases hca
          · simp only [sail_assert, PreSail.sail_assert, EStateM.run, ↓reduceIte]; rfl
        simp only [esm_bind_ok ha0]
        exact (pure_ok_iff.mp hc).1 ▸ rfl
  have hup_pure : ∀ (opt : Option (BitVec (pte_width * 8))),
      (updated_pte_bits pte ac).run s = .ok opt s →
      (updated_pte_bits pte ac).run s0 = .ok opt s0 := by
    intro opt hu
    unfold updated_pte_bits at hu ⊢
    cases ac with
    | InstructionFetch u =>
      cases u
      simp only [pure_bind] at hu ⊢
      split at hu <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (pure_ok_iff.mp hu).1 ▸ rfl
    | Read _ =>
      simp only [pure_bind] at hu ⊢
      split at hu <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (pure_ok_iff.mp hu).1 ▸ rfl
    | Write _ =>
      simp only [pure_bind] at hu ⊢
      split at hu <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (pure_ok_iff.mp hu).1 ▸ rfl
    | ReadWrite p =>
      rcases p with ⟨_, _⟩
      simp only [pure_bind] at hu ⊢
      split at hu <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (pure_ok_iff.mp hu).1 ▸ rfl
    | Cache c =>
      cases c with
      | Zero =>
        simp only [pure_bind] at hu ⊢
        split at hu <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (pure_ok_iff.mp hu).1 ▸ rfl
      | _ =>
        dsimp only at hu
        sail_step hu => _, _, herr
        exact False.elim (internal_error_not_ok herr)
  unfold update_pte at hrun ⊢
  refine sailME_run_congr ?_ ?_ hrun
  · intro e s' h1
    sail_step h1 => u1, sa, hu1
    have hsa : sa = s := by
      sail_step hu1 => opt1, sa1, hopt1
      obtain ⟨raw1, hsa1, he1, _⟩ := liftM_sailME_stateEq (stateEq_updated_pte_bits pte ac) hopt1
      subst sa1; subst he1
      dsimp only [ExceptT.bindCont] at hu1
      cases raw1 with
      | some p1 =>
        sail_step hu1 => opt2, sb1, hopt2
        obtain ⟨raw2, hsb1, he2, _⟩ := liftM_sailME_stateEq (stateEq_updated_cheri_pte_bits p1 ac) hopt2
        subst sb1; subst he2
        dsimp only [ExceptT.bindCont] at hu1
        cases raw2 <;> exact (pure_ok_iff.mp hu1).2.symm
      | none =>
        sail_step hu1 => opt2, sb1, hopt2
        obtain ⟨raw2, hsb1, he2, _⟩ := liftM_sailME_stateEq (stateEq_updated_cheri_pte_bits pte ac) hopt2
        subst sb1; subst he2
        dsimp only [ExceptT.bindCont] at hu1
        cases raw2 <;> exact (pure_ok_iff.mp hu1).2.symm
    subst sa
    cases u1 with
    | error err => exact (pure_ok_iff.mp h1).2.symm
    | ok pair =>
      dsimp only [ExceptT.bindCont] at h1
      rw [hSvade] at h1
      exact (pure_ok_iff.mp h1).2.symm
  · intro e h1
    simp only [bind_assoc] at h1 ⊢
    sail_step h1 => opt1, sa1, hopt1
    obtain ⟨raw1, hsa1, hopt1_eq, hraw1⟩ := liftM_sailME_stateEq (stateEq_updated_pte_bits pte ac) hopt1
    subst sa1; subst hopt1_eq
    have hraw1_0 := liftM_sailME_ok (ε := Result (Option (BitVec (pte_width * 8))) PTW_Error × ext_ptw) (hup_pure raw1 hraw1)
    rw [exceptT_bind_ok hraw1_0]
    dsimp only [ExceptT.bindCont] at h1 ⊢
    cases raw1 with
    | some p1 =>
      simp only [bind_assoc] at h1 ⊢
      sail_step h1 => opt2, sb1, hopt2
      obtain ⟨raw2, hsb1, hopt2_eq, hraw2⟩ := liftM_sailME_stateEq (stateEq_updated_cheri_pte_bits p1 ac) hopt2
      subst sb1; subst hopt2_eq
      have hraw2_0 := liftM_sailME_ok (ε := Result (Option (BitVec (pte_width * 8))) PTW_Error × ext_ptw) (hcheri p1 raw2 hraw2)
      rw [exceptT_bind_ok hraw2_0]
      dsimp only [ExceptT.bindCont] at h1 ⊢
      cases raw2 <;> (simp only [pure_bind, hSvade] at h1 ⊢; exact (pure_ok_iff.mp h1).1 ▸ rfl)
    | none =>
      simp only [bind_assoc] at h1 ⊢
      sail_step h1 => opt2, sb1, hopt2
      obtain ⟨raw2, hsb1, hopt2_eq, hraw2⟩ := liftM_sailME_stateEq (stateEq_updated_cheri_pte_bits pte ac) hopt2
      subst sb1; subst hopt2_eq
      have hraw2_0 := liftM_sailME_ok (ε := Result (Option (BitVec (pte_width * 8))) PTW_Error × ext_ptw) (hcheri pte raw2 hraw2)
      rw [exceptT_bind_ok hraw2_0]
      dsimp only [ExceptT.bindCont] at h1 ⊢
      cases raw2 with
      | some p2 => simp only [pure_bind, hSvade] at h1 ⊢; exact (pure_ok_iff.mp h1).1 ▸ rfl
      | none =>
        have h1' : EStateM.Result.ok (Except.error (Sum.inr (Result.Ok none, ep))) s = .ok e s := h1
        cases h1'
        rfl

theorem bv_happend_toNat {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x +++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  change (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  have hy : y.toNat < 2 ^ m := y.isLt
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < m
  · have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
      rw [← Nat.pow_add, show i + (m - i) = m by omega]
    have h2 : 2 ^ (m - i) = 2 * 2 ^ (m - i - 1) := calc
      2 ^ (m - i) = 2 ^ ((m - i - 1) + 1) := by congr 1; omega
      _ = 2 ^ (m - i - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (m - i - 1) := Nat.mul_comm _ _
    have hdiv : x.toNat * 2 ^ m / 2 ^ i % 2 = 0 := by
      rw [hpow, show x.toNat * (2 ^ i * 2 ^ (m - i)) = 2 ^ i * (x.toNat * 2 ^ (m - i)) by ac_rfl,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos i), h2,
          show x.toNat * (2 * 2 ^ (m - i - 1)) = 2 * (x.toNat * 2 ^ (m - i - 1)) by ac_rfl,
          Nat.mul_mod_right]
    have hadd : (x.toNat * 2 ^ m + y.toNat) / 2 ^ i % 2 = y.toNat / 2 ^ i % 2 := by
      rw [hpow, show x.toNat * (2 ^ i * 2 ^ (m - i)) = 2 ^ i * (x.toNat * 2 ^ (m - i)) by ac_rfl,
          Nat.mul_add_div (Nat.two_pow_pos i), h2,
          show x.toNat * (2 * 2 ^ (m - i - 1)) = 2 * (x.toNat * 2 ^ (m - i - 1)) by ac_rfl,
          Nat.mul_add_mod]
    simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv, hadd, show decide ((0 : Nat) = 1) = false by decide, Bool.false_or]
  · have hdiv_y : y.toNat / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
    have hpow : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by
      rw [← Nat.pow_add, show m + (i - m) = i by omega]
    have hadd : (x.toNat * 2 ^ m + y.toNat) / 2 ^ i = x.toNat * 2 ^ m / 2 ^ i := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          show x.toNat * 2 ^ m = 2 ^ m * x.toNat by ac_rfl,
          Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hy, Nat.add_zero,
          Nat.mul_div_cancel_left x.toNat (Nat.two_pow_pos m)]
    simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv_y, hadd, Nat.zero_mod, show decide ((0 : Nat) = 1) = false by decide, Bool.or_false]

private theorem pt_walk_pte_addr_eq (sv_width : Nat)
    (hsw : sv_width = 32 ∨ sv_width = 39 ∨ sv_width = 48 ∨ sv_width = 57)
    (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44))
    {w_v : Nat} (hw : w_v = if sv_width = 32 then 10 else 9)
    (vpn_i : BitVec w_v) :
    Physaddr (zero_extend (m := 64)
      (pt_base +++ (vpn_i +++ zeros (n := if (sv_width == 32 : Bool) then 2 else 3)))) =
    pteEntryAddr sv_width pt_base.toNat vpn_i.toNat := by
  subst hw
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

theorem pt_walk_congr {SandboxPAddr : BitVec 64 → Prop} {s0 s : State}
    (hctrl : CtrlRegsEq s0 s)
    (hbytes_eq : ∀ addr : BitVec 64, ¬ SandboxPAddr addr → s.mem[addr.toNat]? = s0.mem[addr.toNat]?)
    (sv_width : Nat)
    (hsw : sv_width = 32 ∨ sv_width = 39 ∨ sv_width = 48 ∨ sv_width = 57)
    (vpn : BitVec (sv_width - 12)) (ac : AccessType ext_access_type)
    (priv : Privilege) (mxr do_sum : Bool) :
    ∀ (level : Nat) (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44))
      (global : Bool) (ep : ext_ptw),
      PtTreeProtectedAt SandboxPAddr s0 sv_width pt_base.toNat level →
      ∀ {res : Result (PTW_Output sv_width × ext_ptw) (PTW_Error × ext_ptw)},
      (pt_walk sv_width vpn ac priv mxr do_sum pt_base level global ep).run s = .ok res s →
      (pt_walk sv_width vpn ac priv mxr do_sum pt_base level global ep).run s0 = .ok res s0 := by
  have hwalk_step : ∀ (level : Nat) (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44))
      (global : Bool) (ep : ext_ptw)
      (hprot : PtTreeProtectedAt SandboxPAddr s0 sv_width pt_base.toNat level)
      (hih : ∀ lvl', level = lvl' + 1 →
        ∀ (pb' : BitVec (if (sv_width = 32 : Bool) then 22 else 44)) (g' : Bool) (ep' : ext_ptw)
          (_ : PtTreeProtectedAt SandboxPAddr s0 sv_width pb'.toNat lvl')
          {r' : Result (PTW_Output sv_width × ext_ptw) (PTW_Error × ext_ptw)},
          (pt_walk sv_width vpn ac priv mxr do_sum pb' lvl' g' ep').run s = .ok r' s →
          (pt_walk sv_width vpn ac priv mxr do_sum pb' lvl' g' ep').run s0 = .ok r' s0)
      {res : Result (PTW_Output sv_width × ext_ptw) (PTW_Error × ext_ptw)}
      (hrun : (pt_walk sv_width vpn ac priv mxr do_sum pt_base level global ep).run s = .ok res s),
      (pt_walk sv_width vpn ac priv mxr do_sum pt_base level global ep).run s0 = .ok res s0 := by
    intro level pt_base global ep hprot hih res hrun
    rw [pt_walk.eq_def] at hrun ⊢
    dsimp only at hrun ⊢
    let vpn_i_size : Int := if (sv_width == 32 : Bool) then 10 else 9
    let vpn_i := Sail.BitVec.extractLsb vpn (((↑level + 1) * vpn_i_size - 1).toNat) ((↑level * vpn_i_size).toNat)
    have hw_vpn : (((↑level + 1) * vpn_i_size - 1).toNat - (↑level * vpn_i_size).toNat + 1) =
        (if sv_width = 32 then 10 else 9) := by
      rcases hsw with rfl | rfl | rfl | rfl <;> (dsimp [vpn_i_size]; omega)
    have hidx_lt : vpn_i.toNat < (if sv_width = 32 then 1024 else 512) := by
      have hlt : vpn_i.toNat < 2 ^ (if sv_width = 32 then 10 else 9) := hw_vpn ▸ vpn_i.isLt
      rcases hsw with rfl | rfl | rfl | rfl <;> simpa using hlt
    have haddr_eq := pt_walk_pte_addr_eq sv_width hsw pt_base hw_vpn vpn_i
    have hsz_eq : ((fun x y => x ^ y) (2 : Int) (↑(if (sv_width == 32 : Bool) then 2 else 3))).toNat =
        (if sv_width = 32 then 4 else 8) := by
      rcases hsw with rfl | rfl | rfl | rfl <;> decide
    have hout : PteOutside SandboxPAddr s0
        (Physaddr (zero_extend (m := 64)
          (pt_base +++ (vpn_i +++ zeros (n := if (sv_width == 32 : Bool) then 2 else 3)))))
        ((fun x y => x ^ y) (2 : Int) (↑(if (sv_width == 32 : Bool) then 2 else 3))).toNat := by
      have hp : PteOutside SandboxPAddr s0 (pteEntryAddr sv_width pt_base.toNat vpn_i.toNat) (if sv_width = 32 then 4 else 8) := by
        unfold PtTreeProtectedAt at hprot
        cases level with
        | zero => exact hprot vpn_i.toNat hidx_lt
        | succ _ => exact (hprot vpn_i.toNat hidx_lt).1
      rwa [← haddr_eq, ← hsz_eq] at hp
    refine sailME_run_congr ?_ ?_ hrun
    · intro e s' h1
      sail_step h1 => ea, sa, ha
      obtain ⟨_, hsa, hea, _⟩ := liftM_sailME_stateEq (StateEq.sail_assert _ _) ha
      subst sa; subst hea
      sail_step h1 => epr, spr, hpr
      obtain ⟨pr, hspr, hepr, _⟩ := liftM_sailME_stateEq (stateEq_read_pte _ _) hpr
      subst spr; subst hepr
      cases pr with
      | Err _ => exact (pure_ok_iff.mp h1).2.symm
      | Ok pte =>
        sail_step h1 => einv, sinv, hinv
        obtain ⟨inv, hsinv, heinv, _⟩ := liftM_sailME_stateEq (stateEq_pte_is_invalid _ _) hinv
        subst sinv; subst heinv
        cases inv with
        | true => exact (pure_ok_iff.mp h1).2.symm
        | false =>
          by_cases hptr : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = true
          · simp only [hptr, ↓reduceIte] at h1
            cases level with
            | zero => exact (pure_ok_iff.mp h1).2.symm
            | succ lvl =>
              have hgt : ((lvl + 1) >b 0) = true := by simp
              simp only [hgt, ↓reduceIte] at h1
              sail_step h1 => rrec, srec, hrec
              have hsrec : srec = s := stateEq_pt_walk sv_width vpn ac priv mxr do_sum _ _ _ ep s rrec srec hrec
              subst srec
              exact (pure_ok_iff.mp h1).2.symm
          · simp only [hptr, Bool.false_eq_true, ↓reduceIte] at h1
            sail_step h1 => em, sm, hm
            have hsm : sm = s := by
              by_cases hlv : (level >b 0) = true
              · simp only [hlv, ↓reduceIte] at hm
                exact stateEq_ite_throw_pure _ _ hm
              · simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hm; exact (pure_ok_iff.mp hm).2.symm
            subst sm
            cases em with
            | error _ => exact (pure_ok_iff.mp h1).2.symm
            | ok _ =>
              dsimp only [ExceptT.bindCont] at h1
              sail_step h1 => eop, sop, hop
              obtain ⟨okp, hsop, heop, _⟩ := liftM_sailME_stateEq (stateEq_pte_permission_ok _ _ _ _ _ _ _) hop
              subst sop; subst heop
              dsimp only [ExceptT.bindCont] at h1
              cases hokp : okp.1 <;> simp only [hokp, Bool.false_eq_true, ↓reduceIte] at h1 <;> exact (pure_ok_iff.mp h1).2.symm
    · intro e h1
      sail_step h1 => ea, sa, ha
      obtain ⟨_, hsa, hea, ha_s⟩ := liftM_sailME_stateEq (StateEq.sail_assert _ _) ha
      subst sa; subst hea
      obtain ⟨hca, _⟩ := sail_assert_ok_elim ha_s
      have ha0 : (sail_assert (sv_width == 32 || Functions.xlen == 64) "riscv_vmem.sail:89.36-89.37").run s0 = .ok () s0 := by
        cases h : (sv_width == 32 || Functions.xlen == 64)
        · rw [h] at hca; cases hca
        · simp only [sail_assert, PreSail.sail_assert, EStateM.run, ↓reduceIte]; rfl
      rw [exceptT_bind_ok (liftM_sailME_ok ha0)]
      sail_step h1 => epr, spr, hpr
      obtain ⟨pr, hspr, hepr, hpr_s⟩ := liftM_sailME_stateEq (stateEq_read_pte _ _) hpr
      subst spr; subst hepr
      have hpr_step : ∀ {pa1 : physaddr} {n1 : Nat} {r : Result (BitVec (8 * n1)) ExceptionType},
          (read_pte pa1 n1).run s = .ok r s →
          pa1 = pteEntryAddr sv_width pt_base.toNat vpn_i.toNat →
          n1 = (if sv_width = 32 then 4 else 8) →
          (read_pte pa1 n1).run s0 = .ok r s0 := by
        intro pa1 n1 r hr hpa hn
        exact read_pte_congr hctrl hbytes_eq pa1 n1 (by
          rw [hpa, hn]
          unfold PtTreeProtectedAt at hprot
          cases level with
          | zero => exact hprot vpn_i.toNat hidx_lt
          | succ _ => exact (hprot vpn_i.toNat hidx_lt).1) hr
      have hpr0 := hpr_step hpr_s haddr_eq hsz_eq
      rw [exceptT_bind_ok (liftM_sailME_ok hpr0)]
      cases pr with
      | Err _ => exact (pure_ok_iff.mp h1).1 ▸ rfl
      | Ok pte =>
        sail_step h1 => einv, sinv, hinv
        obtain ⟨inv, hsinv, heinv, hinv_s⟩ := liftM_sailME_stateEq (stateEq_pte_is_invalid _ _) hinv
        subst sinv; subst heinv
        have hinv0 := pte_is_invalid_congr hctrl _ _ hinv_s
        rw [exceptT_bind_ok (liftM_sailME_ok hinv0)]
        cases inv with
        | true => exact (pure_ok_iff.mp h1).1 ▸ rfl
        | false =>
          by_cases hptr : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = true
          · simp only [hptr, ↓reduceIte] at h1 ⊢
            cases level with
            | zero => exact (pure_ok_iff.mp h1).1 ▸ rfl
            | succ lvl =>
              have hgt : ((lvl + 1) >b 0) = true := by simp
              simp only [hgt, ↓reduceIte] at h1 ⊢
              sail_step h1 => rrec, srec, hrec
              have hsrec : srec = s := stateEq_pt_walk sv_width vpn ac priv mxr do_sum _ _ _ ep s rrec srec hrec
              subst srec
              have hlvl : ((↑(lvl + 1) : Int) - 1).toNat = lvl := by omega
              rw [hlvl] at hrec
              have hprot_next_step : ∀ {pa1 : physaddr} {n1 : Nat} (pte1 : BitVec (8 * n1)),
                  pa1 = pteEntryAddr sv_width pt_base.toNat vpn_i.toNat →
                  n1 = (if sv_width = 32 then 4 else 8) →
                  (read_pte pa1 n1).run s0 = .ok (.Ok pte1) s0 →
                  (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb pte1 7 0))
                    (ext_bits_of_PTE pte1)).run s0 = .ok false s0 →
                  pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte1 7 0)) = true →
                  PtTreeProtectedAt SandboxPAddr s0 sv_width (PPN_of_PTE pte1).toNat lvl := by
                rintro pa1 n1 pte1 rfl rfl hr1 hi1 hp1
                exact (hprot vpn_i.toNat hidx_lt).2 pte1 s0 hr1 hi1 hp1
              have hprot_next := hprot_next_step pte haddr_eq hsz_eq hpr0 hinv0 hptr
              have hppn_w : (BitVec.setWidth (if decide (sv_width = 32) = true then 22 else 44) (PPN_of_PTE pte)).toNat =
                  (PPN_of_PTE pte).toNat := by
                rw [BitVec.toNat_setWidth]
                have hlt := (PPN_of_PTE pte).isLt
                apply Nat.mod_eq_of_lt
                rcases hsw with rfl | rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_eq hlt (by decide)
              have hrec0 := hih lvl rfl _ (global || _) ep (hppn_w ▸ hprot_next) hrec
              obtain ⟨he, _⟩ := pure_ok_iff.mp h1; subst he
              rw [hlvl]
              exact liftM_sailME_ok hrec0
          · simp only [hptr, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            sail_step h1 => em, sm, hm
            by_cases hlv : (level >b 0) = true
            · simp only [hlv, ↓reduceIte] at hm ⊢
              obtain ⟨hsm, ⟨hc, hem⟩ | ⟨hc, hem⟩⟩ := ite_throw_pure_split _ _ hm
              · subst sm; subst em
                simp only [hc, ↓reduceIte]
                have hthrow : (ExceptT.run (SailME.throw (Err (PTW_Error.PTW_Misaligned (), ep)) :
                    SailME (Result (PTW_Output sv_width × ext_ptw) (PTW_Error × ext_ptw)) Unit)).run s0 =
                    .ok (.error (.inr (Err (PTW_Error.PTW_Misaligned (), ep)))) s0 := rfl
                rw [exceptT_bind_err hthrow]
                exact (pure_ok_iff.mp h1).1 ▸ rfl
              · subst sm; subst em
                simp only [hc, Bool.false_eq_true, ↓reduceIte]
                have hpure : (ExceptT.run (pure () :
                    SailME (Result (PTW_Output sv_width × ext_ptw) (PTW_Error × ext_ptw)) Unit)).run s0 =
                    .ok (.ok ()) s0 := rfl
                rw [exceptT_bind_ok hpure]
                dsimp only [ExceptT.bindCont] at h1 ⊢
                sail_step h1 => eop, sop, hop
                obtain ⟨okp, hsop, heop, hop_s⟩ := liftM_sailME_stateEq (stateEq_pte_permission_ok _ _ _ _ _ _ _) hop
                subst sop; subst heop
                have hop0 := pte_permission_ok_congr hctrl _ _ _ _ _ _ _ hop_s
                rw [exceptT_bind_ok (liftM_sailME_ok hop0)]
                dsimp only [ExceptT.bindCont] at h1 ⊢
                cases hokp : okp.1 <;> simp only [hokp, hlv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> exact (pure_ok_iff.mp h1).1 ▸ rfl
            · simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hm ⊢
              obtain ⟨hem, hsm⟩ := pure_ok_iff.mp hm; subst sm; subst em
              simp only [pure_bind]
              sail_step h1 => eop, sop, hop
              obtain ⟨okp, hsop, heop, hop_s⟩ := liftM_sailME_stateEq (stateEq_pte_permission_ok _ _ _ _ _ _ _) hop
              subst sop; subst heop
              have hop0 := pte_permission_ok_congr hctrl _ _ _ _ _ _ _ hop_s
              rw [exceptT_bind_ok (liftM_sailME_ok hop0)]
              dsimp only [ExceptT.bindCont] at h1 ⊢
              cases hokp : okp.1 <;> simp only [hokp, hlv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> exact (pure_ok_iff.mp h1).1 ▸ rfl
  intro level
  induction level with
  | zero => intro pb g ep hprot res hr; exact hwalk_step 0 pb g ep hprot (fun _ h => by omega) hr
  | succ lvl ih =>
    intro pb g ep hprot res hr
    exact hwalk_step (lvl + 1) pb g ep hprot (fun lvl' heq => by cases heq; exact ih) hr

theorem ptTreeProtectedAt_emptyTlb {SandboxPAddr : BitVec 64 → Prop} {s0 : State}
    (sv_width : Nat) (pt_base : Nat) :
    ∀ level,
      PtTreeProtectedAt SandboxPAddr s0 sv_width pt_base level →
      PtTreeProtectedAt SandboxPAddr (emptyTlbState s0) sv_width pt_base level := by
  have hctrl_e : CtrlRegsEq s0 (emptyTlbState s0) :=
    ⟨fun r hr => by
      have hne : (Register.tlb == r) = false :=
        beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isCtrlReg] at hr
      simp [emptyTlbState, Std.ExtDHashMap.get?_insert, hne],
     by unfold MstatusCtrlEq; simp [emptyTlbState, Std.ExtDHashMap.get?_insert]⟩
  have hout_e : ∀ pa sz, PteOutside SandboxPAddr s0 pa sz → PteOutside SandboxPAddr (emptyTlbState s0) pa sz :=
    fun pa sz ⟨hm, hn, ho⟩ => ⟨within_mmio_readable_congr hctrl_e.symm pa sz hm, hn, ho⟩
  intro level
  induction level generalizing pt_base with
  | zero => exact fun h idx hi => hout_e _ _ (h idx hi)
  | succ lvl ih =>
    intro h idx hi
    obtain ⟨ho, hn⟩ := h idx hi
    refine ⟨hout_e _ _ ho, fun pte s1 hpr hinv hptr => ?_⟩
    have hs1 : s1 = emptyTlbState s0 := stateEq_read_pte _ _ _ _ _ hpr
    rw [hs1] at hpr
    have hpr0 := read_pte_congr hctrl_e (fun _ _ => rfl) _ _ ho hpr
    have hinv0 := pte_is_invalid_congr hctrl_e _ _ hinv
    exact ih _ (hn pte s0 hpr0 hinv0 hptr)

end CheriProofs
