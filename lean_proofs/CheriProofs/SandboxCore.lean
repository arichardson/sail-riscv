/-
  CheriProofs.SandboxCore
  =======================
  Core invariants, region-scoped CHERI/U-mode/S-mode-no-ASR instruction proofs,
  `SandboxCtx` / `SharedSandboxCtx`, and `tick_pc` / post-tick helpers supporting
  the full-ISA sandboxing theorems in `CheriProofs.Sandboxing` (under Svade,
  `Functions.plat_enable_dirty_update = false`, without assuming `Auth` is closed
  under sentry unsealing).

  Key contents:
    1. `CoreSandboxInv`, `UserSandboxInv`, `TrapStablePrivCsrs`, and `StayedInSandbox`.
    2. Region-scoped capability, CHERI CSR, and U-mode privileged instruction lemmas.
    3. Sentry-jump predicates and `tick_pc` preservation helpers.
    4. Full `try_step` trichotomy lemmas, compositional `UserSandboxTrace` /
       `SupervisorSandboxTrace` theorems, and Bare-mode corollaries build on this
       module in `CheriProofs.SandboxTraps` and `CheriProofs.Sandboxing`.
-/

import CheriProofs.CapMonotonicity
import CheriProofs.SentryDiscipline
import CheriProofs.LocalCapNonLeakage
import CheriProofs.StepAndDecode
import CheriProofs.CtrlAndMemSafety
import CheriProofs.VmemIsolation
import CheriProofs.NotXret

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType
open Privilege PointerMode ExecutionResult Step

/-! ### 1. Core & User Sandbox Invariants, `TrapStablePrivCsrs`, & Region Predicates -/

/-- Privileged capability CSRs expected to stay constant across trap/return.
    Excludes `mepc_y`/`sepc_y` (overwritten by hardware on every trap entry and used
    by `MRET`/`SRET` to resume) and `mscratch_y`/`sscratch_y` (handler scratch CSRs). -/
def isPersistentPrivCapCsr : Register → Bool
  | .mtvec_y | .stvec_y | .mtidc | .stidc => true
  | _ => false

/-- Persistent privileged capability CSRs in `s` equal their values in `s0`. -/
def TrapStablePrivCsrs (s0 s : State) : Prop :=
  ∀ r, isPersistentPrivCapCsr r = true → s.regs.get? r = s0.regs.get? r

/-- Shared region-scoped sandbox invariant pinning capability authority, canonicality,
    persistent privileged capability CSRs, tagged RAM slots inside `SandboxPAddr`,
    mode registers, control CSRs (`CtrlRegsEq`), TLB entries (`TlbSubset`), and raw
    byte+tag RAM outside `SandboxPAddr` (`MemTagsEqOutside`). -/
structure CoreSandboxInv (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 s : State) : Prop where
  bounded : StateBoundedBy Auth s
  canonical : StateCanonical s
  privCsrs : TrapStablePrivCsrs s0 s
  ram : RamCapsBoundedOn SandboxPAddr Auth s
  noDebug : s.regs.get? Register.debug_mode_active = some false
  noDebug0 : s0.regs.get? Register.debug_mode_active = some false
  privEq : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege
  ctrl : CtrlRegsEq s0 s
  tlbSub : TlbSubset s0 s
  memOutside : MemTagsEqOutside SandboxPAddr s0 s

/-- Concrete U-mode sandbox invariant over `CoreSandboxInv`. -/
structure UserSandboxInv (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 s : State) : Prop where
  core : CoreSandboxInv Auth SandboxPAddr s0 s
  privUser : s.regs.get? Register.true_cur_privilege = some .User

theorem CoreSandboxInv.dbgEq {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s : State} (h : CoreSandboxInv Auth SandboxPAddr s0 s) :
    s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active :=
  h.noDebug.trans h.noDebug0.symm

theorem CoreSandboxInv.toFullUnprivSelf {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s : State} (h : CoreSandboxInv Auth SandboxPAddr s0 s) :
    FullUnprivInvOn SandboxPAddr Auth s s :=
  ⟨⟨h.bounded, h.canonical, fun _ _ => rfl, ModeRegsEq.refl s⟩, h.ram⟩

theorem CoreSandboxInv.ofStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : CoreSandboxInv Auth SandboxPAddr s0 s)
    (hstep : FullUnprivInvOn SandboxPAddr Auth s s')
    (hctrl : CtrlRegsEq s s')
    (htlb : TlbSubset s0 s')
    (hmem : MemTagsEqOutside SandboxPAddr s s') :
    CoreSandboxInv Auth SandboxPAddr s0 s' :=
  ⟨hstep.unpriv.bounded, hstep.unpriv.canonical,
   fun r hr => (hstep.unpriv.privCapCsrs r (by cases r <;> simp [isPersistentPrivCapCsr, isPrivCapCsr] at hr ⊢)).trans (h.privCsrs r hr),
   hstep.ram,
   hstep.unpriv.mode.debugModeEq.symm.trans h.noDebug,
   h.noDebug0,
   hstep.unpriv.mode.privilegeEq.symm.trans h.privEq,
   h.ctrl.trans hctrl,
   htlb,
   h.memOutside.trans hmem⟩

theorem CoreSandboxInv.ofRegionCtrlStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : CoreSandboxInv Auth SandboxPAddr s0 s)
    (hstep : RegionCtrlStep SandboxPAddr s s') :
    CoreSandboxInv Auth SandboxPAddr s0 s' :=
  h.ofStep (hstep.nonCap.preserves_fullUnprivOn h.toFullUnprivSelf) hstep.ctrl
    (h.tlbSub.trans hstep.tlb.toSubset) hstep.memOutside

theorem CoreSandboxInv.ofPureCtrlStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : CoreSandboxInv Auth SandboxPAddr s0 s)
    (hstep : PureCtrlStep s s') :
    CoreSandboxInv Auth SandboxPAddr s0 s' :=
  h.ofRegionCtrlStep (hstep.toRegion SandboxPAddr)

theorem CoreSandboxInv.insert_hart_state {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s : State} (htag : TagRamContract) (hinv : CoreSandboxInv Auth SandboxPAddr s0 s)
    (hs : HartState) :
    CoreSandboxInv Auth SandboxPAddr s0 { s with regs := s.regs.insert Register.hart_state hs } := by
  refine ⟨fun r v hget => ?_, fun r v hget => ?_, fun r hr => ?_,
    ramCapsPredOn_of_regs_update htag s _ hinv.ram,
    by simpa [Std.ExtDHashMap.get?_insert] using hinv.noDebug,
    hinv.noDebug0,
    by simpa [Std.ExtDHashMap.get?_insert] using hinv.privEq,
    hinv.ctrl.trans ⟨fun r hr => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
    hinv.tlbSub.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]).toSubset,
    hinv.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)⟩
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.hart_state = r := eq_of_beq hb; subst heq; exact trivial
    · exact hinv.bounded r v hget
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.hart_state = r := eq_of_beq hb; subst heq; exact trivial
    · exact hinv.canonical r v hget
  · have hne : (Register.hart_state == r) = false := by
      cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne] using hinv.privCsrs r hr
  · have hne : (Register.hart_state == r) = false :=
      beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isCtrlReg] at hr
    dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne]

theorem CoreSandboxInv.pointwiseTranslate {Auth : AuthoritySet}
    {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {s0 s : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (h : CoreSandboxInv Auth SandboxPAddr s0 s) :
    PointwiseTranslateOk SandboxVAddr SandboxPAddr s :=
  translateAddr_sound_of_vmemInv hSvade hvmem h.dbgEq h.privEq h.ctrl h.tlbSub h.memOutside

theorem CoreSandboxInv.subpageTranslate {Auth : AuthoritySet}
    {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {s0 s : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (h : CoreSandboxInv Auth SandboxPAddr s0 s) :
    SubpageTranslateOk SandboxVAddr SandboxPAddr s :=
  translateAddr_subpage_bytes_sound hSvade (h.pointwiseTranslate hSvade hvmem)

theorem CoreSandboxInv.reverseTranslate {Auth : AuthoritySet}
    {SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop} {s0 s : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
    (h : CoreSandboxInv Auth SandboxPAddr s0 s) :
    ReverseTranslateOk SharedVAddr SharedPAddr s :=
  translateAddr_shared_of_vmemInv hSvade hvmem.1 hshared h.dbgEq h.privEq h.ctrl h.tlbSub h.memOutside

theorem UserSandboxInv.ofStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : UserSandboxInv Auth SandboxPAddr s0 s)
    (hstep : FullUnprivInvOn SandboxPAddr Auth s s')
    (hctrl : CtrlRegsEq s s')
    (htlb : TlbSubset s0 s')
    (hmem : MemTagsEqOutside SandboxPAddr s s') :
    UserSandboxInv Auth SandboxPAddr s0 s' :=
  ⟨h.core.ofStep hstep hctrl htlb hmem, hstep.unpriv.mode.privilegeEq.symm.trans h.privUser⟩

theorem UserSandboxInv.ofRegionCtrlStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : UserSandboxInv Auth SandboxPAddr s0 s)
    (hstep : RegionCtrlStep SandboxPAddr s s') :
    UserSandboxInv Auth SandboxPAddr s0 s' :=
  ⟨h.core.ofRegionCtrlStep hstep, hstep.nonCap.2.1.privilegeEq.symm.trans h.privUser⟩

theorem UserSandboxInv.ofPureCtrlStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : UserSandboxInv Auth SandboxPAddr s0 s)
    (hstep : PureCtrlStep s s') :
    UserSandboxInv Auth SandboxPAddr s0 s' :=
  ⟨h.core.ofPureCtrlStep hstep, hstep.nonCap.2.1.privilegeEq.symm.trans h.privUser⟩

theorem UserSandboxInv.insert_hart_state {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s : State} (htag : TagRamContract) (hinv : UserSandboxInv Auth SandboxPAddr s0 s)
    (hs : HartState) :
    UserSandboxInv Auth SandboxPAddr s0 { s with regs := s.regs.insert Register.hart_state hs } :=
  ⟨hinv.core.insert_hart_state htag hs, by simpa [Std.ExtDHashMap.get?_insert] using hinv.privUser⟩

/-- Every capability memory access (`Cap_Read`, `Cap_Write`, `Cap_ReadWrite`) authorized by a
    capability in `Auth` targets a virtual address inside `SandboxVAddr`. Writes are bounded
    separately by `AuthWriteBoundedToVAddr`. -/
def AuthBoundedToVAddr (Auth : AuthoritySet) (SandboxVAddr : BitVec 64 → Prop) : Prop :=
  ∀ c va acc, Auth.holds c → CapMemAuthorised c va acc → SandboxVAddr va

theorem authBoundedToVAddr_univ (Auth : AuthoritySet) :
    AuthBoundedToVAddr Auth (fun _ => True) :=
  fun _ _ _ _ _ => trivial

/-- Non-circular predicate asserting that a transition kept `PCC`, `nextPCC`,
    `true_cur_privilege`, and the control bits of `mstatus` inside the sandbox. -/
structure StayedInSandbox (Auth : AuthoritySet) (s s' : State) : Prop where
  pcc : ∀ v, s'.regs.get? Register.PCC = some v → Auth.holds v
  nextPcc : ∀ v, s'.regs.get? Register.nextPCC = some v → Auth.holds v
  privEq : s'.regs.get? Register.true_cur_privilege = s.regs.get? Register.true_cur_privilege
  mstatusCtrl : MstatusCtrlEq s s'

/-- Bundled platform, Svade, virtual-memory, and authority-bound context for sandbox proofs. -/
structure SandboxCtx (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State) : Prop where
  svade : Functions.plat_enable_dirty_update = false
  tagRam : TagRamContract
  plat : PlatformExterns
  granuleClosed : GranuleClosed SandboxPAddr
  vmemSafe : InitialVmemSafe SandboxVAddr SandboxPAddr s0
  vaddrBound : AuthBoundedToVAddr Auth SandboxVAddr
  writeBound : AuthWriteBoundedToVAddr Auth SandboxVAddr

/-- Bundled context for shared-RAM local-capability (`G`/`SL`) non-leakage theorems. -/
structure SharedSandboxCtx (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State) : Prop where
  svade : Functions.plat_enable_dirty_update = false
  tagRam : TagRamContract
  plat : PlatformExterns
  vmemSafe : InitialVmemSafe SandboxVAddr SandboxPAddr s0
  sharedVmemSafe : InitialSharedVmemSafe SharedVAddr SharedPAddr s0
  noSL : AuthHasNoSLOn Auth SharedVAddr

theorem SandboxCtx.toShared {SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
    (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr) :
    SharedSandboxCtx SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr Auth s0 :=
  ⟨ctx.svade, ctx.tagRam, ctx.plat, ctx.vmemSafe, hshared, hnoSL⟩

theorem SandboxCtx.ofBare {R : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed R)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
    (hva_bound : AuthBoundedToVAddr Auth R)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth R) :
    SandboxCtx R R Auth s0 :=
  ⟨hSvade, htag, hplat, hgran, initialVmemSafe_of_bare R s0 hbare, hva_bound, hwrite_bound⟩

/-! ### 2. Sentry-Jump & Post-Execute / Post-`tick_pc` Predicates -/

/-- The 3 instructions that can unseal a sealed sentry capability into `nextPCC`. -/
def isSentryJumpInstr : instruction → Bool
  | .Make_instruction_J (.JALR_capmode _) => true
  | .Make_instruction_C (.C_JR_capmode _) => true
  | .Make_instruction_C (.C_JALR_capmode _) => true
  | _ => false

/-- The 9 capability memory instructions handled directly with region-scoped RAM proofs. -/
private def isCapMemInstr : instruction → Bool
  | .Make_instruction_L (.LoadCapImm _) => true
  | .Make_instruction_L (.LoadResCap _) => true
  | .Make_instruction_S (.StoreCapImm _) => true
  | .Make_instruction_S (.StoreCondCap _) => true
  | .Make_instruction_A (.AMOSwapCap _) => true
  | .Make_instruction_C (.C_LYSP _) => true
  | .Make_instruction_C (.C_LY _) => true
  | .Make_instruction_C (.C_SYSP _) => true
  | .Make_instruction_C (.C_SY _) => true
  | _ => false

/-- Post-`execute` state predicate for sentry jumps, scoped to `SandboxPAddr`:
    every register other than `nextPCC`, every privileged CSR, all control CSRs, `tlb`,
    `utidc`, and all raw bytes/tags outside `SandboxPAddr` are preserved, while `nextPCC`
    is either in `Auth` or an unsealed sentry from `Auth` at its exact entry address. -/
structure FullUnprivInvOrSentryOn (SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 s' : State) : Prop where
  regs :
    ∀ (r : Register) (v : RegisterType r),
      s'.regs.get? r = some v →
      match r with
      | .nextPCC => Auth.holds v ∨ (UnsealedSentryFrom Auth v ∧ s'.regs.get? Register.nextPC = some v.address)
      | r => RegBoundedBy Auth r v
  canonical : StateCanonical s'
  privCsrs : PrivCapCsrsEq s0 s'
  mode : ModeRegsEq s0 s'
  ram : RamCapsBoundedOn SandboxPAddr Auth s'
  ctrl : CtrlRegsEq s0 s'
  tlb : TlbEq s0 s'
  memOutside : MemTagsEqOutside SandboxPAddr s0 s'
  utidc : s'.regs.get? Register.utidc = s0.regs.get? Register.utidc

/-- Post-`tick_pc` sentry entry state scoped to `SandboxPAddr`: `PCC` (and `nextPCC`)
    may hold an unsealed sentry from `Auth` at its exact entry address, `PC` equals
    `PCC.address`, and every other register, all 8 M/S privileged CSRs, control CSRs,
    `tlb`, `utidc`, and raw bytes/tags outside `SandboxPAddr` remain preserved. -/
structure SentryEntryStateOn (SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 s' : State) : Prop where
  regs :
    ∀ (r : Register) (v : RegisterType r),
      s'.regs.get? r = some v →
      match r with
      | .PCC => (Auth.holds v ∨ UnsealedSentryFrom Auth v) ∧ PccNotSealed v
      | .nextPCC => Auth.holds v ∨ UnsealedSentryFrom Auth v
      | r => RegBoundedBy Auth r v
  pcCoupled : ∀ v, s'.regs.get? Register.PCC = some v → s'.regs.get? Register.PC = some v.address
  canonical : StateCanonical s'
  privCsrs : PrivCapCsrsEq s0 s'
  mode : ModeRegsEq s0 s'
  ram : RamCapsBoundedOn SandboxPAddr Auth s'
  ctrl : CtrlRegsEq s0 s'
  tlb : TlbEq s0 s'
  memOutside : MemTagsEqOutside SandboxPAddr s0 s'
  utidc : s'.regs.get? Register.utidc = s0.regs.get? Register.utidc

/-- If `PCC` and `nextPCC` are both in `Auth` after `tick_pc`, a `SentryEntryStateOn`
    collapses directly back into `UserSandboxInv`. -/
theorem SentryEntryStateOn.toUserSandboxInv_of_inAuth {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s_base s' : State}
    (hbase : UserSandboxInv Auth SandboxPAddr s0 s_base)
    (hent : SentryEntryStateOn SandboxPAddr Auth s_base s')
    (hpcc : ∀ v, s'.regs.get? Register.PCC = some v → Auth.holds v)
    (hnpcc : ∀ v, s'.regs.get? Register.nextPCC = some v → Auth.holds v) :
    UserSandboxInv Auth SandboxPAddr s0 s' := by
  refine ⟨⟨fun r v hget => ?_, hent.canonical, ?_, hent.ram,
           hent.mode.debugModeEq.symm.trans hbase.core.noDebug,
           hbase.core.noDebug0,
           hent.mode.privilegeEq.symm.trans hbase.core.privEq,
           hbase.core.ctrl.trans hent.ctrl,
           hbase.core.tlbSub.trans hent.tlb.toSubset,
           hbase.core.memOutside.trans hent.memOutside⟩,
          hent.mode.privilegeEq.symm.trans hbase.privUser⟩
  · have hr := hent.regs r v hget
    cases r with
    | PCC => exact ⟨hpcc v hget, hr.2⟩
    | nextPCC => exact hnpcc v hget
    | _ => exact hr
  · intro r hr
    exact (hent.privCsrs r (by cases r <;> simp [isPersistentPrivCapCsr, isPrivCapCsr] at hr ⊢)).trans
      (hbase.core.privCsrs r hr)

/-! ### 3. Region-Scoped Capability Memory, Sentry-Jump, CHERI, & U-Mode Privileged Proofs -/

private theorem pureSail_canC_tagged_sb (auth_val : Capability) :
    PureSail (do if (← canC auth_val) then pure ext_access_type.Tagged else pure ext_access_type.Data) :=
  PureSail.bind (pureSail_canC auth_val) fun b _ => by cases b <;> exact PureSail.pure trivial

private theorem capCanonical_with_tag_sb (c : Capability) (t : Bool) (h : CapCanonical c) :
    CapCanonical { c with tag := t } := h

private theorem capCanonical_null_with_addr_sb (addr : BitVec 64) :
    CapCanonical { null_cap with address := addr } := by
  dsimp only [CapCanonical, null_cap]
  decide

/-- Auxiliary `UnprivCapInv` tracking `CtrlRegsEq`, `TlbEq`, `MemTagsEq`, and `utidc`
    equality relative to `s_base` (for pure cap-register CHERI ops, `tick_pc`, sentry jumps,
    and `ddc` / read-only `tidc` CSR ops). -/
def UnprivCapInv.ctrlTlbMem (htag : TagRamContract) (s_base : State) : UnprivCapInv where
  inv st :=
    CtrlRegsEq s_base st ∧ TlbEq s_base st ∧ MemTagsEq s_base st ∧
    st.regs.get? Register.utidc = s_base.regs.get? Register.utidc
  cap _ := True
  pccCap _ := True
  pccToCap _ := trivial
  untagged _ _ _ := trivial
  downwardOf _ _ _ _ := trivial
  downwardOfCanon _ _ _ _ _ _ := trivial
  downwardPair _ _ _ _ _ _ _ _ := trivial
  downwardPcc _ _ _ _ _ _ := trivial
  rX_full r s _ s' hinv hrun := by rw [stateEq_rX_full r s _ s' hrun]; exact ⟨hinv, trivial⟩
  wX_full r v _ := by
    cases r with | Regno n =>
    unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals
      intro s _ s' hinv hrun
      have hs' := writeReg_ok_elim hrun
      rw [hs']
      refine ⟨⟨hinv.1.trans ⟨fun r' hr' => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
               hinv.2.1.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]),
               hinv.2.2.1.trans ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩,
               by simpa [Std.ExtDHashMap.get?_insert] using hinv.2.2.2⟩, trivial⟩
      dsimp only; rw [Std.ExtDHashMap.get?_insert]
      split
      · rename_i hb; have heq := eq_of_beq hb; subst heq; simp [isCtrlReg] at hr'
      · rfl
  readPCC s _ s' hinv hrun := by obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hinv, trivial⟩
  readNextPCC s _ s' hinv hrun := by obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hinv, trivial⟩
  readDDC s _ s' hinv hrun := by obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hinv, trivial⟩
  writeNextPC v s _ s' hinv hrun := by
    rw [writeReg_ok_elim hrun]
    refine ⟨⟨hinv.1.trans ⟨fun r' hr' => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
             hinv.2.1.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]),
             hinv.2.2.1.trans ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩,
             by simpa [Std.ExtDHashMap.get?_insert] using hinv.2.2.2⟩, trivial⟩
    have hfalse : (Register.nextPC == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
    dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hfalse]
  writeNextPCC {_} _ s _ s' hinv hrun := by
    rw [writeReg_ok_elim hrun]
    refine ⟨⟨hinv.1.trans ⟨fun r' hr' => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
             hinv.2.1.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]),
             hinv.2.2.1.trans ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩,
             by simpa [Std.ExtDHashMap.get?_insert] using hinv.2.2.2⟩, trivial⟩
    have hfalse : (Register.nextPCC == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
    dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hfalse]

private theorem ctrlTlbMem_write_ddc (htag : TagRamContract) (s_base : State) (c : Capability) :
    PreservesInv (UnprivCapInv.ctrlTlbMem htag s_base).inv (writeReg Register.ddc c) := by
  intro s _ s' hinv hrun
  rw [writeReg_ok_elim hrun]
  refine ⟨⟨hinv.1.trans ⟨fun r' hr' => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
           hinv.2.1.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]),
           hinv.2.2.1.trans ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩,
           by simpa [Std.ExtDHashMap.get?_insert] using hinv.2.2.2⟩, trivial⟩
  have hfalse : (Register.ddc == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
  dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hfalse]

private theorem ctrlTlbMem_write_utidc (htag : TagRamContract) (s_base : State) (c : Capability) :
    PreservesInv (fun st => CtrlRegsEq s_base st ∧ TlbEq s_base st ∧ MemTagsEq s_base st)
      (writeReg Register.utidc c) := by
  intro s _ s' hinv hrun
  rw [writeReg_ok_elim hrun]
  refine ⟨⟨hinv.1.trans ⟨fun r' hr' => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
           hinv.2.1.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]),
           hinv.2.2.trans ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩⟩, trivial⟩
  have hfalse : (Register.utidc == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
  dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hfalse]

private theorem stateEq_mem_read_cap (htag : TagRamContract)
    (typ : AccessType ext_access_type) (addr : physaddr) (pbmt : PBMT) (aq rl res : Bool) :
    StateEq (mem_read_cap typ addr pbmt aq rl res) := by
  intro s r s' hrun
  exact (mem_read_cap_predOn (Region := fun _ => True) (R := fun st => st = s) (P := fun _ => True)
    (fun _ _ => trivial) htag typ addr pbmt aq rl res trivial s r s'
    ⟨rfl, fun _ _ _ _ _ _ _ => trivial⟩ hrun).1.1

private theorem mem_write_cap_preserves_utidc (htag : TagRamContract) (hplat : PlatformExterns)
    (addr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (s : State) (res : Result Bool ExceptionType) (s' : State)
    (hrun : (mem_write_cap addr pbmt cap aq rl con).run s = .ok res s') :
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc :=
  (mem_write_cap_predOn (Region := fun _ => True)
    (R := fun st => st.regs.get? Register.utidc = s.regs.get? Register.utidc)
    (P := fun _ => True)
    (fun _ _ hc _ h => (hc Register.utidc rfl).symm.trans h)
    htag hplat addr pbmt cap aq rl con (fun _ _ => trivial)
    s res s' ⟨rfl, fun _ _ _ _ _ _ _ => trivial⟩ hrun).1.1

private theorem capByteWriteAuthorised_of_capMemAuthorised {c : Capability} {va : BitVec 64}
    {acc : CapAccessType}
    (hw : acc = .Cap_Write ∨ acc = .Cap_ReadWrite)
    (hauth : CapMemAuthorised c va acc) :
    ∀ k < 16, CapByteWriteAuthorised c (BitVec.ofNat 64 (va.toNat + k)) := by
  obtain ⟨ht, hnm, huns, hperm, base, top, hcb, hcase⟩ := hauth
  have hcanw : ∃ s', (canW c).run default = .ok true s' := by
    rcases hw with rfl | rfl
    · exact hperm
    · exact hperm.2
  have hcs : Functions.cap_size.toNat = 16 := by decide
  rw [hcs] at hcase
  intro k hk
  refine ⟨ht, hnm, huns, hcanw, base, top, hcb, ?_⟩
  rcases hcase with ⟨hlo, hhi⟩ | hinf
  · left
    have hlt : va.toNat + k < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 (va.toNat + k)).toNat = va.toNat + k := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hto]; omega
  · right; exact hinf

private theorem subpage_of_aligned_16 {va : BitVec 64}
    (halign : is_aligned_vaddr (virtaddr.Virtaddr va) Functions.cap_size.toNat = true) :
    va.toNat % 4096 + 16 ≤ 4096 := by
  have hdvd : 16 ∣ va.toNat := by
    simp only [is_aligned_vaddr, beq_iff_eq] at halign
    have hcs : Functions.cap_size.toNat = 16 := by decide
    rw [hcs] at halign
    have hmod : va.toNat % 16 = 0 := by
      have : (va.toNat : Int) % (16 : Int) = 0 := by
        simpa [BitVec.toNatInt, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] using halign
      exact_mod_cast this
    exact Nat.dvd_of_mod_eq_zero hmod
  have hdvd_mod : 16 ∣ va.toNat % 4096 := (Nat.dvd_mod_iff (by decide : 16 ∣ 4096)).mpr hdvd
  have hlt : va.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
  omega

private theorem load_tail_fullUnprivOn (Region : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s0 : State) (htag : TagRamContract) (rd : regidx) (v auth_val : Capability)
    (hv : Auth.holds v ∧ CapCanonical v) (ptw : ext_ptw) :
    PreservesInv (FullUnprivInvOn Region Auth s0)
      (do
        let c ← legalizeLoadedPermissions
          (clearTagIf v (← ((pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
            (do pure (Functions.not (← canC auth_val)))))) auth_val
        wY_bits rd c
        pure RETIRE_SUCCESS) := by
  let U := UnprivCapInv.fullUnprivOn Region Auth s0 htag
  exact PreservesInv.bind
    (U.liftPure (PureSail.orM (PureSail.pure trivial)
      (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial))) fun clear_tag _ =>
    PreservesInv.bind
      (U.liftPure ((pureSail_legalizeLoadedPermissions _ auth_val).weaken fun _ h =>
        let hc := U.clearTagIf_cap hv clear_tag
        ⟨Auth.downward _ _ hc.1 (h.authorityLe (Auth.wellFormed _ hc.1) (Auth.hasBounds _ hc.1)), h.preservesCanonical hc.2⟩)) fun _ hfinal =>
      PreservesInv.bind (U.wY_bits rd hfinal) fun _ _ => PreservesInv.pure trivial

private theorem load_tail_ctrlTlbMem (htag : TagRamContract) (s_base : State)
    (rd : regidx) (v auth_val : Capability) (ptw : ext_ptw) :
    PreservesInv (UnprivCapInv.ctrlTlbMem htag s_base).inv
      (do
        let c ← legalizeLoadedPermissions
          (clearTagIf v (← ((pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
            (do pure (Functions.not (← canC auth_val)))))) auth_val
        wY_bits rd c
        pure RETIRE_SUCCESS) := by
  let U := UnprivCapInv.ctrlTlbMem htag s_base
  exact PreservesInv.bind
    (U.liftPure (PureSail.orM (PureSail.pure trivial)
      (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial))) fun clear_tag _ =>
    PreservesInv.bind
      (U.liftPure (pureSail_legalizeLoadedPermissions _ auth_val)) fun _ hfinal =>
      PreservesInv.bind (U.wY_bits rd trivial) fun _ _ => PreservesInv.pure trivial

private theorem mem_read_cap_fullUnprivOn (Region : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s0 : State) (htag : TagRamContract)
    (typ : AccessType ext_access_type) (addr : physaddr) (pbmt : PBMT) (aq rl res : Bool)
    (hreg : Region (bits_of_physaddr addr)) :
    PreservesInv (FullUnprivInvOn Region Auth s0) (mem_read_cap typ addr pbmt aq rl res)
      (fun r => match r with | .Ok c => Auth.holds c ∧ CapCanonical c | .Err _ => True) :=
  PreservesInv.ofEquiv (fullUnprivInvOn_iff Region Auth s0)
    ((mem_read_cap_predOn (Region := Region) (R := UnprivInv Auth s0) Auth.untagged htag typ addr pbmt aq rl res hreg).weaken
      fun r hr => by
        cases r with
        | Err _ => exact trivial
        | Ok c => obtain ⟨hauth, t, b, rfl⟩ := hr; exact ⟨hauth, capCanonical_bitsToCap t b⟩)

private theorem mem_write_cap_fullUnprivOn (Region : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s0 : State) (htag : TagRamContract) (hplat : PlatformExterns)
    (addr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (hc : Auth.holds cap) :
    PreservesInv (FullUnprivInvOn Region Auth s0) (mem_write_cap addr pbmt cap aq rl con) :=
  PreservesInv.ofEquiv (fullUnprivInvOn_iff Region Auth s0)
    (mem_write_cap_predOn (Region := Region) (capModeRegOnly_unprivInv Auth s0) htag hplat addr pbmt cap aq rl con
      (fun _ _ => hc))

/-- Combined single-step preservation bundle for region-scoped sandbox capability, control, TLB, RAM, and `utidc` invariants. -/
structure CapStepPres (SandboxPAddr : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s s' : State) : Prop where
  unpriv : FullUnprivInvOn SandboxPAddr Auth s s'
  ctrl : CtrlRegsEq s s'
  tlb : TlbEq s s'
  memOutside : MemTagsEqOutside SandboxPAddr s s'
  utidcEq : s'.regs.get? Register.utidc = s.regs.get? Register.utidc

private theorem CapStepPres.refl (SandboxPAddr : BitVec 64 → Prop) (Auth : AuthoritySet)
    {s : State} (hfull : FullUnprivInvOn SandboxPAddr Auth s s) :
    CapStepPres SandboxPAddr Auth s s :=
  ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s, rfl⟩

private theorem execute_LoadCapImm_preserves
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet)
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (rd rs1 : regidx) (imm : BitVec 12)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s s)
    (hpt : PointwiseTranslateOk SandboxVAddr SandboxPAddr s)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok res s') :
    CapStepPres SandboxPAddr Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn SandboxPAddr Auth s htag
  let UC := UnprivCapInv.ctrlTlbMem htag s
  have hcm0 : UC.inv s := ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩
  unfold execute_LoadCapImm at hrun; dsimp only at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
  | none =>
    have hva : SandboxVAddr (bits_of_virtaddr vaddr) :=
      hva_bound auth_val _ Cap_Read hauth_cap.1 (hspec2.2.1 rfl).1
    sail_step hrun => typ, s3, h3
    rw [(pureSail_canC_tagged_sb auth_val).stateEq h3] at hrun
    simp only [pure_bind] at hrun
    sail_step hrun => tr, s4, h4
    have hs4 : s4 = s1 := stateEq_translateAddr_of_svade hSvade vaddr _ s1 tr s4 h4
    rw [hs4] at hrun
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      have hpa : SandboxPAddr (bits_of_physaddr pa) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        rw [hs4] at h4
        exact hpt va _ p pbmt ext_ptw s hva (hs1 ▸ h4)
      sail_step hrun => mr, s5, h5
      have hs5 : s5 = s1 := stateEq_mem_read_cap htag _ pa pbmt false false false s1 mr s5 h5
      have ⟨hfull5, hmr⟩ := mem_read_cap_fullUnprivOn SandboxPAddr Auth s htag _ pa pbmt false false false hpa s1 mr s5 hfull1 h5
      cases mr with
      | Err _ => rw [← (pure_ok_iff.mp hrun).2, hs5, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
      | Ok v =>
        dsimp only at hmr hrun
        split at hrun
        · rw [← (pure_ok_iff.mp hrun).2, hs5, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
        · have hf' := (load_tail_fullUnprivOn SandboxPAddr Auth s htag rd v auth_val hmr ext_ptw s5 res s' hfull5 hrun).1
          have hcm5 : UC.inv s5 := by rw [hs5, hs1]; exact hcm0
          have hc' := (load_tail_ctrlTlbMem htag s rd v auth_val ext_ptw s5 res s' hcm5 hrun).1
          exact ⟨hf', hc'.1, hc'.2.1, hc'.2.2.1.toOutside SandboxPAddr, hc'.2.2.2⟩

private theorem execute_LoadResCap_preserves
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet)
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (rd rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s s)
    (hpt : PointwiseTranslateOk SandboxVAddr SandboxPAddr s)
    (hrun : (execute_LoadResCap rd rs1 aq rl).run s = .ok res s') :
    CapStepPres SandboxPAddr Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn SandboxPAddr Auth s htag
  let UC := UnprivCapInv.ctrlTlbMem htag s
  have hcm0 : UC.inv s := ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩
  unfold execute_LoadResCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
  | none =>
    have hva : SandboxVAddr (bits_of_virtaddr vaddr) :=
      hva_bound auth_val _ Cap_Read hauth_cap.1 (hspec2.2.1 rfl).1
    sail_step hrun => typ, s3, h3
    rw [(pureSail_canC_tagged_sb auth_val).stateEq h3] at hrun
    simp only [pure_bind] at hrun
    sail_step hrun => tr, s4, h4
    have hs4 : s4 = s1 := stateEq_translateAddr_of_svade hSvade vaddr _ s1 tr s4 h4
    rw [hs4] at hrun
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      have hpa : SandboxPAddr (bits_of_physaddr pa) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        rw [hs4] at h4
        exact hpt va _ p pbmt ext_ptw s hva (hs1 ▸ h4)
      sail_step hrun => mr, s5, h5
      have hs5 : s5 = s1 := stateEq_mem_read_cap htag _ pa pbmt aq (aq && rl) true s1 mr s5 h5
      have ⟨hfull5, hmr⟩ := mem_read_cap_fullUnprivOn SandboxPAddr Auth s htag _ pa pbmt aq (aq && rl) true hpa s1 mr s5 hfull1 h5
      cases mr with
      | Err _ => rw [← (pure_ok_iff.mp hrun).2, hs5, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
      | Ok v =>
        dsimp only at hmr hrun
        split at hrun
        · rw [← (pure_ok_iff.mp hrun).2, hs5, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
        · sail_step hrun => _, s6, h6
          have hcs6 := hplat.load_reservation_capState _ s5 _ s6 h6
          have htlb6 := hplat.load_reservation_tlbEq _ s5 _ s6 h6
          have hfull6 := (PreservesInv.ofEquiv (fullUnprivInvOn_iff SandboxPAddr Auth s)
            ((hplat.load_reservation_capState _).toPreservesInvOn (capModeRegOnly_unprivInv Auth s)) s5 _ s6 hfull5 h6).1
          rw [hs5, hs1] at hcs6 htlb6
          have hcm6 : UC.inv s6 :=
            ⟨hcs6.2.2.2.1, htlb6, ⟨hcs6.2.2.2.2.1, hcs6.2.2.2.2.2⟩, (hcs6.1 .utidc rfl).symm⟩
          have hf' := (load_tail_fullUnprivOn SandboxPAddr Auth s htag rd v auth_val hmr ext_ptw s6 res s' hfull6 hrun).1
          have hc' := (load_tail_ctrlTlbMem htag s rd v auth_val ext_ptw s6 res s' hcm6 hrun).1
          exact ⟨hf', hc'.1, hc'.2.1, hc'.2.2.1.toOutside SandboxPAddr, hc'.2.2.2⟩

private theorem execute_StoreCapImm_preserves
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet)
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (rs2 rs1 : regidx) (imm : BitVec 12)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s s)
    (hsub : SubpageTranslateOk SandboxVAddr SandboxPAddr s)
    (hrun : (execute_StoreCapImm rs2 rs1 imm).run s = .ok res s') :
    CapStepPres SandboxPAddr Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn SandboxPAddr Auth s htag
  unfold execute_StoreCapImm at hrun; dsimp only at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec2.2.1 rfl
    have hvin : ∀ k < 16, SandboxVAddr (BitVec.ofNat 64 ((bits_of_virtaddr vaddr).toNat + k)) :=
      fun k hk => hwrite_bound auth_val _ hauth_cap.1
        (capByteWriteAuthorised_of_capMemAuthorised (Or.inl rfl) hauth_m k hk)
    sail_step hrun => c_rs2, s3, h3
    have hs3 : s3 = s1 := stateEq_rY_bits rs2 s1 c_rs2 s3 h3
    have ⟨hfull3, hc_rs2⟩ := U.rY_bits rs2 s1 c_rs2 s3 hfull1 h3
    sail_step hrun => b_canC, s4, h4
    rw [(pureSail_canC auth_val).stateEq h4] at hrun
    simp only [pure_bind] at hrun
    sail_step hrun => c2, s5, h5
    have hleg := (pureSail_legalizeStoredPermissions (clearTagIf c_rs2 (Functions.not b_canC)) auth_val).weaken fun _ h =>
      U.downwardOf _ _ (U.clearTagIf_cap hc_rs2 (Functions.not b_canC)) h
    have ⟨hfull5, hc2⟩ := hleg.toPreservesInvAny (I := FullUnprivInvOn SandboxPAddr Auth s) s3 c2 s5 hfull3 h5
    have hs5 : s5 = s3 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq h5
    sail_step hrun => tr, s6, h6
    have hs6 : s6 = s5 := stateEq_translateAddr_of_svade hSvade vaddr _ s5 tr s6 h6
    rw [hs6] at hrun
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2, hs5, hs3, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
    | Ok t =>
      rcases t with ⟨pa, pbmt, _⟩
      have hpa_sub : (bits_of_physaddr pa).toNat + 16 ≤ 2 ^ 64 ∧
          ∀ k < 16, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        rw [hs6, hs5, hs3, hs1] at h6
        exact hsub va 16 _ p pbmt _ s (by decide) (subpage_of_aligned_16 halign) hvin h6
      dsimp only at hrun
      split at hrun
      · rw [← (pure_ok_iff.mp hrun).2, hs5, hs3, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
      · sail_step hrun => mw, s7, h7
        have hf7 := (mem_write_cap_fullUnprivOn SandboxPAddr Auth s htag hplat pa pbmt c2 false false false hc2.1 s5 mw s7 hfull5 h7).1
        have hreg7 := mem_write_cap_region_safe htag hplat hgran pa pbmt c2 false false false hpa_sub.1 hpa_sub.2 s5 mw s7 h7
        have hut7 := mem_write_cap_preserves_utidc htag hplat pa pbmt c2 false false false s5 mw s7 h7
        rw [hs5, hs3, hs1] at hreg7 hut7
        cases mw with
        | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hf7, hreg7.1, hreg7.2.1, hreg7.2.2, hut7⟩
        | Ok b =>
          cases b
          · exact absurd hrun internal_error_not_ok
          · rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hf7, hreg7.1, hreg7.2.1, hreg7.2.2, hut7⟩

private theorem execute_StoreCondCap_preserves
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet)
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s s)
    (hsub : SubpageTranslateOk SandboxVAddr SandboxPAddr s)
    (hrun : (execute_StoreCondCap rd rs2 rs1 aq rl).run s = .ok res s') :
    CapStepPres SandboxPAddr Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn SandboxPAddr Auth s htag
  have hcancel : ∀ (v : BitVec 64) (sa sb : State) (out : ExecutionResult),
      FullUnprivInvOn SandboxPAddr Auth s sa →
      CtrlRegsEq s sa → TlbEq s sa → MemTagsEqOutside SandboxPAddr s sa →
      sa.regs.get? Register.utidc = s.regs.get? Register.utidc →
      (do wX_bits rd v; cancel_reservation (); pure RETIRE_SUCCESS).run sa = .ok out sb →
      CapStepPres SandboxPAddr Auth s sb := by
    intro v sa sb out hfa hctrl_a htlb_a hmem_a hut_a hr
    sail_step hr => _, s1, h1
    have hfa1 := (U.wX_bits rd v sa () s1 hfa h1).1
    have hpc1 := PureCtrlRel.wX_bits htag rd v sa () s1 h1
    sail_step hr => _, s2, h2
    have hcs2 := hplat.cancel_reservation_capState s1 () s2 h2
    have htlb2 := hplat.cancel_reservation_tlbEq s1 () s2 h2
    have hfa2 := (PreservesInv.ofEquiv (fullUnprivInvOn_iff SandboxPAddr Auth s)
      (hplat.cancel_reservation_capState.toPreservesInvOn (capModeRegOnly_unprivInv Auth s)) s1 () s2 hfa1 h2).1
    rw [← (pure_ok_iff.mp hr).2]
    exact ⟨hfa2,
      hctrl_a.trans (hpc1.ctrl.trans hcs2.2.2.2.1),
      htlb_a.trans (hpc1.tlb.trans htlb2),
      hmem_a.trans ((hpc1.memTags.toOutside SandboxPAddr).trans
        (MemTagsEq.toOutside SandboxPAddr ⟨hcs2.2.2.2.2.1, hcs2.2.2.2.2.2⟩)),
      (hcs2.1 .utidc rfl).symm.trans (hpc1.nonCap.utidc_eq.trans hut_a)⟩
  unfold execute_StoreCondCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec2.2.1 rfl
    have hvin : ∀ k < 16, SandboxVAddr (BitVec.ofNat 64 ((bits_of_virtaddr vaddr).toNat + k)) :=
      fun k hk => hwrite_bound auth_val _ hauth_cap.1
        (capByteWriteAuthorised_of_capMemAuthorised (Or.inl rfl) hauth_m k hk)
    sail_step hrun => c_rs2, s3, h3
    have hs3 : s3 = s1 := stateEq_rY_bits rs2 s1 c_rs2 s3 h3
    have ⟨hfull3, hc_rs2⟩ := U.rY_bits rs2 s1 c_rs2 s3 hfull1 h3
    sail_step hrun => b_canC, s4, h4
    rw [(pureSail_canC auth_val).stateEq h4] at hrun
    simp only [pure_bind] at hrun
    sail_step hrun => c2, s5, h5
    have hleg := (pureSail_legalizeStoredPermissions (clearTagIf c_rs2 (Functions.not b_canC)) auth_val).weaken fun _ h =>
      U.downwardOf _ _ (U.clearTagIf_cap hc_rs2 (Functions.not b_canC)) h
    have ⟨hfull5, hc2⟩ := hleg.toPreservesInvAny (I := FullUnprivInvOn SandboxPAddr Auth s) s3 c2 s5 hfull3 h5
    have hs5 : s5 = s3 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq h5
    sail_step hrun => tr, s6, h6
    have hs6 : s6 = s5 := stateEq_translateAddr_of_svade hSvade vaddr _ s5 tr s6 h6
    rw [hs6] at hrun
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2, hs5, hs3, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
    | Ok t =>
      rcases t with ⟨pa, pbmt, _⟩
      have hpa_sub : (bits_of_physaddr pa).toNat + 16 ≤ 2 ^ 64 ∧
          ∀ k < 16, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        rw [hs6, hs5, hs3, hs1] at h6
        exact hsub va 16 _ p pbmt _ s (by decide) (subpage_of_aligned_16 halign) hvin h6
      dsimp only at hrun
      split at hrun
      · exact hcancel _ s5 s' res hfull5 (hs5 ▸ hs3 ▸ hs1 ▸ CtrlRegsEq.refl s)
          (hs5 ▸ hs3 ▸ hs1 ▸ TlbEq.refl s) (hs5 ▸ hs3 ▸ hs1 ▸ MemTagsEqOutside.refl SandboxPAddr s)
          (by rw [hs5, hs3, hs1]) hrun
      · split at hrun
        · rw [← (pure_ok_iff.mp hrun).2, hs5, hs3, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
        · sail_step hrun => mw, s7, h7
          have hf7 := (mem_write_cap_fullUnprivOn SandboxPAddr Auth s htag hplat pa pbmt c2 (aq && rl) rl true hc2.1 s5 mw s7 hfull5 h7).1
          have hreg7 := mem_write_cap_region_safe htag hplat hgran pa pbmt c2 (aq && rl) rl true hpa_sub.1 hpa_sub.2 s5 mw s7 h7
          have hut7 := mem_write_cap_preserves_utidc htag hplat pa pbmt c2 (aq && rl) rl true s5 mw s7 h7
          rw [hs5, hs3, hs1] at hreg7 hut7
          cases mw with
          | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hf7, hreg7.1, hreg7.2.1, hreg7.2.2, hut7⟩
          | Ok b =>
            cases b <;> exact hcancel _ s7 s' res hf7 hreg7.1 hreg7.2.1 hreg7.2.2 hut7 hrun

private theorem execute_AMOSwapCap_preserves
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet)
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s s)
    (hpt : PointwiseTranslateOk SandboxVAddr SandboxPAddr s)
    (hsub : SubpageTranslateOk SandboxVAddr SandboxPAddr s)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = .ok res s') :
    CapStepPres SandboxPAddr Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn SandboxPAddr Auth s htag
  let UC := UnprivCapInv.ctrlTlbMem htag s
  unfold execute_AMOSwapCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl SandboxPAddr Auth hfull
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec2.2.1 rfl
    have hva : SandboxVAddr (bits_of_virtaddr vaddr) := hva_bound auth_val _ Cap_ReadWrite hauth_cap.1 hauth_m
    have hvin : ∀ k < 16, SandboxVAddr (BitVec.ofNat 64 ((bits_of_virtaddr vaddr).toNat + k)) :=
      fun k hk => hwrite_bound auth_val _ hauth_cap.1
        (capByteWriteAuthorised_of_capMemAuthorised (Or.inr rfl) hauth_m k hk)
    sail_step hrun => rs2_cap, s3, h3
    have ⟨hfull3, hc_rs2⟩ := U.rY_bits rs2 s1 rs2_cap s3 hfull1 h3
    have hs3 : s3 = s1 := stateEq_rY_bits rs2 s1 rs2_cap s3 h3
    sail_step hrun => b_canC, s4, h4
    rw [(pureSail_canC auth_val).stateEq h4] at hrun
    sail_step hrun => c1, s4b, h4b
    rcases pure_ok_iff.mp h4b with ⟨rfl, rfl⟩
    sail_step hrun => c2, s5, h5
    have hleg := (pureSail_legalizeStoredPermissions (clearTagIf rs2_cap (Functions.not b_canC)) auth_val).weaken fun _ h =>
      U.downwardOf _ _ (U.clearTagIf_cap hc_rs2 (Functions.not b_canC)) h
    have ⟨hfull5, hc2⟩ := hleg.toPreservesInvAny (I := FullUnprivInvOn SandboxPAddr Auth s) s3 c2 s5 hfull3 h5
    have hs5 : s5 = s3 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq h5
    sail_step hrun => typ, s5b, h5b
    rw [(pureSail_canC_tagged_sb auth_val).stateEq h5b] at hrun
    sail_step hrun => acc, s5c, h5c
    rw [← (pure_ok_iff.mp h5c).2] at hrun
    have hs5_eq : s5 = s := hs5.trans (hs3.trans hs1)
    sail_step hrun => tr, s6, h6
    have hs6 : s6 = s5 := stateEq_translateAddr_of_svade hSvade vaddr acc s5 tr s6 h6
    rw [hs6] at hrun
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2, hs5_eq]; exact CapStepPres.refl SandboxPAddr Auth hfull
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      have hpa : SandboxPAddr (bits_of_physaddr pa) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        rw [hs6] at h6
        exact hpt va acc p pbmt ext_ptw s hva (hs5_eq ▸ h6)
      have hpa_sub : (bits_of_physaddr pa).toNat + 16 ≤ 2 ^ 64 ∧
          ∀ k < 16, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        rw [hs6] at h6
        exact hsub va 16 acc p pbmt ext_ptw s (by decide) (subpage_of_aligned_16 halign) hvin (hs5_eq ▸ h6)
      dsimp only at hrun
      split at hrun
      · rw [← (pure_ok_iff.mp hrun).2, hs5_eq]; exact CapStepPres.refl SandboxPAddr Auth hfull
      · sail_step hrun => mr, s7, h7
        have hs7 : s7 = s5 := stateEq_mem_read_cap htag acc pa pbmt aq (aq && rl) false s5 mr s7 h7
        have ⟨hfull7, hmr⟩ := mem_read_cap_fullUnprivOn SandboxPAddr Auth s htag acc pa pbmt aq (aq && rl) false hpa s5 mr s7 hfull5 h7
        cases mr with
        | Err _ => rw [← (pure_ok_iff.mp hrun).2, hs7, hs5_eq]; exact CapStepPres.refl SandboxPAddr Auth hfull
        | Ok v =>
          dsimp only at hmr hrun
          split at hrun
          · rw [← (pure_ok_iff.mp hrun).2, hs7, hs5_eq]; exact CapStepPres.refl SandboxPAddr Auth hfull
          · sail_step hrun => mw, s8, h8
            have hf8 := (mem_write_cap_fullUnprivOn SandboxPAddr Auth s htag hplat pa pbmt c2 (aq && rl) rl false hc2.1 s7 mw s8 hfull7 h8).1
            have hreg8 := mem_write_cap_region_safe htag hplat hgran pa pbmt c2 (aq && rl) rl false hpa_sub.1 hpa_sub.2 s7 mw s8 h8
            have hut8 := mem_write_cap_preserves_utidc htag hplat pa pbmt c2 (aq && rl) rl false s7 mw s8 h8
            rw [hs7, hs5_eq] at hreg8 hut8
            cases mw with
            | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hf8, hreg8.1, hreg8.2.1, hreg8.2.2, hut8⟩
            | Ok _ =>
              have hf' := (load_tail_fullUnprivOn SandboxPAddr Auth s htag rd v auth_val hmr ext_ptw s8 res s' hf8 hrun).1
              have hc' := (load_tail_ctrlTlbMem htag s8 rd v auth_val ext_ptw s8 res s'
                ⟨CtrlRegsEq.refl s8, TlbEq.refl s8, MemTagsEq.refl s8, rfl⟩ hrun).1
              exact ⟨hf', hreg8.1.trans hc'.1, hreg8.2.1.trans hc'.2.1,
                hreg8.2.2.trans (hc'.2.2.1.toOutside SandboxPAddr), hc'.2.2.2.trans hut8⟩

private theorem execute_JALR_capmode_preserves_ramOn (SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (htag : TagRamContract) (imm : BitVec 12) (rs1 rd : regidx) :
    PreservesInv (RamCapsBoundedOn SandboxPAddr Auth) (execute_JALR_capmode imm rs1 rd) := by
  let UR : UnprivCapInv :=
    { inv := RamCapsBoundedOn SandboxPAddr Auth
      cap := fun _ => True
      pccCap := fun _ => True
      pccToCap := fun _ => trivial
      untagged := fun _ _ _ => trivial
      downwardOf := fun _ _ _ _ => trivial
      downwardOfCanon := fun _ _ _ _ _ _ => trivial
      downwardPair := fun _ _ _ _ _ _ _ _ => trivial
      downwardPcc := fun _ _ _ _ _ _ => trivial
      rX_full := fun r s _ s' hram hrun => by
        rw [stateEq_rX_full r s _ s' hrun]; exact ⟨hram, trivial⟩
      wX_full := fun r _ _ => by
        cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
        · exact PreservesInv.pure trivial
        all_goals
          exact fun s _ s' hram hrun => by
            rw [writeReg_ok_elim hrun]; exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩
      readPCC := fun s _ s' hram hrun => by
        obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
      readNextPCC := fun s _ s' hram hrun => by
        obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
      readDDC := fun s _ s' hram hrun => by
        obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
      writeNextPC := fun v s _ s' hram hrun => by
        rw [writeReg_ok_elim hrun]; exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩
      writeNextPCC := fun {v} _ s _ s' hram hrun => by
        rw [writeReg_ok_elim hrun]; exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩ }
  exact execute_JALR_capmode_inv UR (fun _ _ => trivial) imm rs1 rd

private theorem execute_JALR_capmode_full_or_sentry (SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract)
    (imm : BitVec 12) (rs1 rd : regidx)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s0 s)
    (hcm : (UnprivCapInv.ctrlTlbMem htag s0).inv s)
    (hrun : (execute_JALR_capmode imm rs1 rd).run s = .ok res s') :
    FullUnprivInvOrSentryOn SandboxPAddr Auth s0 s' := by
  have hor := cheri_jalr_sentry_discipline Auth s0 imm rs1 rd s res s' hfull.unpriv hrun
  have hram := (execute_JALR_capmode_preserves_ramOn SandboxPAddr Auth htag imm rs1 rd s res s' hfull.ram hrun).1
  have hctm := (execute_JALR_capmode_inv (UnprivCapInv.ctrlTlbMem htag s0) (fun _ _ => trivial) imm rs1 rd s res s' hcm hrun).1
  refine ⟨fun r v hget => ?_, hor.canonical, hor.privCapCsrs, hor.mode, hram,
          hctm.1, hctm.2.1, hctm.2.2.1.toOutside SandboxPAddr, hctm.2.2.2⟩
  have hr := hor.regsBounded r v hget
  cases r with
  | nextPCC =>
    rcases hr with hauth | ⟨_, hnpc, hsent⟩
    · exact Or.inl hauth
    · exact Or.inr ⟨hsent, hnpc⟩
  | _ => exact hr

theorem execute_sentryJump_full_or_sentry (SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract)
    (instr : instruction) (hns : isSentryJumpInstr instr = true)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s0 s)
    (hcm : (UnprivCapInv.ctrlTlbMem htag s0).inv s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInvOrSentryOn SandboxPAddr Auth s0 s' := by
  cases instr with
  | Make_instruction_J sub =>
    cases sub with
    | JALR_capmode arg =>
      exact execute_JALR_capmode_full_or_sentry SandboxPAddr Auth s0 htag arg.1 arg.2.1 arg.2.2 s res s' hfull hcm hrun
    | _ => exact Bool.noConfusion hns
  | Make_instruction_C sub =>
    cases sub with
    | C_JR_capmode rs1 =>
      exact execute_JALR_capmode_full_or_sentry SandboxPAddr Auth s0 htag _ rs1 zreg s res s' hfull hcm hrun
    | C_JALR_capmode rs1 =>
      exact execute_JALR_capmode_full_or_sentry SandboxPAddr Auth s0 htag _ rs1 ra s res s' hfull hcm hrun
    | _ => exact Bool.noConfusion hns
  | _ => exact Bool.noConfusion hns

set_option maxHeartbeats 2000000 in
private theorem execute_all_non_priv_non_capmem_no_sentry (SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction)
    (hNotPriv : isPrivInstr instr = false)
    (hns : isSentryJumpInstr instr = false)
    (hcm : isCapMemInstr instr = false) :
    PreservesInv (FullUnprivInvOn SandboxPAddr Auth s0) (execute instr) := by
  have hb := boundsNarrowingClosed_unpriv Auth s0
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_execute_no_sentry_o1 (UnprivCapInv.fullUnprivOn SandboxPAddr Auth s0 htag), hb
  all_goals first
    | exact execute_YPERMC_inv (UnprivCapInv.fullUnprivOn SandboxPAddr Auth s0 htag) (fun c1 c2 hc2 hm =>
        ⟨Auth.downward c1 c2 hc2.1 (hm.authorityLe (Auth.wellFormed c2 hc2.1) (Auth.hasBounds c2 hc2.1)), hm.preservesCanonical hc2.2⟩) _ _ _
    | simp_all [isPrivInstr, isSentryJumpInstr, isCapMemInstr]

/-- All 22 pure capability-register CHERI instructions preserve `CtrlRegsEq`, `TlbEq`,
    `MemTagsEq`, and `utidc`. -/
private theorem execute_cheri_caponly_ctrlTlbMem (htag : TagRamContract) (s_base : State)
    (instr : instruction)
    (hcap : isCheriUnprivInstr instr = true)
    (hcm : isCapMemInstr instr = false)
    (hns : isSentryJumpInstr instr = false) :
    PreservesInv (UnprivCapInv.ctrlTlbMem htag s_base).inv (execute instr) := by
  let U := UnprivCapInv.ctrlTlbMem htag s_base
  have hb : BoundsNarrowingClosed U := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  cases instr with
  | Make_instruction_A sub =>
    cases sub with
    | AUIPC_capmode arg => exact execute_AUIPC_capmode_inv U arg.1 arg.2
    | AMOSwapCap _ => simp [isCapMemInstr] at hcm
    | _ => simp [isCheriUnprivInstr] at hcap
  | Make_instruction_C sub =>
    cases sub with
    | C_YMV arg => exact execute_C_YMV_inv U arg.1 arg.2
    | C_ADDI4SPN_capmode arg => exact execute_C_ADDI4SPN_capmode_inv U arg.1 arg.2
    | C_ADDI16SP_capmode imm => exact execute_C_ADDI16SP_capmode_inv U imm
    | C_JAL_capmode imm => exact execute_C_JAL_capmode_inv U imm
    | C_LYSP _ | C_LY _ | C_SYSP _ | C_SY _ => simp [isCapMemInstr] at hcm
    | C_JR_capmode _ | C_JALR_capmode _ => simp [isSentryJumpInstr] at hns
    | _ => simp [isCheriUnprivInstr] at hcap
  | Make_instruction_Z sub =>
    cases sub with
    | ZBA_Y_RTYPE arg => exact execute_ZBA_Y_RTYPE_inv U arg.1 arg.2.1 arg.2.2.1 arg.2.2.2
    | ZBA_Y_RTYPEUW arg => exact execute_ZBA_Y_RTYPEUW_inv U arg.1 arg.2.1 arg.2.2.1 arg.2.2.2
    | _ => simp [isCheriUnprivInstr] at hcap
  | Make_instruction_J sub =>
    cases sub with
    | JAL_capmode arg => exact execute_JAL_capmode_inv U arg.1 arg.2
    | JALR_capmode _ => simp [isSentryJumpInstr] at hns
    | _ => simp [isCheriUnprivInstr] at hcap
  | Make_instruction_Y sub =>
    cases sub with
    | YHIW arg => exact execute_YHIW_inv U arg.1 arg.2.1 arg.2.2
    | YMV arg => exact execute_YMV_inv U arg.1 arg.2
    | YADDRW arg => exact execute_YADDRW_inv U arg.1 arg.2.1 arg.2.2
    | YADDI arg => exact execute_YADDI_inv U arg.1 arg.2.1 arg.2.2
    | YADD arg => exact execute_YADD_inv U arg.1 arg.2.1 arg.2.2
    | YSEALE arg => exact execute_YSEALE_inv U arg.1 arg.2
    | YBLD arg => exact execute_YBLD_inv U arg.1 arg.2.1 arg.2.2
    | YUNSEALS arg => exact execute_YUNSEALS_inv U arg.1 arg.2.1 arg.2.2
    | YMODEW arg => exact execute_YMODEW_inv U arg.1 arg.2.1 arg.2.2
    | YMODESW mode => exact execute_YMODESW_inv U mode
    | YPERMC arg => exact execute_YPERMC_inv U (fun _ _ _ _ => trivial) arg.1 arg.2.1 arg.2.2
    | YBNDSWI arg => exact execute_YBNDSWI_inv U hb arg.1 arg.2.1 arg.2.2
    | YBNDSW arg => exact execute_YBNDSW_inv U hb arg.1 arg.2.1 arg.2.2
    | YBNDSRW arg => exact execute_YBNDSRW_inv U hb arg.1 arg.2.1 arg.2.2
    | _ => simp [isCheriUnprivInstr] at hcap
  | _ =>
    rename_i sub; cases sub <;> simp [isCheriUnprivInstr, isCapMemInstr] at hcap hcm hns

/-- Reusable `RegionStoreCtx` builder for `execute_all_non_priv_non_cap_non_sfence_regionCtrlRel`
    over any `CoreSandboxInv`. -/
private theorem mkRegionStoreCtx {Auth : AuthoritySet}
    {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {s0 : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr) :
    RegionStoreCtx (CoreSandboxInv Auth SandboxPAddr s0) Auth SandboxVAddr SandboxPAddr where
  hSvade := hSvade
  htag := htag
  hplat := hplat
  hgran := hgran
  hP_step _ _ hP hstep := hP.ofRegionCtrlStep hstep
  hP_bdd _ hP := hP.bounded
  hP_trans _ hP := hP.subpageTranslate hSvade hvmem
  hva_bound := hwrite_bound

theorem execute_MRET_non_machine_illegal (p : Privilege) (hp : (bne p .Machine) = true)
    (arg : Unit) (s : State) (res : ExecutionResult) (s' : State)
    (hpriv : s.regs.get? Register.true_cur_privilege = some p)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (execute_MRET arg).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold execute_MRET at hrun
  have hcur : (cur_privilege ()).run s = .ok p s := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
  simp only [pure_bind, _root_.orM, toBool, esm_bind_ok hcur, hp, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

private theorem execute_SRET_user_illegal (arg : Unit) (s : State) (res : ExecutionResult) (s' : State)
    (hpriv : s.regs.get? Register.true_cur_privilege = some .User)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (execute_SRET arg).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold execute_SRET at hrun
  have hcur : (cur_privilege ()).run s = .ok .User s := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
  sail_step hrun => y, sy, hy
  sail_step hy => b, sb, hb
  rw [esm_bind_ok hcur] at hb
  obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hb
  obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hy
  obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
  exact ⟨hres.symm, hs'.symm⟩

theorem execute_SFENCE_VMA_inner (rs1 rs2 : regidx) (s : State) (res : ExecutionResult) (s' : State)
    (hrun : (execute_SFENCE_VMA rs1 rs2).run s = .ok res s') :
    ∃ (addr : Option (BitVec 64)) (asid : Option (BitVec 16)),
      (do
        match ← cur_privilege () with
        | Privilege.User => pure (Illegal_Instruction ())
        | Privilege.Supervisor => do
          match _get_Mstatus_TVM (← readReg Register.mstatus) with
          | 1#1 => pure (Illegal_Instruction ())
          | _ => do flush_TLB asid addr; pure RETIRE_SUCCESS
        | Privilege.Machine => do flush_TLB asid addr; pure RETIRE_SUCCESS).run s = .ok res s' := by
  unfold execute_SFENCE_VMA at hrun
  dsimp only at hrun
  split at hrun
  · sail_step hrun => v1, s1, hv1
    rw [stateEq_rX_bits rs1 s v1 s1 hv1] at hrun
    simp only [pure_bind] at hrun
    split at hrun
    · sail_step hrun => v2, s2, hv2
      rw [stateEq_rX_bits rs2 s v2 s2 hv2] at hrun
      exact ⟨_, _, hrun⟩
    · exact ⟨_, _, hrun⟩
  · simp only [pure_bind] at hrun
    split at hrun
    · sail_step hrun => v2, s2, hv2
      rw [stateEq_rX_bits rs2 s v2 s2 hv2] at hrun
      exact ⟨_, _, hrun⟩
    · exact ⟨_, _, hrun⟩

private theorem execute_SFENCE_VMA_user_illegal (rs1 rs2 : regidx) (s : State) (res : ExecutionResult) (s' : State)
    (hpriv : s.regs.get? Register.true_cur_privilege = some .User)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (execute_SFENCE_VMA rs1 rs2).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  obtain ⟨_, _, hinner⟩ := execute_SFENCE_VMA_inner rs1 rs2 s res s' hrun
  have hcur : (cur_privilege ()).run s = .ok .User s := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
  rw [esm_bind_ok hcur] at hinner
  obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hinner
  exact ⟨hres.symm, hs'.symm⟩

theorem is_ylen_csr_user_cases (csr : BitVec 12) (hyl : is_ylen_csr csr = true)
    (huser : check_CSR_priv csr .User = true) :
    csr = 0x03F#12 ∨ csr = 0x07F#12 := by
  by_cases h1 : csr = 0x03F#12; · exact Or.inl h1
  by_cases h2 : csr = 0x07F#12; · exact Or.inr h2
  exfalso
  unfold is_ylen_csr csr_type at hyl
  split at hyl <;> first
    | exact absurd hyl (by decide)
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd huser (by decide)

theorem check_CSR_priv_block {csr : BitVec 12} {p : Privilege} {isW : Bool}
    {s : State} {b : Bool} {s' : State}
    (hpriv : check_CSR_priv csr p = false)
    (hrun : (check_CSR csr p isW).run s = .ok b s') :
    b = false ∧ s' = s := by
  unfold check_CSR at hrun
  rcases andM_ok_elim hrun with ⟨hdef, rfl⟩ | ⟨s1, hdef, h2⟩
  · exact ⟨rfl, stateEq_is_CSR_defined csr s false s' hdef⟩
  · rw [stateEq_is_CSR_defined csr s true s1 hdef] at h2
    rcases andM_ok_elim h2 with ⟨hp, rfl⟩ | ⟨_, hp, _⟩
    · exact ⟨rfl, (pure_ok_iff.mp hp).2.symm⟩
    · have := (pure_ok_iff.mp hp).1; rw [hpriv] at this; cases this

theorem pcc_access_system_regs_of_no_asr_sb {Auth : AuthoritySet} {s : State}
    (hb : StateBoundedBy Auth s) (hpcc_tag : PccTagged s) (hno_asr : AuthHasNoASR Auth)
    {b : Bool} {s' : State} (hrun : (pcc_access_system_regs ()).run s = .ok b s') :
    b = false ∧ s' = s := by
  unfold pcc_access_system_regs at hrun
  sail_step hrun => pcc, s1, h1
  obtain ⟨hget, hs1⟩ := readReg_ok_elim h1; subst s1
  have htag := hpcc_tag pcc hget
  have hno := hno_asr pcc (hb .PCC pcc hget).1 htag
  have hs' := (pureSail_canASR pcc).stateEq hrun
  subst s'
  exact ⟨hno s b s hrun, rfl⟩

theorem doCSR_requires_asr_eq {Auth : AuthoritySet}
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (hreq : csrRequiresAsr csr isW = true)
    (s : State) (res : ExecutionResult) (s' : State)
    (hb : StateBoundedBy Auth s) (hpcc_tag : PccTagged s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    s' = s := by
  cases h : (pcc_access_system_regs ()).run s with
  | ok b s1 =>
    obtain ⟨hb', hs1⟩ := pcc_access_system_regs_of_no_asr_sb hb hpcc_tag hno_asr h
    have hfalse : (pcc_access_system_regs ()).run s = .ok false s := by rwa [hb', hs1] at h
    exact (doCSR_without_asr_illegal csr rs1 rd op isW isImm s res s' hreq hfalse hrun).2
  | error e s1 =>
    unfold doCSR at hrun
    sail_step hrun => p, sp, hp
    rw [stateEq_cur_privilege s p sp hp] at hrun
    sail_step hrun => ok, sok, hok
    obtain ⟨rfl, hsok⟩ := check_CSR_err_pcc_of_requires_asr csr p isW s e s1 h ok sok hok
    rw [hsok] at hrun
    simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
    exact hrun.2.symm

theorem handle_csr_op_ddc_preserves {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns) (s0 : State)
    (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PreservesInv (fun st => FullUnprivInvOn SandboxPAddr Auth s0 st ∧
        (UnprivCapInv.ctrlTlbMem htag s0).inv st)
      (handle_csr_op 0x03F#12 rs1 rd is_imm op isW isR) := by
  let U := UnprivCapInv.fullUnprivOn SandboxPAddr Auth s0 htag
  let UC := UnprivCapInv.ctrlTlbMem htag s0
  let I st := FullUnprivInvOn SandboxPAddr Auth s0 st ∧ UC.inv st
  unfold handle_csr_op
  have hyl : is_ylen_csr 0x03F#12 = true := by decide
  simp only [hyl, ↓reduceIte]
  have hpair : ∀ {α : Type} {m : SailM α} {P : α → Prop},
      PreservesInv (FullUnprivInvOn SandboxPAddr Auth s0) m P →
      PreservesInv UC.inv m (fun _ => True) →
      PreservesInv I m P := fun hm hc st r st' hi hr =>
    ⟨⟨(hm st r st' hi.1 hr).1, (hc st r st' hi.2 hr).1⟩, (hm st r st' hi.1 hr).2⟩
  refine PreservesInv.bind (hpair stateEq_effective_cheri_mode.toPreservesInv stateEq_effective_cheri_mode.toPreservesInv) fun _ _ => ?_
  refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun yw _ => ?_
  cases is_imm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun wv hwv => ?_;
     · first
       | exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr_sb _⟩
       | (cases yw
          · refine PreservesInv.bind (hpair (stateEq_rX_bits rs1).toPreservesInv (stateEq_rX_bits rs1).toPreservesInv) fun v _ => ?_
            exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr_sb v⟩
          · exact hpair (U.rY_bits rs1) (UC.rY_bits rs1))
     · cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
         (refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun cv hcv => ?_;
          · first
            | exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr_sb _⟩
            | exact hpair U.readDDC UC.readDDC
          · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
            · cases isW
              · exact PreservesInv.pure trivial
              · cases yw
                · unfold write_ylen_csr_with_xlen set_ddc_xlen
                  have hcb : ∀ addr, PureCtrlRel (csr_id_write_callback 0x03F#12 addr) := fun _ => by pure_ctrl_auto
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun res _ =>
                    fun st a st' hi hr =>
                      let hp := hcb res.address st a st' hr
                      ⟨⟨hp.nonCap.preserves_fullUnprivOn hi.1,
                        hi.2.1.trans hp.ctrl, hi.2.2.1.trans hp.tlb,
                        hi.2.2.2.1.trans hp.memTags, hp.nonCap.utidc_eq.trans hi.2.2.2.2⟩, trivial⟩
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => hpair (U.readDDC.weaken fun _ _ => trivial) UC.readDDC
                  refine PreservesInv.bind (hpair U.readDDC UC.readDDC) fun old hold => ?_
                  refine PreservesInv.bind (pureSail_setCapCSRAddr old _).toPreservesInvAny fun c' ⟨_, hle, hcan⟩ => ?_
                  exact hpair (fullUnprivInvOn_writeReg SandboxPAddr Auth s0 htag Register.ddc (by decide) c'
                    (Auth.downward c' old hold.1 (hle (Auth.wellFormed old hold.1)).1) (hcan hold.2)) (ctrlTlbMem_write_ddc htag s0 c')
                · unfold write_ylen_csr set_ddc
                  have hcb : ∀ addr, PureCtrlRel (csr_id_write_callback 0x03F#12 addr) := fun _ => by pure_ctrl_auto
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun res _ =>
                    fun st a st' hi hr =>
                      let hp := hcb res.address st a st' hr
                      ⟨⟨hp.nonCap.preserves_fullUnprivOn hi.1,
                        hi.2.1.trans hp.ctrl, hi.2.2.1.trans hp.tlb,
                        hi.2.2.2.1.trans hp.memTags, hp.nonCap.utidc_eq.trans hi.2.2.2.2⟩, trivial⟩
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => hpair (U.readDDC.weaken fun _ _ => trivial) UC.readDDC
                  let stripped := { wv with tag := (wv.tag && Functions.not
                    (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed wv)) }
                  have hstr_auth : Auth.holds stripped := by
                    dsimp only [stripped]
                    cases (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed wv)
                    · have : { wv with tag := wv.tag && Functions.not false } = wv := by
                        cases wv; simp [Functions.not]
                      rw [this]; exact hwv.1
                    · exact Auth.untagged _ (by simp [Functions.not])
                  have hstr_can : CapCanonical stripped := capCanonical_with_tag_sb wv _ hwv.2
                  refine PreservesInv.bind (pureSail_convertInvalidAddrCap stripped).toPreservesInvAny
                    fun c' ⟨_, _, _, _, _, hcan', hle'⟩ => ?_
                  have hc'_auth : Auth.holds c' :=
                    Auth.downward c' stripped hstr_auth
                      (hle' (Auth.wellFormed stripped hstr_auth) hstr_can (Auth.hasBounds stripped hstr_auth)).1
                  exact hpair (fullUnprivInvOn_writeReg SandboxPAddr Auth s0 htag Register.ddc (by decide) c'
                    hc'_auth (hcan' hstr_can)) (ctrlTlbMem_write_ddc htag s0 c')
            · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
              refine PreservesInv.bind (hpair stateEq_effective_cheri_mode.toPreservesInv stateEq_effective_cheri_mode.toPreservesInv) fun _ _ => ?_
              split
              · exact hpair (U.wY_bits rd hcv) (UC.wY_bits rd trivial)
              · exact hpair ((NonCapRel.wX_bits htag rd cv.address).toPreservesFullUnprivOn SandboxPAddr Auth s0)
                  (UC.wX_bits rd cv.address)))

theorem handle_csr_op_readonly_tidc_preserves {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (htag : TagRamContract) (s0 : State) (csr : BitVec 12) (hyl : is_ylen_csr csr = true)
    (hread_ok : ∀ w, PreservesInv (fun st => FullUnprivInvOn SandboxPAddr Auth s0 st ∧
        (UnprivCapInv.ctrlTlbMem htag s0).inv st) (read_ylen_csr csr w)
      (fun c => Auth.holds c ∧ CapCanonical c))
    (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isR : Bool) :
    PreservesInv (fun st => FullUnprivInvOn SandboxPAddr Auth s0 st ∧
        (UnprivCapInv.ctrlTlbMem htag s0).inv st)
      (handle_csr_op csr rs1 rd is_imm op false isR) := by
  let U := UnprivCapInv.fullUnprivOn SandboxPAddr Auth s0 htag
  let UC := UnprivCapInv.ctrlTlbMem htag s0
  let I st := FullUnprivInvOn SandboxPAddr Auth s0 st ∧ UC.inv st
  have hpair : ∀ {α : Type} {m : SailM α} {P : α → Prop},
      PreservesInv (FullUnprivInvOn SandboxPAddr Auth s0) m P →
      PreservesInv UC.inv m (fun _ => True) →
      PreservesInv I m P := fun hm hc st r st' hi hr =>
    ⟨⟨(hm st r st' hi.1 hr).1, (hc st r st' hi.2 hr).1⟩, (hm st r st' hi.1 hr).2⟩
  unfold handle_csr_op
  simp only [hyl, ↓reduceIte]
  refine PreservesInv.bind (hpair stateEq_effective_cheri_mode.toPreservesInv stateEq_effective_cheri_mode.toPreservesInv) fun _ _ => ?_
  refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun yw _ => ?_
  cases is_imm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (refine PreservesInv.bind (P := fun _ => True) ?_ fun wv _ => ?_;
     · first
       | exact PreservesInv.pure trivial
       | (cases yw
          · refine PreservesInv.bind (hpair (stateEq_rX_bits rs1).toPreservesInv (stateEq_rX_bits rs1).toPreservesInv) fun _ _ => ?_
            exact PreservesInv.pure trivial
          · exact hpair (stateEq_rY_bits rs1).toPreservesInv (stateEq_rY_bits rs1).toPreservesInv)
     · cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
         (refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun cv hcv => ?_;
          · first
            | exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr_sb _⟩
            | exact hread_ok wv
          · refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun _ _ => ?_
            refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
            refine PreservesInv.bind (hpair stateEq_effective_cheri_mode.toPreservesInv stateEq_effective_cheri_mode.toPreservesInv) fun _ _ => ?_
            split
            · exact hpair (U.wY_bits rd hcv) (UC.wY_bits rd trivial)
            · exact hpair ((NonCapRel.wX_bits htag rd cv.address).toPreservesFullUnprivOn SandboxPAddr Auth s0)
                (UC.wX_bits rd cv.address)))

private theorem handle_csr_op_utidc_preserves {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns) (s0 : State)
    (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PreservesInv (fun st => FullUnprivInvOn SandboxPAddr Auth s0 st ∧
        CtrlRegsEq s0 st ∧ TlbEq s0 st ∧ MemTagsEq s0 st)
      (handle_csr_op 0x07F#12 rs1 rd is_imm op isW isR) := by
  let U := UnprivCapInv.fullUnprivOn SandboxPAddr Auth s0 htag
  let I st := FullUnprivInvOn SandboxPAddr Auth s0 st ∧ CtrlRegsEq s0 st ∧ TlbEq s0 st ∧ MemTagsEq s0 st
  have hread_u : PreservesInv I (readReg Register.utidc) (fun c => Auth.holds c ∧ CapCanonical c) :=
    fun st c st' hi hr => by
      obtain ⟨hg, rfl⟩ := readReg_ok_elim hr
      exact ⟨hi, ⟨hi.1.unpriv.bounded .utidc c hg, hi.1.unpriv.canonical .utidc c hg⟩⟩
  have hstate : ∀ {α : Type} {m : SailM α}, StateEq m → PreservesInv I m :=
    fun hm st a st' hi hr => by rw [hm st a st' hr]; exact ⟨hi, trivial⟩
  have hpair_pc : ∀ {α : Type} {m : SailM α}, PureCtrlRel m → PreservesInv I m :=
    fun hm st a st' hi hr =>
      let hp := hm st a st' hr
      ⟨⟨hp.nonCap.preserves_fullUnprivOn hi.1, hi.2.1.trans hp.ctrl, hi.2.2.1.trans hp.tlb, hi.2.2.2.trans hp.memTags⟩, trivial⟩
  have hpair_u : ∀ {α : Type} {m : SailM α} {P : α → Prop},
      PreservesInv (FullUnprivInvOn SandboxPAddr Auth s0) m P →
      (∀ base, PreservesInv (UnprivCapInv.ctrlTlbMem htag base).inv m (fun _ => True)) →
      PreservesInv I m P := fun hm hc st r st' hi hr =>
    let hm' := hm st r st' hi.1 hr
    let hc' := hc st st r st' ⟨CtrlRegsEq.refl st, TlbEq.refl st, MemTagsEq.refl st, rfl⟩ hr
    ⟨⟨hm'.1, hi.2.1.trans hc'.1.1, hi.2.2.1.trans hc'.1.2.1, hi.2.2.2.trans hc'.1.2.2.1⟩, hm'.2⟩
  unfold handle_csr_op
  have hyl : is_ylen_csr 0x07F#12 = true := by decide
  simp only [hyl, ↓reduceIte]
  refine PreservesInv.bind (hstate stateEq_effective_cheri_mode) fun _ _ => ?_
  refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun yw _ => ?_
  cases is_imm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun wv hwv => ?_;
     · first
       | exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr_sb _⟩
       | (cases yw
          · refine PreservesInv.bind (hstate (stateEq_rX_bits rs1)) fun v _ => ?_
            exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr_sb v⟩
          · exact hpair_u (U.rY_bits rs1) fun b => (UnprivCapInv.ctrlTlbMem htag b).rY_bits rs1)
     · cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
         (refine PreservesInv.bind (P := fun c => Auth.holds c ∧ CapCanonical c) ?_ fun cv hcv => ?_;
          · first
            | exact PreservesInv.pure ⟨Auth.untagged _ rfl, capCanonical_null_with_addr_sb _⟩
            | exact hread_u
          · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
            · cases isW
              · exact PreservesInv.pure trivial
              · cases yw
                · unfold write_ylen_csr_with_xlen set_utidc_xlen
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun res _ =>
                    hpair_pc (by pure_ctrl_auto : PureCtrlRel (csr_id_write_callback 0x07F#12 res.address))
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => hread_u.weaken fun _ _ => trivial
                  refine PreservesInv.bind hread_u fun old hold => ?_
                  refine PreservesInv.bind (pureSail_setCapAddrChecked old _ false).toPreservesInvAny fun c' ⟨_, hle, _, _, hcan_imp⟩ => ?_
                  intro st _ st' hi hr
                  have hf' := (fullUnprivInvOn_writeReg SandboxPAddr Auth s0 htag Register.utidc (by decide) c'
                    (Auth.downward c' old hold.1 (hle (Auth.wellFormed old hold.1)).toCapLeq) (hcan_imp hold.2) st () st' hi.1 hr).1
                  have hc' := (ctrlTlbMem_write_utidc htag st c' st () st'
                    ⟨CtrlRegsEq.refl st, TlbEq.refl st, MemTagsEq.refl st⟩ hr).1
                  exact ⟨⟨hf', hi.2.1.trans hc'.1, hi.2.2.1.trans hc'.2.1, hi.2.2.2.trans hc'.2.2⟩, trivial⟩
                · unfold write_ylen_csr set_utidc
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun res _ =>
                    hpair_pc (by pure_ctrl_auto : PureCtrlRel (csr_id_write_callback 0x07F#12 res.address))
                  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => hread_u.weaken fun _ _ => trivial
                  let stripped := { wv with tag := (wv.tag && Functions.not
                    (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed wv)) }
                  have hstr_auth : Auth.holds stripped := by
                    dsimp only [stripped]
                    cases (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed wv)
                    · have : { wv with tag := wv.tag && Functions.not false } = wv := by
                        cases wv; simp [Functions.not]
                      rw [this]; exact hwv.1
                    · exact Auth.untagged _ (by simp [Functions.not])
                  have hstr_can : CapCanonical stripped := capCanonical_with_tag_sb wv _ hwv.2
                  intro st _ st' hi hr
                  have hf' := (fullUnprivInvOn_writeReg SandboxPAddr Auth s0 htag Register.utidc (by decide) stripped
                    hstr_auth hstr_can st () st' hi.1 hr).1
                  have hc' := (ctrlTlbMem_write_utidc htag st stripped st () st'
                    ⟨CtrlRegsEq.refl st, TlbEq.refl st, MemTagsEq.refl st⟩ hr).1
                  exact ⟨⟨hf', hi.2.1.trans hc'.1, hi.2.2.1.trans hc'.2.1, hi.2.2.2.trans hc'.2.2⟩, trivial⟩
            · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
              refine PreservesInv.bind (hstate stateEq_effective_cheri_mode) fun _ _ => ?_
              split
              · exact hpair_u (U.wY_bits rd hcv) fun b => (UnprivCapInv.ctrlTlbMem htag b).wY_bits rd trivial
              · exact hpair_u ((NonCapRel.wX_bits htag rd cv.address).toPreservesFullUnprivOn SandboxPAddr Auth s0)
                  fun b => (UnprivCapInv.ctrlTlbMem htag b).wX_bits rd cv.address))

/-- In U-mode, `doCSR` preserves `FullUnprivInvOn`, `CtrlRegsEq`, `TlbEq`, and `MemTagsEq`,
    and preserves `utidc` for every CSR access other than writing `utidc` (`0x07F`). -/
private theorem doCSR_user_preserves {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hpriv : s.regs.get? Register.true_cur_privilege = some .User)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    FullUnprivInvOn SandboxPAddr Auth s s' ∧
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEq s s' ∧
    (csr ≠ 0x07F#12 ∨ isW = false → s'.regs.get? Register.utidc = s.regs.get? Register.utidc) := by
  have hcur : (cur_privilege ()).run s = .ok .User s := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
  unfold doCSR at hrun
  rw [esm_bind_ok hcur] at hrun
  sail_step hrun => ok, sok, hok
  cases hup : check_CSR_priv csr .User with
  | false =>
    obtain ⟨rfl, hsok⟩ := check_CSR_priv_block hup hok
    rw [hsok] at hrun
    simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
    exact hrun.2 ▸ ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, fun _ => rfl⟩
  | true =>
    have hchk : PureCtrlStep s sok := (by pure_ctrl_auto : PureCtrlRel (check_CSR csr .User isW)) s ok sok hok
    have hfull_ok : FullUnprivInvOn SandboxPAddr Auth s sok := hchk.nonCap.preserves_fullUnprivOn hfull
    cases ok with
    | false =>
      simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
      rw [← hrun.2]
      exact ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags, fun _ => hchk.nonCap.utidc_eq⟩
    | true =>
      simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hyl : is_ylen_csr csr with
      | false =>
        unfold handle_csr_op at hrun
        simp only [hyl, Bool.false_eq_true, ↓reduceIte] at hrun
        have hp2 := pureCtrlRel_default_handle_csr_op_user_non_ylen hSvade htag hplat csr hup hyl rs1 rd isImm op isW _ sok res s' hrun
        exact ⟨hp2.nonCap.preserves_fullUnprivOn hfull_ok, hchk.ctrl.trans hp2.ctrl,
               hchk.tlb.trans hp2.tlb, hchk.memTags.trans hp2.memTags,
               fun _ => hp2.nonCap.utidc_eq.trans hchk.nonCap.utidc_eq⟩
      | true =>
        rcases is_ylen_csr_user_cases csr hyl hup with rfl | rfl
        · have hres := (handle_csr_op_ddc_preserves hSvade htag hplat s rs1 rd isImm op isW _ sok res s'
            ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags, hchk.nonCap.utidc_eq⟩ hrun).1
          exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun _ => hres.2.2.2.2⟩
        · cases isW with
          | false =>
            have hres := (handle_csr_op_readonly_tidc_preserves htag s 0x07F#12 (by decide) ?_ rs1 rd isImm op _ sok res s'
              ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags, hchk.nonCap.utidc_eq⟩ hrun).1
            · exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun _ => hres.2.2.2.2⟩
            · intro _ sa c sa' hfa hra
              unfold read_ylen_csr at hra
              obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
              exact ⟨hfa, ⟨hfa.1.unpriv.bounded .utidc c hget, hfa.1.unpriv.canonical .utidc c hget⟩⟩
          | true =>
            have hres := (handle_csr_op_utidc_preserves hSvade htag hplat s rs1 rd isImm op true _ sok res s'
              ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags⟩ hrun).1
            exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2, fun hne => by
              rcases hne with h | h
              · exact absurd rfl h
              · cases h⟩

/-- In U-mode with `AuthHasNoASR Auth`, `doCSR` preserves `utidc`. -/
private theorem doCSR_user_no_asr_preserves_utidc {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hpriv : s.regs.get? Register.true_cur_privilege = some .User)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s s) (hpcc_tag : PccTagged s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  by_cases hw : csr = 0x07F#12 ∧ isW = true
  · rcases hw with ⟨rfl, rfl⟩
    exact (doCSR_requires_asr_eq hno_asr 0x07F#12 rs1 rd op true isImm (by decide) s res s' hfull.1.1 hpcc_tag hrun) ▸ rfl
  · exact (doCSR_user_preserves hSvade htag hplat csr rs1 rd op isW isImm s res s' hpriv hdbg hfull hrun).2.2.2.2
      (by
        by_cases hc : csr = 0x07F#12
        · right; cases isW
          · rfl
          · exact absurd ⟨hc, rfl⟩ hw
        · exact Or.inl hc)

/-- Shared non-privileged, non-TLB-flush, non-sentry-jump `execute` preservation proof
    covering all 377 unprivileged instructions under `CoreSandboxInv`. -/
theorem execute_unpriv_non_sentry_preserves
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (instr : instruction)
    (hNotPriv : isPrivInstr instr = false)
    (hnf : isTlbFlushInstr instr = false)
    (hns : isSentryJumpInstr instr = false)
    (hvalid : ValidMemWidthInstr instr)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : CoreSandboxInv Auth SandboxPAddr s0 s)
    (hrun : (execute instr).run s = .ok res s') :
    CapStepPres SandboxPAddr Auth s s' := by
  have hfull := hinv.toFullUnprivSelf
  have hpt := hinv.pointwiseTranslate hSvade hvmem
  have hsub := hinv.subpageTranslate hSvade hvmem
  cases hcap : isCheriUnprivInstr instr with
  | false =>
    let ctx := mkRegionStoreCtx hSvade htag hplat hgran hvmem hwrite_bound
    have hr := execute_all_non_priv_non_cap_non_sfence_regionCtrlRel ctx instr hNotPriv hnf hcap hvalid s res s' hinv hrun
    exact ⟨hr.nonCap.preserves_fullUnprivOn hfull, hr.ctrl, hr.tlb, hr.memOutside, hr.nonCap.utidc_eq⟩
  | true =>
    cases hcm : isCapMemInstr instr with
    | false =>
      have hf := (execute_all_non_priv_non_capmem_no_sentry SandboxPAddr Auth s htag hplat instr hNotPriv hns hcm s res s' hfull hrun).1
      have hc := (execute_cheri_caponly_ctrlTlbMem htag s instr hcap hcm hns s res s'
        ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩ hrun).1
      exact ⟨hf, hc.1, hc.2.1, hc.2.2.1.toOutside SandboxPAddr, hc.2.2.2⟩
    | true =>
      cases instr with
      | Make_instruction_L sub =>
        cases sub with
        | LoadCapImm arg => exact execute_LoadCapImm_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hva_bound arg.1 arg.2.1 arg.2.2 s res s' hfull hpt hrun
        | LoadResCap arg => exact execute_LoadResCap_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hplat hva_bound arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 s res s' hfull hpt hrun
        | _ => simp [isCapMemInstr] at hcm
      | Make_instruction_S sub =>
        cases sub with
        | StoreCapImm arg => exact execute_StoreCapImm_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hplat hgran hwrite_bound arg.1 arg.2.1 arg.2.2 s res s' hfull hsub hrun
        | StoreCondCap arg => exact execute_StoreCondCap_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hplat hgran hwrite_bound arg.1 arg.2.1 arg.2.2.1 arg.2.2.2.1 arg.2.2.2.2 s res s' hfull hsub hrun
        | _ => simp [isCapMemInstr] at hcm
      | Make_instruction_A sub =>
        cases sub with
        | AMOSwapCap arg => exact execute_AMOSwapCap_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hplat hgran hva_bound hwrite_bound arg.1 arg.2.1 arg.2.2.1 arg.2.2.2.1 arg.2.2.2.2 s res s' hfull hpt hsub hrun
        | _ => simp [isCapMemInstr] at hcm
      | Make_instruction_C sub =>
        cases sub with
        | C_LYSP arg =>
          unfold execute execute_C_LYSP at hrun
          exact execute_LoadCapImm_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hva_bound arg.1 _ _ s res s' hfull hpt hrun
        | C_LY arg =>
          unfold execute execute_C_LY at hrun
          exact execute_LoadCapImm_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hva_bound _ _ _ s res s' hfull hpt hrun
        | C_SYSP arg =>
          unfold execute execute_C_SYSP at hrun
          exact execute_StoreCapImm_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hplat hgran hwrite_bound arg.1 _ _ s res s' hfull hsub hrun
        | C_SY arg =>
          unfold execute execute_C_SY at hrun
          exact execute_StoreCapImm_preserves SandboxVAddr SandboxPAddr Auth hSvade htag hplat hgran hwrite_bound _ _ _ s res s' hfull hsub hrun
        | _ => simp [isCapMemInstr] at hcm
      | _ => simp [isCapMemInstr] at hcm

/-- All 383 non-sentry-jump instructions in U-mode preserve `FullUnprivInvOn`, `CtrlRegsEq`,
    `TlbEq`, and `MemTagsEqOutside SandboxPAddr`. -/
theorem execute_user_non_sentry_preserves
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (instr : instruction) (hns : isSentryJumpInstr instr = false)
    (hvalid : ValidMemWidthInstr instr)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInvOn SandboxPAddr Auth s s' ∧
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s' := by
  have hfull := hinv.core.toFullUnprivSelf
  cases hNotPriv : isPrivInstr instr with
  | true =>
    cases instr with
    | Make_instruction_M sub =>
      cases sub with
      | MRET arg =>
        rw [(execute_MRET_non_machine_illegal .User rfl arg s res s' hinv.privUser hinv.core.noDebug hrun).2]
        exact ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩
      | _ => simp [isPrivInstr] at hNotPriv
    | Make_instruction_S sub =>
      cases sub with
      | SRET arg =>
        rw [(execute_SRET_user_illegal arg s res s' hinv.privUser hinv.core.noDebug hrun).2]
        exact ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩
      | _ => simp [isPrivInstr] at hNotPriv
    | Make_instruction_C sub =>
      cases sub with
      | CSRReg arg =>
        obtain ⟨hf, hc, ht, hm, _⟩ := doCSR_user_preserves hSvade htag hplat arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false s res s'
          hinv.privUser hinv.core.noDebug hfull hrun
        exact ⟨hf, hc, ht, hm.toOutside SandboxPAddr⟩
      | CSRImm arg =>
        obtain ⟨hf, hc, ht, hm, _⟩ := doCSR_user_preserves hSvade htag hplat arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true s res s'
          hinv.privUser hinv.core.noDebug hfull hrun
        exact ⟨hf, hc, ht, hm.toOutside SandboxPAddr⟩
      | _ => simp [isPrivInstr] at hNotPriv
    | _ => rename_i sub; cases sub <;> simp [isPrivInstr] at hNotPriv
  | false =>
    cases hnf : isTlbFlushInstr instr with
    | true =>
      cases instr with
      | Make_instruction_S sub =>
        cases sub with
        | SFENCE_VMA arg =>
          rw [(execute_SFENCE_VMA_user_illegal arg.1 arg.2 s res s' hinv.privUser hinv.core.noDebug hrun).2]
          exact ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩
        | SINVAL_VMA arg =>
          rw [(execute_SFENCE_VMA_user_illegal arg.1 arg.2 s res s' hinv.privUser hinv.core.noDebug hrun).2]
          exact ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩
        | _ => simp [isTlbFlushInstr] at hnf
      | _ => rename_i sub; cases sub <;> simp [isTlbFlushInstr] at hnf
    | false =>
      have hpack := execute_unpriv_non_sentry_preserves SandboxVAddr SandboxPAddr Auth s0
        hSvade htag hplat hgran hvmem hva_bound hwrite_bound instr hNotPriv hnf hns hvalid s res s' hinv.core hrun
      exact ⟨hpack.unpriv, hpack.ctrl, hpack.tlb, hpack.memOutside⟩

/-- Every instruction in U-mode with `AuthHasNoASR Auth` and `PccTagged s` preserves `utidc`. -/
theorem execute_user_no_asr_preserves_utidc
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (instr : instruction) (hvalid : ValidMemWidthInstr instr)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s)
    (hpcc_tag : PccTagged s)
    (hrun : (execute instr).run s = .ok res s') :
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  have hfull := hinv.core.toFullUnprivSelf
  cases hns : isSentryJumpInstr instr with
  | true =>
    exact (execute_sentryJump_full_or_sentry SandboxPAddr Auth s htag instr hns s res s' hfull
      ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩ hrun).utidc
  | false =>
    cases hNotPriv : isPrivInstr instr with
    | true =>
      cases instr with
      | Make_instruction_M sub =>
        cases sub with
        | MRET arg => exact (execute_MRET_non_machine_illegal .User rfl arg s res s' hinv.privUser hinv.core.noDebug hrun).2 ▸ rfl
        | _ => simp [isPrivInstr] at hNotPriv
      | Make_instruction_S sub =>
        cases sub with
        | SRET arg => exact (execute_SRET_user_illegal arg s res s' hinv.privUser hinv.core.noDebug hrun).2 ▸ rfl
        | _ => simp [isPrivInstr] at hNotPriv
      | Make_instruction_C sub =>
        cases sub with
        | CSRReg arg =>
          exact doCSR_user_no_asr_preserves_utidc hSvade htag hplat hno_asr arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false
            s res s' hinv.privUser hinv.core.noDebug hfull hpcc_tag hrun
        | CSRImm arg =>
          exact doCSR_user_no_asr_preserves_utidc hSvade htag hplat hno_asr arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true
            s res s' hinv.privUser hinv.core.noDebug hfull hpcc_tag hrun
        | _ => simp [isPrivInstr] at hNotPriv
      | _ => rename_i sub; cases sub <;> simp [isPrivInstr] at hNotPriv
    | false =>
      cases hnf : isTlbFlushInstr instr with
      | true =>
        cases instr with
        | Make_instruction_S sub =>
          cases sub with
          | SFENCE_VMA arg => exact (execute_SFENCE_VMA_user_illegal arg.1 arg.2 s res s' hinv.privUser hinv.core.noDebug hrun).2 ▸ rfl
          | SINVAL_VMA arg => exact (execute_SFENCE_VMA_user_illegal arg.1 arg.2 s res s' hinv.privUser hinv.core.noDebug hrun).2 ▸ rfl
          | _ => simp [isTlbFlushInstr] at hnf
        | _ => rename_i sub; cases sub <;> simp [isTlbFlushInstr] at hnf
      | false =>
        exact (execute_unpriv_non_sentry_preserves SandboxVAddr SandboxPAddr Auth s0
          hSvade htag hplat hgran hvmem hva_bound hwrite_bound instr hNotPriv hnf hns hvalid s res s' hinv.core hrun).utidcEq

/-! ### 4. `tick_pc ()`, `NonCapStep`, and `try_step` Post-Tick Helpers -/

/-- Relational characterization of a succeeding `tick_pc ()` step, proving `PC = nextPC`. -/
theorem tick_pc_ok_elim {s s' : State} {u : Unit}
    (hrun : (tick_pc ()).run s = .ok u s') :
    ∃ npcc npc pcc',
      s.regs.get? Register.nextPCC = some npcc ∧
      s.regs.get? Register.nextPC = some npc ∧
      (setCapAddrChecked npcc npc false).run s = .ok pcc' s ∧
      s' = { s with regs := (s.regs.insert Register.PCC pcc').insert Register.PC npc } := by
  unfold tick_pc at hrun
  sail_step hrun => npcc, s1, h1
  obtain ⟨hget_npcc, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => npc, s2, h2
  obtain ⟨hget_npc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => pcc', s3, h3
  have ⟨hs3, _, _⟩ := pureSail_setCapAddrChecked npcc npc false s pcc' s3 h3
  rw [hs3] at hrun h3
  sail_step hrun => _, s4, h4
  rw [writeReg_ok_elim h4] at hrun
  sail_step hrun => npc2, s5, h5
  obtain ⟨hget_npc2, hs5⟩ := readReg_ok_elim h5; rw [hs5] at hrun
  have hnpc_eq : npc2 = npc := by
    have hne : (Register.PCC == Register.nextPC) = false := rfl
    simp only [Std.ExtDHashMap.get?_insert, hne, Bool.false_eq_true, ↓reduceDIte] at hget_npc2
    rw [hget_npc] at hget_npc2; cases hget_npc2; rfl
  rw [hnpc_eq] at hrun
  sail_step hrun => _, s6, h6
  rw [writeReg_ok_elim h6] at hrun
  sail_step hrun => _, s7, h7
  obtain ⟨_, hs7⟩ := readReg_ok_elim h7; rw [hs7] at hrun
  exact ⟨npcc, npc, pcc', hget_npcc, hget_npc, h3, (pure_ok_iff.mp hrun).2.symm⟩

theorem tick_pc_ctrlTlbMem (htag : TagRamContract) (s_base : State) :
    PreservesInv (UnprivCapInv.ctrlTlbMem htag s_base).inv (tick_pc ()) :=
  (UnprivCapInv.ctrlTlbMem htag s_base).tick_pc
    (fun _ s _ s' hinv hrun => by
      rw [writeReg_ok_elim hrun]
      refine ⟨⟨hinv.1.trans ⟨fun r' hr' => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
               hinv.2.1.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]),
               hinv.2.2.1.trans ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩,
               by simpa [Std.ExtDHashMap.get?_insert] using hinv.2.2.2⟩, trivial⟩
      have hfalse : (Register.PC == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
      dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hfalse])
    (fun _ _ s _ s' hinv hrun => by
      rw [writeReg_ok_elim hrun]
      refine ⟨⟨hinv.1.trans ⟨fun r' hr' => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
               hinv.2.1.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]),
               hinv.2.2.1.trans ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩,
               by simpa [Std.ExtDHashMap.get?_insert] using hinv.2.2.2⟩, trivial⟩
      have hfalse : (Register.PCC == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
      dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hfalse])

/-- `tick_pc ()` maps `FullUnprivInvOrSentryOn` to `SentryEntryStateOn`:
    it copies `nextPCC` (with address checked/updated) into `PCC` and preserves every GPR,
    `DDC`, `UTIDC`, privileged CSR, control CSR, `tlb`, and raw RAM outside `SandboxPAddr`. -/
theorem tick_pc_or_sentry (SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract)
    (s : State) (u : Unit) (s' : State)
    (h : FullUnprivInvOrSentryOn SandboxPAddr Auth s0 s)
    (hrun : (tick_pc ()).run s = .ok u s') :
    SentryEntryStateOn SandboxPAddr Auth s0 s' := by
  obtain ⟨npcc, npc, pcc', hget_npcc, hget_npc, hset, hs'⟩ := tick_pc_ok_elim hrun
  have ⟨_, ⟨_, hle, haddr_pcc', huns, hcan_imp⟩, _⟩ :=
    pureSail_setCapAddrChecked npcc npc false s pcc' s hset
  subst hs'
  have hnpcc_bound := h.regs Register.nextPCC npcc hget_npcc
  have hnpcc_can : CapCanonical npcc := h.canonical Register.nextPCC npcc hget_npcc
  have hpcc'_bound : Auth.holds pcc' ∨ UnsealedSentryFrom Auth pcc' := by
    rcases hnpcc_bound with hauth | ⟨⟨c1, hc1, htag1, hseal1, hbit0, haddr1, hle1⟩, hnpc_eq⟩
    · exact Or.inl (Auth.downward pcc' npcc hauth (hle (Auth.wellFormed npcc hauth)).toCapLeq)
    · have hnpc_val : npc = npcc.address := Option.some.inj (hget_npc.symm.trans hnpc_eq)
      exact Or.inr ⟨c1, hc1, htag1, hseal1, hbit0, (haddr_pcc'.trans hnpc_val).trans haddr1,
        capLeq_trans (hle (fun ht => (hle1 ht).2.1 ht)).toCapLeq hle1⟩
  have hcan' : StateCanonical { s with regs := (s.regs.insert Register.PCC pcc').insert Register.PC npc } :=
    regPredInv_insert (regPredInv_insert h.canonical Register.PCC pcc' (hcan_imp hnpcc_can)) Register.PC npc trivial
  refine ⟨fun r v hget => ?_, fun v hv => ?_, hcan', fun r hpriv => ?_, ⟨?_, ?_, ?_⟩,
    ramCapsPredOn_of_regs_update htag s _ h.ram,
    h.ctrl.trans ⟨fun r hr => ?_, by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩,
    h.tlb.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]),
    h.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩),
    by simpa [Std.ExtDHashMap.get?_insert] using h.utidc⟩
  · dsimp only at hget
    rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.PC = r := eq_of_beq hb; subst heq; exact trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget
      split at hget
      · rename_i hb2; have heq : Register.PCC = r := eq_of_beq hb2; subst heq
        cases hget; exact ⟨hpcc'_bound, huns rfl⟩
      · have hr := h.regs r v hget
        cases r with
        | PCC => exact ⟨Or.inl hr.1, hr.2⟩
        | nextPCC => exact hr.elim Or.inl (fun h' => Or.inr h'.1)
        | _ => exact hr
  · dsimp only at hv ⊢
    have hne : (Register.PC == Register.PCC) = false := rfl
    rw [Std.ExtDHashMap.get?_insert] at hv
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hv
    rw [Std.ExtDHashMap.get?_insert_self, ← hv, haddr_pcc']
  · have hne1 : (Register.PC == r) = false := by cases r <;> simp [isPrivCapCsr] at hpriv ⊢
    have hne2 : (Register.PCC == r) = false := by cases r <;> simp [isPrivCapCsr] at hpriv ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne1, hne2] using h.privCsrs r hpriv
  · dsimp only; rw [Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.get?_insert]; simpa using h.mode.debugModeEq
  · dsimp only; rw [Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.get?_insert]; simpa using h.mode.privilegeEq
  · dsimp only; rw [Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.get?_insert]; simpa using h.mode.hartStateEq
  · have hne1 : (Register.PC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    have hne2 : (Register.PCC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    dsimp only; rw [Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.get?_insert]; simp [hne1, hne2]

theorem PureCtrlStep.preserves_sentryEntryStateOn {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s' : State}
    (hctrl : PureCtrlStep s s') (hent : SentryEntryStateOn SandboxPAddr Auth s0 s) :
    SentryEntryStateOn SandboxPAddr Auth s0 s' := by
  have hstep := hctrl.nonCap
  obtain ⟨hb, hpcc_pc, hc, hp, hm, hram, hct, htlb, hmo, hut⟩ := hent
  refine ⟨fun r v hget => ?_, fun v hv => ?_, fun r v hget => ?_, fun r hpriv => ?_, hm.trans hstep.2.1,
    hstep.preserves_ramCapsPredOn hram,
    hct.trans hctrl.ctrl,
    htlb.trans hctrl.tlb,
    hmo.trans (hctrl.memTags.toOutside SandboxPAddr),
    hstep.utidc_eq.trans hut⟩
  · cases hcap : isCapReg r with
    | false =>
      cases r <;> first | trivial | (simp [isCapReg] at hcap)
    | true =>
      rcases hstep.1 r hcap with heq | ⟨v0, hget0, huc⟩
      · exact hb r v (heq ▸ hget)
      · rw [hget] at hget0; cases hget0
        cases r with
        | PCC => exact False.elim huc
        | nextPCC => exact Or.inl (Auth.untagged v huc.1)
        | _ =>
          first | exact False.elim huc | exact Auth.untagged v huc.1
  · rcases hstep.1 Register.PCC rfl with heq | ⟨_, _, huc⟩
    · rw [hstep.pc_eq]; exact hpcc_pc v (heq ▸ hv)
    · exact False.elim huc
  · cases hcap : isCapReg r with
    | false =>
      cases r <;> first | trivial | (simp [isCapReg] at hcap)
    | true =>
      rcases hstep.1 r hcap with heq | ⟨v0, hget0, huc⟩
      · exact hc r v (heq ▸ hget)
      · rw [hget] at hget0; cases hget0
        cases r <;> first | exact False.elim huc | exact (by simp only [RegCapProp]; exact huc.2)
  · have hcap : isCapReg r = true := by
      cases r <;> simp [isPrivCapCsr, isCapReg] at hpriv ⊢
    rcases hstep.1 r hcap with heq | ⟨_, _, huc⟩
    · exact heq.trans (hp r hpriv)
    · cases r <;> simp [isPrivCapCsr] at hpriv <;> exact False.elim huc

theorem try_step_post_tick_false_eq {s s' : State} {b : Bool}
    (hrun : (tryStepPostTick false).run s = .ok b s') :
    b = false ∧ s' = s := by
  unfold tryStepPostTick get_config_rvfi at hrun
  simp only [Bool.false_eq_true, ↓reduceIte, _root_.andM, toBool, pure_bind] at hrun
  obtain ⟨hb, hs⟩ := pure_ok_iff.mp hrun
  exact ⟨hb.symm, hs.symm⟩

end CheriProofs
