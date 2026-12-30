/-
  CheriProofs.Sandboxing
  ======================
  Mode-independent CHERI sandboxing & local-capability non-leakage proofs directly
  over Sail's `fetch`, `execute` (all 386 instructions), and `tick_pc` transitions.

  Virtual-memory translation invariants are supplied via `VmemContract R` (discharged
  unconditionally for Bare mode by `VmemContract.ofBare`; `TODO(svadu-vmem)` for paged
  translation). Non-CHERI scalar/vector store safety is supplied via
  `MemAccessContract vc Auth` (`TODO(mem-access-contract)`). All CHERI capability
  memory operations (`LoadCapImm`, `LoadResCap`, `StoreCapImm`, `StoreCondCap`,
  `AMOSwapCap`, `C_LY`, `C_LYSP`, `C_SY`, `C_SYSP`), sentry-jump discipline, CSR/ASR
  enforcement, and local-capability non-leakage are proved directly from Sail.

  Sections:
  1. Sandbox invariants, authority bounds, and `SandboxCtx` / `SharedSandboxCtx`.
  2. Sentry-jump, `FullUnprivInvOrSentryOn`, `SentryEntryStateOn`, `TrapEntryStateOn`.
  3. Region-scoped CHERI capability memory, sentry-jump, CSR/ASR, and `tick_pc` proofs.
  4. `fetch` & non-sentry `execute` preservation (U-mode and S-mode without `ASR`).
  5. U-mode & S-mode sandbox trace isolation, Bare-mode corollaries, and local-cap
     non-leakage.
-/

import CheriProofs.CtrlAndMemSafety
import CheriProofs.SentryDiscipline
import CheriProofs.LocalCapNonLeakage
import CheriProofs.TrapAndXret

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege PointerMode ExecutionResult CapAccessType

/-! ### 1. Sandbox Invariants & Contexts -/

/-- Persistent privileged capability CSRs that unprivileged / no-`ASR` execution
    cannot modify (excludes `ddc`, `utidc`, and `PCC`/`nextPCC`/`PC`). -/
def isPersistentPrivCapCsr : Register → Bool
  | .ddc | .utidc => false
  | r => isPrivCapCsr r

/-- All persistent privileged capability CSRs match `s0`. -/
def TrapStablePrivCsrs (s0 s : State) : Prop :=
  ∀ r, isPersistentPrivCapCsr r = true → s.regs.get? r = s0.regs.get? r

/-- Core mode-independent sandbox invariant shared by U-mode and S-mode sandboxing. -/
structure CoreSandboxInv (Auth : AuthoritySet) {R : VmemRegions} (vc : VmemContract R)
    (s0 s : State) : Prop where
  bounded : StateBoundedBy Auth s
  canonical : StateCanonical s
  privCsrs : TrapStablePrivCsrs s0 s
  ram : RamCapsBoundedOn R.sandboxPAddr Auth s
  noDebug : s.regs.get? Register.debug_mode_active = some false
  noDebug0 : s0.regs.get? Register.debug_mode_active = some false
  privEq : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege
  ctrl : CtrlRegsEq s0 s
  vmem : vc.inv s
  hostMem : MemTagsEqOn R.hostPAddr s0 s

theorem CoreSandboxInv.dbgEq {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    {s0 s : State} (h : CoreSandboxInv Auth vc s0 s) :
    s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active :=
  h.noDebug.trans h.noDebug0.symm

theorem CoreSandboxInv.toFullUnprivSelf {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s : State} (h : CoreSandboxInv Auth vc s0 s) :
    FullUnprivInvOn R.sandboxPAddr Auth s s :=
  ⟨⟨h.bounded, h.canonical, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩⟩,
   h.ram⟩

theorem CoreSandboxInv.ofStep {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    {s0 s s' : State} (h : CoreSandboxInv Auth vc s0 s)
    (hstep : FullUnprivInvOn R.sandboxPAddr Auth s s')
    (hctrl : CtrlRegsEq s s')
    (hvmem : vc.inv s')
    (hhost : MemTagsEqOn R.hostPAddr s s') :
    CoreSandboxInv Auth vc s0 s' :=
  ⟨hstep.unpriv.bounded, hstep.unpriv.canonical,
   fun r hr => (hstep.unpriv.privCapCsrs r (by cases r <;> simp [isPersistentPrivCapCsr, isPrivCapCsr] at hr ⊢)).trans
     (h.privCsrs r hr),
   hstep.ram,
   hstep.unpriv.mode.debugModeEq.symm.trans h.noDebug,
   h.noDebug0,
   hstep.unpriv.mode.privilegeEq.symm.trans h.privEq,
   h.ctrl.trans hctrl,
   hvmem,
   h.hostMem.trans hhost⟩

theorem CoreSandboxInv.ofVmemCtrlStep {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s s' : State} (h : CoreSandboxInv Auth vc s0 s)
    (hstep : VmemCtrlStep vc s s') :
    CoreSandboxInv Auth vc s0 s' :=
  h.ofStep (hstep.nonCap.preserves_fullUnprivOn h.toFullUnprivSelf)
    hstep.ctrl hstep.vmem hstep.hostMem

theorem CoreSandboxInv.ofRegionCtrlStep {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s s' : State} (h : CoreSandboxInv Auth vc s0 s)
    (hstep : VmemCtrlStep vc s s') :
    CoreSandboxInv Auth vc s0 s' :=
  h.ofVmemCtrlStep hstep

theorem CoreSandboxInv.ofPureCtrlStep {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s s' : State} (h : CoreSandboxInv Auth vc s0 s)
    (hstep : PureCtrlStep s s') :
    CoreSandboxInv Auth vc s0 s' :=
  h.ofVmemCtrlStep (hstep.toVmemCtrlStep h.vmem)

/-- U-mode sandbox invariant (`CoreSandboxInv` with `true_cur_privilege = User`). -/
structure UserSandboxInv (Auth : AuthoritySet) {R : VmemRegions} (vc : VmemContract R)
    (s0 s : State) : Prop where
  core : CoreSandboxInv Auth vc s0 s
  privUser : s.regs.get? Register.true_cur_privilege = some .User

theorem UserSandboxInv.ofStep {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    {s0 s s' : State} (h : UserSandboxInv Auth vc s0 s)
    (hstep : FullUnprivInvOn R.sandboxPAddr Auth s s')
    (hctrl : CtrlRegsEq s s')
    (hvmem : vc.inv s')
    (hhost : MemTagsEqOn R.hostPAddr s s') :
    UserSandboxInv Auth vc s0 s' :=
  ⟨h.core.ofStep hstep hctrl hvmem hhost,
   hstep.unpriv.mode.privilegeEq.symm.trans h.privUser⟩

theorem UserSandboxInv.ofVmemCtrlStep {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s s' : State} (h : UserSandboxInv Auth vc s0 s)
    (hstep : VmemCtrlStep vc s s') :
    UserSandboxInv Auth vc s0 s' :=
  ⟨h.core.ofVmemCtrlStep hstep, hstep.nonCap.2.1.privilegeEq.symm.trans h.privUser⟩

theorem UserSandboxInv.ofPureCtrlStep {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s s' : State} (h : UserSandboxInv Auth vc s0 s)
    (hstep : PureCtrlStep s s') :
    UserSandboxInv Auth vc s0 s' :=
  h.ofVmemCtrlStep (hstep.toVmemCtrlStep h.core.vmem)

/-- S-mode sandbox invariant (`CoreSandboxInv` with `true_cur_privilege = Supervisor`
    and `utidc` pinned to `s0`). -/
structure SupervisorSandboxInv (Auth : AuthoritySet) {R : VmemRegions} (vc : VmemContract R)
    (s0 s : State) : Prop where
  core : CoreSandboxInv Auth vc s0 s
  privSup : s.regs.get? Register.true_cur_privilege = some .Supervisor
  utidcEq : s.regs.get? Register.utidc = s0.regs.get? Register.utidc

theorem SupervisorSandboxInv.ofStep {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s s' : State} (h : SupervisorSandboxInv Auth vc s0 s)
    (hstep : FullUnprivInvOn R.sandboxPAddr Auth s s')
    (hctrl : CtrlRegsEq s s')
    (hvmem : vc.inv s')
    (hhost : MemTagsEqOn R.hostPAddr s s')
    (hutidc : s'.regs.get? Register.utidc = s.regs.get? Register.utidc) :
    SupervisorSandboxInv Auth vc s0 s' :=
  ⟨h.core.ofStep hstep hctrl hvmem hhost,
   hstep.unpriv.mode.privilegeEq.symm.trans h.privSup,
   hutidc.trans h.utidcEq⟩

theorem SupervisorSandboxInv.ofVmemCtrlStep {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s s' : State} (h : SupervisorSandboxInv Auth vc s0 s)
    (hstep : VmemCtrlStep vc s s') :
    SupervisorSandboxInv Auth vc s0 s' :=
  h.ofStep (hstep.nonCap.preserves_fullUnprivOn h.core.toFullUnprivSelf)
    hstep.ctrl hstep.vmem hstep.hostMem hstep.nonCap.utidc_eq

theorem SupervisorSandboxInv.ofPureCtrlStep {Auth : AuthoritySet} {R : VmemRegions}
    {vc : VmemContract R} {s0 s s' : State} (h : SupervisorSandboxInv Auth vc s0 s)
    (hstep : PureCtrlStep s s') :
    SupervisorSandboxInv Auth vc s0 s' :=
  h.ofVmemCtrlStep (hstep.toVmemCtrlStep h.core.vmem)

/-- Every capability memory access (`Cap_Read`, `Cap_Write`, `Cap_ReadWrite`) authorized
    by a capability in `Auth` targets a virtual address inside `SandboxVAddr`. -/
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

/-- Bundled platform, virtual-memory, memory-access, and authority-bound context for
    mode-independent sandbox proofs. -/
structure SandboxCtx (R : VmemRegions) (vc : VmemContract R) (Auth : AuthoritySet) : Prop where
  tagRam : TagRamContract
  plat : PlatformExterns
  granuleClosed : GranuleClosed R.sandboxPAddr
  disjHost : DisjointPAddr R.sandboxPAddr R.hostPAddr
  vaddrBound : AuthBoundedToVAddr Auth R.sandboxVAddr
  writeBound : AuthWriteBoundedToVAddr Auth R.sandboxVAddr
  memAccess : MemAccessContract vc Auth

/-- Bundled context for shared-RAM local-capability (`G`/`SL`) non-leakage theorems. -/
structure SharedSandboxCtx (R : VmemRegions) (vc : VmemContract R)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop) (Auth : AuthoritySet) : Prop where
  tagRam : TagRamContract
  plat : PlatformExterns
  sharedVmem : SharedVmemContract vc SharedVAddr SharedPAddr
  noSL : AuthHasNoSLOn Auth SharedVAddr

theorem SandboxCtx.toShared {R : VmemRegions} {vc : VmemContract R}
    {SharedVAddr SharedPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (ctx : SandboxCtx R vc Auth)
    (hshared : SharedVmemContract vc SharedVAddr SharedPAddr)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr) :
    SharedSandboxCtx R vc SharedVAddr SharedPAddr Auth :=
  ⟨ctx.tagRam, ctx.plat, hshared, hnoSL⟩

/-- Unconditional Bare-mode constructor for `SandboxCtx` (no paged-vmem assumptions). -/
theorem SandboxCtx.ofBare {P : BitVec 64 → Prop} {Auth : AuthoritySet}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed P)
    (hva_bound : AuthBoundedToVAddr Auth P)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth P)
    (hmem : MemAccessContract (VmemContract.ofBare P) Auth) :
    SandboxCtx ⟨P, P, fun a => ¬ P a⟩ (VmemContract.ofBare P) Auth :=
  ⟨htag, hplat, hgran, fun _ h1 h2 => h2 h1, hva_bound, hwrite_bound, hmem⟩

/-! ### 2. Sentry-Jump, `SentryEntryStateOn`, & `TrapEntryStateOn` -/

/-- The 3 unprivileged sentry-capable jump instructions in Sail. -/
def isSentryJumpInstr : instruction → Bool
  | .Make_instruction_J (.JALR_capmode _) => true
  | .Make_instruction_C (.C_JR_capmode _) => true
  | .Make_instruction_C (.C_JALR_capmode _) => true
  | _ => false

/-- The 9 CHERI capability load/store/AMO instructions. -/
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

/-- Intermediate state after executing a sentry jump (before `tick_pc ()`):
    every register/RAM slot stays in `Auth`, except `nextPCC` may hold an unsealed
    entry capability derived from a sealed sentry in `Auth` with `nextPC = nextPCC.address`. -/
structure FullUnprivInvOrSentryOn {R : VmemRegions} (vc : VmemContract R)
    (Auth : AuthoritySet) (s0 s : State) : Prop where
  regs : ∀ r v, s.regs.get? r = some v →
    match r with
    | .nextPCC => Auth.holds v ∨ (UnsealedSentryFrom Auth v ∧ s.regs.get? Register.nextPC = some v.address)
    | r => RegBoundedBy Auth r v
  canonical : StateCanonical s
  privCsrs : PrivCapCsrsEq s0 s
  mode : ModeRegsEq s0 s
  ram : RamCapsBoundedOn R.sandboxPAddr Auth s
  ctrl : CtrlRegsEq s0 s
  vmem : vc.inv s
  hostMem : MemTagsEqOn R.hostPAddr s0 s
  utidc : s.regs.get? Register.utidc = s0.regs.get? Register.utidc

/-- State reached immediately after `tick_pc ()` commits a sentry jump:
    every slot stays inside `Auth` except `PCC`/`nextPCC` which may hold the unsealed
    entry capability with `PC = PCC.address`. -/
structure SentryEntryStateOn {R : VmemRegions} (vc : VmemContract R)
    (Auth : AuthoritySet) (s0 s : State) : Prop where
  regs : ∀ r v, s.regs.get? r = some v →
    match r with
    | .PCC => (Auth.holds v ∨ UnsealedSentryFrom Auth v) ∧ PccNotSealed v
    | .nextPCC => Auth.holds v ∨ UnsealedSentryFrom Auth v
    | r => RegBoundedBy Auth r v
  pcMatchesPcc : ∀ v, s.regs.get? Register.PCC = some v → s.regs.get? Register.PC = some v.address
  canonical : StateCanonical s
  privCsrs : PrivCapCsrsEq s0 s
  mode : ModeRegsEq s0 s
  ram : RamCapsBoundedOn R.sandboxPAddr Auth s
  ctrl : CtrlRegsEq s0 s
  vmem : vc.inv s
  hostMem : MemTagsEqOn R.hostPAddr s0 s
  utidc : s.regs.get? Register.utidc = s0.regs.get? Register.utidc

/-- Re-entering the sandbox from a `SentryEntryStateOn` whose `PCC` and `nextPCC`
    are inside `Auth` directly recovers `UserSandboxInv`. -/
theorem SentryEntryStateOn.toUserSandboxInv_of_inAuth {R : VmemRegions} {vc : VmemContract R}
    {Auth : AuthoritySet} {s0 s_base s_ent : State}
    (hbase : UserSandboxInv Auth vc s0 s_base)
    (hent : SentryEntryStateOn vc Auth s_base s_ent)
    (hpcc : ∀ v, s_ent.regs.get? Register.PCC = some v → Auth.holds v)
    (hnpcc : ∀ v, s_ent.regs.get? Register.nextPCC = some v → Auth.holds v) :
    UserSandboxInv Auth vc s0 s_ent := by
  refine ⟨⟨fun r v hget => ?_, hent.canonical,
           fun r hr => (hent.privCsrs r (by cases r <;> simp [isPersistentPrivCapCsr, isPrivCapCsr] at hr ⊢)).trans (hbase.core.privCsrs r hr),
           hent.ram,
           hent.mode.debugModeEq.symm.trans hbase.core.noDebug,
           hbase.core.noDebug0,
           hent.mode.privilegeEq.symm.trans hbase.core.privEq,
           hbase.core.ctrl.trans hent.ctrl,
           hent.vmem,
           hbase.core.hostMem.trans hent.hostMem⟩,
          hent.mode.privilegeEq.symm.trans hbase.privUser⟩
  have hr := hent.regs r v hget
  cases r with
  | PCC => exact ⟨hpcc v hget, hr.2⟩
  | nextPCC => exact hnpcc v hget
  | _ => exact hr

/-- Re-entering the S-mode sandbox from a `SentryEntryStateOn` whose `PCC` and `nextPCC`
    are inside `Auth` directly recovers `SupervisorSandboxInv`. -/
theorem SentryEntryStateOn.toSupervisorSandboxInv_of_inAuth {R : VmemRegions} {vc : VmemContract R}
    {Auth : AuthoritySet} {s0 s_base s_ent : State}
    (hbase : SupervisorSandboxInv Auth vc s0 s_base)
    (hent : SentryEntryStateOn vc Auth s_base s_ent)
    (hpcc : ∀ v, s_ent.regs.get? Register.PCC = some v → Auth.holds v)
    (hnpcc : ∀ v, s_ent.regs.get? Register.nextPCC = some v → Auth.holds v) :
    SupervisorSandboxInv Auth vc s0 s_ent := by
  refine ⟨⟨fun r v hget => ?_, hent.canonical,
           fun r hr => (hent.privCsrs r (by cases r <;> simp [isPersistentPrivCapCsr, isPrivCapCsr] at hr ⊢)).trans (hbase.core.privCsrs r hr),
           hent.ram,
           hent.mode.debugModeEq.symm.trans hbase.core.noDebug,
           hbase.core.noDebug0,
           hent.mode.privilegeEq.symm.trans hbase.core.privEq,
           hbase.core.ctrl.trans hent.ctrl,
           hent.vmem,
           hbase.core.hostMem.trans hent.hostMem⟩,
          hent.mode.privilegeEq.symm.trans hbase.privSup,
          hent.utidc.trans hbase.utidcEq⟩
  have hr := hent.regs r v hget
  cases r with
  | PCC => exact ⟨hpcc v hget, hr.2⟩
  | nextPCC => exact hnpcc v hget
  | _ => exact hr

/-- State immediately upon entering a trap handler (after a fault, exception, or `ECALL`):
    the untrusted sandbox's registers, RAM, control CSRs, `vc.inv`, and host RAM remain intact. -/
structure TrapEntryStateOn {R : VmemRegions} (vc : VmemContract R)
    (Auth : AuthoritySet) (s0 s : State) : Prop where
  bounded : StateBoundedBy Auth s
  canonical : StateCanonical s
  privCsrs : TrapStablePrivCsrs s0 s
  ram : RamCapsBoundedOn R.sandboxPAddr Auth s
  dbgEq : s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active
  privEq : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege
  ctrl : CtrlRegsEq s0 s
  vmem : vc.inv s
  hostMem : MemTagsEqOn R.hostPAddr s0 s
  utidc : s.regs.get? Register.utidc = s0.regs.get? Register.utidc

theorem TrapEntryStateOn.ofCore {R : VmemRegions} {vc : VmemContract R}
    {Auth : AuthoritySet} {s0 s : State} (h : CoreSandboxInv Auth vc s0 s)
    (hutidc : s.regs.get? Register.utidc = s0.regs.get? Register.utidc) :
    TrapEntryStateOn vc Auth s0 s :=
  ⟨h.bounded, h.canonical, h.privCsrs, h.ram, h.dbgEq, h.privEq,
   h.ctrl, h.vmem, h.hostMem, hutidc⟩

/-! ### 3. CHERI Cap-Memory, Sentry-Jump, CSR/ASR, & `tick_pc` Proofs -/

private theorem pureSail_canC_tagged_sb (auth_val : Capability) :
    PureSail (do if (← canC auth_val) then pure ext_access_type.Tagged else pure ext_access_type.Data) :=
  PureSail.bind (pureSail_canC auth_val) fun b _ => by cases b <;> exact PureSail.pure trivial

private theorem capCanonical_with_tag_sb (c : Capability) (t : Bool) (h : CapCanonical c) :
    CapCanonical { c with tag := t } := h

private theorem capCanonical_null_with_addr_sb (addr : BitVec 64) :
    CapCanonical { null_cap with address := addr } := by
  dsimp only [CapCanonical, null_cap]; decide

/-- Auxiliary `UnprivCapInv` tracking `CtrlRegsEq`, `TlbEq`, `MemTagsEq`, and `utidc`
    equality relative to `s_base`. -/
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
      rw [writeReg_ok_elim hrun]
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
    (s0 : State) (htag : TagRamContract)
    (rd : regidx) (v auth_val : Capability) (hv : Auth.holds v ∧ CapCanonical v)
    (ptw : ext_ptw) :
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

/-- Combined single-step preservation bundle for mode-independent sandbox proofs. -/
structure CapStepPres {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (s s' : State) : Prop where
  unpriv : FullUnprivInvOn R.sandboxPAddr Auth s s'
  ctrl : CtrlRegsEq s s'
  vmem : vc.inv s'
  hostMem : MemTagsEqOn R.hostPAddr s s'
  utidcEq : s'.regs.get? Register.utidc = s.regs.get? Register.utidc

private theorem CapStepPres.refl {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet}
    {s : State} (hfull : FullUnprivInvOn R.sandboxPAddr Auth s s) (hv : vc.inv s) :
    CapStepPres vc Auth s s :=
  ⟨hfull, CtrlRegsEq.refl s, hv, MemTagsEqOn.refl R.hostPAddr s, rfl⟩

private theorem execute_LoadCapImm_preserves
    {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (rd rs1 : regidx) (imm : BitVec 12)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn R.sandboxPAddr Auth s s)
    (hv : vc.inv s)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok res s') :
    CapStepPres vc Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam
  let UC := UnprivCapInv.ctrlTlbMem ctx.tagRam s
  unfold execute_LoadCapImm at hrun; dsimp only at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl hfull hv
  | none =>
    have hva : R.sandboxVAddr (bits_of_virtaddr vaddr) :=
      ctx.vaddrBound auth_val _ Cap_Read hauth_cap.1 (hspec2.2.1 rfl).1
    sail_step hrun => typ, s3, h3
    rw [(pureSail_canC_tagged_sb auth_val).stateEq h3] at hrun
    simp only [pure_bind] at hrun
    sail_step hrun => tr, s4, h4
    have ⟨hnc4, hctrl4, hv4, hhost4⟩ := vc.translate_step vaddr _ s1 tr s4 (hs1 ▸ hv) h4
    have hfull4 := hnc4.preserves_fullUnprivOn hfull1
    have hut4 := hnc4.utidc_eq
    rw [hs1] at hctrl4 hhost4 hut4
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull4, hctrl4, hv4, hhost4, hut4⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      have hpa : R.sandboxPAddr (bits_of_physaddr pa) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        exact vc.translate_pointwise (hs1 ▸ hv) hva h4
      sail_step hrun => mr, s5, h5
      have hs5 : s5 = s4 := stateEq_mem_read_cap ctx.tagRam _ pa pbmt false false false s4 mr s5 h5
      have ⟨hfull5, hmr⟩ := mem_read_cap_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam _ pa pbmt false false false hpa s4 mr s5 hfull4 h5
      cases mr with
      | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull5, hs5 ▸ hctrl4, hs5 ▸ hv4, hs5 ▸ hhost4, hs5 ▸ hut4⟩
      | Ok v =>
        dsimp only at hmr hrun
        split at hrun
        · rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull5, hs5 ▸ hctrl4, hs5 ▸ hv4, hs5 ▸ hhost4, hs5 ▸ hut4⟩
        · have hf' := (load_tail_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam rd v auth_val hmr ext_ptw s5 res s' hfull5 hrun).1
          have hc' := (load_tail_ctrlTlbMem ctx.tagRam s5 rd v auth_val ext_ptw s5 res s'
            ⟨CtrlRegsEq.refl s5, TlbEq.refl s5, MemTagsEq.refl s5, rfl⟩ hrun).1
          have hv' := vc.preserves_mem_write s5 s'
            (hf'.unpriv.mode.debugModeEq.symm.trans (hs5 ▸ hs1 ▸ hnc4.2.1.debugModeEq))
            (hf'.unpriv.mode.privilegeEq.symm.trans (hs5 ▸ hs1 ▸ hnc4.2.1.privilegeEq))
            hc'.1 hc'.2.1.toSubset (hc'.2.2.1.toOutside R.sandboxPAddr) (hs5 ▸ hv4)
          exact ⟨hf', hctrl4.trans (hs5 ▸ hc'.1), hv',
            hhost4.trans (hs5 ▸ hc'.2.2.1.toMemTagsEqOn),
            (hc'.2.2.2.trans (hs5 ▸ hut4))⟩

private theorem execute_LoadResCap_preserves
    {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (rd rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn R.sandboxPAddr Auth s s)
    (hv : vc.inv s)
    (hrun : (execute_LoadResCap rd rs1 aq rl).run s = .ok res s') :
    CapStepPres vc Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam
  unfold execute_LoadResCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl hfull hv
  | none =>
    have hva : R.sandboxVAddr (bits_of_virtaddr vaddr) :=
      ctx.vaddrBound auth_val _ Cap_Read hauth_cap.1 (hspec2.2.1 rfl).1
    sail_step hrun => typ, s3, h3
    rw [(pureSail_canC_tagged_sb auth_val).stateEq h3] at hrun
    simp only [pure_bind] at hrun
    sail_step hrun => tr, s4, h4
    have ⟨hnc4, hctrl4, hv4, hhost4⟩ := vc.translate_step vaddr _ s1 tr s4 (hs1 ▸ hv) h4
    have hfull4 := hnc4.preserves_fullUnprivOn hfull1
    have hut4 := hnc4.utidc_eq
    rw [hs1] at hctrl4 hhost4 hut4
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull4, hctrl4, hv4, hhost4, hut4⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      have hpa : R.sandboxPAddr (bits_of_physaddr pa) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        exact vc.translate_pointwise (hs1 ▸ hv) hva h4
      sail_step hrun => mr, s5, h5
      have hs5 : s5 = s4 := stateEq_mem_read_cap ctx.tagRam _ pa pbmt aq (aq && rl) true s4 mr s5 h5
      have ⟨hfull5, hmr⟩ := mem_read_cap_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam _ pa pbmt aq (aq && rl) true hpa s4 mr s5 hfull4 h5
      cases mr with
      | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull5, hs5 ▸ hctrl4, hs5 ▸ hv4, hs5 ▸ hhost4, hs5 ▸ hut4⟩
      | Ok v =>
        dsimp only at hmr hrun
        split at hrun
        · rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull5, hs5 ▸ hctrl4, hs5 ▸ hv4, hs5 ▸ hhost4, hs5 ▸ hut4⟩
        · sail_step hrun => _, s6, h6
          have hcs6 := ctx.plat.load_reservation_capState _ s5 _ s6 h6
          have htlb6 := ctx.plat.load_reservation_tlbEq _ s5 _ s6 h6
          have hfull6 := (PreservesInv.ofEquiv (fullUnprivInvOn_iff R.sandboxPAddr Auth s)
            ((ctx.plat.load_reservation_capState _).toPreservesInvOn (capModeRegOnly_unprivInv Auth s)) s5 _ s6 hfull5 h6).1
          have hmt6 : MemTagsEq s5 s6 := ⟨hcs6.2.2.2.2.1, hcs6.2.2.2.2.2⟩
          have hc' := (load_tail_ctrlTlbMem ctx.tagRam s5 rd v auth_val ext_ptw s6 res s'
            ⟨hcs6.2.2.2.1, htlb6, hmt6, (hcs6.1 .utidc rfl).symm⟩ hrun).1
          have hf' := (load_tail_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam rd v auth_val hmr ext_ptw s6 res s' hfull6 hrun).1
          have hv' := vc.preserves_mem_write s5 s'
            (hf'.unpriv.mode.debugModeEq.symm.trans (hs5 ▸ hs1 ▸ hnc4.2.1.debugModeEq))
            (hf'.unpriv.mode.privilegeEq.symm.trans (hs5 ▸ hs1 ▸ hnc4.2.1.privilegeEq))
            hc'.1 hc'.2.1.toSubset (hc'.2.2.1.toOutside R.sandboxPAddr) (hs5 ▸ hv4)
          exact ⟨hf', hctrl4.trans (hs5 ▸ hc'.1), hv',
            hhost4.trans (hs5 ▸ hc'.2.2.1.toMemTagsEqOn),
            hc'.2.2.2.trans (hs5 ▸ hut4)⟩

private theorem execute_StoreCapImm_preserves
    {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (rs2 rs1 : regidx) (imm : BitVec 12)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn R.sandboxPAddr Auth s s)
    (hv : vc.inv s)
    (hrun : (execute_StoreCapImm rs2 rs1 imm).run s = .ok res s') :
    CapStepPres vc Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam
  unfold execute_StoreCapImm at hrun; dsimp only at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl hfull hv
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec2.2.1 rfl
    have hvin : ∀ k < 16, R.sandboxVAddr (BitVec.ofNat 64 ((bits_of_virtaddr vaddr).toNat + k)) :=
      fun k hk => ctx.writeBound auth_val _ hauth_cap.1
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
    have ⟨hfull5, hc2⟩ := hleg.toPreservesInvAny (I := FullUnprivInvOn R.sandboxPAddr Auth s) s3 c2 s5 hfull3 h5
    have hs5 : s5 = s3 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq h5
    have hs5_eq : s5 = s := hs5.trans (hs3.trans hs1)
    sail_step hrun => tr, s6, h6
    have ⟨hnc6, hctrl6, hv6, hhost6⟩ := vc.translate_step vaddr _ s5 tr s6 (hs5_eq ▸ hv) h6
    have hfull6 := hnc6.preserves_fullUnprivOn hfull5
    have hut6 := hnc6.utidc_eq
    rw [hs5_eq] at hctrl6 hhost6 hut6
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull6, hctrl6, hv6, hhost6, hut6⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, _⟩
      have hpa_sub : (bits_of_physaddr pa).toNat + 16 ≤ 2 ^ 64 ∧
          ∀ k < 16, R.sandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        exact vc.translate_subpage va 16 _ p pbmt _ s5 s6 (hs5_eq ▸ hv) (by decide) (subpage_of_aligned_16 halign) hvin h6
      dsimp only at hrun
      split at hrun
      · rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull6, hctrl6, hv6, hhost6, hut6⟩
      · sail_step hrun => mw, s7, h7
        have hf7 := (mem_write_cap_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam ctx.plat pa pbmt c2 false false false hc2.1 s6 mw s7 hfull6 h7).1
        have hreg7 := mem_write_cap_region_safe ctx.tagRam ctx.plat ctx.granuleClosed pa pbmt c2 false false false hpa_sub.1 hpa_sub.2 s6 mw s7 h7
        have hut7 := mem_write_cap_preserves_utidc ctx.tagRam ctx.plat pa pbmt c2 false false false s6 mw s7 h7
        have hv7 := vc.preserves_mem_write s6 s7
          (hf7.unpriv.mode.debugModeEq.symm.trans hfull6.unpriv.mode.debugModeEq)
          (hf7.unpriv.mode.privilegeEq.symm.trans hfull6.unpriv.mode.privilegeEq)
          hreg7.1 hreg7.2.1.toSubset hreg7.2.2 hv6
        have hpres : CapStepPres vc Auth s s7 :=
          ⟨hf7, hctrl6.trans hreg7.1, hv7,
           hhost6.trans (hreg7.2.2.toMemTagsEqOn ctx.disjHost),
           hut7.trans hut6⟩
        cases mw with
        | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hpres
        | Ok b =>
          cases b
          · exact absurd hrun internal_error_not_ok
          · rw [← (pure_ok_iff.mp hrun).2]; exact hpres

private theorem execute_StoreCondCap_preserves
    {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn R.sandboxPAddr Auth s s)
    (hv : vc.inv s)
    (hrun : (execute_StoreCondCap rd rs2 rs1 aq rl).run s = .ok res s') :
    CapStepPres vc Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam
  have htail : ∀ (v : BitVec 64) (sa sb : State) (out : ExecutionResult),
      CapStepPres vc Auth s sa →
      (do wX_bits rd v; cancel_reservation (); pure RETIRE_SUCCESS).run sa = .ok out sb →
      CapStepPres vc Auth s sb := by
    intro v sa sb out hpa htr
    sail_step htr => _, s1, h1
    have hfa1 := (U.wX_bits rd v sa () s1 hpa.unpriv h1).1
    have hpc1 := PureCtrlRel.wX_bits ctx.tagRam rd v sa () s1 h1
    sail_step htr => _, s2, h2
    have hcs2 := ctx.plat.cancel_reservation_capState s1 () s2 h2
    have htlb2 := ctx.plat.cancel_reservation_tlbEq s1 () s2 h2
    have hfa2 := (PreservesInv.ofEquiv (fullUnprivInvOn_iff R.sandboxPAddr Auth s)
      (ctx.plat.cancel_reservation_capState.toPreservesInvOn (capModeRegOnly_unprivInv Auth s)) s1 () s2 hfa1 h2).1
    have hctrl12 : CtrlRegsEq sa s2 := hpc1.ctrl.trans hcs2.2.2.2.1
    have htlb12 : TlbSubset sa s2 := (hpc1.tlb.trans htlb2).toSubset
    have hmem12 : MemTagsEq sa s2 := hpc1.memTags.trans ⟨hcs2.2.2.2.2.1, hcs2.2.2.2.2.2⟩
    have hv2 := vc.preserves_mem_write sa s2
      (hfa2.unpriv.mode.debugModeEq.symm.trans hpa.unpriv.unpriv.mode.debugModeEq)
      (hfa2.unpriv.mode.privilegeEq.symm.trans hpa.unpriv.unpriv.mode.privilegeEq)
      hctrl12 htlb12 (hmem12.toOutside R.sandboxPAddr) hpa.vmem
    rw [← (pure_ok_iff.mp htr).2]
    exact ⟨hfa2, hpa.ctrl.trans hctrl12, hv2,
      hpa.hostMem.trans hmem12.toMemTagsEqOn,
      (hcs2.1 .utidc rfl).symm.trans (hpc1.nonCap.utidc_eq.trans hpa.utidcEq)⟩
  unfold execute_StoreCondCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl hfull hv
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec2.2.1 rfl
    have hvin : ∀ k < 16, R.sandboxVAddr (BitVec.ofNat 64 ((bits_of_virtaddr vaddr).toNat + k)) :=
      fun k hk => ctx.writeBound auth_val _ hauth_cap.1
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
    have ⟨hfull5, hc2⟩ := hleg.toPreservesInvAny (I := FullUnprivInvOn R.sandboxPAddr Auth s) s3 c2 s5 hfull3 h5
    have hs5 : s5 = s3 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq h5
    have hs5_eq : s5 = s := hs5.trans (hs3.trans hs1)
    sail_step hrun => tr, s6, h6
    have ⟨hnc6, hctrl6, hv6, hhost6⟩ := vc.translate_step vaddr _ s5 tr s6 (hs5_eq ▸ hv) h6
    have hfull6 := hnc6.preserves_fullUnprivOn hfull5
    have hut6 := hnc6.utidc_eq
    rw [hs5_eq] at hctrl6 hhost6 hut6
    have hp6 : CapStepPres vc Auth s s6 := ⟨hfull6, hctrl6, hv6, hhost6, hut6⟩
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hp6
    | Ok t =>
      rcases t with ⟨pa, pbmt, _⟩
      have hpa_sub : (bits_of_physaddr pa).toNat + 16 ≤ 2 ^ 64 ∧
          ∀ k < 16, R.sandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        exact vc.translate_subpage va 16 _ p pbmt _ s5 s6 (hs5_eq ▸ hv) (by decide) (subpage_of_aligned_16 halign) hvin h6
      dsimp only at hrun
      split at hrun
      · exact htail _ s6 s' res hp6 hrun
      · split at hrun
        · rw [← (pure_ok_iff.mp hrun).2]; exact hp6
        · sail_step hrun => mw, s7, h7
          have hf7 := (mem_write_cap_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam ctx.plat pa pbmt c2 (aq && rl) rl true hc2.1 s6 mw s7 hfull6 h7).1
          have hreg7 := mem_write_cap_region_safe ctx.tagRam ctx.plat ctx.granuleClosed pa pbmt c2 (aq && rl) rl true hpa_sub.1 hpa_sub.2 s6 mw s7 h7
          have hut7 := mem_write_cap_preserves_utidc ctx.tagRam ctx.plat pa pbmt c2 (aq && rl) rl true s6 mw s7 h7
          have hv7 := vc.preserves_mem_write s6 s7
            (hf7.unpriv.mode.debugModeEq.symm.trans hfull6.unpriv.mode.debugModeEq)
            (hf7.unpriv.mode.privilegeEq.symm.trans hfull6.unpriv.mode.privilegeEq)
            hreg7.1 hreg7.2.1.toSubset hreg7.2.2 hv6
          have hp7 : CapStepPres vc Auth s s7 :=
            ⟨hf7, hctrl6.trans hreg7.1, hv7,
             hhost6.trans (hreg7.2.2.toMemTagsEqOn ctx.disjHost),
             hut7.trans hut6⟩
          cases mw with
          | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hp7
          | Ok b =>
            cases b <;> exact htail _ s7 s' res hp7 hrun

private theorem execute_AMOSwapCap_preserves
    {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn R.sandboxPAddr Auth s s)
    (hv : vc.inv s)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = .ok res s') :
    CapStepPres vc Auth s s' := by
  let U := UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam
  unfold execute_AMOSwapCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 h1
  have ⟨hfull1, hauth_cap⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hfull h1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2, hs1]; exact CapStepPres.refl hfull hv
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec2.2.1 rfl
    have hva : R.sandboxVAddr (bits_of_virtaddr vaddr) := ctx.vaddrBound auth_val _ Cap_ReadWrite hauth_cap.1 hauth_m
    have hvin : ∀ k < 16, R.sandboxVAddr (BitVec.ofNat 64 ((bits_of_virtaddr vaddr).toNat + k)) :=
      fun k hk => ctx.writeBound auth_val _ hauth_cap.1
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
    have ⟨hfull5, hc2⟩ := hleg.toPreservesInvAny (I := FullUnprivInvOn R.sandboxPAddr Auth s) s3 c2 s5 hfull3 h5
    have hs5 : s5 = s3 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq h5
    sail_step hrun => typ, s5b, h5b
    rw [(pureSail_canC_tagged_sb auth_val).stateEq h5b] at hrun
    sail_step hrun => acc, s5c, h5c
    rw [← (pure_ok_iff.mp h5c).2] at hrun
    have hs5_eq : s5 = s := hs5.trans (hs3.trans hs1)
    sail_step hrun => tr, s6, h6
    have ⟨hnc6, hctrl6, hv6, hhost6⟩ := vc.translate_step vaddr acc s5 tr s6 (hs5_eq ▸ hv) h6
    have hfull6 := hnc6.preserves_fullUnprivOn hfull5
    have hut6 := hnc6.utidc_eq
    rw [hs5_eq] at hctrl6 hhost6 hut6
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull6, hctrl6, hv6, hhost6, hut6⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      have hpa : R.sandboxPAddr (bits_of_physaddr pa) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        exact vc.translate_pointwise (hs5_eq ▸ hv) hva h6
      have hpa_sub : (bits_of_physaddr pa).toNat + 16 ≤ 2 ^ 64 ∧
          ∀ k < 16, R.sandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) := by
        cases vaddr with | Virtaddr va =>
        cases pa with | Physaddr p =>
        exact vc.translate_subpage va 16 acc p pbmt ext_ptw s5 s6 (hs5_eq ▸ hv) (by decide) (subpage_of_aligned_16 halign) hvin h6
      dsimp only at hrun
      split at hrun
      · rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull6, hctrl6, hv6, hhost6, hut6⟩
      · sail_step hrun => mr, s7, h7
        have hs7 : s7 = s6 := stateEq_mem_read_cap ctx.tagRam acc pa pbmt aq (aq && rl) false s6 mr s7 h7
        have ⟨hfull7, hmr⟩ := mem_read_cap_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam acc pa pbmt aq (aq && rl) false hpa s6 mr s7 hfull6 h7
        cases mr with
        | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull7, hs7 ▸ hctrl6, hs7 ▸ hv6, hs7 ▸ hhost6, hs7 ▸ hut6⟩
        | Ok v =>
          dsimp only at hmr hrun
          split at hrun
          · rw [← (pure_ok_iff.mp hrun).2]; exact ⟨hfull7, hs7 ▸ hctrl6, hs7 ▸ hv6, hs7 ▸ hhost6, hs7 ▸ hut6⟩
          · sail_step hrun => mw, s8, h8
            have hf8 := (mem_write_cap_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam ctx.plat pa pbmt c2 (aq && rl) rl false hc2.1 s7 mw s8 hfull7 h8).1
            have hreg8 := mem_write_cap_region_safe ctx.tagRam ctx.plat ctx.granuleClosed pa pbmt c2 (aq && rl) rl false hpa_sub.1 hpa_sub.2 s7 mw s8 h8
            have hut8 := mem_write_cap_preserves_utidc ctx.tagRam ctx.plat pa pbmt c2 (aq && rl) rl false s7 mw s8 h8
            have hv8 := vc.preserves_mem_write s7 s8
              (hf8.unpriv.mode.debugModeEq.symm.trans hfull7.unpriv.mode.debugModeEq)
              (hf8.unpriv.mode.privilegeEq.symm.trans hfull7.unpriv.mode.privilegeEq)
              hreg8.1 hreg8.2.1.toSubset hreg8.2.2 (hs7 ▸ hv6)
            have hp8 : CapStepPres vc Auth s s8 :=
              ⟨hf8, hctrl6.trans (hs7 ▸ hreg8.1), hv8,
               hhost6.trans (hs7 ▸ hreg8.2.2.toMemTagsEqOn ctx.disjHost),
               hut8.trans (hs7 ▸ hut6)⟩
            cases mw with
            | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hp8
            | Ok _ =>
              have hf' := (load_tail_fullUnprivOn R.sandboxPAddr Auth s ctx.tagRam rd v auth_val hmr ext_ptw s8 res s' hf8 hrun).1
              have hc' := (load_tail_ctrlTlbMem ctx.tagRam s8 rd v auth_val ext_ptw s8 res s'
                ⟨CtrlRegsEq.refl s8, TlbEq.refl s8, MemTagsEq.refl s8, rfl⟩ hrun).1
              have hv' := vc.preserves_mem_write s8 s'
                (hf'.unpriv.mode.debugModeEq.symm.trans hf8.unpriv.mode.debugModeEq)
                (hf'.unpriv.mode.privilegeEq.symm.trans hf8.unpriv.mode.privilegeEq)
                hc'.1 hc'.2.1.toSubset (hc'.2.2.1.toOutside R.sandboxPAddr) hv8
              exact ⟨hf', hp8.ctrl.trans hc'.1, hv',
                hp8.hostMem.trans hc'.2.2.1.toMemTagsEqOn,
                hc'.2.2.2.trans hp8.utidcEq⟩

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
      rX_full := fun r s _ s' hram hrun => by rw [stateEq_rX_full r s _ s' hrun]; exact ⟨hram, trivial⟩
      wX_full := fun r _ _ => by
        cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
        · exact PreservesInv.pure trivial
        all_goals
          exact fun s _ s' hram hrun => by
            rw [writeReg_ok_elim hrun]; exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩
      readPCC := fun s _ s' hram hrun => by obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
      readNextPCC := fun s _ s' hram hrun => by obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
      readDDC := fun s _ s' hram hrun => by obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
      writeNextPC := fun _ s _ s' hram hrun => by
        rw [writeReg_ok_elim hrun]; exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩
      writeNextPCC := fun {_} _ s _ s' hram hrun => by
        rw [writeReg_ok_elim hrun]; exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩ }
  exact execute_JALR_capmode_inv UR (fun _ _ => trivial) imm rs1 rd

private theorem execute_JALR_capmode_full_or_sentry {R : VmemRegions} (vc : VmemContract R)
    (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract)
    (imm : BitVec 12) (rs1 rd : regidx)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn R.sandboxPAddr Auth s0 s)
    (hcm : (UnprivCapInv.ctrlTlbMem htag s0).inv s)
    (hv : vc.inv s)
    (hhost : MemTagsEqOn R.hostPAddr s0 s)
    (hrun : (execute_JALR_capmode imm rs1 rd).run s = .ok res s') :
    FullUnprivInvOrSentryOn vc Auth s0 s' := by
  have hor := cheri_jalr_sentry_discipline Auth s0 imm rs1 rd s res s' hfull.unpriv hrun
  have hram := (execute_JALR_capmode_preserves_ramOn R.sandboxPAddr Auth htag imm rs1 rd s res s' hfull.ram hrun).1
  have hctm := (execute_JALR_capmode_inv (UnprivCapInv.ctrlTlbMem htag s0) (fun _ _ => trivial) imm rs1 rd s res s' hcm hrun).1
  have hctm_s := (execute_JALR_capmode_inv (UnprivCapInv.ctrlTlbMem htag s) (fun _ _ => trivial) imm rs1 rd s res s'
    ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩ hrun).1
  have hv' := vc.preserves_mem_write s s'
    (hor.mode.debugModeEq.symm.trans hfull.unpriv.mode.debugModeEq)
    (hor.mode.privilegeEq.symm.trans hfull.unpriv.mode.privilegeEq)
    hctm_s.1 hctm_s.2.1.toSubset (hctm_s.2.2.1.toOutside R.sandboxPAddr) hv
  refine ⟨fun r v hget => ?_, hor.canonical, hor.privCapCsrs, hor.mode, hram,
          hctm.1, hv', hhost.trans hctm_s.2.2.1.toMemTagsEqOn, hctm.2.2.2⟩
  have hr := hor.regsBounded r v hget
  cases r with
  | nextPCC =>
    rcases hr with hauth | ⟨_, hnpc, hsent⟩
    · exact Or.inl hauth
    · exact Or.inr ⟨hsent, hnpc⟩
  | _ => exact hr

theorem execute_sentryJump_full_or_sentry {R : VmemRegions} (vc : VmemContract R)
    (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract)
    (instr : instruction) (hns : isSentryJumpInstr instr = true)
    (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInvOn R.sandboxPAddr Auth s0 s)
    (hcm : (UnprivCapInv.ctrlTlbMem htag s0).inv s)
    (hv : vc.inv s)
    (hhost : MemTagsEqOn R.hostPAddr s0 s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInvOrSentryOn vc Auth s0 s' := by
  cases instr with
  | Make_instruction_J sub =>
    cases sub with
    | JALR_capmode arg =>
      exact execute_JALR_capmode_full_or_sentry vc Auth s0 htag arg.1 arg.2.1 arg.2.2 s res s' hfull hcm hv hhost hrun
    | _ => exact Bool.noConfusion hns
  | Make_instruction_C sub =>
    cases sub with
    | C_JR_capmode rs1 =>
      exact execute_JALR_capmode_full_or_sentry vc Auth s0 htag _ rs1 zreg s res s' hfull hcm hv hhost hrun
    | C_JALR_capmode rs1 =>
      exact execute_JALR_capmode_full_or_sentry vc Auth s0 htag _ rs1 ra s res s' hfull hcm hv hhost hrun
    | _ => exact Bool.noConfusion hns
  | _ => exact Bool.noConfusion hns

private theorem execute_all_non_priv_non_capmem_no_sentry (SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract) (hplat : PlatformExterns)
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
    | exact Bool.noConfusion hNotPriv
    | exact Bool.noConfusion hns
    | exact Bool.noConfusion hcm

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

/-- Reusable `RegionStoreCtx` builder over any `CoreSandboxInv`. -/
theorem mkRegionStoreCtx {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet} {s0 : State}
    (ctx : SandboxCtx R vc Auth) :
    RegionStoreCtx (CoreSandboxInv Auth vc s0) Auth vc where
  htag := ctx.tagRam
  hplat := ctx.plat
  hP_step _ _ hP hstep := hP.ofVmemCtrlStep hstep
  hP_bdd _ hP := hP.bounded
  memAccess := ctx.memAccess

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

theorem execute_SRET_user_illegal (arg : Unit) (s : State) (res : ExecutionResult) (s' : State)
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

theorem execute_SRET_no_asr_illegal {Auth : AuthoritySet}
    (hno_asr : AuthHasNoASR Auth)
    (arg : Unit) (s : State) (res : ExecutionResult) (s' : State)
    (hb : StateBoundedBy Auth s) (hpcc_tag : PccTagged s)
    (hrun : (execute_SRET arg).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  cases h : (pcc_access_system_regs ()).run s with
  | ok b s1 =>
    obtain ⟨hb', hs1⟩ := pcc_access_system_regs_of_no_asr_sb hb hpcc_tag hno_asr h
    have hfalse : (pcc_access_system_regs ()).run s = .ok false s := by rwa [hb', hs1] at h
    exact execute_SRET_without_asr_illegal s res s' hfalse hrun
  | error e s1 =>
    unfold execute_SRET at hrun
    sail_step hrun => cond, sc, hcond
    have hfirst_eq : StateEq (do
        match (← cur_privilege ()) with
        | .User => Pure.pure true
        | .Supervisor =>
          (Pure.pure (Functions.not (← currentlyEnabled .Ext_S))) <||>
          (do Pure.pure (_get_Mstatus_TSR (← readReg Register.mstatus) == 1#1))
        | .Machine => Pure.pure (Functions.not (← currentlyEnabled .Ext_S))) := by
      refine StateEq.bind stateEq_cur_privilege fun p => ?_
      cases p with
      | User => exact StateEq.pure _
      | Machine => exact StateEq.bind (stateEq_currentlyEnabled .Ext_S) fun _ => StateEq.pure _
      | Supervisor =>
        exact StateEq.bind (stateEq_currentlyEnabled .Ext_S) fun _ =>
          StateEq.orM (StateEq.pure _)
            (StateEq.bind (StateEq.readReg Register.mstatus) fun _ => StateEq.pure _)
    rcases orM_ok_elim hcond with ⟨h1, rfl⟩ | ⟨s0, h1, hasr⟩
    · rw [hfirst_eq s true sc h1] at hrun
      simp only [↓reduceIte, pure_ok_iff] at hrun
      exact ⟨hrun.1.symm, hrun.2.symm⟩
    · rw [hfirst_eq s false s0 h1] at hasr
      sail_step hasr => a, sa, ha
      rw [ext_check_system_priv_eq, h] at ha
      cases ha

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

theorem execute_SFENCE_VMA_user_illegal (rs1 rs2 : regidx) (s : State) (res : ExecutionResult) (s' : State)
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

theorem execute_SFENCE_VMA_supervisor_preserves {R : VmemRegions} (vc : VmemContract R) (htag : TagRamContract)
    (rs1 rs2 : regidx) (s : State) (res : ExecutionResult) (s' : State)
    (hpriv : s.regs.get? Register.true_cur_privilege = some .Supervisor)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hvmem : vc.inv s)
    (hrun : (execute_SFENCE_VMA rs1 rs2).run s = .ok res s') :
    NonCapStep s s' ∧ CtrlRegsEq s s' ∧ vc.inv s' ∧ MemTagsEq s s' := by
  obtain ⟨addr, asid, hinner⟩ := execute_SFENCE_VMA_inner rs1 rs2 s res s' hrun
  have hcur : (cur_privilege ()).run s = .ok .Supervisor s := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
  rw [esm_bind_ok hcur] at hinner
  sail_step hinner => ms, sms, hms
  rw [(readReg_ok_elim hms).2] at hinner
  split at hinner
  · rw [← (pure_ok_iff.mp hinner).2]
    exact ⟨NonCapStep.refl s, CtrlRegsEq.refl s, hvmem, MemTagsEq.refl s⟩
  · sail_step hinner => _, s_fl, hfl
    rw [← (pure_ok_iff.mp hinner).2]
    obtain ⟨hnc, hc, htlb_sub, hmem⟩ :=
      flush_TLB_preserves_ctrl_mem_tlbSubset htag asid addr s s s_fl (TlbSubset.refl s) hfl
    exact ⟨hnc, hc,
      vc.preserves_mem_write s s_fl hnc.2.1.debugModeEq.symm hnc.2.1.privilegeEq.symm hc htlb_sub (hmem.toOutside R.sandboxPAddr) hvmem,
      hmem⟩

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

theorem doCSR_user_preserves {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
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
    have hfull_ok := hchk.nonCap.preserves_fullUnprivOn hfull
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
        have hp2 := pureCtrlRel_default_handle_csr_op_user_non_ylen htag hplat csr hup hyl rs1 rd isImm op isW _ sok res s' hrun
        exact ⟨hp2.nonCap.preserves_fullUnprivOn hfull_ok, hchk.ctrl.trans hp2.ctrl,
               hchk.tlb.trans hp2.tlb, hchk.memTags.trans hp2.memTags,
               fun _ => hp2.nonCap.utidc_eq.trans hchk.nonCap.utidc_eq⟩
      | true =>
        rcases is_ylen_csr_user_cases csr hyl hup with rfl | rfl
        · have hres := (handle_csr_op_ddc_preserves htag hplat s rs1 rd isImm op isW _ sok res s'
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
            have hres := (handle_csr_op_utidc_preserves htag hplat s rs1 rd isImm op true _ sok res s'
              ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags⟩ hrun).1
            exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2, fun hne => by
              rcases hne with h | h
              · exact absurd rfl h
              · cases h⟩

theorem doCSR_supervisor_no_asr_preserves {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hpriv : s.regs.get? Register.true_cur_privilege = some .Supervisor)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hfull : FullUnprivInvOn SandboxPAddr Auth s s)
    (hstidc : ∀ c, s.regs.get? Register.stidc = some c → Auth.holds c)
    (hpcc_tag : PccTagged s)
    (hrun : (doCSR csr rs1 rd op isW isImm).run s = .ok res s') :
    FullUnprivInvOn SandboxPAddr Auth s s' ∧
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEq s s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  have hcur : (cur_privilege ()).run s = .ok .Supervisor s := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
  cases hreq : csrRequiresAsr csr isW with
  | true =>
    have hs' := doCSR_requires_asr_eq hno_asr csr rs1 rd op isW isImm hreq s res s' hfull.unpriv.bounded hpcc_tag hrun
    rw [hs']
    exact ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩
  | false =>
    cases hz : isZstidCsrAddr csr with
    | true =>
      have hisW : isW = false := by simpa [csrRequiresAsr, hz] using hreq
      subst hisW
      have hcases : csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12 := by
        unfold isZstidCsrAddr at hz
        simp only [Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      unfold doCSR at hrun
      rw [esm_bind_ok hcur] at hrun
      sail_step hrun => ok, sok, hok
      let htidc_ro : ∀ (addr : BitVec 12) (hro : is_ylen_csr addr = true ∧ addr ≠ 0x37F#12),
          (∀ (w : Capability) (sa : State) (c : Capability) (sa' : State),
            FullUnprivInvOn SandboxPAddr Auth s sa ∧ (UnprivCapInv.ctrlTlbMem htag s).inv sa →
            (read_ylen_csr addr w).run sa = .ok c sa' →
            (FullUnprivInvOn SandboxPAddr Auth s sa' ∧ (UnprivCapInv.ctrlTlbMem htag s).inv sa') ∧
              Auth.holds c ∧ CapCanonical c) →
          ∀ (ok isR : Bool) (sok : State),
            (check_CSR addr .Supervisor false).run s = .ok ok sok →
            (if Functions.not ok then Pure.pure (Illegal_Instruction ())
             else handle_csr_op addr rs1 rd isImm op false isR).run sok = .ok res s' →
            FullUnprivInvOn SandboxPAddr Auth s s' ∧
            CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEq s s' ∧
            s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
        intro addr hro hread ok isR sok hok htail
        have hchk : PureCtrlStep s sok :=
          (by pure_ctrl_auto : PureCtrlRel (check_CSR addr .Supervisor false)) s ok sok hok
        have hfull_ok := hchk.nonCap.preserves_fullUnprivOn hfull
        cases ok with
        | false =>
          simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at htail
          exact htail.2 ▸ ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags, hchk.nonCap.utidc_eq⟩
        | true =>
          simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htail
          exact (handle_csr_op_readonly_tidc_preserves htag s addr hro.1 hread rs1 rd isImm op isR sok res s'
            ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags, hchk.nonCap.utidc_eq⟩ htail).1
      rcases hcases with rfl | rfl | rfl
      · obtain ⟨rfl, hsok⟩ := check_CSR_priv_block (csr := 0x37F#12) (p := .Supervisor) (by decide) hok
        rw [hsok] at hrun
        simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
        exact hrun.2 ▸ ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩
      · refine htidc_ro 0x17F#12 (by decide) ?_ ok _ sok hok hrun
        intro _ sa c sa' hfa hra
        unfold read_ylen_csr at hra
        obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
        have hget_s : s.regs.get? Register.stidc = some c :=
          (hfa.1.unpriv.privCapCsrs .stidc rfl).symm.trans hget
        exact ⟨hfa, hstidc c hget_s, hfa.1.unpriv.canonical .stidc c hget⟩
      · refine htidc_ro 0x07F#12 (by decide) ?_ ok _ sok hok hrun
        intro _ sa c sa' hfa hra
        unfold read_ylen_csr at hra
        obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
        exact ⟨hfa, hfa.1.unpriv.bounded .utidc c hget, hfa.1.unpriv.canonical .utidc c hget⟩
    | false =>
      have hup : check_CSR_priv csr .User = true := by simpa [csrRequiresAsr, hz] using hreq
      unfold doCSR at hrun
      rw [esm_bind_ok hcur] at hrun
      sail_step hrun => ok, sok, hok
      have hchk : PureCtrlStep s sok := (by pure_ctrl_auto : PureCtrlRel (check_CSR csr .Supervisor isW)) s ok sok hok
      have hfull_ok := hchk.nonCap.preserves_fullUnprivOn hfull
      cases ok with
      | false =>
        simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
        exact hrun.2 ▸ ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags, hchk.nonCap.utidc_eq⟩
      | true =>
        simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
        cases hyl : is_ylen_csr csr with
        | false =>
          unfold handle_csr_op at hrun
          simp only [hyl, Bool.false_eq_true, ↓reduceIte] at hrun
          have hp2 := pureCtrlRel_default_handle_csr_op_user_non_ylen htag hplat csr hup hyl rs1 rd isImm op isW _ sok res s' hrun
          exact ⟨hp2.nonCap.preserves_fullUnprivOn hfull_ok, hchk.ctrl.trans hp2.ctrl,
                 hchk.tlb.trans hp2.tlb, hchk.memTags.trans hp2.memTags,
                 hp2.nonCap.utidc_eq.trans hchk.nonCap.utidc_eq⟩
        | true =>
          rcases is_ylen_csr_user_cases csr hyl hup with rfl | rfl
          · exact (handle_csr_op_ddc_preserves htag hplat s rs1 rd isImm op isW _ sok res s'
              ⟨hfull_ok, hchk.ctrl, hchk.tlb, hchk.memTags, hchk.nonCap.utidc_eq⟩ hrun).1
          · simp [isZstidCsrAddr] at hz

/-- Relational characterization of a succeeding `tick_pc ()` step. -/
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

theorem coreSandboxInv_tick_pc {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (htag : TagRamContract) {s0 s s' : State} {u : Unit}
    (hinv : CoreSandboxInv Auth vc s0 s)
    (hrun : (tick_pc ()).run s = .ok u s') :
    CoreSandboxInv Auth vc s0 s' := by
  have hfull := ((UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s htag).tick_pc
    (fun pc => fullUnprivInvOn_writeReg R.sandboxPAddr Auth s htag Register.PC (by decide) pc trivial trivial)
    (fun {pcc} hpcc huns => fullUnprivInvOn_writeReg R.sandboxPAddr Auth s htag Register.PCC (by decide) pcc ⟨hpcc.1, huns⟩ hpcc.2)
    s u s' hinv.toFullUnprivSelf hrun).1
  have hcm := (tick_pc_ctrlTlbMem htag s s u s' ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩ hrun).1
  have hv' := vc.preserves_mem_write s s'
    hfull.unpriv.mode.debugModeEq.symm
    hfull.unpriv.mode.privilegeEq.symm
    hcm.1 hcm.2.1.toSubset (hcm.2.2.1.toOutside R.sandboxPAddr) hinv.vmem
  exact hinv.ofStep hfull hcm.1 hv' hcm.2.2.1.toMemTagsEqOn

/-- `tick_pc ()` maps `FullUnprivInvOrSentryOn` to `SentryEntryStateOn`. -/
theorem tick_pc_or_sentry {R : VmemRegions} (vc : VmemContract R)
    (Auth : AuthoritySet) (s0 : State) (htag : TagRamContract)
    (s : State) (u : Unit) (s' : State)
    (h : FullUnprivInvOrSentryOn vc Auth s0 s)
    (hrun : (tick_pc ()).run s = .ok u s') :
    SentryEntryStateOn vc Auth s0 s' := by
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
  have hctrl_s : CtrlRegsEq s { s with regs := (s.regs.insert Register.PCC pcc').insert Register.PC npc } :=
    ⟨fun r hr => by
      have hne1 : (Register.PC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
      have hne2 : (Register.PCC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
      simp [Std.ExtDHashMap.get?_insert, hne1, hne2],
     by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩
  have htlb_s : TlbSubset s { s with regs := (s.regs.insert Register.PCC pcc').insert Register.PC npc } :=
    (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]).toSubset
  have hmem_s : MemTagsEq s { s with regs := (s.regs.insert Register.PCC pcc').insert Register.PC npc } :=
    ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩
  have hv' := vc.preserves_mem_write s _
    (by simp [Std.ExtDHashMap.get?_insert])
    (by simp [Std.ExtDHashMap.get?_insert])
    hctrl_s htlb_s (hmem_s.toOutside R.sandboxPAddr) h.vmem
  refine ⟨fun r v hget => ?_, fun v hv => ?_, hcan', fun r hpriv => ?_, ⟨?_, ?_, ?_⟩,
    ramCapsPredOn_of_regs_update htag s _ h.ram,
    h.ctrl.trans hctrl_s, hv', h.hostMem.trans hmem_s.toMemTagsEqOn,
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

/-! ### 4. `fetch` & Non-Sentry `execute` Preservation -/

/-- `fetch ()` preserves `CoreSandboxInv`. -/
theorem fetch_preserves_coreSandboxInv {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet}
    (ctx : SandboxCtx R vc Auth) {s0 s s' : State} {f : FetchResult}
    (hinv : CoreSandboxInv Auth vc s0 s)
    (hrun : (fetch ()).run s = .ok f s') :
    CoreSandboxInv Auth vc s0 s' :=
  hinv.ofVmemCtrlStep (vmemCtrlRel_fetch vc ctx.tagRam ctx.plat s f s' hrun hinv.vmem)

/-- `fetch ()` preserves `UserSandboxInv`. -/
theorem fetch_preserves_userSandboxInv {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet}
    (ctx : SandboxCtx R vc Auth) {s0 s s' : State} {f : FetchResult}
    (hinv : UserSandboxInv Auth vc s0 s)
    (hrun : (fetch ()).run s = .ok f s') :
    UserSandboxInv Auth vc s0 s' :=
  hinv.ofVmemCtrlStep (vmemCtrlRel_fetch vc ctx.tagRam ctx.plat s f s' hrun hinv.core.vmem)

/-- `fetch ()` preserves `SupervisorSandboxInv`. -/
theorem fetch_preserves_supervisorSandboxInv {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet}
    (ctx : SandboxCtx R vc Auth) {s0 s s' : State} {f : FetchResult}
    (hinv : SupervisorSandboxInv Auth vc s0 s)
    (hrun : (fetch ()).run s = .ok f s') :
    SupervisorSandboxInv Auth vc s0 s' :=
  hinv.ofVmemCtrlStep (vmemCtrlRel_fetch vc ctx.tagRam ctx.plat s f s' hrun hinv.core.vmem)

/-- Shared non-privileged, non-TLB-flush, non-sentry-jump `execute` preservation proof
    covering all 377 unprivileged instructions under `CoreSandboxInv`. -/
theorem execute_unpriv_non_sentry_preserves
    {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet) (s0 : State)
    (ctx : SandboxCtx R vc Auth)
    (instr : instruction)
    (hNotPriv : isPrivInstr instr = false)
    (hnf : isTlbFlushInstr instr = false)
    (hns : isSentryJumpInstr instr = false)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : CoreSandboxInv Auth vc s0 s)
    (hrun : (execute instr).run s = .ok res s') :
    CapStepPres vc Auth s s' := by
  have hfull := hinv.toFullUnprivSelf
  cases hcap : isCheriUnprivInstr instr with
  | false =>
    have hr := execute_all_non_priv_non_cap_non_sfence_regionCtrlRel (mkRegionStoreCtx ctx) instr hNotPriv hnf hcap s res s' hinv hinv.vmem hrun
    exact ⟨hr.nonCap.preserves_fullUnprivOn hfull, hr.ctrl, hr.vmem, hr.hostMem, hr.nonCap.utidc_eq⟩
  | true =>
    cases hcm : isCapMemInstr instr with
    | false =>
      have hf := (execute_all_non_priv_non_capmem_no_sentry R.sandboxPAddr Auth s ctx.tagRam ctx.plat instr hNotPriv hns hcm s res s' hfull hrun).1
      have hc := (execute_cheri_caponly_ctrlTlbMem ctx.tagRam s instr hcap hcm hns s res s'
        ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩ hrun).1
      have hv' := vc.preserves_mem_write s s'
        hf.unpriv.mode.debugModeEq.symm
        hf.unpriv.mode.privilegeEq.symm
        hc.1 hc.2.1.toSubset (hc.2.2.1.toOutside R.sandboxPAddr) hinv.vmem
      exact ⟨hf, hc.1, hv', hc.2.2.1.toMemTagsEqOn, hc.2.2.2⟩
    | true =>
      cases instr with
      | Make_instruction_L sub =>
        cases sub with
        | LoadCapImm arg => exact execute_LoadCapImm_preserves vc Auth ctx arg.1 arg.2.1 arg.2.2 s res s' hfull hinv.vmem hrun
        | LoadResCap arg => exact execute_LoadResCap_preserves vc Auth ctx arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 s res s' hfull hinv.vmem hrun
        | _ => simp [isCapMemInstr] at hcm
      | Make_instruction_S sub =>
        cases sub with
        | StoreCapImm arg => exact execute_StoreCapImm_preserves vc Auth ctx arg.1 arg.2.1 arg.2.2 s res s' hfull hinv.vmem hrun
        | StoreCondCap arg => exact execute_StoreCondCap_preserves vc Auth ctx arg.1 arg.2.1 arg.2.2.1 arg.2.2.2.1 arg.2.2.2.2 s res s' hfull hinv.vmem hrun
        | _ => simp [isCapMemInstr] at hcm
      | Make_instruction_A sub =>
        cases sub with
        | AMOSwapCap arg => exact execute_AMOSwapCap_preserves vc Auth ctx arg.1 arg.2.1 arg.2.2.1 arg.2.2.2.1 arg.2.2.2.2 s res s' hfull hinv.vmem hrun
        | _ => simp [isCapMemInstr] at hcm
      | Make_instruction_C sub =>
        cases sub with
        | C_LYSP arg =>
          unfold execute execute_C_LYSP at hrun
          exact execute_LoadCapImm_preserves vc Auth ctx arg.1 _ _ s res s' hfull hinv.vmem hrun
        | C_LY arg =>
          unfold execute execute_C_LY at hrun
          exact execute_LoadCapImm_preserves vc Auth ctx _ _ _ s res s' hfull hinv.vmem hrun
        | C_SYSP arg =>
          unfold execute execute_C_SYSP at hrun
          exact execute_StoreCapImm_preserves vc Auth ctx arg.1 _ _ s res s' hfull hinv.vmem hrun
        | C_SY arg =>
          unfold execute execute_C_SY at hrun
          exact execute_StoreCapImm_preserves vc Auth ctx _ _ _ s res s' hfull hinv.vmem hrun
        | _ => simp [isCapMemInstr] at hcm
      | _ => simp [isCapMemInstr] at hcm

/-- All 383 non-sentry-jump instructions in U-mode preserve `UserSandboxInv`. -/
theorem execute_user_non_sentry_preserves
    {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet) (s0 : State)
    (ctx : SandboxCtx R vc Auth)
    (instr : instruction) (hns : isSentryJumpInstr instr = false)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : UserSandboxInv Auth vc s0 s)
    (hrun : (execute instr).run s = .ok res s') :
    UserSandboxInv Auth vc s0 s' := by
  have hfull := hinv.core.toFullUnprivSelf
  cases hNotPriv : isPrivInstr instr with
  | true =>
    cases instr with
    | Make_instruction_M sub =>
      cases sub with
      | MRET arg =>
        have hs' := (execute_MRET_non_machine_illegal .User (by decide) arg s res s' hinv.privUser hinv.core.noDebug hrun).2
        exact hs' ▸ hinv
      | _ => simp [isPrivInstr] at hNotPriv
    | Make_instruction_S sub =>
      cases sub with
      | SRET arg =>
        have hs' := (execute_SRET_user_illegal arg s res s' hinv.privUser hinv.core.noDebug hrun).2
        exact hs' ▸ hinv
      | _ => simp [isPrivInstr] at hNotPriv
    | Make_instruction_C sub =>
      cases sub with
      | CSRReg arg =>
        obtain ⟨hf, hc, ht, hm, _⟩ := doCSR_user_preserves ctx.tagRam ctx.plat arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false s res s'
          hinv.privUser hinv.core.noDebug hfull hrun
        have hv' := vc.preserves_mem_write s s'
          hf.unpriv.mode.debugModeEq.symm
          hf.unpriv.mode.privilegeEq.symm hc ht.toSubset (hm.toOutside R.sandboxPAddr) hinv.core.vmem
        exact hinv.ofStep hf hc hv' hm.toMemTagsEqOn
      | CSRImm arg =>
        obtain ⟨hf, hc, ht, hm, _⟩ := doCSR_user_preserves ctx.tagRam ctx.plat arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true s res s'
          hinv.privUser hinv.core.noDebug hfull hrun
        have hv' := vc.preserves_mem_write s s'
          hf.unpriv.mode.debugModeEq.symm
          hf.unpriv.mode.privilegeEq.symm hc ht.toSubset (hm.toOutside R.sandboxPAddr) hinv.core.vmem
        exact hinv.ofStep hf hc hv' hm.toMemTagsEqOn
      | _ => simp [isPrivInstr] at hNotPriv
    | _ => rename_i sub; cases sub <;> simp [isPrivInstr] at hNotPriv
  | false =>
    cases hnf : isTlbFlushInstr instr with
    | true =>
      cases instr with
      | Make_instruction_S sub =>
        cases sub with
        | SFENCE_VMA arg =>
          exact (execute_SFENCE_VMA_user_illegal arg.1 arg.2 s res s' hinv.privUser hinv.core.noDebug hrun).2 ▸ hinv
        | SINVAL_VMA arg =>
          exact (execute_SFENCE_VMA_user_illegal arg.1 arg.2 s res s' hinv.privUser hinv.core.noDebug hrun).2 ▸ hinv
        | _ => simp [isTlbFlushInstr] at hnf
      | _ => rename_i sub; cases sub <;> simp [isTlbFlushInstr] at hnf
    | false =>
      have hp := execute_unpriv_non_sentry_preserves vc Auth s0 ctx instr hNotPriv hnf hns s res s' hinv.core hrun
      exact hinv.ofStep hp.unpriv hp.ctrl hp.vmem hp.hostMem

/-- All 383 non-sentry-jump instructions in S-mode without `ASR` preserve
    `SupervisorSandboxInv`. -/
theorem execute_supervisor_non_sentry_preserves
    {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet) (s0 : State)
    (ctx : SandboxCtx R vc Auth)
    (hno_asr : AuthHasNoASR Auth)
    (hstidc : ∀ c, s0.regs.get? Register.stidc = some c → Auth.holds c)
    (instr : instruction) (hns : isSentryJumpInstr instr = false)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : SupervisorSandboxInv Auth vc s0 s)
    (hpcc_tag : PccTagged s)
    (hrun : (execute instr).run s = .ok res s') :
    SupervisorSandboxInv Auth vc s0 s' := by
  have hfull := hinv.core.toFullUnprivSelf
  have hstidc_s : ∀ c, s.regs.get? Register.stidc = some c → Auth.holds c := fun c hc =>
    hstidc c ((hinv.core.privCsrs .stidc rfl).symm.trans hc)
  cases hNotPriv : isPrivInstr instr with
  | true =>
    cases instr with
    | Make_instruction_M sub =>
      cases sub with
      | MRET arg =>
        exact (execute_MRET_non_machine_illegal .Supervisor (by decide) arg s res s' hinv.privSup hinv.core.noDebug hrun).2 ▸ hinv
      | _ => simp [isPrivInstr] at hNotPriv
    | Make_instruction_S sub =>
      cases sub with
      | SRET arg =>
        exact (execute_SRET_no_asr_illegal hno_asr arg s res s' hinv.core.bounded hpcc_tag hrun).2 ▸ hinv
      | _ => simp [isPrivInstr] at hNotPriv
    | Make_instruction_C sub =>
      cases sub with
      | CSRReg arg =>
        obtain ⟨hf, hc, ht, hm, hut⟩ := doCSR_supervisor_no_asr_preserves ctx.tagRam ctx.plat hno_asr
          arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false s res s'
          hinv.privSup hinv.core.noDebug hfull hstidc_s hpcc_tag hrun
        have hv' := vc.preserves_mem_write s s'
          hf.unpriv.mode.debugModeEq.symm
          hf.unpriv.mode.privilegeEq.symm hc ht.toSubset (hm.toOutside R.sandboxPAddr) hinv.core.vmem
        exact hinv.ofStep hf hc hv' hm.toMemTagsEqOn hut
      | CSRImm arg =>
        obtain ⟨hf, hc, ht, hm, hut⟩ := doCSR_supervisor_no_asr_preserves ctx.tagRam ctx.plat hno_asr
          arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true s res s'
          hinv.privSup hinv.core.noDebug hfull hstidc_s hpcc_tag hrun
        have hv' := vc.preserves_mem_write s s'
          hf.unpriv.mode.debugModeEq.symm
          hf.unpriv.mode.privilegeEq.symm hc ht.toSubset (hm.toOutside R.sandboxPAddr) hinv.core.vmem
        exact hinv.ofStep hf hc hv' hm.toMemTagsEqOn hut
      | _ => simp [isPrivInstr] at hNotPriv
    | _ => rename_i sub; cases sub <;> simp [isPrivInstr] at hNotPriv
  | false =>
    cases hnf : isTlbFlushInstr instr with
    | true =>
      cases instr with
      | Make_instruction_S sub =>
        cases sub with
        | SFENCE_VMA arg =>
          obtain ⟨hnc, hc, hv', hm⟩ := execute_SFENCE_VMA_supervisor_preserves vc ctx.tagRam arg.1 arg.2 s res s'
            hinv.privSup hinv.core.noDebug hinv.core.vmem hrun
          exact hinv.ofVmemCtrlStep ⟨hnc, hc, hv', hm.toMemTagsEqOn⟩
        | SINVAL_VMA arg =>
          obtain ⟨hnc, hc, hv', hm⟩ := execute_SFENCE_VMA_supervisor_preserves vc ctx.tagRam arg.1 arg.2 s res s'
            hinv.privSup hinv.core.noDebug hinv.core.vmem hrun
          exact hinv.ofVmemCtrlStep ⟨hnc, hc, hv', hm.toMemTagsEqOn⟩
        | _ => simp [isTlbFlushInstr] at hnf
      | _ => rename_i sub; cases sub <;> simp [isTlbFlushInstr] at hnf
    | false =>
      have hp := execute_unpriv_non_sentry_preserves vc Auth s0 ctx instr hNotPriv hnf hns s res s' hinv.core hrun
      exact hinv.ofStep hp.unpriv hp.ctrl hp.vmem hp.hostMem hp.utidcEq

/-! ### 5. `execute` + `fetch` Sandbox Traces & Local-Capability Non-Leakage -/

/-- Contract for trusted sentry callees returning to the U-mode sandbox. -/
def UserSentryCalleeContract {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (calleeRel : State → State → Prop) : Prop :=
  ∀ s0 s_pre s_ent s_post,
    UserSandboxInv Auth vc s0 s_pre →
    SentryEntryStateOn vc Auth s_pre s_ent →
    calleeRel s_ent s_post →
    UserSandboxInv Auth vc s0 s_post

/-- Contract for the trusted trap handler returning to the U-mode sandbox. -/
def UserTrapHandlerContract {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (trapRel : State → State → Prop) : Prop :=
  ∀ s0 s_pre s_trap s_post,
    UserSandboxInv Auth vc s0 s_pre →
    TrapEntryStateOn vc Auth s_pre s_trap →
    trapRel s_trap s_post →
    UserSandboxInv Auth vc s0 s_post

/-- Single step of a U-mode sandbox trace at the `fetch` + `execute` + `tick_pc` level. -/
inductive UserSandboxStep {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (calleeRel trapRel : State → State → Prop) : State → State → Prop
  | fetch {s s' : State} {f : FetchResult}
      (h : (fetch ()).run s = .ok f s') :
      UserSandboxStep vc Auth ctx calleeRel trapRel s s'
  | exec {s s1 s' : State} {instr : instruction} {res : ExecutionResult}
      (hns : isSentryJumpInstr instr = false)
      (hex : (execute instr).run s = .ok res s1)
      (htick : (tick_pc ()).run s1 = .ok () s') :
      UserSandboxStep vc Auth ctx calleeRel trapRel s s'
  | sentry_call {s s1 s2 s' : State} {instr : instruction} {res : ExecutionResult}
      (hsen : isSentryJumpInstr instr = true)
      (hex : (execute instr).run s = .ok res s1)
      (htick : (tick_pc ()).run s1 = .ok () s2)
      (hcal : calleeRel s2 s') :
      UserSandboxStep vc Auth ctx calleeRel trapRel s s'
  | trap_call {s s' : State}
      (htrap : trapRel s s') :
      UserSandboxStep vc Auth ctx calleeRel trapRel s s'

/-- Finite sequence of `UserSandboxStep` transitions. -/
inductive UserSandboxTrace {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (calleeRel trapRel : State → State → Prop) : State → State → Prop
  | refl (s : State) : UserSandboxTrace vc Auth ctx calleeRel trapRel s s
  | step {s1 s2 s3 : State}
      (h : UserSandboxStep vc Auth ctx calleeRel trapRel s1 s2)
      (hr : UserSandboxTrace vc Auth ctx calleeRel trapRel s2 s3) :
      UserSandboxTrace vc Auth ctx calleeRel trapRel s1 s3

/-- Single-step U-mode sandbox isolation: every `fetch`, non-sentry `execute`+`tick_pc`,
    sentry call, and trap call preserves `UserSandboxInv Auth vc s0`. -/
theorem user_sandbox_step_isolation {R : VmemRegions} {vc : VmemContract R}
    {Auth : AuthoritySet} {ctx : SandboxCtx R vc Auth}
    {calleeRel trapRel : State → State → Prop}
    (hcallee : UserSentryCalleeContract vc Auth calleeRel)
    (htrap : UserTrapHandlerContract vc Auth trapRel)
    {s0 s s' : State}
    (hinv : UserSandboxInv Auth vc s0 s)
    (hstep : UserSandboxStep vc Auth ctx calleeRel trapRel s s') :
    UserSandboxInv Auth vc s0 s' := by
  cases hstep with
  | fetch h => exact fetch_preserves_userSandboxInv ctx hinv h
  | exec hns hex htick =>
    have h1 := execute_user_non_sentry_preserves vc Auth s0 ctx _ hns _ _ _ hinv hex
    exact ⟨coreSandboxInv_tick_pc ctx.tagRam h1.core htick,
      (by
        obtain ⟨_, _, _, _, _, _, hs'⟩ := tick_pc_ok_elim htick
        rw [hs']
        simp [Std.ExtDHashMap.get?_insert, h1.privUser])⟩
  | sentry_call hsen hex htick hcal =>
    have h1 := execute_sentryJump_full_or_sentry vc Auth s ctx.tagRam _ hsen s _ _
      hinv.core.toFullUnprivSelf ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩
      hinv.core.vmem (MemTagsEqOn.refl R.hostPAddr s) hex
    have hent := tick_pc_or_sentry vc Auth s ctx.tagRam _ () _ h1 htick
    exact hcallee s0 s _ _ hinv hent hcal
  | trap_call htr =>
    exact htrap s0 s s _ hinv (TrapEntryStateOn.ofCore (by
      exact ⟨hinv.core.bounded, hinv.core.canonical, fun _ _ => rfl, hinv.core.ram,
        hinv.core.noDebug, hinv.core.noDebug, rfl, CtrlRegsEq.refl s, hinv.core.vmem,
        MemTagsEqOn.refl R.hostPAddr s⟩) rfl) htr

/-- Multi-step U-mode sandbox isolation across arbitrary `UserSandboxTrace`s. -/
theorem user_sandbox_isolation_trace {R : VmemRegions} {vc : VmemContract R}
    {Auth : AuthoritySet} {ctx : SandboxCtx R vc Auth}
    {calleeRel trapRel : State → State → Prop}
    (hcallee : UserSentryCalleeContract vc Auth calleeRel)
    (htrap : UserTrapHandlerContract vc Auth trapRel)
    {s0 s s' : State}
    (hinv : UserSandboxInv Auth vc s0 s)
    (htr : UserSandboxTrace vc Auth ctx calleeRel trapRel s s') :
    UserSandboxInv Auth vc s0 s' := by
  induction htr with
  | refl _ => exact hinv
  | step h _ ih => exact ih (user_sandbox_step_isolation hcallee htrap hinv h)

/-- Bare-mode (`satp.MODE = 0`) specialization of `user_sandbox_isolation_trace`. -/
theorem user_sandbox_bare_trace {P : BitVec 64 → Prop} {Auth : AuthoritySet}
    (ctx : SandboxCtx ⟨P, P, fun a => ¬ P a⟩ (VmemContract.ofBare P) Auth)
    {calleeRel trapRel : State → State → Prop}
    (hcallee : UserSentryCalleeContract (VmemContract.ofBare P) Auth calleeRel)
    (htrap : UserTrapHandlerContract (VmemContract.ofBare P) Auth trapRel)
    {s0 s s' : State}
    (hinv : UserSandboxInv Auth (VmemContract.ofBare P) s0 s)
    (htr : UserSandboxTrace (VmemContract.ofBare P) Auth ctx calleeRel trapRel s s') :
    UserSandboxInv Auth (VmemContract.ofBare P) s0 s' :=
  user_sandbox_isolation_trace hcallee htrap hinv htr

/-- Local-capability (`G`/`SL`) non-leakage across a `UserSandboxTrace`:
    if every sentry callee and trap handler preserves `RamGlobalOn SharedPAddr`, then no
    local capability can ever be written into `SharedPAddr`. -/
theorem user_sandbox_local_non_leakage {R : VmemRegions} {vc : VmemContract R}
    {SharedVAddr SharedPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    {ctx : SandboxCtx R vc Auth}
    (sctx : SharedSandboxCtx R vc SharedVAddr SharedPAddr Auth)
    {calleeRel trapRel : State → State → Prop}
    (hcallee : UserSentryCalleeContract vc Auth calleeRel)
    (htrap : UserTrapHandlerContract vc Auth trapRel)
    (hcallee_glob : ∀ s s', calleeRel s s' → RamGlobalOn SharedPAddr s → RamGlobalOn SharedPAddr s')
    (htrap_glob : ∀ s s', trapRel s s' → RamGlobalOn SharedPAddr s → RamGlobalOn SharedPAddr s')
    {s0 s s' : State}
    (hinv : UserSandboxInv Auth vc s0 s)
    (hglob : RamGlobalOn SharedPAddr s)
    (htr : UserSandboxTrace vc Auth ctx calleeRel trapRel s s') :
    UserSandboxInv Auth vc s0 s' ∧ RamGlobalOn SharedPAddr s' := by
  induction htr with
  | refl _ => exact ⟨hinv, hglob⟩
  | @step s1 s2 s3 h _ ih =>
    have hinv' := user_sandbox_step_isolation hcallee htrap hinv h
    have htrans : SharedAddrTranslation vc.inv SharedVAddr SharedPAddr := by
      intro vaddr ac sa sb pa pbmt ep hv hr hpa
      cases vaddr with | Virtaddr va =>
      cases pa with | Physaddr p =>
      exact sctx.sharedVmem.translate_reverse va ac p pbmt ep sa sb hv hr hpa
    have huniv : UnprivInv Auth s1 s1 := ⟨hinv.core.bounded, hinv.core.canonical, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩⟩
    have hglob' : RamGlobalOn SharedPAddr s2 := by
      cases h with
      | fetch hf =>
        exact (vmemCtrlRel_fetch vc sctx.tagRam sctx.plat s1 _ s2 hf hinv.core.vmem).nonCap.preserves_ramCapsPredOn hglob
      | exec _ hex htick =>
        have hg1 := execute_all_preserves_ramGlobalOn Auth s1 vc.inv SharedVAddr SharedPAddr
          sctx.tagRam sctx.plat sctx.noSL htrans _ s1 _ _ huniv hinv.core.vmem hglob hex
        exact (tick_pc_preserves_ramGlobalOn SharedPAddr sctx.tagRam _ () _ hg1 htick).1
      | sentry_call _ hex htick hcal =>
        have hg1 := execute_all_preserves_ramGlobalOn Auth s1 vc.inv SharedVAddr SharedPAddr
          sctx.tagRam sctx.plat sctx.noSL htrans _ s1 _ _ huniv hinv.core.vmem hglob hex
        have hg2 := (tick_pc_preserves_ramGlobalOn SharedPAddr sctx.tagRam _ () _ hg1 htick).1
        exact hcallee_glob _ _ hcal hg2
      | trap_call htr => exact htrap_glob _ _ htr hglob
    exact ih hinv' hglob'

/-- Contract for trusted sentry callees returning to the S-mode sandbox. -/
def SupervisorSentryCalleeContract {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (calleeRel : State → State → Prop) : Prop :=
  ∀ s0 s_pre s_ent s_post,
    SupervisorSandboxInv Auth vc s0 s_pre →
    SentryEntryStateOn vc Auth s_pre s_ent →
    calleeRel s_ent s_post →
    SupervisorSandboxInv Auth vc s0 s_post

/-- Contract for the trusted trap handler returning to the S-mode sandbox. -/
def SupervisorTrapHandlerContract {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (trapRel : State → State → Prop) : Prop :=
  ∀ s0 s_pre s_trap s_post,
    SupervisorSandboxInv Auth vc s0 s_pre →
    TrapEntryStateOn vc Auth s_pre s_trap →
    trapRel s_trap s_post →
    SupervisorSandboxInv Auth vc s0 s_post

/-- Single step of an S-mode (no-`ASR`) sandbox trace at the `fetch` + `execute` + `tick_pc` level. -/
inductive SupervisorSandboxStep {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (calleeRel trapRel : State → State → Prop) : State → State → Prop
  | fetch {s s' : State} {f : FetchResult}
      (h : (fetch ()).run s = .ok f s') :
      SupervisorSandboxStep vc Auth ctx calleeRel trapRel s s'
  | exec {s s1 s' : State} {instr : instruction} {res : ExecutionResult}
      (hns : isSentryJumpInstr instr = false)
      (hpcc : PccTagged s)
      (hex : (execute instr).run s = .ok res s1)
      (htick : (tick_pc ()).run s1 = .ok () s') :
      SupervisorSandboxStep vc Auth ctx calleeRel trapRel s s'
  | sentry_call {s s1 s2 s' : State} {instr : instruction} {res : ExecutionResult}
      (hsen : isSentryJumpInstr instr = true)
      (hex : (execute instr).run s = .ok res s1)
      (htick : (tick_pc ()).run s1 = .ok () s2)
      (hcal : calleeRel s2 s') :
      SupervisorSandboxStep vc Auth ctx calleeRel trapRel s s'
  | trap_call {s s' : State}
      (htrap : trapRel s s') :
      SupervisorSandboxStep vc Auth ctx calleeRel trapRel s s'

/-- Finite sequence of `SupervisorSandboxStep` transitions. -/
inductive SupervisorSandboxTrace {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet)
    (ctx : SandboxCtx R vc Auth)
    (calleeRel trapRel : State → State → Prop) : State → State → Prop
  | refl (s : State) : SupervisorSandboxTrace vc Auth ctx calleeRel trapRel s s
  | step {s1 s2 s3 : State}
      (h : SupervisorSandboxStep vc Auth ctx calleeRel trapRel s1 s2)
      (hr : SupervisorSandboxTrace vc Auth ctx calleeRel trapRel s2 s3) :
      SupervisorSandboxTrace vc Auth ctx calleeRel trapRel s1 s3

/-- Single-step S-mode (no-`ASR`) sandbox isolation. -/
theorem supervisor_sandbox_step_isolation {R : VmemRegions} {vc : VmemContract R}
    {Auth : AuthoritySet} {ctx : SandboxCtx R vc Auth}
    (hno_asr : AuthHasNoASR Auth)
    {s0 : State}
    (hstidc : ∀ c, s0.regs.get? Register.stidc = some c → Auth.holds c)
    {calleeRel trapRel : State → State → Prop}
    (hcallee : SupervisorSentryCalleeContract vc Auth calleeRel)
    (htrap : SupervisorTrapHandlerContract vc Auth trapRel)
    {s s' : State}
    (hinv : SupervisorSandboxInv Auth vc s0 s)
    (hstep : SupervisorSandboxStep vc Auth ctx calleeRel trapRel s s') :
    SupervisorSandboxInv Auth vc s0 s' := by
  cases hstep with
  | fetch h => exact fetch_preserves_supervisorSandboxInv ctx hinv h
  | exec hns hpcc hex htick =>
    have h1 := execute_supervisor_non_sentry_preserves vc Auth s0 ctx hno_asr hstidc _ hns _ _ _ hinv hpcc hex
    obtain ⟨_, _, _, _, _, _, hs'⟩ := tick_pc_ok_elim htick
    refine ⟨coreSandboxInv_tick_pc ctx.tagRam h1.core htick, ?_, ?_⟩
    · rw [hs']; simp [Std.ExtDHashMap.get?_insert, h1.privSup]
    · rw [hs']; simp [Std.ExtDHashMap.get?_insert, h1.utidcEq]
  | sentry_call hsen hex htick hcal =>
    have h1 := execute_sentryJump_full_or_sentry vc Auth s ctx.tagRam _ hsen s _ _
      hinv.core.toFullUnprivSelf ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩
      hinv.core.vmem (MemTagsEqOn.refl R.hostPAddr s) hex
    have hent := tick_pc_or_sentry vc Auth s ctx.tagRam _ () _ h1 htick
    exact hcallee s0 s _ _ hinv hent hcal
  | trap_call htr =>
    exact htrap s0 s s _ hinv (TrapEntryStateOn.ofCore
      ⟨hinv.core.bounded, hinv.core.canonical, fun _ _ => rfl, hinv.core.ram,
       hinv.core.noDebug, hinv.core.noDebug, rfl, CtrlRegsEq.refl s, hinv.core.vmem,
       MemTagsEqOn.refl R.hostPAddr s⟩ rfl) htr

/-- Multi-step S-mode (no-`ASR`) sandbox isolation across arbitrary `SupervisorSandboxTrace`s. -/
theorem supervisor_sandbox_isolation_trace {R : VmemRegions} {vc : VmemContract R}
    {Auth : AuthoritySet} {ctx : SandboxCtx R vc Auth}
    (hno_asr : AuthHasNoASR Auth)
    {s0 : State}
    (hstidc : ∀ c, s0.regs.get? Register.stidc = some c → Auth.holds c)
    {calleeRel trapRel : State → State → Prop}
    (hcallee : SupervisorSentryCalleeContract vc Auth calleeRel)
    (htrap : SupervisorTrapHandlerContract vc Auth trapRel)
    {s s' : State}
    (hinv : SupervisorSandboxInv Auth vc s0 s)
    (htr : SupervisorSandboxTrace vc Auth ctx calleeRel trapRel s s') :
    SupervisorSandboxInv Auth vc s0 s' := by
  induction htr with
  | refl _ => exact hinv
  | step h _ ih => exact ih (supervisor_sandbox_step_isolation hno_asr hstidc hcallee htrap hinv h)

/-- Bare-mode (`satp.MODE = 0`) specialization of `supervisor_sandbox_isolation_trace`. -/
theorem supervisor_sandbox_bare_trace {P : BitVec 64 → Prop} {Auth : AuthoritySet}
    (ctx : SandboxCtx ⟨P, P, fun a => ¬ P a⟩ (VmemContract.ofBare P) Auth)
    (hno_asr : AuthHasNoASR Auth)
    {s0 : State}
    (hstidc : ∀ c, s0.regs.get? Register.stidc = some c → Auth.holds c)
    {calleeRel trapRel : State → State → Prop}
    (hcallee : SupervisorSentryCalleeContract (VmemContract.ofBare P) Auth calleeRel)
    (htrap : SupervisorTrapHandlerContract (VmemContract.ofBare P) Auth trapRel)
    {s s' : State}
    (hinv : SupervisorSandboxInv Auth (VmemContract.ofBare P) s0 s)
    (htr : SupervisorSandboxTrace (VmemContract.ofBare P) Auth ctx calleeRel trapRel s s') :
    SupervisorSandboxInv Auth (VmemContract.ofBare P) s0 s' :=
  supervisor_sandbox_isolation_trace hno_asr hstidc hcallee htrap hinv htr

end CheriProofs
