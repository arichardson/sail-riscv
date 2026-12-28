/-
  CheriProofs.SandboxTraps
  ========================
  Hardware trap-entry state predicate (`TrapEntryStateOn`), `PreTrapState`,
  and trap-handler lifting theorems over Sail's `try_step` tail.
-/

import CheriProofs.SandboxCore

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType
open Privilege PointerMode ExecutionResult Step

/-! ### 5. Hardware Trap Entry State (`TrapEntryStateOn`) & Trap-Handler Lifting -/

/-- `tvec` equals the initial trap-vector CSR (`mtvec_y` or `stvec_y`) in `s0`. -/
def tvecRegMatches (delPriv : Privilege) (s0 : State) (tvec : Capability) : Prop :=
  match delPriv with
  | .Machine => s0.regs.get? Register.mtvec_y = some tvec
  | .Supervisor => s0.regs.get? Register.stvec_y = some tvec
  | .User => False

/-- Exact architectural state immediately after `try_step` handles any hardware trap,
    interrupt, or fetch fault and executes `tick_pc ()`. Omits `MstatusCtrlEq` (since
    `trap_handler` updates `MPP`/`MPIE`/`MIE`/`SPP`/`SPIE`/`SIE`) and `utidc` (tracked
    explicitly per step). -/
structure TrapEntryStateOn (SandboxPAddr : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s0 s' : State) : Prop where
  noDebug : s'.regs.get? Register.debug_mode_active = some false
  hartActive : s'.regs.get? Register.hart_state = some (.HART_ACTIVE ())
  tvec_entry :
    ∃ (delPriv : Privilege) (tvec trapPcc : Capability) (addr : BitVec 64) (pcc' : Capability) (cause : BitVec 64),
      (delPriv = .Machine ∨ delPriv = .Supervisor) ∧
      s'.regs.get? Register.true_cur_privilege = some delPriv ∧
      tvecRegMatches delPriv s0 tvec ∧
      tvec_addr (Mk_Mtvec tvec.address) cause = some addr ∧
      (convertInvalidAddrCap { tvec with address := addr }).run s' = .ok trapPcc s' ∧
      s'.regs.get? Register.PC = some (convertInvalidAddrBits addr) ∧
      s'.regs.get? Register.nextPC = some (convertInvalidAddrBits addr) ∧
      s'.regs.get? Register.nextPCC = some trapPcc ∧
      s'.regs.get? Register.PCC = some pcc' ∧
      (setCapAddrChecked trapPcc (convertInvalidAddrBits addr) false).run s' = .ok pcc' s' ∧
      PccNotSealed pcc'
  regs_bounded :
    ∀ (r : Register) (v : RegisterType r),
      s'.regs.get? r = some v →
      match r with
      | .PCC => capWellFormed v ∧ PccNotSealed v
      | .nextPCC => capWellFormed v
      | r => RegBoundedBy Auth r v
  canonical : StateCanonical s'
  privCsrs : TrapStablePrivCsrs s0 s'
  ram : RamCapsBoundedOn SandboxPAddr Auth s'
  ctrlRegs : ∀ r, isCtrlReg r = true → s'.regs.get? r = s0.regs.get? r
  tlbSub : TlbSubset s0 s'
  memOutside : MemTagsEqOutside SandboxPAddr s0 s'

/-- If `s'` satisfies `TrapEntryStateOn` and `StayedInSandbox Auth s_base s'`, it collapses
    directly back into `UserSandboxInv Auth SandboxPAddr s0 s'`. -/
theorem TrapEntryStateOn.toUserSandboxInv_of_stayed {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s_base s' : State}
    (hbase : UserSandboxInv Auth SandboxPAddr s0 s_base)
    (htrap : TrapEntryStateOn SandboxPAddr Auth s0 s')
    (hstayed : StayedInSandbox Auth s_base s') :
    UserSandboxInv Auth SandboxPAddr s0 s' := by
  have hpriv_eq : s'.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege :=
    hstayed.privEq.trans hbase.core.privEq
  refine ⟨⟨fun r v hget => ?_, htrap.canonical, htrap.privCsrs, htrap.ram, htrap.noDebug,
    hbase.core.noDebug0, hpriv_eq,
    ⟨fun r hr => (htrap.ctrlRegs r hr), hbase.core.ctrl.mstatus.trans hstayed.mstatusCtrl⟩,
    htrap.tlbSub, htrap.memOutside⟩,
    hstayed.privEq.trans hbase.privUser⟩
  have hr := htrap.regs_bounded r v hget
  cases r with
  | PCC => exact ⟨hstayed.pcc v hget, hr.2⟩
  | nextPCC => exact hstayed.nextPcc v hget
  | _ => exact hr

/-- Intermediate machine state immediately before hardware trap dispatch (`handle_trap_extension` / `exception_handler`). -/
structure PreTrapState (SandboxPAddr : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s0 s : State) : Prop where
  regs_bounded :
    ∀ (r : Register) (v : RegisterType r),
      s.regs.get? r = some v →
      match r with
      | .nextPCC => capWellFormed v
      | r => RegBoundedBy Auth r v
  canonical : StateCanonical s
  privCsrs : TrapStablePrivCsrs s0 s
  noDebug : s.regs.get? Register.debug_mode_active = some false
  hartActive : s.regs.get? Register.hart_state = some (.HART_ACTIVE ())
  ram : RamCapsBoundedOn SandboxPAddr Auth s
  ctrlRegs : ∀ r, isCtrlReg r = true → s.regs.get? r = s0.regs.get? r
  tlbSub : TlbSubset s0 s
  memOutside : MemTagsEqOutside SandboxPAddr s0 s

theorem PreTrapState.ofOrSentry {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s_base s : State}
    (hbase : CoreSandboxInv Auth SandboxPAddr s0 s_base)
    (hha : s_base.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (hmid : FullUnprivInvOrSentryOn SandboxPAddr Auth s_base s) :
    PreTrapState SandboxPAddr Auth s0 s := by
  refine ⟨fun r v hget => ?_, hmid.canonical, ?_,
    hmid.mode.debugModeEq.symm.trans hbase.noDebug,
    hmid.mode.hartStateEq.symm.trans hha,
    hmid.ram,
    fun r hr => (hbase.ctrl.trans hmid.ctrl).regs r hr,
    hbase.tlbSub.trans hmid.tlb.toSubset,
    hbase.memOutside.trans hmid.memOutside⟩
  · have hr := hmid.regs r v hget
    cases r with
    | nextPCC =>
      rcases hr with hauth | ⟨⟨c1, hc1, _, _, _, _, hle1⟩, _⟩
      · exact Auth.wellFormed v hauth
      · intro ht; exact (hle1 ht).2.1 ht
    | _ => exact hr
  · intro r hr
    exact (hmid.privCsrs r (by cases r <;> simp [isPersistentPrivCapCsr, isPrivCapCsr] at hr ⊢)).trans
      (hbase.privCsrs r hr)

theorem PreTrapState.ofFullUnpriv {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s_base s : State}
    (hbase : CoreSandboxInv Auth SandboxPAddr s0 s_base)
    (hha : s_base.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (hmid : FullUnprivInvOn SandboxPAddr Auth s_base s)
    (hctrl : CtrlRegsEq s_base s)
    (htlb : TlbSubset s0 s)
    (hmem : MemTagsEqOutside SandboxPAddr s_base s) :
    PreTrapState SandboxPAddr Auth s0 s := by
  refine ⟨fun r v hget => ?_, hmid.unpriv.canonical, ?_,
    hmid.unpriv.mode.debugModeEq.symm.trans hbase.noDebug,
    hmid.unpriv.mode.hartStateEq.symm.trans hha,
    hmid.ram,
    fun r hr => (hbase.ctrl.trans hctrl).regs r hr,
    htlb,
    hbase.memOutside.trans hmem⟩
  · have hr := hmid.unpriv.bounded r v hget
    cases r with
    | nextPCC => exact Auth.wellFormed v hr
    | _ => exact hr
  · intro r hr
    exact (hmid.unpriv.privCapCsrs r (by cases r <;> simp [isPersistentPrivCapCsr, isPrivCapCsr] at hr ⊢)).trans
      (hbase.privCsrs r hr)

theorem PreTrapState.ofCore {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s : State}
    (hbase : CoreSandboxInv Auth SandboxPAddr s0 s)
    (hha : s.regs.get? Register.hart_state = some (.HART_ACTIVE ())) :
    PreTrapState SandboxPAddr Auth s0 s :=
  PreTrapState.ofFullUnpriv hbase hha hbase.toFullUnprivSelf
    (CtrlRegsEq.refl s) hbase.tlbSub (MemTagsEqOutside.refl SandboxPAddr s)

private theorem PreTrapState.writeReg_nonCtrl {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s' : State} (htag : TagRamContract)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (r : Register) (hnc : isCapOrModeReg r = false) (hctrl : isCtrlReg r = false)
    (htlb : r ≠ .tlb) (v : RegisterType r)
    (hrun : (writeReg r v).run s = .ok () s') :
    PreTrapState SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  have hs' := writeReg_ok_elim hrun
  have hstep := NonCapRel.writeReg_nonCap htag r hnc v s () s' hrun
  have hne_c : ∀ r', isCtrlReg r' = true → (r == r') = false := fun r' hr' =>
    beq_eq_false_iff_ne.mpr fun h => by subst h; rw [hctrl] at hr'; cases hr'
  have hne_t : (r == Register.tlb) = false := beq_eq_false_iff_ne.mpr htlb
  rw [hs'] at hstep ⊢
  refine ⟨⟨fun r' v' hget => ?_, fun r' v' hget => ?_, fun r' hr' => ?_,
    hstep.2.1.debugModeEq.symm.trans hpre.noDebug,
    hstep.2.1.hartStateEq.symm.trans hpre.hartActive,
    hstep.preserves_ramCapsPredOn hpre.ram,
    fun r' hr' => by dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne_c r' hr', hpre.ctrlRegs r' hr'],
    hpre.tlbSub.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert, hne_t]).toSubset,
    hpre.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)⟩,
    hstep.utidc_eq⟩
  · cases hcap : isCapReg r' with
    | false => cases r' <;> first | trivial | (simp [isCapReg] at hcap)
    | true =>
      rcases hstep.1 r' hcap with heq | ⟨v0, hget0, huc⟩
      · exact hpre.regs_bounded r' v' (heq ▸ hget)
      · rw [hget] at hget0; cases hget0
        cases r' with
        | nextPCC => exact capWellFormed_of_tag_false huc.1
        | _ => first | exact False.elim huc | exact Auth.untagged v' huc.1
  · cases hcap : isCapReg r' with
    | false => cases r' <;> first | trivial | (simp [isCapReg] at hcap)
    | true =>
      rcases hstep.1 r' hcap with heq | ⟨v0, hget0, huc⟩
      · exact hpre.canonical r' v' (heq ▸ hget)
      · rw [hget] at hget0; cases hget0
        cases r' <;> first | exact False.elim huc | exact (by simp only [RegCapProp]; exact huc.2)
  · have hcap : isCapReg r' = true := by cases r' <;> simp [isPersistentPrivCapCsr, isCapReg] at hr' ⊢
    rcases hstep.1 r' hcap with heq | ⟨_, _, huc⟩
    · exact heq.trans (hpre.privCsrs r' hr')
    · cases r' <;> simp [isPersistentPrivCapCsr] at hr' <;> exact False.elim huc

private theorem PreTrapState.insert_mepc_y {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s : State} (htag : TagRamContract)
    (hpre : PreTrapState SandboxPAddr Auth s0 s) (c : Capability)
    (hwf : capWellFormed c) (hcan : CapCanonical c) :
    PreTrapState SandboxPAddr Auth s0 { s with regs := s.regs.insert Register.mepc_y c } := by
  refine ⟨fun r' v hget => ?_, regPredInv_insert hpre.canonical .mepc_y c hcan,
    fun r' hr' => ?_, by simpa [Std.ExtDHashMap.get?_insert] using hpre.noDebug,
    by simpa [Std.ExtDHashMap.get?_insert] using hpre.hartActive,
    ramCapsPredOn_of_regs_update htag s _ hpre.ram,
    fun r' hr' => ?_,
    hpre.tlbSub.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]).toSubset,
    hpre.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)⟩
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.mepc_y = r' := eq_of_beq hb; subst heq; cases hget; exact hwf
    · exact hpre.regs_bounded r' v hget
  · have hne : (Register.mepc_y == r') = false := by cases r' <;> simp [isPersistentPrivCapCsr] at hr' ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne] using hpre.privCsrs r' hr'
  · have hne : (Register.mepc_y == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
    dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne, hpre.ctrlRegs r' hr']

private theorem PreTrapState.insert_sepc_y {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s : State} (htag : TagRamContract)
    (hpre : PreTrapState SandboxPAddr Auth s0 s) (c : Capability)
    (hwf : capWellFormed c) (hcan : CapCanonical c) :
    PreTrapState SandboxPAddr Auth s0 { s with regs := s.regs.insert Register.sepc_y c } := by
  refine ⟨fun r' v hget => ?_, regPredInv_insert hpre.canonical .sepc_y c hcan,
    fun r' hr' => ?_, by simpa [Std.ExtDHashMap.get?_insert] using hpre.noDebug,
    by simpa [Std.ExtDHashMap.get?_insert] using hpre.hartActive,
    ramCapsPredOn_of_regs_update htag s _ hpre.ram,
    fun r' hr' => ?_,
    hpre.tlbSub.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]).toSubset,
    hpre.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)⟩
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.sepc_y = r' := eq_of_beq hb; subst heq; cases hget; exact hwf
    · exact hpre.regs_bounded r' v hget
  · have hne : (Register.sepc_y == r') = false := by cases r' <;> simp [isPersistentPrivCapCsr] at hr' ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne] using hpre.privCsrs r' hr'
  · have hne : (Register.sepc_y == r') = false := by cases r' <;> simp [isCtrlReg] at hr' ⊢
    dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne, hpre.ctrlRegs r' hr']

private theorem PreTrapState.set_epc_ok {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s' : State} (htag : TagRamContract)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (isM : Bool) (pc : BitVec 64)
    (hrun : (if isM then set_mepc pc else set_sepc pc).run s = .ok () s') :
    PreTrapState SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  cases isM with
  | true =>
    simp only [↓reduceIte] at hrun; unfold set_mepc at hrun
    sail_step hrun => old, s1, h1; obtain ⟨hget, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
    sail_step hrun => c', s2, h2
    obtain ⟨hs2, ⟨hwf', _, hcan'⟩, _⟩ := pureSail_setCapCSRAddr old _ s c' s2 h2; rw [hs2] at hrun
    rw [writeReg_ok_elim hrun]
    exact ⟨hpre.insert_mepc_y htag c' (hwf' (hpre.regs_bounded .mepc_y old hget)) (hcan' (hpre.canonical .mepc_y old hget)),
           by simp [Std.ExtDHashMap.get?_insert]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun; unfold set_sepc at hrun
    sail_step hrun => old, s1, h1; obtain ⟨hget, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
    sail_step hrun => c', s2, h2
    obtain ⟨hs2, ⟨hwf', _, hcan'⟩, _⟩ := pureSail_setCapCSRAddr old _ s c' s2 h2; rw [hs2] at hrun
    rw [writeReg_ok_elim hrun]
    exact ⟨hpre.insert_sepc_y htag c' (hwf' (hpre.regs_bounded .sepc_y old hget)) (hcan' (hpre.canonical .sepc_y old hget)),
           by simp [Std.ExtDHashMap.get?_insert]⟩

private theorem PreTrapState.insert_cur_privilege {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s : State} (htag : TagRamContract)
    (hpre : PreTrapState SandboxPAddr Auth s0 s) (p : Privilege) :
    PreTrapState SandboxPAddr Auth s0 { s with regs := s.regs.insert Register.true_cur_privilege p } := by
  refine ⟨fun r v hget => ?_, fun r v hget => ?_, fun r hr => ?_, ?_, ?_,
    ramCapsPredOn_of_regs_update htag s _ hpre.ram,
    fun r hr => ?_,
    hpre.tlbSub.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]).toSubset,
    hpre.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)⟩
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.true_cur_privilege = r := eq_of_beq hb; subst heq; exact trivial
    · exact hpre.regs_bounded r v hget
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.true_cur_privilege = r := eq_of_beq hb; subst heq; exact trivial
    · exact hpre.canonical r v hget
  · have hne : (Register.true_cur_privilege == r) = false := by
      cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne] using hpre.privCsrs r hr
  · simpa [Std.ExtDHashMap.get?_insert] using hpre.noDebug
  · simpa [Std.ExtDHashMap.get?_insert] using hpre.hartActive
  · have hne : (Register.true_cur_privilege == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne, hpre.ctrlRegs r hr]

private theorem PreTrapState.set_next_pcc_tvec {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s : State} (htag : TagRamContract)
    (hpre : PreTrapState SandboxPAddr Auth s0 s) (c : Capability)
    (hwf : capWellFormed c) (hcan : CapCanonical c) :
    PreTrapState SandboxPAddr Auth s0 { s with regs := s.regs.insert Register.nextPCC c } := by
  refine ⟨fun r v hget => ?_, regPredInv_insert hpre.canonical Register.nextPCC c hcan,
    fun r hr => ?_, ?_, ?_, ramCapsPredOn_of_regs_update htag s _ hpre.ram,
    fun r hr => ?_,
    hpre.tlbSub.trans (show TlbEq s _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]).toSubset,
    hpre.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩)⟩
  · dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.nextPCC = r := eq_of_beq hb; subst heq; cases hget; exact hwf
    · exact hpre.regs_bounded r v hget
  · have hne : (Register.nextPCC == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne] using hpre.privCsrs r hr
  · simpa [Std.ExtDHashMap.get?_insert] using hpre.noDebug
  · simpa [Std.ExtDHashMap.get?_insert] using hpre.hartActive
  · have hne : (Register.nextPCC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne, hpre.ctrlRegs r hr]

private theorem PreTrapState.handle_trap_extension_ok {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s' : State} (htag : TagRamContract)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (del_priv : Privilege) (pc : BitVec 64)
    (hrun : (handle_trap_extension del_priv pc).run s = .ok () s') :
    PreTrapState SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.true_cur_privilege = s.regs.get? Register.true_cur_privilege ∧
    s'.regs.get? Register.nextPCC = s.regs.get? Register.nextPCC ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  unfold handle_trap_extension at hrun
  sail_step hrun => dbg, s1, hdbg
  obtain ⟨hget_dbg, hs1⟩ := readReg_ok_elim hdbg; rw [hs1] at hrun
  rw [hpre.noDebug] at hget_dbg; cases hget_dbg
  simp only [Functions.not, Bool.not_false, ↓reduceIte] at hrun
  sail_step hrun => pcc, s2, hpcc
  obtain ⟨hget_pcc, hs2⟩ := readReg_ok_elim hpcc; rw [hs2] at hrun
  sail_step hrun => pair, s3, hset
  obtain ⟨hs3, ⟨hnew, _⟩, _⟩ := pureSail_setCapAddr pcc pc s pair s3 hset; rw [hs3] at hrun
  have hcan_pair : CapCanonical pair.2 := by rw [hnew]; exact hpre.canonical Register.PCC pcc hget_pcc
  cases del_priv with
  | Machine =>
    unfold set_mepc_y at hrun
    sail_step hrun => v1, sv1, hv1
    obtain ⟨hsv1, ⟨_, _, _, _, hwf_v1, hcan_v1, _⟩, _⟩ := pureSail_convertInvalidAddrCap pair.2 s v1 sv1 hv1
    rw [hsv1] at hrun
    sail_step hrun => c', s4, hc'
    unfold legalize_epc_y at hc'
    obtain ⟨hs4, ⟨hwf', _, _, _, hcan_imp⟩, _⟩ := pureSail_setCapAddrChecked v1 _ true s c' s4 hc'
    rw [hs4] at hrun
    rw [writeReg_ok_elim hrun]
    exact ⟨hpre.insert_mepc_y htag c'
        (hwf' (hwf_v1 (by rw [hnew]; exact capWellFormed_with_address (Auth.wellFormed pcc (hpre.regs_bounded .PCC pcc hget_pcc).1) pc)))
        (hcan_imp (hcan_v1 hcan_pair)),
           by simp [Std.ExtDHashMap.get?_insert], by simp [Std.ExtDHashMap.get?_insert],
           by simp [Std.ExtDHashMap.get?_insert]⟩
  | Supervisor =>
    unfold set_sepc_y at hrun
    sail_step hrun => v1, sv1, hv1
    obtain ⟨hsv1, ⟨_, _, _, _, hwf_v1, hcan_v1, _⟩, _⟩ := pureSail_convertInvalidAddrCap pair.2 s v1 sv1 hv1
    rw [hsv1] at hrun
    sail_step hrun => c', s4, hc'
    unfold legalize_epc_y at hc'
    obtain ⟨hs4, ⟨hwf', _, _, _, hcan_imp⟩, _⟩ := pureSail_setCapAddrChecked v1 _ true s c' s4 hc'
    rw [hs4] at hrun
    rw [writeReg_ok_elim hrun]
    exact ⟨hpre.insert_sepc_y htag c'
        (hwf' (hwf_v1 (by rw [hnew]; exact capWellFormed_with_address (Auth.wellFormed pcc (hpre.regs_bounded .PCC pcc hget_pcc).1) pc)))
        (hcan_imp (hcan_v1 hcan_pair)),
           by simp [Std.ExtDHashMap.get?_insert], by simp [Std.ExtDHashMap.get?_insert],
           by simp [Std.ExtDHashMap.get?_insert]⟩
  | User => exact absurd hrun internal_error_not_ok

private theorem stateEq_track_trap_m : StateEq (track_trap .Machine) := by
  intro s _ s' hrun
  unfold track_trap long_csr_write_callback csr_name_write_callback at hrun
  simp only [bind_assoc, pure_bind] at hrun
  sail_step hrun => _, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
  rw [esm_bind_ok (show (csr_name_map_backwards "mstatus").run s = .ok _ s from rfl)] at hrun
  sail_step hrun => _, s2, h2; rw [(readReg_ok_elim h2).2] at hrun
  rw [esm_bind_ok (show (csr_name_map_backwards "mcause").run s = .ok _ s from rfl)] at hrun
  sail_step hrun => _, s3, h3; rw [(readReg_ok_elim h3).2] at hrun
  rw [esm_bind_ok (show (csr_name_map_backwards "mtval").run s = .ok _ s from rfl)] at hrun
  sail_step hrun => _, s4, h4; rw [(readReg_ok_elim h4).2] at hrun
  rw [esm_bind_ok (show (csr_name_map_backwards "mepc").run s = .ok _ s from rfl)] at hrun
  exact (pure_ok_iff.mp hrun).2.symm

private theorem stateEq_track_trap_s : StateEq (track_trap .Supervisor) := by
  intro s _ s' hrun
  unfold track_trap long_csr_write_callback csr_name_write_callback at hrun
  simp only [bind_assoc, pure_bind] at hrun
  sail_step hrun => _, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
  rw [esm_bind_ok (show (csr_name_map_backwards "mstatus").run s = .ok _ s from rfl)] at hrun
  sail_step hrun => _, s2, h2; rw [(readReg_ok_elim h2).2] at hrun
  rw [esm_bind_ok (show (csr_name_map_backwards "scause").run s = .ok _ s from rfl)] at hrun
  sail_step hrun => _, s3, h3; rw [(readReg_ok_elim h3).2] at hrun
  rw [esm_bind_ok (show (csr_name_map_backwards "stval").run s = .ok _ s from rfl)] at hrun
  sail_step hrun => _, s4, h4; rw [(readReg_ok_elim h4).2] at hrun
  rw [esm_bind_ok (show (csr_name_map_backwards "sepc").run s = .ok _ s from rfl)] at hrun
  exact (pure_ok_iff.mp hrun).2.symm

theorem stateEq_exception_delegatee_sb (e : ExceptionType) (p : Privilege) :
    StateEq (exception_delegatee e p) := by
  intro s pv s' hrun
  unfold exception_delegatee at hrun
  sail_step hrun => _, s1, h1; rw [(readReg_ok_elim h1).2] at hrun
  sail_step hrun => _, s2, h2
  rw [← (pure_ok_iff.mp h2).2] at hrun
  dsimp only at hrun
  sail_step hrun => en, sen, hen
  rw [stateEq_currentlyEnabled .Ext_S s en sen hen] at hrun
  split at hrun
  · simp only [pure_bind] at hrun
    split at hrun <;> exact (pure_ok_iff.mp hrun).2.symm
  · simp only [pure_bind] at hrun
    split at hrun <;> exact (pure_ok_iff.mp hrun).2.symm

private theorem trap_handler_to_preTrap {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s' : State}
    (htag : TagRamContract) (_hplat : PlatformExterns)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64)
    (info : Option (BitVec 64)) (newPc : BitVec 64)
    (hrun : (trap_handler del_priv intr c pc info).run s = .ok newPc s') :
    (del_priv = .Machine ∨ del_priv = .Supervisor) ∧
    PreTrapState SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.true_cur_privilege = some del_priv ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc ∧
    ∃ (tvec trapPcc : Capability) (cause : BitVec 64),
      tvecRegMatches del_priv s0 tvec ∧
      tvec_addr (Mk_Mtvec tvec.address) cause = some newPc ∧
      (convertInvalidAddrCap { tvec with address := newPc }).run s' = .ok trapPcc s' ∧
      s'.regs.get? Register.nextPCC = some trapPcc := by
  have hptv : ∀ (dp : Privilege) (cause : BitVec 64) (sa sb : State) (addr : BitVec 64),
      (dp = .Machine ∨ dp = .Supervisor) →
      PreTrapState SandboxPAddr Auth s0 sa →
      (prepare_trap_vector dp cause).run sa = .ok addr sb →
      ∃ (tvec trapPcc : Capability),
        tvecRegMatches dp s0 tvec ∧
        tvec_addr (Mk_Mtvec tvec.address) cause = some addr ∧
        (convertInvalidAddrCap { tvec with address := addr }).run sb = .ok trapPcc sb ∧
        PreTrapState SandboxPAddr Auth s0 sb ∧
        sb.regs.get? Register.true_cur_privilege = sa.regs.get? Register.true_cur_privilege ∧
        sb.regs.get? Register.nextPCC = some trapPcc ∧
        sb.regs.get? Register.utidc = sa.regs.get? Register.utidc := by
    intro dp cause sa sb addr hdp hpa hr
    unfold prepare_trap_vector at hr
    sail_step hr => tvec, st, ht
    have ⟨hget_tvec, hst⟩ : tvecRegMatches dp s0 tvec ∧ st = sa := by
      rcases hdp with rfl | rfl
      · obtain ⟨hg, hst⟩ := readReg_ok_elim ht
        exact ⟨(hpa.privCsrs .mtvec_y (by decide)).symm.trans hg, hst⟩
      · obtain ⟨hg, hst⟩ := readReg_ok_elim ht
        exact ⟨(hpa.privCsrs .stvec_y (by decide)).symm.trans hg, hst⟩
    rw [hst] at hr
    cases hta : tvec_addr (Mk_Mtvec tvec.address) cause with
    | none => rw [hta] at hr; exact absurd hr internal_error_not_ok
    | some a =>
      rw [hta] at hr; dsimp only at hr
      sail_step hr => _, s1, h1
      sail_step h1 => dbg, s2, hdbg
      obtain ⟨hget_dbg, hs2⟩ := readReg_ok_elim hdbg; rw [hs2] at h1
      rw [hpa.noDebug] at hget_dbg; cases hget_dbg
      simp only [Functions.not, Bool.not_false, ↓reduceIte] at h1
      obtain ⟨trapPcc, hconv, hs1⟩ := set_next_pcc_ok_elim { tvec with address := a } sa s1 h1
      rw [hs1] at hr
      obtain ⟨ha_eq, hsb⟩ := pure_ok_iff.mp hr; subst ha_eq; subst hsb
      have htvec_wf : capWellFormed tvec := by
        rcases hdp with rfl | rfl
        · exact hpa.regs_bounded .mtvec_y tvec ((hpa.privCsrs .mtvec_y (by decide)).trans hget_tvec)
        · exact hpa.regs_bounded .stvec_y tvec ((hpa.privCsrs .stvec_y (by decide)).trans hget_tvec)
      have htvec_can : CapCanonical tvec := by
        rcases hdp with rfl | rfl
        · exact hpa.canonical .mtvec_y tvec ((hpa.privCsrs .mtvec_y (by decide)).trans hget_tvec)
        · exact hpa.canonical .stvec_y tvec ((hpa.privCsrs .stvec_y (by decide)).trans hget_tvec)
      obtain ⟨_, ⟨_, _, _, _, hwf_tp, hcan_tp, _⟩, _⟩ :=
        pureSail_convertInvalidAddrCap { tvec with address := a } sa trapPcc sa hconv
      exact ⟨tvec, trapPcc, hget_tvec, hta,
        (pureSail_convertInvalidAddrCap { tvec with address := a }).transfer hconv _,
        hpa.set_next_pcc_tvec htag trapPcc (hwf_tp (capWellFormed_with_address htvec_wf a)) (hcan_tp htvec_can),
        by simp [Std.ExtDHashMap.get?_insert], by simp, by simp [Std.ExtDHashMap.get?_insert]⟩
  unfold trap_handler get_config_print_platform at hrun
  sail_step hrun => addr, s_mid, hbody
  cases del_priv with
  | User => exact absurd hbody internal_error_not_ok
  | Machine =>
    sail_step hbody => _, s1, h1; rw [(readReg_ok_elim h1).2] at hbody
    sail_step hbody => _, s2, h2
    obtain ⟨hp2, hu2⟩ := hpre.writeReg_nonCtrl htag Register.mcause rfl rfl (by decide) _ h2
    sail_step hbody => _, s3, h3; rw [(readReg_ok_elim h3).2] at hbody
    sail_step hbody => _, s4, h4
    obtain ⟨hp4, hu4⟩ := hp2.writeReg_nonCtrl htag Register.mcause rfl rfl (by decide) _ h4
    sail_step hbody => _, s5, h5; rw [(readReg_ok_elim h5).2] at hbody
    sail_step hbody => _, s6, h6; rw [(readReg_ok_elim h6).2] at hbody
    sail_step hbody => _, s7, h7
    obtain ⟨hp7, hu7⟩ := hp4.writeReg_nonCtrl htag Register.mstatus rfl rfl (by decide) _ h7
    sail_step hbody => _, s8, h8; rw [(readReg_ok_elim h8).2] at hbody
    sail_step hbody => _, s9, h9
    obtain ⟨hp9, hu9⟩ := hp7.writeReg_nonCtrl htag Register.mstatus rfl rfl (by decide) _ h9
    sail_step hbody => _, s10, h10; rw [(readReg_ok_elim h10).2] at hbody
    sail_step hbody => _, s11, h11; rw [stateEq_cur_privilege s9 _ s11 h11] at hbody
    sail_step hbody => _, s12, h12
    obtain ⟨hp12, hu12⟩ := hp9.writeReg_nonCtrl htag Register.mstatus rfl rfl (by decide) _ h12
    sail_step hbody => _, s13, h13
    obtain ⟨hp13, hu13⟩ := hp12.writeReg_nonCtrl htag Register.mtval rfl rfl (by decide) _ h13
    sail_step hbody => _, s_priv, hepc
    sail_step hbody => _, s_trk, hcp
    sail_step hbody => _, s_vec, htrk
    sail_step hbody => cause, s_c, hc; rw [(readReg_ok_elim hc).2] at hbody
    obtain ⟨hp_p, hu_p⟩ := hp13.set_epc_ok htag true pc hepc
    have hp_t : PreTrapState SandboxPAddr Auth s0 s_trk := by
      rw [writeReg_ok_elim hcp]; exact hp_p.insert_cur_privilege htag .Machine
    have hpriv_t : s_trk.regs.get? Register.true_cur_privilege = some .Machine := by
      rw [writeReg_ok_elim hcp]; simp
    have hu_t : s_trk.regs.get? Register.utidc = s_priv.regs.get? Register.utidc := by
      rw [writeReg_ok_elim hcp]; simp [Std.ExtDHashMap.get?_insert]
    rw [stateEq_track_trap_m s_trk () s_vec htrk] at hbody
    obtain ⟨tvec, trapPcc, hget_tvec, hta, hconv, hp5, hpriv5, hnpcc5, hu5⟩ := hptv .Machine cause s_trk s_mid addr (Or.inl rfl) hp_t hbody
    sail_step hrun => _, s_ext, hext
    obtain ⟨hp6, hpriv6, hnpcc6, hu6⟩ := hp5.handle_trap_extension_ok htag .Machine pc hext
    obtain ⟨hnpc_eq, hs'⟩ := pure_ok_iff.mp hrun; subst hnpc_eq; subst hs'
    have hu_all : s_ext.regs.get? Register.utidc = s.regs.get? Register.utidc :=
      hu6.trans (hu5.trans (hu_t.trans (hu_p.trans (hu13.trans (hu12.trans (hu9.trans (hu7.trans (hu4.trans hu2))))))))
    exact ⟨Or.inl rfl, hp6, hpriv6.trans (hpriv5.trans hpriv_t), hu_all, tvec, trapPcc, cause, hget_tvec, hta,
      (pureSail_convertInvalidAddrCap { tvec with address := addr }).transfer hconv _, hnpcc6.trans hnpcc5⟩
  | Supervisor =>
    sail_step hbody => en, s_en, hen; rw [stateEq_currentlyEnabled .Ext_S s en s_en hen] at hbody
    sail_step hbody => _, s_a, ha; rw [(sail_assert_ok_elim ha).2] at hbody
    sail_step hbody => _, s1, h1; rw [(readReg_ok_elim h1).2] at hbody
    sail_step hbody => _, s2, h2
    obtain ⟨hp2, hu2⟩ := hpre.writeReg_nonCtrl htag Register.scause rfl rfl (by decide) _ h2
    sail_step hbody => _, s3, h3; rw [(readReg_ok_elim h3).2] at hbody
    sail_step hbody => _, s4, h4
    obtain ⟨hp4, hu4⟩ := hp2.writeReg_nonCtrl htag Register.scause rfl rfl (by decide) _ h4
    sail_step hbody => _, s5, h5; rw [(readReg_ok_elim h5).2] at hbody
    sail_step hbody => _, s6, h6; rw [(readReg_ok_elim h6).2] at hbody
    sail_step hbody => _, s7, h7
    obtain ⟨hp7, hu7⟩ := hp4.writeReg_nonCtrl htag Register.mstatus rfl rfl (by decide) _ h7
    sail_step hbody => _, s8, h8; rw [(readReg_ok_elim h8).2] at hbody
    sail_step hbody => _, s9, h9
    obtain ⟨hp9, hu9⟩ := hp7.writeReg_nonCtrl htag Register.mstatus rfl rfl (by decide) _ h9
    sail_step hbody => _, s10, h10; rw [(readReg_ok_elim h10).2] at hbody
    sail_step hbody => _, s11, h11
    have hs11 : s11 = s9 := by
      sail_step h11 => pv, spv, hpv; rw [stateEq_cur_privilege s9 pv spv hpv] at h11
      cases pv
      · exact (pure_ok_iff.mp h11).2.symm
      · exact (pure_ok_iff.mp h11).2.symm
      · exact absurd h11 internal_error_not_ok
    rw [hs11] at hbody
    sail_step hbody => _, s12, h12
    obtain ⟨hp12, hu12⟩ := hp9.writeReg_nonCtrl htag Register.mstatus rfl rfl (by decide) _ h12
    sail_step hbody => _, s13, h13
    obtain ⟨hp13, hu13⟩ := hp12.writeReg_nonCtrl htag Register.stval rfl rfl (by decide) _ h13
    sail_step hbody => _, s_priv, hepc
    sail_step hbody => _, s_trk, hcp
    sail_step hbody => _, s_vec, htrk
    sail_step hbody => cause, s_c, hc; rw [(readReg_ok_elim hc).2] at hbody
    obtain ⟨hp_p, hu_p⟩ := hp13.set_epc_ok htag false pc hepc
    have hp_t : PreTrapState SandboxPAddr Auth s0 s_trk := by
      rw [writeReg_ok_elim hcp]; exact hp_p.insert_cur_privilege htag .Supervisor
    have hpriv_t : s_trk.regs.get? Register.true_cur_privilege = some .Supervisor := by
      rw [writeReg_ok_elim hcp]; simp
    have hu_t : s_trk.regs.get? Register.utidc = s_priv.regs.get? Register.utidc := by
      rw [writeReg_ok_elim hcp]; simp [Std.ExtDHashMap.get?_insert]
    rw [stateEq_track_trap_s s_trk () s_vec htrk] at hbody
    obtain ⟨tvec, trapPcc, hget_tvec, hta, hconv, hp5, hpriv5, hnpcc5, hu5⟩ := hptv .Supervisor cause s_trk s_mid addr (Or.inr rfl) hp_t hbody
    sail_step hrun => _, s_ext, hext
    obtain ⟨hp6, hpriv6, hnpcc6, hu6⟩ := hp5.handle_trap_extension_ok htag .Supervisor pc hext
    obtain ⟨hnpc_eq, hs'⟩ := pure_ok_iff.mp hrun; subst hnpc_eq; subst hs'
    have hu_all : s_ext.regs.get? Register.utidc = s.regs.get? Register.utidc :=
      hu6.trans (hu5.trans (hu_t.trans (hu_p.trans (hu13.trans (hu12.trans (hu9.trans (hu7.trans (hu4.trans hu2))))))))
    exact ⟨Or.inr rfl, hp6, hpriv6.trans (hpriv5.trans hpriv_t), hu_all, tvec, trapPcc, cause, hget_tvec, hta,
      (pureSail_convertInvalidAddrCap { tvec with address := addr }).transfer hconv _, hnpcc6.trans hnpcc5⟩

noncomputable def tryStepTail (retired : Bool) : SailM Bool := do
  match (← readReg Register.hart_state) with
  | .HART_WAITING _ => pure true
  | .HART_ACTIVE () => do
    tick_pc ()
    let _ ← (do
      if (← ((pure retired : SailM Bool) <&&> (do readReg Register.minstret_increment))) then
        writeReg Register.minstret (BitVec.addInt (← readReg Register.minstret) 1)
      else pure ())
    let _ ← (do
      if (get_config_rvfi () : Bool) then
        writeReg Register.rvfi_pc_data (Sail.BitVec.updateSubrange (← readReg Register.rvfi_pc_data) 127 64
          (zero_extend (m := 64) (← get_arch_pc ())))
      else pure ())
    let _ : Unit := ext_post_step_hook ()
    pure false

noncomputable def tryStepDispatch (step_val : Step) : SailM Bool := do
  let _ ← ((do
    match step_val with
    | .Step_Pending_Interrupt (intr, priv) => handle_interrupt intr priv
    | .Step_Ext_Fetch_Failure e => ext_handle_fetch_check_error e
    | .Step_Fetch_Failure (vaddr, e) => handle_mem_exception vaddr e
    | .Step_Waiting _ =>
      sail_assert (hart_is_waiting (← readReg Register.hart_state)) "cannot be Waiting in a non-Wait state"
    | .Step_Execute (.Retire_Success (), _) =>
      sail_assert (hart_is_active (← readReg Register.hart_state)) "riscv_step.sail:185.74-185.75"
    | .Step_Execute (.Trap (priv, ctl, pc), _) =>
      set_next_pc (← exception_handler priv ctl pc)
    | .Step_Execute (.Memory_Exception (vaddr, e), _) => handle_mem_exception vaddr e
    | .Step_Execute (.Illegal_Instruction (), instbits) => handle_illegal instbits
    | .Step_Execute (.Translate_Exception (vaddr, exc, _), _) => handle_translate_exception vaddr exc
    | .Step_Execute (.CHERI_Exception (ty, vaddr), _) => handle_cheri_exception ty vaddr
    | .Step_Execute (.Enter_Wait wr, instbits) =>
      if (wait_is_nop wr : Bool) then
        sail_assert (hart_is_active (← readReg Register.hart_state)) "riscv_step.sail:195.41-195.42"
      else do
        let _ ← ((do
          if (get_config_print_instr () : Bool) then
            pure (print_endline
              (HAppend.hAppend "entering "
                (HAppend.hAppend (wait_name_forwards wr)
                  (HAppend.hAppend " state at PC " (BitVec.toFormatted (← readReg Register.PC))))))
          else pure ()) : SailM Unit)
        writeReg Register.hart_state (.HART_WAITING (wr, instbits))
    | .Step_Execute (.Ext_DataAddr_Check_Failure e, _) => ext_handle_data_check_error e) : SailM Unit)
  tryStepTail (match step_val with
    | .Step_Execute (.Retire_Success (), _) => true
    | .Step_Execute (.Enter_Wait wr, _) => if wait_is_nop wr then true else false
    | _ => false)

private theorem trap_handler_try_step_tail {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s_th s_npc s' : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64)
    (info : Option (BitVec 64)) (newPc : BitVec 64) (b : Bool)
    (hth : (trap_handler del_priv intr c pc info).run s = .ok newPc s_th)
    (hsnpc : (set_next_pc newPc).run s_th = .ok () s_npc)
    (htail : (tryStepTail false).run s_npc = .ok b s') :
    b = false ∧ TrapEntryStateOn SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  obtain ⟨hdp, hp_th, hpriv_th, hu_th, tvec, trapPcc, cause, htvec_s0, hta, hconv_th, hnpcc_th⟩ :=
    trap_handler_to_preTrap htag hplat hpre del_priv intr c pc info newPc hth
  let cNewPc := convertInvalidAddrBits newPc
  have hsnpc_wr : (writeReg Register.nextPC cNewPc).run s_th = .ok () s_npc := by
    unfold set_next_pc at hsnpc; exact hsnpc
  obtain ⟨hp_npc, hu_npc⟩ := hp_th.writeReg_nonCtrl htag Register.nextPC rfl rfl (by decide) cNewPc hsnpc_wr
  have hsnpc_eq : s_npc = { s_th with regs := s_th.regs.insert Register.nextPC cNewPc } :=
    writeReg_ok_elim hsnpc_wr
  have hget_npc_npc : s_npc.regs.get? Register.nextPC = some cNewPc := by rw [hsnpc_eq]; simp
  have hget_npcc_npc : s_npc.regs.get? Register.nextPCC = some trapPcc := by
    rw [hsnpc_eq]; simpa [Std.ExtDHashMap.get?_insert] using hnpcc_th
  have hpriv_npc : s_npc.regs.get? Register.true_cur_privilege = some del_priv := by
    rw [hsnpc_eq]; simpa [Std.ExtDHashMap.get?_insert] using hpriv_th
  unfold tryStepTail at htail
  sail_step htail => hs_end, s_end, hend
  obtain ⟨hget_end, hs_end⟩ := readReg_ok_elim hend; rw [hs_end] at htail
  rw [hp_npc.hartActive] at hget_end; cases hget_end
  sail_step htail => _, s_tick, htick
  have ⟨hb, hs'⟩ := try_step_post_tick_false_eq htail
  subst hs'
  obtain ⟨npcc, npc, pcc', hget_npcc, hget_npc, hset, hstick⟩ := tick_pc_ok_elim htick
  rw [hget_npcc_npc] at hget_npcc; cases hget_npcc
  rw [hget_npc_npc] at hget_npc; cases hget_npc
  have hset_spec := pureSail_setCapAddrChecked trapPcc cNewPc false s_npc pcc' s_npc hset
  obtain ⟨_, ⟨hwf_pcc', _, _, huns_pcc', hcan_pcc'⟩, _⟩ := hset_spec
  have hcan_npcc : CapCanonical trapPcc :=
    hp_npc.canonical Register.nextPCC _ hget_npcc_npc
  have hpcc'_can : CapCanonical pcc' := hcan_pcc' hcan_npcc
  have hset_final : (setCapAddrChecked trapPcc cNewPc false).run s' = .ok pcc' s' :=
    (pureSail_setCapAddrChecked trapPcc cNewPc false).transfer hset s'
  subst hstick
  refine ⟨hb, ⟨?_, ?_, ⟨del_priv, tvec, trapPcc, newPc, pcc', cause, hdp, ?_, htvec_s0, hta,
      (pureSail_convertInvalidAddrCap { tvec with address := newPc }).transfer hconv_th _,
      ?_, ?_, ?_, ?_, hset_final, huns_pcc' rfl⟩,
    ?_, regPredInv_insert (regPredInv_insert hp_npc.canonical Register.PCC pcc' hpcc'_can) Register.PC cNewPc trivial,
    ?_, ramCapsPredOn_of_regs_update htag s_npc _ hp_npc.ram,
    fun r hr => ?_,
    hp_npc.tlbSub.trans (show TlbEq s_npc _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]).toSubset,
    hp_npc.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s_npc _ s_npc.mem b⟩)⟩,
    by simpa [Std.ExtDHashMap.get?_insert] using hu_npc.trans hu_th⟩
  · simpa [Std.ExtDHashMap.get?_insert] using hp_npc.noDebug
  · simpa [Std.ExtDHashMap.get?_insert] using hp_npc.hartActive
  · simpa [Std.ExtDHashMap.get?_insert] using hpriv_npc
  · simp [cNewPc]
  · simpa [Std.ExtDHashMap.get?_insert] using hget_npc_npc
  · simpa [Std.ExtDHashMap.get?_insert] using hget_npcc_npc
  · simp [Std.ExtDHashMap.get?_insert]
  · intro r v hget; dsimp only at hget
    rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hb; have heq : Register.PC = r := eq_of_beq hb; subst heq; exact trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget
      split at hget
      · rename_i hb2; have heq : Register.PCC = r := eq_of_beq hb2; subst heq
        cases hget; exact ⟨hwf_pcc' (hp_npc.regs_bounded .nextPCC trapPcc hget_npcc_npc), huns_pcc' rfl⟩
      · have hr := hp_npc.regs_bounded r v hget
        cases r with
        | PCC => exact ⟨Auth.wellFormed v hr.1, hr.2⟩
        | _ => exact hr
  · intro r hr
    have hne1 : (Register.PC == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    have hne2 : (Register.PCC == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne1, hne2] using hp_npc.privCsrs r hr
  · have hne1 : (Register.PC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    have hne2 : (Register.PCC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    dsimp only; rw [Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.get?_insert]; simp [hne1, hne2, hp_npc.ctrlRegs r hr]

theorem exception_handler_trap_try_step_tail {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s_eh s_npc s' : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (cur_priv : Privilege) (e : sync_exception) (pc newPc : BitVec 64) (b : Bool)
    (heh : (exception_handler cur_priv (.CTL_TRAP e) pc).run s = .ok newPc s_eh)
    (hsnpc : (set_next_pc newPc).run s_eh = .ok () s_npc)
    (htail : (tryStepTail false).run s_npc = .ok b s') :
    b = false ∧ TrapEntryStateOn SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  unfold exception_handler get_config_print_platform at heh
  sail_step heh => del_priv, s1, h1
  rw [stateEq_exception_delegatee_sb e.trap cur_priv s del_priv s1 h1] at heh
  exact trap_handler_try_step_tail htag hplat hpre
    del_priv false (exceptionType_to_bits e.trap) pc e.excinfo newPc b heh hsnpc htail

theorem handle_interrupt_try_step_tail {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s_h s' : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (i : InterruptType) (del_priv : Privilege) (b : Bool)
    (hh : (handle_interrupt i del_priv).run s = .ok () s_h)
    (htail : (tryStepTail false).run s_h = .ok b s') :
    b = false ∧ TrapEntryStateOn SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  unfold handle_interrupt at hh
  sail_step hh => pc, s1, h1; rw [(readReg_ok_elim h1).2] at hh
  sail_step hh => newPc, s2, h2
  exact trap_handler_try_step_tail htag hplat hpre del_priv true
    (interruptType_to_bits i) pc none newPc b h2 hh htail

theorem handle_cheri_exception_try_step_tail {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s_h s' : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (ty : CapCheckType) (va : virtaddr) (b : Bool)
    (hh : (handle_cheri_exception ty va).run s = .ok () s_h)
    (htail : (tryStepTail false).run s_h = .ok b s') :
    b = false ∧ TrapEntryStateOn SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  cases va with | Virtaddr addr =>
  unfold handle_cheri_exception get_config_print_platform at hh
  sail_step hh => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hh
  sail_step hh => pc, s2, h2; rw [(readReg_ok_elim h2).2] at hh
  sail_step hh => newPc, s3, h3
  exact exception_handler_trap_try_step_tail htag hplat hpre p _ pc newPc b h3 hh htail

theorem handle_mem_exception_try_step_tail {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s_h s' : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (va : virtaddr) (e : ExceptionType) (b : Bool)
    (hh : (handle_mem_exception va e).run s = .ok () s_h)
    (htail : (tryStepTail false).run s_h = .ok b s') :
    b = false ∧ TrapEntryStateOn SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  cases va with | Virtaddr addr =>
  unfold handle_mem_exception at hh
  sail_step hh => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hh
  sail_step hh => pc, s2, h2; rw [(readReg_ok_elim h2).2] at hh
  sail_step hh => newPc, s3, h3
  exact exception_handler_trap_try_step_tail htag hplat hpre p _ pc newPc b h3 hh htail

theorem handle_translate_exception_try_step_tail {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s_h s' : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (va : virtaddr) (e : ExceptionType) (b : Bool)
    (hh : (handle_translate_exception va e).run s = .ok () s_h)
    (htail : (tryStepTail false).run s_h = .ok b s') :
    b = false ∧ TrapEntryStateOn SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  cases va with | Virtaddr addr =>
  unfold handle_translate_exception at hh
  sail_step hh => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hh
  sail_step hh => pc, s2, h2; rw [(readReg_ok_elim h2).2] at hh
  sail_step hh => newPc, s3, h3
  exact exception_handler_trap_try_step_tail htag hplat hpre p _ pc newPc b h3 hh htail

theorem handle_illegal_try_step_tail {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s s_h s' : State}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hpre : PreTrapState SandboxPAddr Auth s0 s)
    (instbits : BitVec 32) (b : Bool)
    (hh : (handle_illegal instbits).run s = .ok () s_h)
    (htail : (tryStepTail false).run s_h = .ok b s') :
    b = false ∧ TrapEntryStateOn SandboxPAddr Auth s0 s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  unfold handle_illegal at hh
  sail_step hh => p, s1, h1; rw [stateEq_cur_privilege s p s1 h1] at hh
  sail_step hh => pc, s2, h2; rw [(readReg_ok_elim h2).2] at hh
  sail_step hh => newPc, s3, h3
  exact exception_handler_trap_try_step_tail htag hplat hpre p _ pc newPc b h3 hh htail

end CheriProofs
