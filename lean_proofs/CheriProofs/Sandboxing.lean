/-
  CheriProofs.Sandboxing
  ======================
  Full-ISA, region-scoped CHERI sandboxing and virtual-memory isolation theorems
  over Sail's `try_step` loop under Svade (`Functions.plat_enable_dirty_update = false`),
  without assuming `Auth` is closed under sentry unsealing. Builds on
  `CheriProofs.SandboxCore` and `CheriProofs.SandboxTraps`.
-/

import CheriProofs.SandboxCore
import CheriProofs.SandboxTraps

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType
open Privilege PointerMode ExecutionResult Step

/-! ### 6. Unified `try_step` Decomposition & Mode-Parameterized Trichotomy -/

private theorem pureCtrlStep_to_ctrlTlbMem (htag : TagRamContract) {s s' : State}
    (h : PureCtrlStep s s') : (UnprivCapInv.ctrlTlbMem htag s).inv s' :=
  ⟨h.2.1, h.2.2.1, h.2.2.2, h.1.utidc_eq⟩

private theorem coreSandboxInv_tick_pc {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (htag : TagRamContract)
    (hinv : CoreSandboxInv Auth SandboxPAddr s0 s)
    (htick : (tick_pc ()).run s = .ok () s') :
    CoreSandboxInv Auth SandboxPAddr s0 s' := by
  have hf := ((UnprivCapInv.fullUnprivOn SandboxPAddr Auth s htag).tick_pc s () s' hinv.toFullUnprivSelf htick).1
  have hc := (tick_pc_ctrlTlbMem htag s s () s'
    ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩ htick).1
  exact hinv.ofStep hf hc.1 (hinv.tlbSub.trans hc.2.1.toSubset) (hc.2.2.1.toOutside SandboxPAddr)

private theorem execute_sentryJump_ne_enterWait (instr : instruction)
    (hns : isSentryJumpInstr instr = true)
    (s : State) (wr : WaitReason) (s' : State)
    (hrun : (execute instr).run s = .ok (.Enter_Wait wr) s') : False := by
  have hjalr : ∀ (imm : BitVec 12) (rs1 rd : regidx),
      (execute_JALR_capmode imm rs1 rd).run s = .ok (.Enter_Wait wr) s' → False := by
    intro imm rs1 rd hr
    unfold execute_JALR_capmode at hr
    sail_step hr => _, _, _
    sail_step hr => cond, _, _
    cases cond with
    | true => simp only [↓reduceIte, pure_ok_iff] at hr; cases hr.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      sail_step hr => _, _, _; sail_step hr => _, _, _; sail_step hr => _, _, _
      sail_step hr => _, _, _; sail_step hr => _, _, _; sail_step hr => _, _, _
      sail_step hr => _, _, _; sail_step hr => _, _, _; sail_step hr => _, _, _
      cases (pure_ok_iff.mp hr).1
  cases instr with
  | Make_instruction_J sub =>
    cases sub with
    | JALR_capmode arg => exact hjalr arg.1 arg.2.1 arg.2.2 hrun
    | _ => exact Bool.noConfusion hns
  | Make_instruction_C sub =>
    cases sub with
    | C_JR_capmode rs1 => exact hjalr _ rs1 zreg hrun
    | C_JALR_capmode rs1 => exact hjalr _ rs1 ra hrun
    | _ => exact Bool.noConfusion hns
  | _ => exact Bool.noConfusion hns

private theorem pccTagged_of_noncap {s s' : State} (hnc : NonCapStep s s') (hp : PccTagged s) :
    PccTagged s' := by
  intro c hget
  rcases hnc.1 Register.PCC rfl with heq | ⟨_, _, huc⟩
  · exact hp c (heq ▸ hget)
  · exact False.elim huc

/-- Outcome classification for a single succeeding `try_step` call. -/
private inductive TryStepCase (s s' : State) (b : Bool) : Prop
  | waiting_stay :
      PureCtrlStep s s' → TryStepCase s s' b
  | waiting_retire (s1 s2 s_tick : State) :
      PureCtrlStep s s1 →
      s2 = { s1 with regs := s1.regs.insert Register.hart_state (.HART_ACTIVE ()) } →
      (tick_pc ()).run s2 = .ok () s_tick →
      PureCtrlStep s_tick s' →
      TryStepCase s s' b
  | waiting_illegal (s1 s2 s3 : State) (ib : BitVec 32) :
      PureCtrlStep s s1 →
      s2 = { s1 with regs := s1.regs.insert Register.hart_state (.HART_ACTIVE ()) } →
      (handle_illegal ib).run s2 = .ok () s3 →
      (tryStepTail false).run s3 = .ok b s' →
      TryStepCase s s' b
  | illegal_tail (s_mid s3 : State) (ib : BitVec 32) :
      PureCtrlStep s s_mid →
      s_mid.regs.get? Register.hart_state = some (.HART_ACTIVE ()) →
      (handle_illegal ib).run s_mid = .ok () s3 →
      (tryStepTail false).run s3 = .ok b s' →
      TryStepCase s s' b
  | interrupt (s1 s3 : State) (i : InterruptType) (dp : Privilege) :
      PureCtrlStep s s1 →
      s1.regs.get? Register.hart_state = some (.HART_ACTIVE ()) →
      (handle_interrupt i dp).run s1 = .ok () s3 →
      (tryStepTail false).run s3 = .ok b s' →
      TryStepCase s s' b
  | fetch_cheri_err (s_f s3 : State) (ty : CapCheckType) (va : virtaddr) :
      PureCtrlStep s s_f →
      s_f.regs.get? Register.hart_state = some (.HART_ACTIVE ()) →
      (handle_cheri_exception ty va).run s_f = .ok () s3 →
      (tryStepTail false).run s3 = .ok b s' →
      TryStepCase s s' b
  | fetch_mem_err (s_f s3 : State) (va : virtaddr) (e : ExceptionType) :
      PureCtrlStep s s_f →
      s_f.regs.get? Register.hart_state = some (.HART_ACTIVE ()) →
      (handle_mem_exception va e).run s_f = .ok () s3 →
      (tryStepTail false).run s3 = .ok b s' →
      TryStepCase s s' b
  | executed (inst : instruction) (res : ExecutionResult) (instbits : BitVec 32)
      (s_npc s_ex : State) :
      ValidMemWidthInstr inst →
      PureCtrlStep s s_npc →
      s.regs.get? Register.hart_state = some (.HART_ACTIVE ()) →
      PccTagged s_npc →
      (execute inst).run s_npc = .ok res s_ex →
      (tryStepDispatch (.Step_Execute (res, instbits))).run s_ex = .ok b s' →
      TryStepCase s s' b

/-- Decomposes any succeeding `try_step` from a non-debug state into one of the eight
    `TryStepCase` constructors, using `run_hart_waiting_spec` and `fetch_rvc_or_base_requires_pcc_bounds`. -/
private theorem try_step_decompose
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (step_no : Nat) (exit_wait : Bool) (s s' : State) (b : Bool)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    TryStepCase s s' b := by
  unfold try_step at hrun
  sail_step hrun => p0, s_p0, hp0
  rw [stateEq_cur_privilege s p0 s_p0 hp0] at hrun
  sail_step hrun => inc, s_inc, hinc
  rw [stateEq_should_inc_minstret p0 s inc s_inc hinc] at hrun
  sail_step hrun => _, s1, hmi
  have hpc1 : PureCtrlStep s s1 := PureCtrlRel.writeReg_unprotected htag Register.minstret_increment rfl inc s () s1 hmi
  have hdbg1 : s1.regs.get? Register.debug_mode_active = some false := hpc1.1.2.1.1.symm.trans hdbg
  sail_step hrun => step_val, s2, hstep_val
  sail_step hstep_val => hs, s_hs, hhs
  cases hs with
  | HART_WAITING w =>
    obtain ⟨hget_hs, hhs_eq⟩ := readReg_ok_elim hhs; rw [hhs_eq] at hstep_val
    rcases run_hart_waiting_spec step_no w.1 w.2 exit_wait s1 s2 step_val hstep_val with
      ⟨⟨wr, hstep_eq⟩, hs2_eq⟩ | ⟨hres_w, hs2⟩
    · rw [hstep_eq, hs2_eq] at hrun
      sail_step hrun => _, s3, h3
      sail_step h3 => _, s_hsw, hhsw; rw [(readReg_ok_elim hhsw).2] at h3
      rw [(sail_assert_ok_elim h3).2] at hrun
      sail_step hrun => hs_end, s_end, hend
      obtain ⟨hget_end, hs_end⟩ := readReg_ok_elim hend; rw [hs_end] at hrun
      rw [hget_hs] at hget_end; cases hget_end
      obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
      exact .waiting_stay (hs' ▸ hpc1)
    · have hha2 : s2.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by rw [hs2]; simp
      rcases hres_w with hstep_eq | hstep_eq
      · rw [hstep_eq] at hrun
        sail_step hrun => _, s3, h3
        sail_step h3 => _, s_hsw, hhsw; rw [(readReg_ok_elim hhsw).2] at h3
        rw [(sail_assert_ok_elim h3).2] at hrun
        sail_step hrun => hs_end, s_end, hend
        obtain ⟨hget_end, hs_end⟩ := readReg_ok_elim hend; rw [hs_end] at hrun
        rw [hha2] at hget_end; cases hget_end
        sail_step hrun => _, s_tick, htick
        exact .waiting_retire s1 s2 s_tick hpc1 hs2 htick (pureCtrlRel_try_step_post_tick htag true s_tick b s' hrun)
      · rw [hstep_eq] at hrun
        sail_step hrun => _, s3, h3
        exact .waiting_illegal s1 s2 s3 w.2 hpc1 hs2 h3 hrun
  | HART_ACTIVE u =>
    obtain ⟨hget_hs, hhs_eq⟩ := readReg_ok_elim hhs; rw [hhs_eq] at hstep_val
    have hha_s : s.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := hpc1.1.2.1.2.2.trans hget_hs
    unfold run_hart_active get_config_print_instr ext_fetch_hook at hstep_val
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep_val
    sail_step hstep_val => priv, s_priv, hpriv
    rw [stateEq_cur_privilege s1 priv s_priv hpriv] at hstep_val
    sail_step hstep_val => intr, s_intr, hintr
    rw [stateEq_dispatchInterrupt priv s1 intr s_intr hintr] at hstep_val
    cases intr with
    | some ip =>
      obtain ⟨hstep_eq, hs2_eq⟩ := pure_ok_iff.mp hstep_val; subst hstep_eq; subst hs2_eq
      sail_step hrun => _, s3, h3; dsimp only at h3
      exact .interrupt s1 s3 ip.1 ip.2 hpc1 hget_hs h3 hrun
    | none =>
      sail_step hstep_val => f, s_f, hf
      have hpc_f := hpc1.trans (pureCtrlRel_fetch hdu htag hplat s1 f s_f hf)
      have hha_f : s_f.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := hpc_f.1.2.1.2.2.symm.trans hha_s
      have hfetch_b := fetch_rvc_or_base_requires_pcc_bounds htag hplat s1 s_f f hdbg1 hf
      cases f with
      | F_Ext_Error e =>
        obtain ⟨hstep_eq, hs2_eq⟩ := pure_ok_iff.mp hstep_val; subst hstep_eq; subst hs2_eq
        sail_step hrun => _, s3, h3; unfold ext_handle_fetch_check_error at h3
        exact .fetch_cheri_err s_f s3 _ _ hpc_f hha_f h3 hrun
      | F_Error e =>
        obtain ⟨hstep_eq, hs2_eq⟩ := pure_ok_iff.mp hstep_val; subst hstep_eq; subst hs2_eq
        sail_step hrun => _, s3, h3
        exact .fetch_mem_err s_f s3 (virtaddr.Virtaddr e.2) e.1 hpc_f hha_f h3 hrun
      | F_RVC h =>
        obtain ⟨hcap_eq, _, _, _, pcc_f, _, hpcc_get, hpcc_nm, _, _, _⟩ := hfetch_b
        have hpcc_f : PccTagged s_f := by
          intro c hg; rw [← hcap_eq Register.PCC rfl] at hg; rw [hpcc_get] at hg; cases hg
          exact (Bool.and_eq_true _ _ ▸ hpcc_nm).1
        sail_step hstep_val => inst, s_dec, hdec
        have hpc_d := pureCtrlRel_ext_decode_compressed hdu htag hplat h s_f inst s_dec hdec
        have hpc_dec := hpc_f.trans hpc_d
        have hvalid := ext_decode_compressed_validMemWidth h s_f inst s_dec hdec
        have hpcc_dec := pccTagged_of_noncap hpc_d.1 hpcc_f
        sail_step hstep_val => _, _, hp_u; rw [← (pure_ok_iff.mp hp_u).2] at hstep_val
        sail_step hstep_val => en, s_en, hen
        rw [stateEq_currentlyEnabled .Ext_Zca s_dec en s_en hen] at hstep_val
        cases en with
        | false =>
          obtain ⟨hstep_eq, hs2_eq⟩ := pure_ok_iff.mp hstep_val; subst hstep_eq; subst hs2_eq
          sail_step hrun => _, s3, h3
          exact .illegal_tail s_dec s3 (zero_extend h) hpc_dec (hpc_dec.1.2.1.2.2.symm.trans hha_s) h3 hrun
        | true =>
          sail_step hstep_val => pc_r, s_pcr, hpcr; rw [(readReg_ok_elim hpcr).2] at hstep_val
          sail_step hstep_val => _, s_npc, hnpc
          have hpc_n := PureCtrlRel.writeReg_unprotected htag Register.nextPC rfl _ s_dec () s_npc hnpc
          sail_step hstep_val => res, s_ex, hex
          obtain ⟨hstep_eq, hs2_eq⟩ := pure_ok_iff.mp hstep_val; subst hstep_eq; subst hs2_eq
          exact .executed inst res (zero_extend h) s_npc s_ex hvalid (hpc_dec.trans hpc_n)
            hha_s (pccTagged_of_noncap hpc_n.1 hpcc_dec) hex hrun
      | F_Base w =>
        obtain ⟨hcap_eq, _, _, _, pcc_f, _, hpcc_get, hpcc_nm, _, _, _, _⟩ := hfetch_b
        have hpcc_f : PccTagged s_f := by
          intro c hg; rw [← hcap_eq Register.PCC rfl] at hg; rw [hpcc_get] at hg; cases hg
          exact (Bool.and_eq_true _ _ ▸ hpcc_nm).1
        sail_step hstep_val => inst, s_dec, hdec
        have hpc_d := pureCtrlRel_ext_decode hdu htag hplat w s_f inst s_dec hdec
        have hpc_dec := hpc_f.trans hpc_d
        have hvalid := ext_decode_validMemWidth w s_f inst s_dec hdec
        have hpcc_dec := pccTagged_of_noncap hpc_d.1 hpcc_f
        sail_step hstep_val => _, s_pr, hpr
        rw [stateEq_ext_print_instr step_no inst w s_dec () s_pr hpr] at hstep_val
        sail_step hstep_val => pc_r, s_pcr, hpcr; rw [(readReg_ok_elim hpcr).2] at hstep_val
        sail_step hstep_val => _, s_npc, hnpc
        have hpc_n := PureCtrlRel.writeReg_unprotected htag Register.nextPC rfl _ s_dec () s_npc hnpc
        sail_step hstep_val => res, s_ex, hex
        obtain ⟨hstep_eq, hs2_eq⟩ := pure_ok_iff.mp hstep_val; subst hstep_eq; subst hs2_eq
        exact .executed inst res (zero_extend w) s_npc s_ex hvalid (hpc_dec.trans hpc_n)
          hha_s (pccTagged_of_noncap hpc_n.1 hpcc_dec) hex hrun

/-- Mode-specific policy plugging U-mode and S-mode (without `PCC.ASR`) into the shared
    `try_step_sandbox_trichotomy_core` proof. -/
private structure SandboxModeSpec (SandboxPAddr : BitVec 64 → Prop) (Auth : AuthoritySet)
    (s0 : State) (htag : TagRamContract) where
  Inv : State → Prop
  UtidcRel : State → State → Prop
  utidc_of_eq : ∀ {sa sb}, sb.regs.get? Register.utidc = sa.regs.get? Register.utidc → UtidcRel sa sb
  utidc_trans : ∀ {sa sb sc}, UtidcRel sb sc → UtidcRel sa sb → UtidcRel sa sc
  toCore : ∀ {s}, Inv s → CoreSandboxInv Auth SandboxPAddr s0 s
  ofStep : ∀ {s s'}, Inv s → FullUnprivInvOn SandboxPAddr Auth s s' → CtrlRegsEq s s' →
    TlbSubset s0 s' → MemTagsEqOutside SandboxPAddr s s' → UtidcRel s s' → Inv s'
  ofPureCtrl : ∀ {s s'}, Inv s → PureCtrlStep s s' → Inv s'
  insertHart : ∀ {s}, Inv s → ∀ hs : HartState, Inv { s with regs := s.regs.insert Register.hart_state hs }
  tickPc : ∀ {s s'}, Inv s → (tick_pc ()).run s = .ok () s' → Inv s'
  execNonSentry : ∀ (inst : instruction) (res : ExecutionResult) (s s' : State),
    isSentryJumpInstr inst = false → ValidMemWidthInstr inst →
    Inv s → PccTagged s → (execute inst).run s = .ok res s' →
    FullUnprivInvOn SandboxPAddr Auth s s' ∧ CtrlRegsEq s s' ∧
    TlbSubset s0 s' ∧ MemTagsEqOutside SandboxPAddr s s' ∧ UtidcRel s s'

private theorem try_step_sandbox_trichotomy_core
    {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (M : SandboxModeSpec SandboxPAddr Auth s0 htag)
    (step_no : Nat) (exit_wait : Bool) (s s' : State) (b : Bool)
    (hinv : M.Inv s) (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    M.Inv s' ∨
    SentryEntryStateOn SandboxPAddr Auth s s' ∨
    (TrapEntryStateOn SandboxPAddr Auth s0 s' ∧ M.UtidcRel s s') := by
  have hdec := try_step_decompose hdu htag hplat step_no exit_wait s s' b (M.toCore hinv).noDebug hrun
  cases hdec with
  | waiting_stay hpc => exact Or.inl (M.ofPureCtrl hinv hpc)
  | waiting_retire s1 s2 s_tick hpc1 hs2 htick hpost =>
    have hinv2 : M.Inv s2 := hs2 ▸ M.insertHart (M.ofPureCtrl hinv hpc1) (.HART_ACTIVE ())
    exact Or.inl (M.ofPureCtrl (M.tickPc hinv2 htick) hpost)
  | waiting_illegal s1 s2 s3 ib hpc1 hs2 h3 htail =>
    have hinv2 : M.Inv s2 := hs2 ▸ M.insertHart (M.ofPureCtrl hinv hpc1) (.HART_ACTIVE ())
    have hha2 : s2.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by rw [hs2]; simp
    have hpre := PreTrapState.ofCore (M.toCore hinv2) hha2
    have hres := handle_illegal_try_step_tail htag hplat hpre ib b h3 htail
    have hu2 : s2.regs.get? Register.utidc = s.regs.get? Register.utidc := by
      rw [hs2]; simpa [Std.ExtDHashMap.get?_insert] using hpc1.1.utidc_eq
    exact Or.inr (Or.inr ⟨hres.2.1, M.utidc_trans (M.utidc_of_eq hres.2.2) (M.utidc_of_eq hu2)⟩)
  | illegal_tail s_mid s3 ib hpc_mid hha_mid h3 htail =>
    have hpre := PreTrapState.ofCore (M.toCore (M.ofPureCtrl hinv hpc_mid)) hha_mid
    have hres := handle_illegal_try_step_tail htag hplat hpre ib b h3 htail
    exact Or.inr (Or.inr ⟨hres.2.1, M.utidc_trans (M.utidc_of_eq hres.2.2) (M.utidc_of_eq hpc_mid.1.utidc_eq)⟩)
  | interrupt s1 s3 i dp hpc1 hha1 h3 htail =>
    have hpre := PreTrapState.ofCore (M.toCore (M.ofPureCtrl hinv hpc1)) hha1
    have hres := handle_interrupt_try_step_tail htag hplat hpre i dp b h3 htail
    exact Or.inr (Or.inr ⟨hres.2.1, M.utidc_trans (M.utidc_of_eq hres.2.2) (M.utidc_of_eq hpc1.1.utidc_eq)⟩)
  | fetch_cheri_err s_f s3 ty va hpc_f hha_f h3 htail =>
    have hpre := PreTrapState.ofCore (M.toCore (M.ofPureCtrl hinv hpc_f)) hha_f
    have hres := handle_cheri_exception_try_step_tail htag hplat hpre ty va b h3 htail
    exact Or.inr (Or.inr ⟨hres.2.1, M.utidc_trans (M.utidc_of_eq hres.2.2) (M.utidc_of_eq hpc_f.1.utidc_eq)⟩)
  | fetch_mem_err s_f s3 va e hpc_f hha_f h3 htail =>
    have hpre := PreTrapState.ofCore (M.toCore (M.ofPureCtrl hinv hpc_f)) hha_f
    have hres := handle_mem_exception_try_step_tail htag hplat hpre va e b h3 htail
    exact Or.inr (Or.inr ⟨hres.2.1, M.utidc_trans (M.utidc_of_eq hres.2.2) (M.utidc_of_eq hpc_f.1.utidc_eq)⟩)
  | executed inst res instbits s_npc s_ex hvalid hpre_ctrl hha_s hpcc_npc hex hdisp =>
    have hinv_pre := M.ofPureCtrl hinv hpre_ctrl
    have hfull_pre := hpre_ctrl.1.preserves_fullUnprivOn (M.toCore hinv).toFullUnprivSelf
    have hcm_pre := pureCtrlStep_to_ctrlTlbMem htag hpre_ctrl
    have hha_npc : s_npc.regs.get? Register.hart_state = some (.HART_ACTIVE ()) :=
      hpre_ctrl.1.2.1.2.2.symm.trans hha_s
    have hpre_and_u : PreTrapState SandboxPAddr Auth s0 s_ex ∧ M.UtidcRel s s_ex := by
      cases hns : isSentryJumpInstr inst with
      | true =>
        have hor := execute_sentryJump_full_or_sentry SandboxPAddr Auth s htag inst hns s_npc res s_ex hfull_pre hcm_pre hex
        exact ⟨PreTrapState.ofOrSentry (M.toCore hinv) hha_s hor, M.utidc_of_eq hor.2.2.2.2.2.2.2.2⟩
      | false =>
        obtain ⟨hf, hc, ht, hm, hu⟩ := M.execNonSentry inst res s_npc s_ex hns hvalid hinv_pre hpcc_npc hex
        exact ⟨PreTrapState.ofFullUnpriv (M.toCore hinv_pre) hha_npc hf hc ht hm,
               M.utidc_trans hu (M.utidc_of_eq hpre_ctrl.1.utidc_eq)⟩
    obtain ⟨hpre_of_ex, hu_ex⟩ := hpre_and_u
    unfold tryStepDispatch at hdisp
    cases res with
    | Retire_Success u =>
      cases u; dsimp only at hdisp
      sail_step hdisp => _, s3, h3
      sail_step h3 => _, s_hs3, hhs3
      obtain ⟨_, hs_hs3⟩ := readReg_ok_elim hhs3; rw [hs_hs3] at h3
      rw [(sail_assert_ok_elim h3).2] at hdisp
      unfold tryStepTail at hdisp
      sail_step hdisp => hs_end, s_end, hend
      obtain ⟨hget_end, hs_end⟩ := readReg_ok_elim hend; rw [hs_end] at hdisp
      cases hns : isSentryJumpInstr inst with
      | false =>
        obtain ⟨hf, hc, ht, hm, hu⟩ := M.execNonSentry inst (.Retire_Success ()) s_npc s_ex hns hvalid hinv_pre hpcc_npc hex
        have hinv_ex := M.ofStep hinv_pre hf hc ht hm hu
        have hha_ex : s_ex.regs.get? Register.hart_state = some (.HART_ACTIVE ()) :=
          hf.1.2.2.2.2.2.symm.trans hha_npc
        rw [hha_ex] at hget_end; cases hget_end
        sail_step hdisp => _, s_tick, htick
        exact Or.inl (M.ofPureCtrl (M.tickPc hinv_ex htick) (pureCtrlRel_try_step_post_tick htag true s_tick b s' hdisp))
      | true =>
        have hor_ex := execute_sentryJump_full_or_sentry SandboxPAddr Auth s htag inst hns s_npc (.Retire_Success ()) s_ex hfull_pre hcm_pre hex
        have hha_ex : s_ex.regs.get? Register.hart_state = some (.HART_ACTIVE ()) :=
          hor_ex.2.2.2.1.2.2.symm.trans hha_s
        rw [hha_ex] at hget_end; cases hget_end
        sail_step hdisp => _, s_tick, htick
        have hent_tick := tick_pc_or_sentry SandboxPAddr Auth s htag s_ex () s_tick hor_ex htick
        exact Or.inr (Or.inl ((pureCtrlRel_try_step_post_tick htag true s_tick b s' hdisp).preserves_sentryEntryStateOn hent_tick))
    | Trap t =>
      rcases t with ⟨priv, ctl, pc⟩
      have hnx := execute_not_xret_trap inst s_npc (.Trap (priv, ctl, pc)) s_ex hex
      cases ctl with
      | CTL_MRET _ => cases hnx
      | CTL_SRET _ => cases hnx
      | CTL_TRAP e =>
        dsimp only at hdisp; sail_step hdisp => _, s3, h3
        sail_step h3 => newPc, s_eh, heh
        have htail := exception_handler_trap_try_step_tail htag hplat hpre_of_ex priv e pc newPc b heh h3 hdisp
        exact Or.inr (Or.inr ⟨htail.2.1, M.utidc_trans (M.utidc_of_eq htail.2.2) hu_ex⟩)
    | Memory_Exception m =>
      dsimp only at hdisp; sail_step hdisp => _, s3, h3
      have htail := handle_mem_exception_try_step_tail htag hplat hpre_of_ex m.1 m.2 b h3 hdisp
      exact Or.inr (Or.inr ⟨htail.2.1, M.utidc_trans (M.utidc_of_eq htail.2.2) hu_ex⟩)
    | Illegal_Instruction u =>
      cases u; dsimp only at hdisp; sail_step hdisp => _, s3, h3
      have htail := handle_illegal_try_step_tail htag hplat hpre_of_ex instbits b h3 hdisp
      exact Or.inr (Or.inr ⟨htail.2.1, M.utidc_trans (M.utidc_of_eq htail.2.2) hu_ex⟩)
    | Translate_Exception t =>
      dsimp only at hdisp; sail_step hdisp => _, s3, h3
      have htail := handle_translate_exception_try_step_tail htag hplat hpre_of_ex t.1 t.2.1 b h3 hdisp
      exact Or.inr (Or.inr ⟨htail.2.1, M.utidc_trans (M.utidc_of_eq htail.2.2) hu_ex⟩)
    | CHERI_Exception c =>
      dsimp only at hdisp; sail_step hdisp => _, s3, h3
      have htail := handle_cheri_exception_try_step_tail htag hplat hpre_of_ex c.1 c.2 b h3 hdisp
      exact Or.inr (Or.inr ⟨htail.2.1, M.utidc_trans (M.utidc_of_eq htail.2.2) hu_ex⟩)
    | Enter_Wait wr =>
      have hns : isSentryJumpInstr inst = false := by
        cases hb : isSentryJumpInstr inst with
        | false => rfl
        | true => exact False.elim (execute_sentryJump_ne_enterWait inst hb s_npc wr s_ex hex)
      obtain ⟨hf, hc, ht, hm, hu⟩ := M.execNonSentry inst (.Enter_Wait wr) s_npc s_ex hns hvalid hinv_pre hpcc_npc hex
      have hinv_ex := M.ofStep hinv_pre hf hc ht hm hu
      have hha_ex : s_ex.regs.get? Register.hart_state = some (.HART_ACTIVE ()) :=
        hf.1.2.2.2.2.2.symm.trans hha_npc
      dsimp only at hdisp
      cases hw : wait_is_nop wr with
      | true =>
        simp only [hw, ↓reduceIte] at hdisp
        sail_step hdisp => _, s3, h3
        sail_step h3 => _, s_hs3, hhs3
        obtain ⟨_, hs_hs3⟩ := readReg_ok_elim hhs3; rw [hs_hs3] at h3
        rw [(sail_assert_ok_elim h3).2] at hdisp
        unfold tryStepTail at hdisp
        sail_step hdisp => hs_end, s_end, hend
        obtain ⟨hget_end, hs_end⟩ := readReg_ok_elim hend; rw [hs_end] at hdisp
        rw [hha_ex] at hget_end; cases hget_end
        sail_step hdisp => _, s_tick, htick
        exact Or.inl (M.ofPureCtrl (M.tickPc hinv_ex htick) (pureCtrlRel_try_step_post_tick htag true s_tick b s' hdisp))
      | false =>
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hdisp
        unfold get_config_print_instr at hdisp
        simp only [Bool.false_eq_true, ↓reduceIte] at hdisp
        sail_step hdisp => _, s3, h3
        have hs3 := writeReg_ok_elim h3; subst hs3
        unfold tryStepTail at hdisp
        sail_step hdisp => hs_end, s_end, hend
        obtain ⟨hget_end, hs_end⟩ := readReg_ok_elim hend; rw [hs_end] at hdisp
        have hwait : ({ s_ex with regs := s_ex.regs.insert Register.hart_state (.HART_WAITING (wr, instbits)) }).regs.get? Register.hart_state =
            some (.HART_WAITING (wr, instbits)) := by simp
        rw [hwait] at hget_end; cases hget_end
        rw [← (pure_ok_iff.mp hdisp).2]
        exact Or.inl (M.insertHart hinv_ex (.HART_WAITING (wr, instbits)))
    | Ext_DataAddr_Check_Failure e =>
      dsimp only at hdisp; unfold ext_handle_data_check_error at hdisp; sail_step hdisp => _, s3, h3
      have htail := handle_cheri_exception_try_step_tail htag hplat hpre_of_ex e.cause e.addr b h3 hdisp
      exact Or.inr (Or.inr ⟨htail.2.1, M.utidc_trans (M.utidc_of_eq htail.2.2) hu_ex⟩)

/-- **Concrete U-Mode `try_step` Sandbox Trichotomy**:
    On Sail's `try_step`, starting from `UserSandboxInv Auth SandboxPAddr s0 s`,
    `InitialVmemSafe SandboxVAddr SandboxPAddr s0`, and `GranuleClosed SandboxPAddr`,
    every succeeding step lands in `UserSandboxInv`, `SentryEntryStateOn`, or
    `TrapEntryStateOn`. -/
theorem try_step_user_sandbox_trichotomy
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State)
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    UserSandboxInv Auth SandboxPAddr s0 s' ∨
    SentryEntryStateOn SandboxPAddr Auth s s' ∨
    TrapEntryStateOn SandboxPAddr Auth s0 s' := by
  let M : SandboxModeSpec SandboxPAddr Auth s0 htag := {
    Inv := UserSandboxInv Auth SandboxPAddr s0
    UtidcRel := fun _ _ => True
    utidc_of_eq := fun _ => trivial
    utidc_trans := fun _ _ => trivial
    toCore := fun h => h.core
    ofStep := fun h hf hc ht hm _ => h.ofStep hf hc ht hm
    ofPureCtrl := fun h hp => h.ofPureCtrlStep hp
    insertHart := fun h hs => h.insert_hart_state htag hs
    tickPc := fun h htick =>
      ⟨coreSandboxInv_tick_pc htag h.core htick,
       ((UnprivCapInv.fullUnprivOn SandboxPAddr Auth _ htag).tick_pc _ () _ h.core.toFullUnprivSelf htick).1.1.2.2.2.2.1.symm.trans h.privUser⟩
    execNonSentry := fun inst res sa sb hns hvalid hi _ hex => by
      obtain ⟨hf, hc, ht, hm⟩ := execute_user_non_sentry_preserves SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hvmem hva_bound hwrite_bound inst hns hvalid sa res sb hi hex
      exact ⟨hf, hc, hi.core.tlbSub.trans ht.toSubset, hm, trivial⟩
  }
  rcases try_step_sandbox_trichotomy_core hdu htag hplat M step_no exit_wait s s' b hinv hrun with
    h1 | h2 | ⟨h3, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- **U-mode `utidc` Preservation Without ASR**:
    When `AuthHasNoASR Auth`, every succeeding `try_step` from `UserSandboxInv`
    preserves `utidc` (including sentry jumps, traps, interrupts, and wait exits). -/
theorem try_step_user_no_asr_preserves_utidc
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State)
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  have htail_u : ∀ (retired : Bool) (sa sb : State) (ret : Bool),
      (tryStepTail retired).run sa = .ok ret sb →
      sb.regs.get? Register.utidc = sa.regs.get? Register.utidc := fun retired sa sb ret ht => by
    unfold tryStepTail at ht
    sail_step ht => hs, s_hs, hhs; rw [(readReg_ok_elim hhs).2] at ht
    cases hs with
    | HART_WAITING _ => rw [← (pure_ok_iff.mp ht).2]
    | HART_ACTIVE _ =>
      sail_step ht => _, s_t, htk
      have hu_t := (tick_pc_ctrlTlbMem htag sa sa () s_t ⟨CtrlRegsEq.refl _, TlbEq.refl _, MemTagsEq.refl _, rfl⟩ htk).1.2.2.2
      exact (pureCtrlRel_try_step_post_tick htag retired s_t ret sb ht).1.utidc_eq.trans hu_t
  cases try_step_decompose hdu htag hplat step_no exit_wait s s' b hinv.core.noDebug hrun with
  | waiting_stay hpc => exact hpc.1.utidc_eq
  | waiting_retire s1 s2 s_tick hpc1 hs2 htick hpost =>
    have hu2 : s2.regs.get? Register.utidc = s.regs.get? Register.utidc := by
      rw [hs2]; simpa [Std.ExtDHashMap.get?_insert] using hpc1.1.utidc_eq
    have hu_t := (tick_pc_ctrlTlbMem htag s2 s2 () s_tick ⟨CtrlRegsEq.refl _, TlbEq.refl _, MemTagsEq.refl _, rfl⟩ htick).1.2.2.2
    exact hpost.1.utidc_eq.trans (hu_t.trans hu2)
  | waiting_illegal s1 s2 s3 ib hpc1 hs2 h3 htail =>
    have hinv2 : UserSandboxInv Auth SandboxPAddr s0 s2 := hs2 ▸ (hinv.ofPureCtrlStep hpc1).insert_hart_state htag (.HART_ACTIVE ())
    have hha2 : s2.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by rw [hs2]; simp
    have hpre := PreTrapState.ofCore hinv2.core hha2
    have hu2 : s2.regs.get? Register.utidc = s.regs.get? Register.utidc := by
      rw [hs2]; simpa [Std.ExtDHashMap.get?_insert] using hpc1.1.utidc_eq
    exact (handle_illegal_try_step_tail htag hplat hpre ib b h3 htail).2.2.trans hu2
  | illegal_tail s_mid s3 ib hpc_mid hha_mid h3 htail =>
    have hpre := PreTrapState.ofCore (hinv.ofPureCtrlStep hpc_mid).core hha_mid
    exact (handle_illegal_try_step_tail htag hplat hpre ib b h3 htail).2.2.trans hpc_mid.1.utidc_eq
  | interrupt s1 s3 i dp hpc1 hha1 h3 htail =>
    have hpre := PreTrapState.ofCore (hinv.ofPureCtrlStep hpc1).core hha1
    exact (handle_interrupt_try_step_tail htag hplat hpre i dp b h3 htail).2.2.trans hpc1.1.utidc_eq
  | fetch_cheri_err s_f s3 ty va hpc_f hha_f h3 htail =>
    have hpre := PreTrapState.ofCore (hinv.ofPureCtrlStep hpc_f).core hha_f
    exact (handle_cheri_exception_try_step_tail htag hplat hpre ty va b h3 htail).2.2.trans hpc_f.1.utidc_eq
  | fetch_mem_err s_f s3 va e hpc_f hha_f h3 htail =>
    have hpre := PreTrapState.ofCore (hinv.ofPureCtrlStep hpc_f).core hha_f
    exact (handle_mem_exception_try_step_tail htag hplat hpre va e b h3 htail).2.2.trans hpc_f.1.utidc_eq
  | executed inst res instbits s_npc s_ex hvalid hpc_npc hha_s hpcc_pre hex hdisp =>
    have hinv_pre := hinv.ofPureCtrlStep hpc_npc
    have hu_ex : s_ex.regs.get? Register.utidc = s.regs.get? Register.utidc :=
      (execute_user_no_asr_preserves_utidc SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hno_asr hvmem hva_bound hwrite_bound inst hvalid s_npc res s_ex
        hinv_pre hpcc_pre hex).trans hpc_npc.1.utidc_eq
    have hpre_ex : PreTrapState SandboxPAddr Auth s0 s_ex := by
      cases hns : isSentryJumpInstr inst with
      | true =>
        exact PreTrapState.ofOrSentry hinv.core hha_s
          (execute_sentryJump_full_or_sentry SandboxPAddr Auth s htag inst hns s_npc res s_ex
            (hpc_npc.1.preserves_fullUnprivOn hinv.core.toFullUnprivSelf)
            (pureCtrlStep_to_ctrlTlbMem htag hpc_npc) hex)
      | false =>
        obtain ⟨hf, hc, ht, hm⟩ := execute_user_non_sentry_preserves SandboxVAddr SandboxPAddr Auth s0
          hdu htag hplat hgran hvmem hva_bound hwrite_bound inst hns hvalid s_npc res s_ex hinv_pre hex
        exact PreTrapState.ofFullUnpriv hinv_pre.core (hpc_npc.1.2.1.2.2.symm.trans hha_s)
          hf hc (hinv_pre.core.tlbSub.trans ht.toSubset) hm
    unfold tryStepDispatch at hdisp
    cases res with
    | Retire_Success u =>
      cases u; dsimp only at hdisp
      sail_step hdisp => _, s3, h3
      sail_step h3 => _, s_h, hh; rw [(readReg_ok_elim hh).2] at h3
      rw [(sail_assert_ok_elim h3).2] at hdisp
      exact (htail_u true s_ex s' b hdisp).trans hu_ex
    | Trap t =>
      rcases t with ⟨priv, ctl, pc⟩
      have hnx := execute_not_xret_trap inst s_npc (.Trap (priv, ctl, pc)) s_ex hex
      cases ctl with
      | CTL_MRET _ => cases hnx
      | CTL_SRET _ => cases hnx
      | CTL_TRAP e =>
        dsimp only at hdisp; sail_step hdisp => _, s3, h3
        sail_step h3 => newPc, s_eh, heh
        exact (exception_handler_trap_try_step_tail htag hplat hpre_ex priv e pc newPc b heh h3 hdisp).2.2.trans hu_ex
    | Memory_Exception m =>
      dsimp only at hdisp; sail_step hdisp => _, s3, h3
      exact (handle_mem_exception_try_step_tail htag hplat hpre_ex m.1 m.2 b h3 hdisp).2.2.trans hu_ex
    | Illegal_Instruction u =>
      cases u; dsimp only at hdisp; sail_step hdisp => _, s3, h3
      exact (handle_illegal_try_step_tail htag hplat hpre_ex instbits b h3 hdisp).2.2.trans hu_ex
    | Translate_Exception t =>
      dsimp only at hdisp; sail_step hdisp => _, s3, h3
      exact (handle_translate_exception_try_step_tail htag hplat hpre_ex t.1 t.2.1 b h3 hdisp).2.2.trans hu_ex
    | CHERI_Exception c =>
      dsimp only at hdisp; sail_step hdisp => _, s3, h3
      exact (handle_cheri_exception_try_step_tail htag hplat hpre_ex c.1 c.2 b h3 hdisp).2.2.trans hu_ex
    | Enter_Wait wr =>
      dsimp only at hdisp
      cases hw : wait_is_nop wr with
      | true =>
        simp only [hw, ↓reduceIte] at hdisp
        sail_step hdisp => _, s3, h3
        sail_step h3 => _, s_h, hh; rw [(readReg_ok_elim hh).2] at h3
        rw [(sail_assert_ok_elim h3).2] at hdisp
        exact (htail_u true s_ex s' b hdisp).trans hu_ex
      | false =>
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hdisp
        unfold get_config_print_instr at hdisp
        simp only [Bool.false_eq_true, ↓reduceIte] at hdisp
        sail_step hdisp => _, s3, h3
        rw [writeReg_ok_elim h3] at hdisp
        exact (htail_u false _ s' b hdisp).trans (by simpa [Std.ExtDHashMap.get?_insert] using hu_ex)
    | Ext_DataAddr_Check_Failure e =>
      dsimp only at hdisp; unfold ext_handle_data_check_error at hdisp; sail_step hdisp => _, s3, h3
      exact (handle_cheri_exception_try_step_tail htag hplat hpre_ex e.cause e.addr b h3 hdisp).2.2.trans hu_ex

/-! ### 7. Direct `try_step` Shared-RAM Global-Capability Preservation -/

private theorem trap_handler_preserves_ramOn {P : BitVec 64 → Prop} {Q : Capability → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64)
    (info : Option (BitVec 64)) :
    PreservesInv (RamCapsPredOn P Q) (trap_handler del_priv intr c pc info) := by
  have hnc_ram : ∀ {α : Type} {m : SailM α}, NonCapRel m → PreservesInv (RamCapsPredOn P Q) m :=
    fun hm s r s' hram hrun => ⟨(hm s r s' hrun).preserves_ramCapsPredOn hram, trivial⟩
  have hwr_ram : ∀ (r : Register) (v : RegisterType r), PreservesInv (RamCapsPredOn P Q) (writeReg r v) :=
    fun r v s _ s' hram hrun => by
      rw [writeReg_ok_elim hrun]; exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩
  have hrd_ram : ∀ (r : Register), PreservesInv (RamCapsPredOn P Q) (readReg r) :=
    fun r s _ s' hram hrun => by
      rw [(readReg_ok_elim hrun).2]; exact ⟨hram, trivial⟩
  have hptv : ∀ (dp : Privilege) (cause : BitVec 64),
      PreservesInv (RamCapsPredOn P Q) (prepare_trap_vector dp cause) := fun dp cause => by
    unfold prepare_trap_vector
    refine PreservesInv.bind (P := fun _ => True) ?_ fun tvec _ => ?_
    · cases dp with
      | Machine => exact hrd_ram .mtvec_y
      | Supervisor => exact hrd_ram .stvec_y
      | User => exact preservesInv_internal_error _ _ _ _
    · cases tvec_addr (Mk_Mtvec tvec.address) cause with
      | none => exact preservesInv_internal_error _ _ _ _
      | some addr =>
        refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
        refine PreservesInv.bind (hrd_ram .debug_mode_active) fun dbg _ => ?_
        cases dbg with
        | true => simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact PreservesInv.pure trivial
        | false =>
          simp only [Functions.not, Bool.not_false, ↓reduceIte]
          intro s _ s' hram hrun
          rw [set_next_pcc_ok_elim _ s s' hrun]
          exact ⟨ramCapsPredOn_of_regs_update htag s _ hram, trivial⟩
  have hext : PreservesInv (RamCapsPredOn P Q) (handle_trap_extension del_priv pc) := by
    unfold handle_trap_extension
    refine PreservesInv.bind (hrd_ram .debug_mode_active) fun dbg _ => ?_
    cases dbg with
    | true => simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact PreservesInv.pure trivial
    | false =>
      simp only [Functions.not, Bool.not_false, ↓reduceIte]
      refine PreservesInv.bind (hrd_ram .PCC) fun pcc _ => ?_
      refine PreservesInv.bind (pureSail_setCapAddr pcc pc).toPreservesInvAny fun pair _ => ?_
      cases del_priv with
      | Machine =>
        unfold set_mepc_y
        refine PreservesInv.bind (pureSail_convertInvalidAddrCap pair.2).toPreservesInvAny fun v1 _ => ?_
        refine PreservesInv.bind (by unfold legalize_epc_y; exact (pureSail_setCapAddrChecked_full v1 _ true).toPreservesInvAny) fun c' _ => ?_
        exact hwr_ram .mepc_y c'
      | Supervisor =>
        unfold set_sepc_y
        refine PreservesInv.bind (pureSail_convertInvalidAddrCap pair.2).toPreservesInvAny fun v1 _ => ?_
        refine PreservesInv.bind (by unfold legalize_epc_y; exact (pureSail_setCapAddrChecked_full v1 _ true).toPreservesInvAny) fun c' _ => ?_
        exact hwr_ram .sepc_y c'
      | User => exact preservesInv_internal_error _ _ _ _
  have hset_epc : ∀ (isM : Bool), PreservesInv (RamCapsPredOn P Q) (if isM then set_mepc pc else set_sepc pc) := fun isM => by
    cases isM with
    | true =>
      simp only [↓reduceIte]; unfold set_mepc
      refine PreservesInv.bind (hrd_ram .mepc_y) fun old _ => ?_
      refine PreservesInv.bind (pureSail_setCapCSRAddr old _).toPreservesInvAny fun c' _ => ?_
      exact hwr_ram .mepc_y c'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; unfold set_sepc
      refine PreservesInv.bind (hrd_ram .sepc_y) fun old _ => ?_
      refine PreservesInv.bind (pureSail_setCapCSRAddr old _).toPreservesInvAny fun c' _ => ?_
      exact hwr_ram .sepc_y c'
  unfold trap_handler get_config_print_platform
  refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.bind hext fun _ _ => PreservesInv.pure trivial
  cases del_priv with
  | User => exact preservesInv_internal_error _ _ _ _
  | Machine =>
    refine PreservesInv.bind (P := fun _ => True) (hrd_ram .mcause) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mcause _) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mcause) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mcause _) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mstatus) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mstatus) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mstatus _) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mstatus) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mstatus _) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mstatus) fun _ _ => ?_
    refine PreservesInv.bind (hnc_ram stateEq_cur_privilege.toNonCapRel) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mstatus _) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mtval _) fun _ _ => ?_
    refine PreservesInv.bind (hset_epc true) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .true_cur_privilege .Machine) fun _ _ => ?_
    refine PreservesInv.bind (hnc_ram (by noncap_auto)) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mcause) fun cause _ => ?_
    exact hptv .Machine cause
  | Supervisor =>
    refine PreservesInv.bind (P := fun _ => True) (hnc_ram (stateEq_currentlyEnabled .Ext_S).toNonCapRel) fun _ _ => ?_
    refine PreservesInv.bind (fun s _ s' hram hrun => by rw [(sail_assert_ok_elim hrun).2]; exact ⟨hram, trivial⟩) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .scause) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .scause _) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .scause) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .scause _) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mstatus) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mstatus) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mstatus _) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mstatus) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mstatus _) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .mstatus) fun _ _ => ?_
    refine PreservesInv.bind (P := fun _ => True) (by
      refine PreservesInv.bind (hnc_ram stateEq_cur_privilege.toNonCapRel) fun pv _ => ?_
      cases pv
      · exact PreservesInv.pure trivial
      · exact PreservesInv.pure trivial
      · exact preservesInv_internal_error _ _ _ _) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .mstatus _) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .stval _) fun _ _ => ?_
    refine PreservesInv.bind (hset_epc false) fun _ _ => ?_
    refine PreservesInv.bind (hwr_ram .true_cur_privilege .Supervisor) fun _ _ => ?_
    refine PreservesInv.bind (hnc_ram (by noncap_auto)) fun _ _ => ?_
    refine PreservesInv.bind (hrd_ram .scause) fun cause _ => ?_
    exact hptv .Supervisor cause

private theorem exception_handler_trap_preserves_ramOn {P : BitVec 64 → Prop} {Q : Capability → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (cur_priv : Privilege) (e : sync_exception) (pc : BitVec 64) :
    PreservesInv (RamCapsPredOn P Q) (exception_handler cur_priv (.CTL_TRAP e) pc) := by
  unfold exception_handler get_config_print_platform
  refine PreservesInv.bind (stateEq_exception_delegatee_sb e.trap cur_priv).toPreservesInv fun dp _ => ?_
  exact trap_handler_preserves_ramOn htag hplat dp false _ pc _

/-- Shared-RAM global-capability preservation over `try_step` from `CoreSandboxInv`. -/
private theorem try_step_core_preserves_ramGlobalOn
    (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State)
    (hinv : CoreSandboxInv Auth SandboxPAddr s0 s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    RamGlobalOn SharedPAddr s' := by
  have hnc_g : ∀ {α : Type} {m : SailM α}, NonCapRel m → PreservesInv (RamGlobalOn SharedPAddr) m :=
    fun hm sa r sb hr h => ⟨(hm sa r sb h).preserves_ramCapsPredOn hr, trivial⟩
  have hmem_trap : ∀ (va : virtaddr) (e : ExceptionType),
      PreservesInv (RamGlobalOn SharedPAddr) (handle_mem_exception va e) := fun va e => by
    cases va with | Virtaddr _ =>
    unfold handle_mem_exception
    refine PreservesInv.bind (hnc_g stateEq_cur_privilege.toNonCapRel) fun p _ => ?_
    refine PreservesInv.bind (hnc_g (NonCapRel.readReg Register.PC)) fun pc _ => ?_
    refine PreservesInv.bind (exception_handler_trap_preserves_ramOn htag hplat p _ pc) fun npc _ => ?_
    exact hnc_g (NonCapRel.set_next_pc htag npc)
  have hcheri_trap : ∀ (ty : CapCheckType) (va : virtaddr),
      PreservesInv (RamGlobalOn SharedPAddr) (handle_cheri_exception ty va) := fun ty va => by
    cases va with | Virtaddr _ =>
    unfold handle_cheri_exception get_config_print_platform
    refine PreservesInv.bind (hnc_g stateEq_cur_privilege.toNonCapRel) fun p _ => ?_
    refine PreservesInv.bind (hnc_g (NonCapRel.readReg Register.PC)) fun pc _ => ?_
    refine PreservesInv.bind (exception_handler_trap_preserves_ramOn htag hplat p _ pc) fun npc _ => ?_
    exact hnc_g (NonCapRel.set_next_pc htag npc)
  have htrans_trap : ∀ (va : virtaddr) (e : ExceptionType),
      PreservesInv (RamGlobalOn SharedPAddr) (handle_translate_exception va e) := fun va e => by
    cases va with | Virtaddr _ =>
    unfold handle_translate_exception
    refine PreservesInv.bind (hnc_g stateEq_cur_privilege.toNonCapRel) fun p _ => ?_
    refine PreservesInv.bind (hnc_g (NonCapRel.readReg Register.PC)) fun pc _ => ?_
    refine PreservesInv.bind (exception_handler_trap_preserves_ramOn htag hplat p _ pc) fun npc _ => ?_
    exact hnc_g (NonCapRel.set_next_pc htag npc)
  have hill_trap : ∀ (ib : BitVec 32),
      PreservesInv (RamGlobalOn SharedPAddr) (handle_illegal ib) := fun ib => by
    unfold handle_illegal
    refine PreservesInv.bind (hnc_g stateEq_cur_privilege.toNonCapRel) fun p _ => ?_
    refine PreservesInv.bind (hnc_g (NonCapRel.readReg Register.PC)) fun pc _ => ?_
    refine PreservesInv.bind (exception_handler_trap_preserves_ramOn htag hplat p _ pc) fun npc _ => ?_
    exact hnc_g (NonCapRel.set_next_pc htag npc)
  have hintr_trap : ∀ (i : InterruptType) (dp : Privilege),
      PreservesInv (RamGlobalOn SharedPAddr) (handle_interrupt i dp) := fun i dp => by
    unfold handle_interrupt
    refine PreservesInv.bind (hnc_g (NonCapRel.readReg Register.PC)) fun pc _ => ?_
    refine PreservesInv.bind (trap_handler_preserves_ramOn htag hplat dp true (interruptType_to_bits i) pc none) fun npc _ => ?_
    exact hnc_g (NonCapRel.set_next_pc htag npc)
  have htail_g : ∀ (retired : Bool) (sa sb : State) (ret : Bool),
      RamGlobalOn SharedPAddr sa → (tryStepTail retired).run sa = .ok ret sb →
      RamGlobalOn SharedPAddr sb := fun retired sa sb ret hg ht => by
    unfold tryStepTail at ht
    sail_step ht => hs, s_hs, hhs
    rw [(readReg_ok_elim hhs).2] at ht
    cases hs with
    | HART_WAITING _ => rw [← (pure_ok_iff.mp ht).2]; exact hg
    | HART_ACTIVE _ =>
      sail_step ht => _, s_t, htk
      have hg_t := (tick_pc_preserves_ramGlobalOn SharedPAddr htag sa () s_t hg htk).1
      exact (pureCtrlRel_try_step_post_tick htag retired s_t ret sb ht).1.preserves_ramCapsPredOn hg_t
  cases try_step_decompose hdu htag hplat step_no exit_wait s s' b hinv.noDebug hrun with
  | waiting_stay hpc => exact hpc.1.preserves_ramCapsPredOn hram
  | waiting_retire s1 s2 s_tick hpc1 hs2 htick hpost =>
    have hram2 : RamGlobalOn SharedPAddr s2 :=
      hs2 ▸ ramCapsPredOn_of_regs_update htag s1 _ (hpc1.1.preserves_ramCapsPredOn hram)
    have hg_t := (tick_pc_preserves_ramGlobalOn SharedPAddr htag s2 () s_tick hram2 htick).1
    exact hpost.1.preserves_ramCapsPredOn hg_t
  | waiting_illegal s1 s2 s3 ib hpc1 hs2 h3 htail =>
    have hram2 : RamGlobalOn SharedPAddr s2 :=
      hs2 ▸ ramCapsPredOn_of_regs_update htag s1 _ (hpc1.1.preserves_ramCapsPredOn hram)
    exact htail_g false s3 s' b (hill_trap ib s2 () s3 hram2 h3).1 htail
  | illegal_tail s_mid s3 ib hpc_mid _ h3 htail =>
    exact htail_g false s3 s' b (hill_trap ib s_mid () s3 (hpc_mid.1.preserves_ramCapsPredOn hram) h3).1 htail
  | interrupt s1 s3 i dp hpc1 _ h3 htail =>
    exact htail_g false s3 s' b (hintr_trap i dp s1 () s3 (hpc1.1.preserves_ramCapsPredOn hram) h3).1 htail
  | fetch_cheri_err s_f s3 ty va hpc_f _ h3 htail =>
    exact htail_g false s3 s' b (hcheri_trap ty va s_f () s3 (hpc_f.1.preserves_ramCapsPredOn hram) h3).1 htail
  | fetch_mem_err s_f s3 va e hpc_f _ h3 htail =>
    exact htail_g false s3 s' b (hmem_trap va e s_f () s3 (hpc_f.1.preserves_ramCapsPredOn hram) h3).1 htail
  | executed inst res instbits s_npc s_ex _ hpc_pre _ _ hex htail_all =>
    have hinv_pre := hinv.ofPureCtrlStep hpc_pre
    have hram_pre := hpc_pre.1.preserves_ramCapsPredOn hram
    have hram_ex := execute_all_preserves_ramGlobalOn Auth s_npc
      (ReverseTranslateOk SharedVAddr SharedPAddr) SharedVAddr SharedPAddr
      htag hplat hnoSL reverseTranslateOk_to_sharedAddrTranslation
      inst s_npc res s_ex hinv_pre.toFullUnprivSelf.1
      (hinv_pre.reverseTranslate hdu hvmem hshared) hram_pre hex
    unfold tryStepDispatch at htail_all
    cases res with
    | Retire_Success u =>
      cases u; dsimp only at htail_all
      sail_step htail_all => _, s3, h3
      sail_step h3 => _, s_h, hh; rw [(readReg_ok_elim hh).2] at h3
      rw [(sail_assert_ok_elim h3).2] at htail_all
      exact htail_g true s_ex s' b hram_ex htail_all
    | Trap t =>
      rcases t with ⟨priv, ctl, pc⟩
      have hnx := execute_not_xret_trap inst s_npc (.Trap (priv, ctl, pc)) s_ex hex
      cases ctl with
      | CTL_MRET _ => cases hnx
      | CTL_SRET _ => cases hnx
      | CTL_TRAP e =>
        dsimp only at htail_all
        sail_step htail_all => _, s3, h3
        sail_step h3 => npc, s_eh, heh
        have hg_eh := (exception_handler_trap_preserves_ramOn htag hplat priv e pc s_ex npc s_eh hram_ex heh).1
        have hg3 := (hnc_g (NonCapRel.set_next_pc htag npc) s_eh () s3 hg_eh h3).1
        exact htail_g false s3 s' b hg3 htail_all
    | Memory_Exception m =>
      dsimp only at htail_all; sail_step htail_all => _, s3, h3
      exact htail_g false s3 s' b (hmem_trap m.1 m.2 s_ex () s3 hram_ex h3).1 htail_all
    | Illegal_Instruction u =>
      cases u; dsimp only at htail_all; sail_step htail_all => _, s3, h3
      exact htail_g false s3 s' b (hill_trap instbits s_ex () s3 hram_ex h3).1 htail_all
    | Translate_Exception t =>
      dsimp only at htail_all; sail_step htail_all => _, s3, h3
      exact htail_g false s3 s' b (htrans_trap t.1 t.2.1 s_ex () s3 hram_ex h3).1 htail_all
    | CHERI_Exception c =>
      dsimp only at htail_all; sail_step htail_all => _, s3, h3
      exact htail_g false s3 s' b (hcheri_trap c.1 c.2 s_ex () s3 hram_ex h3).1 htail_all
    | Enter_Wait wr =>
      dsimp only at htail_all
      cases hw : wait_is_nop wr with
      | true =>
        simp only [hw, ↓reduceIte] at htail_all
        sail_step htail_all => _, s3, h3
        sail_step h3 => _, s_h, hh; rw [(readReg_ok_elim hh).2] at h3
        rw [(sail_assert_ok_elim h3).2] at htail_all
        exact htail_g true s_ex s' b hram_ex htail_all
      | false =>
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at htail_all
        unfold get_config_print_instr at htail_all
        simp only [Bool.false_eq_true, ↓reduceIte] at htail_all
        sail_step htail_all => _, s3, h3
        rw [writeReg_ok_elim h3] at htail_all
        exact htail_g false _ s' b (ramCapsPredOn_of_regs_update htag s_ex _ hram_ex) htail_all
    | Ext_DataAddr_Check_Failure e =>
      dsimp only at htail_all; unfold ext_handle_data_check_error at htail_all
      sail_step htail_all => _, s3, h3
      exact htail_g false s3 s' b (hcheri_trap e.cause e.addr s_ex () s3 hram_ex h3).1 htail_all

/-- Shared induction turning a single-step `try_step` trichotomy into a raw `TryStepTrace`
    containment-until-first-exit theorem. -/
private theorem try_step_trace_until_exit_of_trichotomy
    {Inv : State → Prop} {Exit : State → State → Prop}
    (htri : ∀ step_no exit_wait s b s',
      Inv s → (try_step step_no exit_wait).run s = .ok b s' → Inv s' ∨ Exit s s')
    {s0 s' : State} (hinit : Inv s0) (htrace : TryStepTrace s0 s') :
    Inv s' ∨ ∃ s_prev s_exit, Inv s_prev ∧ Exit s_prev s_exit ∧ TryStepTrace s_exit s' := by
  have go : ∀ {sa sb : State}, TryStepTrace sa sb → Inv sa →
      Inv sb ∨ ∃ s_prev s_exit, Inv s_prev ∧ Exit s_prev s_exit ∧ TryStepTrace s_exit sb := by
    intro sa sb htr hinv
    induction htr with
    | refl _ => exact Or.inl hinv
    | step step_no exit_wait b hrun hrest ih =>
      rcases htri step_no exit_wait _ b _ hinv hrun with hstay | hexit
      · exact ih hstay
      · exact Or.inr ⟨_, _, hinv, hexit, hrest⟩
  exact go htrace hinit

/-- **Direct `try_step` U-Mode Shared-RAM Global-Capability Preservation**:
    Starting from `UserSandboxInv Auth SandboxPAddr s0 s`,
    `InitialVmemSafe SandboxVAddr SandboxPAddr s0`, `InitialSharedVmemSafe SharedVAddr SharedPAddr s0`,
    and `RamGlobalOn SharedPAddr s`, every succeeding `try_step` preserves `RamGlobalOn SharedPAddr`. -/
theorem try_step_user_preserves_ramGlobalOn
    (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State)
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    RamGlobalOn SharedPAddr s' :=
  try_step_core_preserves_ramGlobalOn SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr Auth s0
    hdu htag hplat hvmem hshared hnoSL step_no exit_wait s b s' hinv.core hram hrun

/-! ### 8. Compositional U-Mode Contracts, `UserSandboxStep`, & Main Theorems -/

/-- **Compositional U-Mode Sentry Callee Contract**:
    Whenever the U-mode sandbox invokes a sealed sentry (landing in `SentryEntryStateOn`
    with exact entry address `v.address = c1.address`) and the callee returns in
    state `s_ret` (`calleeRel s_entry s_ret`), the callee re-establishes
    `UserSandboxInv Auth SandboxPAddr s0 s_ret`. -/
def UserSentryCalleeContract (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (calleeRel : State → State → Prop) : Prop :=
  ∀ s_base s_entry s_ret,
    UserSandboxInv Auth SandboxPAddr s0 s_base →
    SentryEntryStateOn SandboxPAddr Auth s_base s_entry →
    calleeRel s_entry s_ret →
    UserSandboxInv Auth SandboxPAddr s0 s_ret

/-- **Compositional U-Mode Trap Handler Contract**:
    Whenever hardware trap dispatch enters `TrapEntryStateOn SandboxPAddr Auth s0 s_trap`
    and the handler returns in state `s_ret` (`trapRel s_trap s_ret`), the handler
    re-establishes `UserSandboxInv Auth SandboxPAddr s0 s_ret`. Handlers may overwrite
    `mepc_y`/`sepc_y` and `mscratch_y`/`sscratch_y`, update `MPP`/`MPIE`/`MIE`/`SPP`/`SPIE`/`SIE`,
    and store private capabilities outside `SandboxPAddr`. -/
def UserTrapHandlerContract (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (trapRel : State → State → Prop) : Prop :=
  ∀ s_base s_trap s_ret,
    UserSandboxInv Auth SandboxPAddr s0 s_base →
    TrapEntryStateOn SandboxPAddr Auth s0 s_trap →
    trapRel s_trap s_ret →
    UserSandboxInv Auth SandboxPAddr s0 s_ret

/-- One step of U-mode sandbox execution over Sail's `try_step`:
    1. `hw_step`: a `try_step` that stays in the sandbox (`StayedInSandbox`).
    2. `sentry_call`: a `try_step` that enters `SentryEntryStateOn`, followed by `calleeRel`.
    3. `trap_call`: a `try_step` that enters `TrapEntryStateOn`, followed by `trapRel`. -/
inductive UserSandboxStep (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (calleeRel trapRel : State → State → Prop) :
    State → State → Prop
  | hw_step (step_no : Nat) (exit_wait : Bool) (b : Bool) (s s' : State) :
      (try_step step_no exit_wait).run s = .ok b s' →
      StayedInSandbox Auth s s' →
      UserSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s'
  | sentry_call (step_no : Nat) (exit_wait : Bool) (b : Bool) (s s_entry s_ret : State) :
      (try_step step_no exit_wait).run s = .ok b s_entry →
      SentryEntryStateOn SandboxPAddr Auth s s_entry →
      calleeRel s_entry s_ret →
      UserSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s_ret
  | trap_call (step_no : Nat) (exit_wait : Bool) (b : Bool) (s s_trap s_ret : State) :
      (try_step step_no exit_wait).run s = .ok b s_trap →
      TrapEntryStateOn SandboxPAddr Auth s0 s_trap →
      trapRel s_trap s_ret →
      UserSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s_ret

/-- Reflexive-transitive closure of `UserSandboxStep`. -/
inductive UserSandboxTrace (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (calleeRel trapRel : State → State → Prop) :
    State → State → Prop
  | refl (s : State) : UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s s
  | step {s s1 s2 : State} :
      UserSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s1 →
      UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s1 s2 →
      UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s s2

/-- Every succeeding `try_step` from `UserSandboxInv` lifts directly into one of the three
    `UserSandboxStep` constructors (for any reflexive `calleeRel`/`trapRel`). -/
theorem try_step_yields_userSandboxStep
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee_refl : ∀ x, calleeRel x x)
    (htrap_refl : ∀ x, trapRel x x)
    (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State)
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    UserSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s' := by
  rcases try_step_user_sandbox_trichotomy SandboxVAddr SandboxPAddr Auth s0
    hdu htag hplat hgran hvmem hva_bound hwrite_bound step_no exit_wait s b s' hinv hrun with
    hstay | hent | htrap
  · exact .hw_step step_no exit_wait b s s' hrun
      ⟨fun v hv => (hstay.core.bounded .PCC v hv).1,
       fun v hv => hstay.core.bounded .nextPCC v hv,
       hstay.core.privEq.trans hinv.core.privEq.symm,
       hinv.core.ctrl.2.symm.trans hstay.core.ctrl.2⟩
  · exact .sentry_call step_no exit_wait b s s' s' hrun hent (hcallee_refl s')
  · exact .trap_call step_no exit_wait b s s' s' hrun htrap (htrap_refl s')

/-- Single-step compositional U-mode sandbox isolation theorem over `UserSandboxStep`. -/
theorem user_sandbox_step_isolation
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap : UserTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    {s s' : State}
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s)
    (hstep : UserSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s') :
    UserSandboxInv Auth SandboxPAddr s0 s' := by
  cases hstep with
  | hw_step step_no exit_wait b _ _ hrun hstayed =>
    rcases try_step_user_sandbox_trichotomy SandboxVAddr SandboxPAddr Auth s0
      hdu htag hplat hgran hvmem hva_bound hwrite_bound step_no exit_wait s b s' hinv hrun with
      hstay | hent | htr
    · exact hstay
    · exact hent.toUserSandboxInv_of_inAuth hinv hstayed.1 hstayed.2.1
    · exact htr.toUserSandboxInv_of_stayed hinv hstayed
  | sentry_call _ _ _ _ s_entry _ _ hent hrel =>
    exact hcallee s s_entry s' hinv hent hrel
  | trap_call _ _ _ _ s_trap _ _ htr hrel =>
    exact htrap s s_trap s' hinv htr hrel

/-- **Concrete U-Mode Region-Scoped Sandboxing Trace Theorem**:
    Across any finite `UserSandboxTrace` over Sail's `try_step`, `UserSandboxInv Auth SandboxPAddr s0`
    is preserved at every step given `InitialVmemSafe`, `UserSentryCalleeContract`,
    and `UserTrapHandlerContract`. -/
theorem user_sandbox_isolation_trace
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap : UserTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    (hinit : UserSandboxInv Auth SandboxPAddr s0 s0)
    {s' : State}
    (htrace : UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s') :
    UserSandboxInv Auth SandboxPAddr s0 s' := by
  have go : ∀ {sa sb : State},
      UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel sa sb →
      UserSandboxInv Auth SandboxPAddr s0 sa → UserSandboxInv Auth SandboxPAddr s0 sb := by
    intro sa sb htr hinv
    induction htr with
    | refl _ => exact hinv
    | step hstep _ ih =>
      exact ih (user_sandbox_step_isolation SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hvmem hva_bound hwrite_bound calleeRel trapRel hcallee htrap hinv hstep)
  exact go htrace hinit

/-- **Concrete U-Mode Sandboxing + Local-Capability (`G`/`SL`) Non-Leakage Trace Theorem**:
    Over Sail's `try_step`, combines virtual-memory sandboxing (`SandboxVAddr`/`SandboxPAddr`)
    with shared-memory non-leakage (`SharedVAddr`/`SharedPAddr`). -/
theorem user_sandbox_local_non_leakage
    (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap : UserTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    (hcallee_loc : ∀ s1 s2, RamGlobalOn SharedPAddr s1 → calleeRel s1 s2 → RamGlobalOn SharedPAddr s2)
    (htrap_loc : ∀ s1 s2, RamGlobalOn SharedPAddr s1 → trapRel s1 s2 → RamGlobalOn SharedPAddr s2)
    (hinit : UserSandboxInv Auth SandboxPAddr s0 s0)
    (hglob0 : RamGlobalOn SharedPAddr s0)
    {s' : State}
    (htrace : UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s') :
    UserSandboxInv Auth SandboxPAddr s0 s' ∧ RamGlobalOn SharedPAddr s' := by
  have go : ∀ {sa sb : State},
      UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel sa sb →
      UserSandboxInv Auth SandboxPAddr s0 sa → RamGlobalOn SharedPAddr sa →
      UserSandboxInv Auth SandboxPAddr s0 sb ∧ RamGlobalOn SharedPAddr sb := by
    intro sa sb htr hinv hglob
    induction htr with
    | refl _ => exact ⟨hinv, hglob⟩
    | step hstep _ ih =>
      have hinv' := user_sandbox_step_isolation SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hvmem hva_bound hwrite_bound calleeRel trapRel hcallee htrap hinv hstep
      cases hstep with
      | hw_step step_no exit_wait b _ _ hrun _ =>
        exact ih hinv' (try_step_user_preserves_ramGlobalOn SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr
          Auth s0 hdu htag hplat hvmem hshared hnoSL step_no exit_wait _ b _ hinv hglob hrun)
      | sentry_call step_no exit_wait b _ s_entry _ hrun _ hrel =>
        have hg_ent := try_step_user_preserves_ramGlobalOn SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr
          Auth s0 hdu htag hplat hvmem hshared hnoSL step_no exit_wait _ b s_entry hinv hglob hrun
        exact ih hinv' (hcallee_loc s_entry _ hg_ent hrel)
      | trap_call step_no exit_wait b _ s_trap _ hrun _ hrel =>
        have hg_tr := try_step_user_preserves_ramGlobalOn SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr
          Auth s0 hdu htag hplat hvmem hshared hnoSL step_no exit_wait _ b s_trap hinv hglob hrun
        exact ih hinv' (htrap_loc s_trap _ hg_tr hrel)
  exact go htrace hinit hglob0

/-- **Global U-Mode No-`SL` Corollary**:
    When `Auth` holds no `SL`-capable capability, every tagged capability stored anywhere
    in RAM across any `UserSandboxTrace` is global (`g = 1#1`). -/
theorem user_sandbox_no_SL_ram_global
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (hnoSL : AuthHasNoSL Auth)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap : UserTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    (hcallee_loc : ∀ s1 s2, RamGlobalOn (fun _ => True) s1 → calleeRel s1 s2 → RamGlobalOn (fun _ => True) s2)
    (htrap_loc : ∀ s1 s2, RamGlobalOn (fun _ => True) s1 → trapRel s1 s2 → RamGlobalOn (fun _ => True) s2)
    (hinit : UserSandboxInv Auth SandboxPAddr s0 s0)
    (hglob0 : RamGlobalOn (fun _ => True) s0)
    {s' : State}
    (htrace : UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s') :
    UserSandboxInv Auth SandboxPAddr s0 s' ∧ RamGlobalOn (fun _ => True) s' :=
  user_sandbox_local_non_leakage
    SandboxVAddr SandboxPAddr (fun _ => True) (fun _ => True)
    Auth s0 hdu htag hplat hgran hvmem ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
    hva_bound hwrite_bound (hnoSL.toNoSLOn _)
    calleeRel trapRel hcallee htrap hcallee_loc htrap_loc hinit hglob0 htrace

/-- **Raw `TryStepTrace` U-Mode Containment Until First Exit**:
    Along a raw `TryStepTrace`, U-mode execution remains inside `UserSandboxInv Auth SandboxPAddr s0`
    until either the trace ends or the first step enters `SentryEntryStateOn` or `TrapEntryStateOn`. -/
theorem try_step_user_trace_until_exit
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (hinit : UserSandboxInv Auth SandboxPAddr s0 s0)
    {s' : State}
    (htrace : TryStepTrace s0 s') :
    UserSandboxInv Auth SandboxPAddr s0 s' ∨
    ∃ s_prev s_exit,
      UserSandboxInv Auth SandboxPAddr s0 s_prev ∧
      (SentryEntryStateOn SandboxPAddr Auth s_prev s_exit ∨
       TrapEntryStateOn SandboxPAddr Auth s0 s_exit) ∧
      TryStepTrace s_exit s' :=
  try_step_trace_until_exit_of_trichotomy
    (fun step_no exit_wait s b s' hinv hrun => by
      rcases try_step_user_sandbox_trichotomy SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hvmem hva_bound hwrite_bound step_no exit_wait s b s' hinv hrun with
        h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
    hinit htrace

/-- **Bare-Mode U-Mode Containment Until First Exit**:
    Specialization of `try_step_user_trace_until_exit` for Bare address translation
    (`satp.MODE = 0`), discharging `InitialVmemSafe R R s0` via `initialVmemSafe_of_bare`. -/
theorem user_sandbox_bare_trace_until_exit
    (R : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed R)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
    (hva_bound : AuthBoundedToVAddr Auth R)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth R)
    (hinit : UserSandboxInv Auth R s0 s0)
    {s' : State}
    (htrace : TryStepTrace s0 s') :
    UserSandboxInv Auth R s0 s' ∨
    ∃ s_prev s_exit,
      UserSandboxInv Auth R s0 s_prev ∧
      (SentryEntryStateOn R Auth s_prev s_exit ∨
       TrapEntryStateOn R Auth s0 s_exit) ∧
      TryStepTrace s_exit s' :=
  try_step_user_trace_until_exit R R Auth s0 hdu htag hplat hgran
    (initialVmemSafe_of_bare R s0 hbare) hva_bound hwrite_bound hinit htrace

/-! ### 9. S-Mode Without ASR: `SupervisorSandboxInv`, Trichotomy, & Compositional Theorems -/

/-- Concrete S-mode sandbox invariant over `CoreSandboxInv` for execution without `PCC.ASR`.
    In addition to `CoreSandboxInv`, pins `true_cur_privilege = .Supervisor`, bounds the
    S-mode-readable `stidc` CSR by `Auth`, and tracks `utidc` preservation relative to `s0`. -/
structure SupervisorSandboxInv (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 s : State) : Prop where
  core : CoreSandboxInv Auth SandboxPAddr s0 s
  privSupervisor : s.regs.get? Register.true_cur_privilege = some .Supervisor
  stidcBounded : ∀ c, s.regs.get? Register.stidc = some c → Auth.holds c
  utidcEq : s.regs.get? Register.utidc = s0.regs.get? Register.utidc

private theorem SupervisorSandboxInv.ofStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hstep : FullUnprivInvOn SandboxPAddr Auth s s')
    (hctrl : CtrlRegsEq s s')
    (htlb : TlbSubset s0 s')
    (hmem : MemTagsEqOutside SandboxPAddr s s')
    (hutidc : s'.regs.get? Register.utidc = s.regs.get? Register.utidc) :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' :=
  ⟨h.core.ofStep hstep hctrl htlb hmem,
   hstep.1.2.2.2.2.1.symm.trans h.privSupervisor,
   fun c hg => h.stidcBounded c ((hstep.1.2.2.1 .stidc rfl).symm.trans hg),
   hutidc.trans h.utidcEq⟩

private theorem SupervisorSandboxInv.ofRegionCtrlStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hstep : RegionCtrlStep SandboxPAddr s s') :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' :=
  h.ofStep (hstep.1.preserves_fullUnprivOn h.core.toFullUnprivSelf) hstep.2.1
    (h.core.tlbSub.trans hstep.2.2.1.toSubset) hstep.2.2.2 hstep.1.utidc_eq

private theorem SupervisorSandboxInv.ofPureCtrlStep {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s s' : State} (h : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hstep : PureCtrlStep s s') :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' :=
  h.ofRegionCtrlStep (hstep.toRegion SandboxPAddr)

private theorem SupervisorSandboxInv.insert_hart_state {Auth : AuthoritySet} {SandboxPAddr : BitVec 64 → Prop}
    {s0 s : State} (htag : TagRamContract) (hinv : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hs : HartState) :
    SupervisorSandboxInv Auth SandboxPAddr s0 { s with regs := s.regs.insert Register.hart_state hs } :=
  ⟨hinv.core.insert_hart_state htag hs,
   by simpa [Std.ExtDHashMap.get?_insert] using hinv.privSupervisor,
   fun c hg => hinv.stidcBounded c (by simpa [Std.ExtDHashMap.get?_insert] using hg),
   by simpa [Std.ExtDHashMap.get?_insert] using hinv.utidcEq⟩

/-- If `PCC` and `nextPCC` are both in `Auth` after `tick_pc`, a `SentryEntryStateOn`
    collapses directly back into `SupervisorSandboxInv`. -/
theorem SentryEntryStateOn.toSupervisorSandboxInv_of_inAuth {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s_base s' : State}
    (hbase : SupervisorSandboxInv Auth SandboxPAddr s0 s_base)
    (hent : SentryEntryStateOn SandboxPAddr Auth s_base s')
    (hpcc : ∀ v, s'.regs.get? Register.PCC = some v → Auth.holds v)
    (hnpcc : ∀ v, s'.regs.get? Register.nextPCC = some v → Auth.holds v) :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' := by
  refine ⟨⟨fun r v hget => ?_, hent.2.1, ?_, hent.2.2.2.2.1,
           hent.2.2.2.1.1.symm.trans hbase.core.noDebug,
           hbase.core.noDebug0,
           hent.2.2.2.1.2.1.symm.trans hbase.core.privEq,
           hbase.core.ctrl.trans hent.2.2.2.2.2.1,
           hbase.core.tlbSub.trans hent.2.2.2.2.2.2.1.toSubset,
           hbase.core.memOutside.trans hent.2.2.2.2.2.2.2.1⟩,
          hent.2.2.2.1.2.1.symm.trans hbase.privSupervisor,
          fun c hg => hbase.stidcBounded c ((hent.2.2.1 .stidc rfl).symm.trans hg),
          hent.2.2.2.2.2.2.2.2.trans hbase.utidcEq⟩
  · have hr := hent.1 r v hget
    cases r with
    | PCC => exact ⟨hpcc v hget, hr.2⟩
    | nextPCC => exact hnpcc v hget
    | _ => exact hr
  · intro r hr
    exact (hent.2.2.1 r (by cases r <;> simp [isPersistentPrivCapCsr, isPrivCapCsr] at hr ⊢)).trans
      (hbase.core.privCsrs r hr)

/-- If `s'` satisfies `TrapEntryStateOn`, `StayedInSandbox Auth s_base s'`, and preserves
    `utidc`, it collapses directly back into `SupervisorSandboxInv Auth SandboxPAddr s0 s'`. -/
theorem TrapEntryStateOn.toSupervisorSandboxInv_of_stayed {SandboxPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 s_base s' : State}
    (hbase : SupervisorSandboxInv Auth SandboxPAddr s0 s_base)
    (htrap : TrapEntryStateOn SandboxPAddr Auth s0 s')
    (hstayed : StayedInSandbox Auth s_base s')
    (hutidc : s'.regs.get? Register.utidc = s_base.regs.get? Register.utidc) :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' := by
  have hpriv_eq : s'.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege :=
    hstayed.2.2.1.trans hbase.core.privEq
  refine ⟨⟨fun r v hget => ?_, htrap.canonical, htrap.privCsrs, htrap.ram, htrap.noDebug,
    hbase.core.noDebug0, hpriv_eq,
    ⟨fun r hr => (htrap.ctrlRegs r hr), hbase.core.ctrl.2.trans hstayed.2.2.2⟩,
    htrap.tlbSub, htrap.memOutside⟩,
    hstayed.2.2.1.trans hbase.privSupervisor,
    fun c hg => hbase.stidcBounded c
      ((hbase.core.privCsrs .stidc rfl).symm ▸ (htrap.privCsrs .stidc rfl).symm.trans hg),
    hutidc.trans hbase.utidcEq⟩
  have hr := htrap.regs_bounded r v hget
  cases r with
  | PCC => exact ⟨hstayed.1 v hget, hr.2⟩
  | nextPCC => exact hstayed.2.1 v hget
  | _ => exact hr

private theorem execute_SRET_no_asr_illegal {Auth : AuthoritySet}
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

private theorem execute_SFENCE_VMA_supervisor_preserves (htag : TagRamContract)
    (s0 : State) (rs1 rs2 : regidx) (s : State) (res : ExecutionResult) (s' : State)
    (hpriv : s.regs.get? Register.true_cur_privilege = some .Supervisor)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (htlb : TlbSubset s0 s)
    (hrun : (execute_SFENCE_VMA rs1 rs2).run s = .ok res s') :
    NonCapStep s s' ∧ CtrlRegsEq s s' ∧ TlbSubset s0 s' ∧ MemTagsEq s s' := by
  obtain ⟨addr, asid, hinner⟩ := execute_SFENCE_VMA_inner rs1 rs2 s res s' hrun
  have hcur : (cur_privilege ()).run s = .ok .Supervisor s := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
  rw [esm_bind_ok hcur] at hinner
  sail_step hinner => ms, sms, hms
  rw [(readReg_ok_elim hms).2] at hinner
  split at hinner
  · rw [← (pure_ok_iff.mp hinner).2]
    exact ⟨NonCapStep.refl s, CtrlRegsEq.refl s, htlb, MemTagsEq.refl s⟩
  · sail_step hinner => _, s_fl, hfl
    rw [← (pure_ok_iff.mp hinner).2]
    exact flush_TLB_preserves_ctrl_mem_tlbSubset htag asid addr s0 s s_fl htlb hfl

/-- In S-mode without `PCC.ASR`, `doCSR` preserves `FullUnprivInvOn`, `CtrlRegsEq`, `TlbEq`,
    `MemTagsEq`, and `utidc`. -/
private theorem doCSR_supervisor_no_asr_preserves {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (hdu : Functions.plat_enable_dirty_update = false)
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
    have hs' := doCSR_requires_asr_eq hno_asr csr rs1 rd op isW isImm hreq s res s' hfull.1.1 hpcc_tag hrun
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
      rcases hcases with rfl | rfl | rfl
      · obtain ⟨rfl, hsok⟩ := check_CSR_priv_block (csr := 0x37F#12) (p := .Supervisor) (by decide) hok
        rw [hsok] at hrun
        simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
        exact hrun.2 ▸ ⟨hfull, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEq.refl s, rfl⟩
      · have hchk : PureCtrlStep s sok := (by pure_ctrl_auto : PureCtrlRel (check_CSR 0x17F#12 .Supervisor false)) s ok sok hok
        have hfull_ok := hchk.1.preserves_fullUnprivOn hfull
        cases ok with
        | false =>
          simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
          exact hrun.2 ▸ ⟨hfull_ok, hchk.2.1, hchk.2.2.1, hchk.2.2.2, hchk.1.utidc_eq⟩
        | true =>
          simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
          refine (handle_csr_op_readonly_tidc_preserves htag s 0x17F#12 (by decide) ?_ rs1 rd isImm op _ sok res s'
            ⟨hfull_ok, hchk.2.1, hchk.2.2.1, hchk.2.2.2, hchk.1.utidc_eq⟩ hrun).1
          intro _ sa c sa' hfa hra
          unfold read_ylen_csr at hra
          obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
          have hget_s : s.regs.get? Register.stidc = some c :=
            (hfa.1.1.2.2.1 .stidc rfl).symm.trans hget
          exact ⟨hfa, ⟨hstidc c hget_s, hfa.1.1.2.1 .stidc c hget⟩⟩
      · have hchk : PureCtrlStep s sok := (by pure_ctrl_auto : PureCtrlRel (check_CSR 0x07F#12 .Supervisor false)) s ok sok hok
        have hfull_ok := hchk.1.preserves_fullUnprivOn hfull
        cases ok with
        | false =>
          simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
          exact hrun.2 ▸ ⟨hfull_ok, hchk.2.1, hchk.2.2.1, hchk.2.2.2, hchk.1.utidc_eq⟩
        | true =>
          simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
          refine (handle_csr_op_readonly_tidc_preserves htag s 0x07F#12 (by decide) ?_ rs1 rd isImm op _ sok res s'
            ⟨hfull_ok, hchk.2.1, hchk.2.2.1, hchk.2.2.2, hchk.1.utidc_eq⟩ hrun).1
          intro _ sa c sa' hfa hra
          unfold read_ylen_csr at hra
          obtain ⟨hget, rfl⟩ := readReg_ok_elim hra
          exact ⟨hfa, ⟨hfa.1.1.1 .utidc c hget, hfa.1.1.2.1 .utidc c hget⟩⟩
    | false =>
      have hup : check_CSR_priv csr .User = true := by
        simpa [csrRequiresAsr, hz] using hreq
      unfold doCSR at hrun
      rw [esm_bind_ok hcur] at hrun
      sail_step hrun => ok, sok, hok
      have hchk : PureCtrlStep s sok := (by pure_ctrl_auto : PureCtrlRel (check_CSR csr .Supervisor isW)) s ok sok hok
      have hfull_ok := hchk.1.preserves_fullUnprivOn hfull
      cases ok with
      | false =>
        simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
        exact hrun.2 ▸ ⟨hfull_ok, hchk.2.1, hchk.2.2.1, hchk.2.2.2, hchk.1.utidc_eq⟩
      | true =>
        simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
        cases hyl : is_ylen_csr csr with
        | false =>
          unfold handle_csr_op at hrun
          simp only [hyl, Bool.false_eq_true, ↓reduceIte] at hrun
          have hp2 := pureCtrlRel_default_handle_csr_op_user_non_ylen hdu htag hplat csr hup hyl rs1 rd isImm op isW _ sok res s' hrun
          exact ⟨hp2.1.preserves_fullUnprivOn hfull_ok, hchk.2.1.trans hp2.2.1,
                 hchk.2.2.1.trans hp2.2.2.1, hchk.2.2.2.trans hp2.2.2.2,
                 hp2.1.utidc_eq.trans hchk.1.utidc_eq⟩
        | true =>
          rcases is_ylen_csr_user_cases csr hyl hup with rfl | rfl
          · exact (handle_csr_op_ddc_preserves hdu htag hplat s rs1 rd isImm op isW _ sok res s'
              ⟨hfull_ok, hchk.2.1, hchk.2.2.1, hchk.2.2.2, hchk.1.utidc_eq⟩ hrun).1
          · simp [isZstidCsrAddr] at hz

/-- All 383 non-sentry-jump instructions in S-mode with `AuthHasNoASR Auth` and `PccTagged s`
    preserve `FullUnprivInvOn`, `CtrlRegsEq`, `TlbSubset s0`, `MemTagsEqOutside SandboxPAddr`,
    and `utidc`. -/
private theorem execute_supervisor_non_sentry_preserves
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (instr : instruction) (hns : isSentryJumpInstr instr = false)
    (hvalid : ValidMemWidthInstr instr)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hpcc_tag : PccTagged s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInvOn SandboxPAddr Auth s s' ∧
    CtrlRegsEq s s' ∧ TlbSubset s0 s' ∧ MemTagsEqOutside SandboxPAddr s s' ∧
    s'.regs.get? Register.utidc = s.regs.get? Register.utidc := by
  have hfull := hinv.core.toFullUnprivSelf
  cases hnp : isPrivInstr instr with
  | true =>
    cases instr with
    | Make_instruction_M sub =>
      cases sub with
      | MRET arg =>
        rw [(execute_MRET_non_machine_illegal .Supervisor rfl arg s res s' hinv.privSupervisor hinv.core.noDebug hrun).2]
        exact ⟨hfull, CtrlRegsEq.refl s, hinv.core.tlbSub, MemTagsEqOutside.refl SandboxPAddr s, rfl⟩
      | _ => simp [isPrivInstr] at hnp
    | Make_instruction_S sub =>
      cases sub with
      | SRET arg =>
        rw [(execute_SRET_no_asr_illegal hno_asr arg s res s' hinv.core.bounded hpcc_tag hrun).2]
        exact ⟨hfull, CtrlRegsEq.refl s, hinv.core.tlbSub, MemTagsEqOutside.refl SandboxPAddr s, rfl⟩
      | _ => simp [isPrivInstr] at hnp
    | Make_instruction_C sub =>
      cases sub with
      | CSRReg arg =>
        obtain ⟨hf, hc, ht, hm, hu⟩ := doCSR_supervisor_no_asr_preserves hdu htag hplat hno_asr
          arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false s res s' hinv.privSupervisor hinv.core.noDebug hfull hinv.stidcBounded hpcc_tag hrun
        exact ⟨hf, hc, hinv.core.tlbSub.trans ht.toSubset, hm.toOutside SandboxPAddr, hu⟩
      | CSRImm arg =>
        obtain ⟨hf, hc, ht, hm, hu⟩ := doCSR_supervisor_no_asr_preserves hdu htag hplat hno_asr
          arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true s res s' hinv.privSupervisor hinv.core.noDebug hfull hinv.stidcBounded hpcc_tag hrun
        exact ⟨hf, hc, hinv.core.tlbSub.trans ht.toSubset, hm.toOutside SandboxPAddr, hu⟩
      | _ => simp [isPrivInstr] at hnp
    | _ => rename_i sub; cases sub <;> simp [isPrivInstr] at hnp
  | false =>
    cases hnf : isTlbFlushInstr instr with
    | true =>
      cases instr with
      | Make_instruction_S sub =>
        cases sub with
        | SFENCE_VMA arg =>
          obtain ⟨hnc, hc, ht, hm⟩ := execute_SFENCE_VMA_supervisor_preserves htag s0 arg.1 arg.2 s res s'
            hinv.privSupervisor hinv.core.noDebug hinv.core.tlbSub hrun
          exact ⟨hnc.preserves_fullUnprivOn hfull, hc, ht, hm.toOutside SandboxPAddr, hnc.utidc_eq⟩
        | SINVAL_VMA arg =>
          obtain ⟨hnc, hc, ht, hm⟩ := execute_SFENCE_VMA_supervisor_preserves htag s0 arg.1 arg.2 s res s'
            hinv.privSupervisor hinv.core.noDebug hinv.core.tlbSub hrun
          exact ⟨hnc.preserves_fullUnprivOn hfull, hc, ht, hm.toOutside SandboxPAddr, hnc.utidc_eq⟩
        | _ => simp [isTlbFlushInstr] at hnf
      | _ => rename_i sub; cases sub <;> simp [isTlbFlushInstr] at hnf
    | false =>
      have hpack := execute_unpriv_non_sentry_preserves SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hvmem hva_bound hwrite_bound instr hnp hnf hns hvalid s res s' hinv.core hrun
      exact ⟨hpack.1, hpack.2.1, hinv.core.tlbSub.trans hpack.2.2.1.toSubset, hpack.2.2.2.1, hpack.2.2.2.2⟩

/-- **Concrete S-Mode Without ASR `try_step` Sandbox Trichotomy**:
    On Sail's `try_step`, starting from `SupervisorSandboxInv Auth SandboxPAddr s0 s`
    with `AuthHasNoASR Auth`, `InitialVmemSafe SandboxVAddr SandboxPAddr s0`, and
    `GranuleClosed SandboxPAddr`, every succeeding step lands in `SupervisorSandboxInv`,
    `SentryEntryStateOn`, or `TrapEntryStateOn` with `utidc` preserved. -/
theorem try_step_supervisor_sandbox_trichotomy
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State)
    (hinv : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' ∨
    SentryEntryStateOn SandboxPAddr Auth s s' ∨
    (TrapEntryStateOn SandboxPAddr Auth s0 s' ∧ s'.regs.get? Register.utidc = s.regs.get? Register.utidc) := by
  let M : SandboxModeSpec SandboxPAddr Auth s0 htag := {
    Inv := SupervisorSandboxInv Auth SandboxPAddr s0
    UtidcRel := fun sa sb => sb.regs.get? Register.utidc = sa.regs.get? Register.utidc
    utidc_of_eq := fun h => h
    utidc_trans := fun h1 h2 => h1.trans h2
    toCore := fun h => h.core
    ofStep := fun h hf hc ht hm hu => h.ofStep hf hc ht hm hu
    ofPureCtrl := fun h hp => h.ofPureCtrlStep hp
    insertHart := fun h hs => h.insert_hart_state htag hs
    tickPc := fun h htick =>
      let htick_cm := (tick_pc_ctrlTlbMem htag _ _ () _
        ⟨CtrlRegsEq.refl _, TlbEq.refl _, MemTagsEq.refl _, rfl⟩ htick).1
      let hf_t := ((UnprivCapInv.fullUnprivOn SandboxPAddr Auth _ htag).tick_pc _ () _ h.core.toFullUnprivSelf htick).1
      ⟨coreSandboxInv_tick_pc htag h.core htick,
       hf_t.1.2.2.2.2.1.symm.trans h.privSupervisor,
       fun c hg => h.stidcBounded c ((hf_t.1.2.2.1 .stidc rfl).symm.trans hg),
       htick_cm.2.2.2.trans h.utidcEq⟩
    execNonSentry := fun inst res sa sb hns hvalid hi hpcc hex =>
      execute_supervisor_non_sentry_preserves SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hno_asr hvmem hva_bound hwrite_bound inst hns hvalid sa res sb hi hpcc hex
  }
  exact try_step_sandbox_trichotomy_core hdu htag hplat M step_no exit_wait s s' b hinv hrun

/-- **Direct `try_step` S-Mode Shared-RAM Global-Capability Preservation**:
    Starting from `SupervisorSandboxInv Auth SandboxPAddr s0 s`,
    `InitialVmemSafe SandboxVAddr SandboxPAddr s0`, `InitialSharedVmemSafe SharedVAddr SharedPAddr s0`,
    and `RamGlobalOn SharedPAddr s`, every succeeding `try_step` preserves `RamGlobalOn SharedPAddr`. -/
theorem try_step_supervisor_preserves_ramGlobalOn
    (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State)
    (hinv : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    RamGlobalOn SharedPAddr s' :=
  try_step_core_preserves_ramGlobalOn SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr Auth s0
    hdu htag hplat hvmem hshared hnoSL step_no exit_wait s b s' hinv.core hram hrun

/-- **Compositional S-Mode Sentry Callee Contract**:
    Whenever the S-mode sandbox invokes a sealed sentry and the callee returns in state
    `s_ret` (`calleeRel s_entry s_ret`), the callee re-establishes `SupervisorSandboxInv`. -/
def SupervisorSentryCalleeContract (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (calleeRel : State → State → Prop) : Prop :=
  ∀ s_base s_entry s_ret,
    SupervisorSandboxInv Auth SandboxPAddr s0 s_base →
    SentryEntryStateOn SandboxPAddr Auth s_base s_entry →
    calleeRel s_entry s_ret →
    SupervisorSandboxInv Auth SandboxPAddr s0 s_ret

/-- **Compositional S-Mode Trap Handler Contract**:
    Whenever hardware trap dispatch enters `TrapEntryStateOn` (with `utidc` preserved) and
    the handler returns in state `s_ret` (`trapRel s_trap s_ret`), the handler re-establishes
    `SupervisorSandboxInv`. -/
def SupervisorTrapHandlerContract (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (trapRel : State → State → Prop) : Prop :=
  ∀ s_base s_trap s_ret,
    SupervisorSandboxInv Auth SandboxPAddr s0 s_base →
    TrapEntryStateOn SandboxPAddr Auth s0 s_trap →
    s_trap.regs.get? Register.utidc = s_base.regs.get? Register.utidc →
    trapRel s_trap s_ret →
    SupervisorSandboxInv Auth SandboxPAddr s0 s_ret

/-- One step of S-mode sandbox execution (without `PCC.ASR`) over Sail's `try_step`:
    `hw_step`, `sentry_call`, or `trap_call`. -/
inductive SupervisorSandboxStep (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (calleeRel trapRel : State → State → Prop) :
    State → State → Prop
  | hw_step (step_no : Nat) (exit_wait : Bool) (b : Bool) (s s' : State) :
      (try_step step_no exit_wait).run s = .ok b s' →
      StayedInSandbox Auth s s' →
      s'.regs.get? Register.utidc = s.regs.get? Register.utidc →
      SupervisorSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s'
  | sentry_call (step_no : Nat) (exit_wait : Bool) (b : Bool) (s s_entry s_ret : State) :
      (try_step step_no exit_wait).run s = .ok b s_entry →
      SentryEntryStateOn SandboxPAddr Auth s s_entry →
      calleeRel s_entry s_ret →
      SupervisorSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s_ret
  | trap_call (step_no : Nat) (exit_wait : Bool) (b : Bool) (s s_trap s_ret : State) :
      (try_step step_no exit_wait).run s = .ok b s_trap →
      TrapEntryStateOn SandboxPAddr Auth s0 s_trap →
      s_trap.regs.get? Register.utidc = s.regs.get? Register.utidc →
      trapRel s_trap s_ret →
      SupervisorSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s_ret

/-- Reflexive-transitive closure of `SupervisorSandboxStep`. -/
inductive SupervisorSandboxTrace (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (calleeRel trapRel : State → State → Prop) :
    State → State → Prop
  | refl (s : State) : SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s s
  | step {s s1 s2 : State} :
      SupervisorSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s1 →
      SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s1 s2 →
      SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s s2

/-- Every succeeding `try_step` from `SupervisorSandboxInv` (with `AuthHasNoASR Auth`) lifts
    directly into one of the three `SupervisorSandboxStep` constructors. -/
theorem try_step_yields_supervisorSandboxStep
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee_refl : ∀ x, calleeRel x x)
    (htrap_refl : ∀ x, trapRel x x)
    (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State)
    (hinv : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    SupervisorSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s' := by
  rcases try_step_supervisor_sandbox_trichotomy SandboxVAddr SandboxPAddr Auth s0
    hdu htag hplat hgran hno_asr hvmem hva_bound hwrite_bound step_no exit_wait s b s' hinv hrun with
    hstay | hent | ⟨htrap, hutidc⟩
  · exact .hw_step step_no exit_wait b s s' hrun
      ⟨fun v hv => (hstay.core.bounded .PCC v hv).1,
       fun v hv => hstay.core.bounded .nextPCC v hv,
       hstay.core.privEq.trans hinv.core.privEq.symm,
       hinv.core.ctrl.2.symm.trans hstay.core.ctrl.2⟩
      (hstay.utidcEq.trans hinv.utidcEq.symm)
  · exact .sentry_call step_no exit_wait b s s' s' hrun hent (hcallee_refl s')
  · exact .trap_call step_no exit_wait b s s' s' hrun htrap hutidc (htrap_refl s')

/-- Single-step compositional S-mode sandbox isolation theorem over `SupervisorSandboxStep`. -/
theorem supervisor_sandbox_step_isolation
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : SupervisorSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap : SupervisorTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    {s s' : State}
    (hinv : SupervisorSandboxInv Auth SandboxPAddr s0 s)
    (hstep : SupervisorSandboxStep Auth SandboxPAddr s0 calleeRel trapRel s s') :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' := by
  cases hstep with
  | hw_step step_no exit_wait b _ _ hrun hstayed hutidc =>
    rcases try_step_supervisor_sandbox_trichotomy SandboxVAddr SandboxPAddr Auth s0
      hdu htag hplat hgran hno_asr hvmem hva_bound hwrite_bound step_no exit_wait s b s' hinv hrun with
      hstay | hent | ⟨htr, _⟩
    · exact hstay
    · exact hent.toSupervisorSandboxInv_of_inAuth hinv hstayed.1 hstayed.2.1
    · exact htr.toSupervisorSandboxInv_of_stayed hinv hstayed hutidc
  | sentry_call _ _ _ _ s_entry _ _ hent hrel =>
    exact hcallee s s_entry s' hinv hent hrel
  | trap_call _ _ _ _ s_trap _ _ htr hutidc hrel =>
    exact htrap s s_trap s' hinv htr hutidc hrel

/-- **Concrete S-Mode Without ASR Region-Scoped Sandboxing Trace Theorem**:
    Across any finite `SupervisorSandboxTrace` over Sail's `try_step`,
    `SupervisorSandboxInv Auth SandboxPAddr s0` is preserved at every step given
    `AuthHasNoASR Auth`, `InitialVmemSafe`, `SupervisorSentryCalleeContract`, and
    `SupervisorTrapHandlerContract`. -/
theorem supervisor_sandbox_isolation_trace
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : SupervisorSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap : SupervisorTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    (hinit : SupervisorSandboxInv Auth SandboxPAddr s0 s0)
    {s' : State}
    (htrace : SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s') :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' := by
  have go : ∀ {sa sb : State},
      SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel sa sb →
      SupervisorSandboxInv Auth SandboxPAddr s0 sa → SupervisorSandboxInv Auth SandboxPAddr s0 sb := by
    intro sa sb htr hinv
    induction htr with
    | refl _ => exact hinv
    | step hstep _ ih =>
      exact ih (supervisor_sandbox_step_isolation SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hno_asr hvmem hva_bound hwrite_bound calleeRel trapRel hcallee htrap hinv hstep)
  exact go htrace hinit

/-- **Concrete S-Mode Without ASR Sandboxing + Local-Capability (`G`/`SL`) Non-Leakage Trace Theorem**:
    Over Sail's `try_step`, combines virtual-memory sandboxing (`SandboxVAddr`/`SandboxPAddr`)
    with shared-memory non-leakage (`SharedVAddr`/`SharedPAddr`). -/
theorem supervisor_sandbox_local_non_leakage
    (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : SupervisorSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap : SupervisorTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    (hcallee_loc : ∀ s1 s2, RamGlobalOn SharedPAddr s1 → calleeRel s1 s2 → RamGlobalOn SharedPAddr s2)
    (htrap_loc : ∀ s1 s2, RamGlobalOn SharedPAddr s1 → trapRel s1 s2 → RamGlobalOn SharedPAddr s2)
    (hinit : SupervisorSandboxInv Auth SandboxPAddr s0 s0)
    (hglob0 : RamGlobalOn SharedPAddr s0)
    {s' : State}
    (htrace : SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s') :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' ∧ RamGlobalOn SharedPAddr s' := by
  have go : ∀ {sa sb : State},
      SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel sa sb →
      SupervisorSandboxInv Auth SandboxPAddr s0 sa → RamGlobalOn SharedPAddr sa →
      SupervisorSandboxInv Auth SandboxPAddr s0 sb ∧ RamGlobalOn SharedPAddr sb := by
    intro sa sb htr hinv hglob
    induction htr with
    | refl _ => exact ⟨hinv, hglob⟩
    | step hstep _ ih =>
      have hinv' := supervisor_sandbox_step_isolation SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hno_asr hvmem hva_bound hwrite_bound calleeRel trapRel hcallee htrap hinv hstep
      cases hstep with
      | hw_step step_no exit_wait b _ _ hrun _ _ =>
        exact ih hinv' (try_step_supervisor_preserves_ramGlobalOn SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr
          Auth s0 hdu htag hplat hvmem hshared hnoSL step_no exit_wait _ b _ hinv hglob hrun)
      | sentry_call step_no exit_wait b _ s_entry _ hrun _ hrel =>
        have hg_ent := try_step_supervisor_preserves_ramGlobalOn SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr
          Auth s0 hdu htag hplat hvmem hshared hnoSL step_no exit_wait _ b s_entry hinv hglob hrun
        exact ih hinv' (hcallee_loc s_entry _ hg_ent hrel)
      | trap_call step_no exit_wait b _ s_trap _ hrun _ _ hrel =>
        have hg_tr := try_step_supervisor_preserves_ramGlobalOn SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr
          Auth s0 hdu htag hplat hvmem hshared hnoSL step_no exit_wait _ b s_trap hinv hglob hrun
        exact ih hinv' (htrap_loc s_trap _ hg_tr hrel)
  exact go htrace hinit hglob0

/-- **Global S-Mode Without ASR No-`SL` Corollary**:
    When `Auth` holds no `ASR` and no `SL`-capable capability, every tagged capability stored
    anywhere in RAM across any `SupervisorSandboxTrace` is global (`g = 1#1`). -/
theorem supervisor_sandbox_no_SL_ram_global
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (hnoSL : AuthHasNoSL Auth)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : SupervisorSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap : SupervisorTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    (hcallee_loc : ∀ s1 s2, RamGlobalOn (fun _ => True) s1 → calleeRel s1 s2 → RamGlobalOn (fun _ => True) s2)
    (htrap_loc : ∀ s1 s2, RamGlobalOn (fun _ => True) s1 → trapRel s1 s2 → RamGlobalOn (fun _ => True) s2)
    (hinit : SupervisorSandboxInv Auth SandboxPAddr s0 s0)
    (hglob0 : RamGlobalOn (fun _ => True) s0)
    {s' : State}
    (htrace : SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s') :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' ∧ RamGlobalOn (fun _ => True) s' :=
  supervisor_sandbox_local_non_leakage
    SandboxVAddr SandboxPAddr (fun _ => True) (fun _ => True)
    Auth s0 hdu htag hplat hgran hno_asr hvmem ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
    hva_bound hwrite_bound (hnoSL.toNoSLOn _)
    calleeRel trapRel hcallee htrap hcallee_loc htrap_loc hinit hglob0 htrace

/-- **Raw `TryStepTrace` S-Mode Without ASR Containment Until First Exit**:
    Along a raw `TryStepTrace`, S-mode execution without `PCC.ASR` remains inside
    `SupervisorSandboxInv` until either the trace ends or the first step enters
    `SentryEntryStateOn` or `TrapEntryStateOn`. -/
theorem try_step_supervisor_trace_until_exit
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hno_asr : AuthHasNoASR Auth)
    (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (hinit : SupervisorSandboxInv Auth SandboxPAddr s0 s0)
    {s' : State}
    (htrace : TryStepTrace s0 s') :
    SupervisorSandboxInv Auth SandboxPAddr s0 s' ∨
    ∃ s_prev s_exit,
      SupervisorSandboxInv Auth SandboxPAddr s0 s_prev ∧
      (SentryEntryStateOn SandboxPAddr Auth s_prev s_exit ∨
       (TrapEntryStateOn SandboxPAddr Auth s0 s_exit ∧ s_exit.regs.get? Register.utidc = s_prev.regs.get? Register.utidc)) ∧
      TryStepTrace s_exit s' :=
  try_step_trace_until_exit_of_trichotomy
    (fun step_no exit_wait s b s' hinv hrun => by
      rcases try_step_supervisor_sandbox_trichotomy SandboxVAddr SandboxPAddr Auth s0
        hdu htag hplat hgran hno_asr hvmem hva_bound hwrite_bound step_no exit_wait s b s' hinv hrun with
        h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
    hinit htrace

/-- **Bare-Mode S-Mode Without ASR Containment Until First Exit**:
    Specialization of `try_step_supervisor_trace_until_exit` for Bare address translation
    (`satp.MODE = 0`), discharging `InitialVmemSafe R R s0` via `initialVmemSafe_of_bare`. -/
theorem supervisor_sandbox_bare_trace_until_exit
    (R : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State)
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed R)
    (hno_asr : AuthHasNoASR Auth)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
    (hva_bound : AuthBoundedToVAddr Auth R)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth R)
    (hinit : SupervisorSandboxInv Auth R s0 s0)
    {s' : State}
    (htrace : TryStepTrace s0 s') :
    SupervisorSandboxInv Auth R s0 s' ∨
    ∃ s_prev s_exit,
      SupervisorSandboxInv Auth R s0 s_prev ∧
      (SentryEntryStateOn R Auth s_prev s_exit ∨
       (TrapEntryStateOn R Auth s0 s_exit ∧ s_exit.regs.get? Register.utidc = s_prev.regs.get? Register.utidc)) ∧
      TryStepTrace s_exit s' :=
  try_step_supervisor_trace_until_exit R R Auth s0 hdu htag hplat hgran hno_asr
    (initialVmemSafe_of_bare R s0 hbare) hva_bound hwrite_bound hinit htrace

end CheriProofs
