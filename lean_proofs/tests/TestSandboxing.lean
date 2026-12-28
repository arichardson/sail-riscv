import CheriProofs.Sandboxing
import TestCommon
import TestVmemIsolation

/-!
# Regression Tests: Concrete U-Mode & S-Mode Sandboxing

Tests exercising `CheriProofs.Sandboxing`:
1. `sealed_sentry_not_closed_under_unseal`: concrete `AuthoritySet` containing
   a sealed sentry whose unsealing (`root_cap`) lies strictly outside `Auth`.
2. `leaky_trap_handler_breaks_sandbox`: a state where a trap handler leaves
   `root_cap` in `x1` violates `UserSandboxInv.core.bounded`.
3. `leaky_sentry_callee_breaks_sandbox`: a state where a sentry callee leaves
   `root_cap` in `x5` violates `UserSandboxInv.core.bounded`.
4. `trap_handler_clobbering_priv_csr_breaks_sandbox`: a state where a trap
   handler overwrites persistent CSR `mtvec_y` violates `TrapStablePrivCsrs`.
5. `compartment_superset_cap_in_other_ram_allowed`: concrete state where
   `root_cap` sits in another compartment's RAM (`0x90000000#64`) outside
   `SandboxPAddr` — `RamCapsBoundedOn` holds while global `RamCapsBounded` fails.
6. `real_trap_handler_updating_mepc_satisfies_contract`: realistic trap handler
   restoring `PCC`/`nextPCC`/`true_cur_privilege`/`mstatus` while updating
   `mepc_y` and `mscratch_y` satisfies `UserTrapHandlerContract`.
7. `trap_handler_escalating_privilege_breaks_sandbox`: a trap handler leaving
   `true_cur_privilege = .Machine` violates `CoreSandboxInv.privEq`.
8. `real_try_step_fetch_fault_reaches_trap_entry_state`: concrete U-mode state
   in Bare mode (`satp = 0#64`, `mstatus.SXL = 2#2`) executes Sail's
   `try_step` and `try_step_user_sandbox_trichotomy` classifies the resulting
   state as `TrapEntryStateOn`.
9. `supervisor_sfence_vma_without_asr_preserves_sandbox`: concrete S-mode
   `SFENCE.VMA (x0, x0)` without `PCC.ASR` retires, clears a live TLB entry,
   keeps `satp`, and preserves `SupervisorSandboxInv`.
10. `supervisor_with_asr_csrw_satp_breaks_sandbox`: concrete S-mode state with
    `PCC = root_cap` (`ASR = true`) executes `csrw satp, x0`, mutating `satp`
    to `0#64` and breaking `CtrlRegsEq` and `SupervisorSandboxInv`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests
open CheriProofs.Tests.VmemIsolation

namespace CheriProofs.Tests.Sandboxing

/-- A sealed sentry capability wrapping `root_cap`. -/
private def sealedRootSentry : Capability := { root_cap with sealed := true }

/-- Concrete sandbox authority set allowing untagged capabilities and capabilities
    bounded by `sealedRootSentry` (excluding unsealed `root_cap`). -/
private def sandboxAuth : AuthoritySet where
  holds c := c.tag = false ∨ capLeq c sealedRootSentry
  untagged _ ht := Or.inl ht
  downward c1 c2 hc2 hle := by
    rcases hc2 with ht2 | hle2
    · cases ht1 : c1.tag with
      | false => exact Or.inl rfl
      | true =>
        have := (hle ht1).1
        rw [ht2] at this
        cases this
    · exact Or.inr (capLeq_trans hle hle2)
  wellFormed c hc := by
    rcases hc with ht | hle
    · intro ht'; rw [ht] at ht'; cases ht'
    · intro ht'; exact (hle ht').2.1 ht'
  hasBounds c hc := by
    rcases hc with ht | hle
    · intro ht'; rw [ht] at ht'; cases ht'
    · intro ht'
      obtain ⟨b, _, _, _, hb, _, _, _⟩ := (hle ht').2.2.2.1
      exact ⟨b, _, hb⟩

private theorem root_cap_not_in_sandboxAuth : ¬ sandboxAuth.holds root_cap := by
  intro h
  rcases h with ht | hle
  · exact Bool.noConfusion ht
  · have hseal := (hle rfl).2.2.2.2.2.2 rfl
    rcases hseal with h | ⟨_, _, h⟩ <;> (have := congrArg Capability.sealed h; cases this)

/-- Test 1: `sandboxAuth` contains `sealedRootSentry` but not `unsealCap sealedRootSentry`. -/
theorem sealed_sentry_not_closed_under_unseal :
    sandboxAuth.holds sealedRootSentry ∧ ¬ sandboxAuth.holds (unsealCap sealedRootSentry) := by
  refine ⟨Or.inr fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl,
    ⟨0, 2 ^ 64, 0, 2 ^ 64, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩,
    ⟨_, _, rfl, rfl, permsLeq_refl _⟩,
    Nat.le_refl _, fun _ => Or.inl rfl⟩, ?_⟩
  have hunseal : unsealCap sealedRootSentry = root_cap := rfl
  rw [hunseal]
  exact root_cap_not_in_sandboxAuth

/-- Test 2: A trap handler that leaves `root_cap` in `x1` violates `UserSandboxInv.core.bounded`. -/
theorem leaky_trap_handler_breaks_sandbox (SandboxPAddr : BitVec 64 → Prop) (s0 : State) :
    let leakyTrap : State → State → Prop :=
      fun s s' => s' = { s with regs := s.regs.insert Register.x1 root_cap }
    ∃ s', leakyTrap s0 s' ∧ ¬ UserSandboxInv sandboxAuth SandboxPAddr s0 s' := by
  intro leakyTrap
  refine ⟨{ s0 with regs := s0.regs.insert Register.x1 root_cap }, rfl, fun hinv => ?_⟩
  have hget : ({ s0 with regs := s0.regs.insert Register.x1 root_cap }).regs.get? Register.x1 = some root_cap := by
    simp
  exact root_cap_not_in_sandboxAuth (hinv.core.bounded Register.x1 root_cap hget)

/-- Test 3: A sentry callee that leaves `root_cap` in `x5` violates `UserSandboxInv.core.bounded`. -/
theorem leaky_sentry_callee_breaks_sandbox (SandboxPAddr : BitVec 64 → Prop) (s0 : State) :
    let leakyCallee : State → State → Prop :=
      fun s_ent s_ret => s_ret = { s_ent with regs := s_ent.regs.insert Register.x5 root_cap }
    ∃ s_ret, leakyCallee s0 s_ret ∧ ¬ UserSandboxInv sandboxAuth SandboxPAddr s0 s_ret := by
  intro leakyCallee
  refine ⟨{ s0 with regs := s0.regs.insert Register.x5 root_cap }, rfl, fun hinv => ?_⟩
  have hget : ({ s0 with regs := s0.regs.insert Register.x5 root_cap }).regs.get? Register.x5 = some root_cap := by
    simp
  exact root_cap_not_in_sandboxAuth (hinv.core.bounded Register.x5 root_cap hget)

/-- Test 4: A trap handler that clobbers persistent CSR `mtvec_y` violates `TrapStablePrivCsrs`. -/
theorem trap_handler_clobbering_priv_csr_breaks_sandbox (SandboxPAddr : BitVec 64 → Prop) :
    let s0 : State := { (default : State) with regs := (default : State).regs.insert Register.mtvec_y null_cap }
    let clobberTrap : State → State → Prop :=
      fun s s' => s' = { s with regs := s.regs.insert Register.mtvec_y root_cap }
    ∃ s', clobberTrap s0 s' ∧ ¬ UserSandboxInv sandboxAuth SandboxPAddr s0 s' := by
  intro s0 clobberTrap
  refine ⟨{ s0 with regs := s0.regs.insert Register.mtvec_y root_cap }, rfl, fun hinv => ?_⟩
  have hpriv := hinv.core.privCsrs Register.mtvec_y (by decide)
  have h0 : s0.regs.get? Register.mtvec_y = some null_cap := by simp [s0]
  have h1 : ({ s0 with regs := s0.regs.insert Register.mtvec_y root_cap }).regs.get? Register.mtvec_y = some root_cap := by
    simp
  rw [h0, h1] at hpriv
  have htag := congrArg (fun opt => opt.map Capability.tag) hpriv
  exact Bool.noConfusion (Option.some.inj htag)

private def rootOtherBits : BitVec 128 :=
  capToMetadataBits root_cap +++ root_cap.address

/-- Test 5: Another compartment holds `root_cap` in RAM at `0x90000000#64` outside
    `SandboxPAddr := fun a => a ≠ 0x90000000#64`. -/
theorem compartment_superset_cap_in_other_ram_allowed :
    let SandboxPAddr : BitVec 64 → Prop := fun a => a ≠ 0x90000000#64
    let s0 : State := { (default : State) with mem := putBytes ∅ 0x90000000 rootOtherBits 16 }
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr 0x90000000#64))).run s0 = .ok true s0 →
    RamCapsBoundedOn SandboxPAddr sandboxAuth s0 ∧ ¬ RamCapsBounded sandboxAuth s0 := by
  intro SandboxPAddr s0 htag_other
  have hrb_other :
      (PreSail.readBytes 16 (0x90000000#64).toNat : SailM (BitVec 128 × Option Bool)).run s0 =
        .ok (rootOtherBits, none) s0 :=
    readBytes_of_mem_bytes (by omega) 0x90000000 rootOtherBits s0 fun i => putBytes_byte ∅ 0x90000000 rootOtherBits 16 i.val i.isLt
  have hdec : bitsToCap true rootOtherBits = root_cap := rfl
  refine ⟨?_, ?_⟩
  · intro addr v o hreg halign _ hrb
    have hmod : addr.toNat % 16 = 0 := aligned_toNat_mod16 addr halign
    have hne_nat : addr.toNat ≠ 0x90000000 := fun heq => hreg (BitVec.eq_of_toNat_eq heq)
    have hout : addr.toNat < 0x90000000 ∨ 0x90000000 + 16 ≤ addr.toNat := by omega
    have hnone : s0.mem[addr.toNat]? = none := by simpa [s0] using putBytes_outside ∅ 0x90000000 rootOtherBits 16 addr.toNat hout
    change (do
      let b ← PreSail.readByte addr.toNat
      let (bytes, bool) ← PreSail.readBytes 15 (addr.toNat + 1)
      have h : 8 * 15 + 8 = 8 * 16 := by omega
      pure (h ▸ bytes.append b, bool)).run s0 = _ at hrb
    sail_step hrb => b, s1, hb
    unfold PreSail.readByte at hb
    have hget : (get : SailM State).run s0 = .ok s0 s0 := rfl
    rw [esm_bind_ok hget, Std.ExtHashMap.get?_eq_getElem?, hnone] at hb
    simp [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hb
  · intro hglob
    have hhold : sandboxAuth.holds (bitsToCap true rootOtherBits) :=
      hglob 0x90000000#64 rootOtherBits none trivial (by decide) htag_other hrb_other
    rw [hdec] at hhold
    exact root_cap_not_in_sandboxAuth hhold

/-- Test 6: A realistic trap handler restoring `PCC`, `nextPCC`, `true_cur_privilege`,
    and `mstatus` while updating `mepc_y` and `mscratch_y` satisfies `UserTrapHandlerContract`. -/
theorem real_trap_handler_updating_mepc_satisfies_contract
    (SandboxPAddr : BitVec 64 → Prop) (s0 : State)
    (pcc0 npcc0 newEpc newScratch : Capability) (m0 : BitVec 64)
    (hpcc0 : s0.regs.get? Register.PCC = some pcc0)
    (hnpcc0 : s0.regs.get? Register.nextPCC = some npcc0)
    (hmst0 : s0.regs.get? Register.mstatus = some m0)
    (hinit : UserSandboxInv sandboxAuth SandboxPAddr s0 s0)
    (hwf_epc : capWellFormed newEpc) (hcan_epc : CapCanonical newEpc)
    (hwf_scr : capWellFormed newScratch) (hcan_scr : CapCanonical newScratch)
    (htag : TagRamContract) :
    let realTrap : State → State → Prop :=
      fun s_trap s_ret =>
        let r := s_trap.regs
        let r := r.insert Register.mepc_y newEpc
        let r := r.insert Register.mscratch_y newScratch
        let r := r.insert Register.PCC pcc0
        let r := r.insert Register.nextPCC npcc0
        let r := r.insert Register.mstatus m0
        let r := r.insert Register.true_cur_privilege .User
        s_ret = { s_trap with regs := r }
    UserTrapHandlerContract sandboxAuth SandboxPAddr s0 realTrap := by
  intro realTrap _ s_trap s_ret _ htrap hrel
  subst hrel
  have hpcc0_b := hinit.core.bounded Register.PCC pcc0 hpcc0
  have hpcc0_c := hinit.core.canonical Register.PCC pcc0 hpcc0
  have hnpcc0_b := hinit.core.bounded Register.nextPCC npcc0 hnpcc0
  have hnpcc0_c := hinit.core.canonical Register.nextPCC npcc0 hnpcc0
  refine ⟨⟨?_, ?_, ?_, ramCapsPredOn_of_regs_update htag s_trap _ htrap.ram,
    by simpa [Std.ExtDHashMap.get?_insert] using htrap.noDebug,
    hinit.core.noDebug0,
    by simpa [Std.ExtDHashMap.get?_insert] using hinit.privUser.symm,
    ⟨fun r hr => ?_, ?_⟩,
    htrap.tlbSub.trans (show TlbEq s_trap _ by unfold TlbEq; simp [Std.ExtDHashMap.get?_insert]).toSubset,
    htrap.memOutside.trans (MemTagsEq.toOutside SandboxPAddr
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s_trap _ s_trap.mem b⟩)⟩,
    by simp⟩
  · intro r v hget
    dsimp only at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have heq : Register.true_cur_privilege = r := eq_of_beq h; subst heq; exact trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have heq : Register.mstatus = r := eq_of_beq h; subst heq; exact trivial
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have heq : Register.nextPCC = r := eq_of_beq h; subst heq; cases hget; exact hnpcc0_b
        · rename_i hnpcc_ne
          rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have heq : Register.PCC = r := eq_of_beq h; subst heq; cases hget; exact hpcc0_b
          · rename_i hpcc_ne
            rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
            · rename_i h; have heq : Register.mscratch_y = r := eq_of_beq h; subst heq; cases hget; exact hwf_scr
            · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
              · rename_i h; have heq : Register.mepc_y = r := eq_of_beq h; subst heq; cases hget; exact hwf_epc
              · have hr := htrap.regs_bounded r v hget
                cases r <;> first | exact hr | exact absurd rfl hnpcc_ne | exact absurd rfl hpcc_ne
  · intro r v hget
    dsimp only at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have heq : Register.true_cur_privilege = r := eq_of_beq h; subst heq; exact trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have heq : Register.mstatus = r := eq_of_beq h; subst heq; exact trivial
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have heq : Register.nextPCC = r := eq_of_beq h; subst heq; cases hget; exact hnpcc0_c
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have heq : Register.PCC = r := eq_of_beq h; subst heq; cases hget; exact hpcc0_c
          · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
            · rename_i h; have heq : Register.mscratch_y = r := eq_of_beq h; subst heq; cases hget; exact hcan_scr
            · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
              · rename_i h; have heq : Register.mepc_y = r := eq_of_beq h; subst heq; cases hget; exact hcan_epc
              · exact htrap.canonical r v hget
  · intro r hr
    have hne1 : (Register.true_cur_privilege == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    have hne2 : (Register.mstatus == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    have hne3 : (Register.nextPCC == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    have hne4 : (Register.PCC == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    have hne5 : (Register.mscratch_y == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    have hne6 : (Register.mepc_y == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne1, hne2, hne3, hne4, hne5, hne6] using htrap.privCsrs r hr
  · have hne1 : (Register.true_cur_privilege == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    have hne2 : (Register.mstatus == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    have hne3 : (Register.nextPCC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    have hne4 : (Register.PCC == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    have hne5 : (Register.mscratch_y == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    have hne6 : (Register.mepc_y == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
    simpa [Std.ExtDHashMap.get?_insert, hne1, hne2, hne3, hne4, hne5, hne6] using htrap.ctrlRegs r hr
  · unfold MstatusCtrlEq
    have hm1 : ({ s_trap with regs := (((((s_trap.regs.insert Register.mepc_y newEpc).insert Register.mscratch_y newScratch).insert Register.PCC pcc0).insert Register.nextPCC npcc0).insert Register.mstatus m0).insert Register.true_cur_privilege .User }).regs.get? Register.mstatus = some m0 := by
      simp [Std.ExtDHashMap.get?_insert]
    rw [hmst0, hm1]

/-- Test 7: A trap handler that returns in Machine mode violates `CoreSandboxInv.privEq`. -/
theorem trap_handler_escalating_privilege_breaks_sandbox (SandboxPAddr : BitVec 64 → Prop) :
    let s0 : State := { (default : State) with regs := (default : State).regs.insert Register.true_cur_privilege .User }
    let escalTrap : State → State → Prop :=
      fun s s' => s' = { s with regs := s.regs.insert Register.true_cur_privilege .Machine }
    ∃ s', escalTrap s0 s' ∧ ¬ UserSandboxInv sandboxAuth SandboxPAddr s0 s' := by
  intro s0 escalTrap
  refine ⟨{ s0 with regs := s0.regs.insert Register.true_cur_privilege .Machine }, rfl, fun hinv => ?_⟩
  have hpe := hinv.core.privEq
  have h0 : s0.regs.get? Register.true_cur_privilege = some .User := by simp [s0]
  have h1 : ({ s0 with regs := s0.regs.insert Register.true_cur_privilege .Machine }).regs.get?
      Register.true_cur_privilege = some .Machine := by simp
  rw [h0, h1] at hpe
  cases hpe

private def noAsrAuth : AuthoritySet where
  holds c := c.tag = false
  untagged _ ht := ht
  downward c1 c2 ht2 hle := by
    cases ht1 : c1.tag with
    | false => rfl
    | true =>
      have := (hle ht1).1
      rw [ht2] at this
      cases this
  wellFormed _ ht := fun h => by rw [ht] at h; cases h
  hasBounds _ ht := fun h => by rw [ht] at h; cases h

private def fetchFaultState : State :=
  let mtvecCap : Capability := { root_cap with address := 0x80000000#64 }
  let r : Std.ExtDHashMap Register RegisterType := ∅
  let r := r.insert Register.debug_mode_active false
  let r := r.insert Register.true_cur_privilege .User
  let r := r.insert Register.hart_state (.HART_ACTIVE ())
  let r := r.insert Register.mcountinhibit 0#32
  let r := r.insert Register.minstretcfg 0#64
  let r := r.insert Register.minstret_increment false
  let r := r.insert Register.mip 0#64
  let r := r.insert Register.mie 0#64
  let r := r.insert Register.mideleg 0#64
  let r := r.insert Register.medeleg 0#64
  let r := r.insert Register.mstatus bareMstatus
  let r := r.insert Register.satp 0#64
  let r := r.insert Register.misa 0#64
  let r := r.insert Register.mcause 0#64
  let r := r.insert Register.mtval 0#64
  let r := r.insert Register.mepc 0#64
  let r := r.insert Register.PC 0x1000#64
  let r := r.insert Register.nextPC 0x1000#64
  let r := r.insert Register.PCC null_cap
  let r := r.insert Register.nextPCC null_cap
  let r := r.insert Register.mtvec_y mtvecCap
  let r := r.insert Register.mepc_y null_cap
  { (default : State) with regs := r, mem := ∅ }

/-- Test 8: Concrete U-mode state in Bare mode faults on fetch, enters Machine mode
    at `mtvec_y`, and `try_step_user_sandbox_trichotomy` classifies the result as
    `TrapEntryStateOn`. -/
theorem real_try_step_fetch_fault_reaches_trap_entry_state
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns) :
    let s0 := fetchFaultState
    UserSandboxInv noAsrAuth (fun _ => True) s0 s0 ∧
    ∃ s_trap,
      (try_step 0 false).run s0 = .ok false s_trap ∧
      TrapEntryStateOn (fun _ => True) noAsrAuth s0 s_trap ∧
      s_trap.regs.get? Register.true_cur_privilege = some .Machine ∧
      s_trap.regs.get? Register.PCC = some { root_cap with address := 0x80000000#64 } := by
  intro s0
  have hwf_mtvec : capWellFormed { root_cap with address := 0x80000000#64 } := fun _ => by decide
  have hcan_mtvec : CapCanonical { root_cap with address := 0x80000000#64 } := capCanonical_root_cap
  have hwf_null : capWellFormed null_cap := capWellFormed_of_tag_false rfl
  have hcan_null : CapCanonical null_cap := capCanonical_null_cap
  have hram0 : RamCapsBoundedOn (fun _ => True) noAsrAuth s0 := by
    intro addr v o _ _ _ hrb
    change (do
      let b ← PreSail.readByte addr.toNat
      let (bytes, bool) ← PreSail.readBytes 15 (addr.toNat + 1)
      have h : 8 * 15 + 8 = 8 * 16 := by omega
      pure (h ▸ bytes.append b, bool)).run s0 = _ at hrb
    sail_step hrb => b, s1, hb
    unfold PreSail.readByte at hb
    have hget : (get : SailM State).run s0 = .ok s0 s0 := rfl
    rw [esm_bind_ok hget] at hb
    simp [s0, fetchFaultState, throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hb
  have h_misa : s0.regs.get? Register.misa = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_priv : s0.regs.get? Register.true_cur_privilege = some .User := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_hs : s0.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_dbg : s0.regs.get? Register.debug_mode_active = some false := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mci : s0.regs.get? Register.mcountinhibit = some 0#32 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mic : s0.regs.get? Register.minstretcfg = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mip : s0.regs.get? Register.mip = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mie : s0.regs.get? Register.mie = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mid : s0.regs.get? Register.mideleg = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_med : s0.regs.get? Register.medeleg = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mst : s0.regs.get? Register.mstatus = some bareMstatus := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_satp : s0.regs.get? Register.satp = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mca : s0.regs.get? Register.mcause = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mtv : s0.regs.get? Register.mtval = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mep : s0.regs.get? Register.mepc = some 0#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_pc : s0.regs.get? Register.PC = some 0x1000#64 := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_pcc : s0.regs.get? Register.PCC = some null_cap := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mtvecy : s0.regs.get? Register.mtvec_y = some { root_cap with address := 0x80000000#64 } := by simp [s0, fetchFaultState, Std.ExtDHashMap.get?_insert]
  have h_mepcy : s0.regs.get? Register.mepc_y = some null_cap := by simp [s0, fetchFaultState]
  have hinv0 : UserSandboxInv noAsrAuth (fun _ => True) s0 s0 := by
    have hreg_ins : ∀ {P : (r : Register) → RegisterType r → Prop}
        {m : Std.ExtDHashMap Register RegisterType} (r : Register) (v : RegisterType r),
        RegPredInv P { (default : State) with regs := m, mem := ∅ } → P r v →
        RegPredInv P { (default : State) with regs := m.insert r v, mem := ∅ } :=
      fun r v hm hv => regPredInv_insert hm r v hv
    have hemp : ∀ {P : (r : Register) → RegisterType r → Prop},
        RegPredInv P { (default : State) with regs := (∅ : Std.ExtDHashMap Register RegisterType), mem := ∅ } :=
      fun _ _ h => by simp at h
    refine ⟨⟨?_, ?_, fun _ _ => rfl, hram0, h_dbg, h_dbg, rfl, CtrlRegsEq.refl s0, TlbSubset.refl s0,
      MemTagsEqOutside.refl (fun _ => True) s0⟩, h_priv⟩
    · unfold s0 fetchFaultState; dsimp only
      repeat (first
        | exact hemp
        | (refine hreg_ins _ _ ?_ (by first | exact hwf_mtvec | exact hwf_null | exact ⟨rfl, fun h => by cases h⟩ | exact rfl | trivial)))
    · change RegPredInv (RegCapProp CapCanonical CapCanonical) s0
      unfold s0 fetchFaultState; dsimp only
      repeat (first
        | exact hemp
        | (refine hreg_ins _ _ ?_ (by first | exact hcan_mtvec | exact hcan_null | trivial)))
  have hs_eval : ∀ (st : State), st.regs.get? Register.misa = some 0#64 →
      (currentlyEnabled extension.Ext_S).run st = .ok false st := by
    intro st hm
    rw [currentlyEnabled.eq_def]
    simp only [_root_.andM, toBool, pure_bind]
    cases hartSupports extension.Ext_S with
    | false => rfl
    | true =>
      dsimp only
      rw [esm_bind_ok (readReg_eval hm)]
      rfl
  have hcur_priv : ∀ (st : State) (p : Privilege),
      st.regs.get? Register.debug_mode_active = some false →
      st.regs.get? Register.true_cur_privilege = some p →
      (cur_privilege ()).run st = .ok p st := by
    intro st p hd hp
    unfold cur_privilege
    rw [esm_bind_ok (readReg_eval hd)]
    exact readReg_eval hp
  have hstep_run : ∃ s_trap,
      (try_step 0 false).run s0 = .ok false s_trap ∧
      s_trap.regs.get? Register.true_cur_privilege = some .Machine ∧
      s_trap.regs.get? Register.PCC = some { root_cap with address := 0x80000000#64 } := by
    have ⟨inc, hinc_eval⟩ : ∃ inc, (should_inc_minstret .User).run s0 = .ok inc s0 := by
      unfold should_inc_minstret get_countinhibit
      simp only [bind_assoc, pure_bind, _root_.andM, toBool]
      rw [esm_bind_ok (readReg_eval h_mci)]
      cases _get_Counterin_IR (Mk_Counterin (0#32 ||| sys_force_countinhibit_bits ())) == 0#1 with
      | false => exact ⟨false, rfl⟩
      | true =>
        dsimp only
        rw [esm_bind_ok (readReg_eval h_mic)]
        exact ⟨_, rfl⟩
    let s1 : State := { s0 with regs := s0.regs.insert Register.minstret_increment inc }
    have h1_hs : s1.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_hs
    have h1_priv : s1.regs.get? Register.true_cur_privilege = some .User := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_priv
    have h1_misa : s1.regs.get? Register.misa = some 0#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_misa
    have h1_mid : s1.regs.get? Register.mideleg = some 0#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mid
    have h1_mip : s1.regs.get? Register.mip = some 0#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mip
    have h1_mie : s1.regs.get? Register.mie = some 0#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mie
    have h1_med : s1.regs.get? Register.medeleg = some 0#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_med
    have h1_mst : s1.regs.get? Register.mstatus = some bareMstatus := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mst
    have h1_mca : s1.regs.get? Register.mcause = some 0#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mca
    have h1_mtv : s1.regs.get? Register.mtval = some 0#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mtv
    have h1_mep : s1.regs.get? Register.mepc = some 0#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mep
    have h1_pc : s1.regs.get? Register.PC = some 0x1000#64 := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_pc
    have h1_pcc : s1.regs.get? Register.PCC = some null_cap := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_pcc
    have h1_dbg : s1.regs.get? Register.debug_mode_active = some false := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_dbg
    have h1_mtvecy : s1.regs.get? Register.mtvec_y = some { root_cap with address := 0x80000000#64 } := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mtvecy
    have h1_mepcy : s1.regs.get? Register.mepc_y = some null_cap := by simpa [s1, Std.ExtDHashMap.get?_insert] using h_mepcy
    have hdisp : (dispatchInterrupt .User).run s1 = .ok none s1 := by
      unfold dispatchInterrupt getPendingSet
      simp only [pure_bind, bind_assoc, _root_.orM, _root_.andM, toBool]
      rw [esm_bind_ok (hs_eval s1 h1_misa)]; dsimp only
      simp only [bind_assoc]
      rw [esm_bind_ok (readReg_eval h1_mid)]
      simp only [sail_assert, PreSail.sail_assert, pure_bind, zeros, BitVec.zero_eq, beq_self_eq_true, ↓reduceIte]
      rw [esm_bind_ok (readReg_eval h1_mip)]
      rw [esm_bind_ok (readReg_eval h1_mie)]
      rw [esm_bind_ok (readReg_eval h1_mid)]
      rw [esm_bind_ok (readReg_eval h1_mip)]
      rw [esm_bind_ok (readReg_eval h1_mie)]
      rw [esm_bind_ok (readReg_eval h1_mid)]
      rfl
    have hfetch : (fetch ()).run s1 = .ok (.F_Ext_Error ()) s1 := by
      unfold fetch get_config_rvfi ext_fetch_check_pc cheri_fetch_addr_check
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
      rw [esm_bind_ok (readReg_eval h1_pc)]
      rw [esm_bind_ok (readReg_eval h1_pc)]
      have hass : (sail_assert (2 ≤b Functions.cap_max_len) "cheri/cheri_addr_checks.sail:65.25-65.26").run s1 = .ok () s1 := rfl
      rw [esm_bind_ok hass]
      rw [esm_bind_ok (readReg_eval h1_pcc)]
      rw [esm_bind_ok (readReg_eval h1_dbg)]
      simp only [_root_.andM, toBool, pure_bind, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hrha : (run_hart_active 0).run s1 = .ok (.Step_Ext_Fetch_Failure ()) s1 := by
      unfold run_hart_active get_config_print_instr ext_fetch_hook
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      rw [esm_bind_ok (hcur_priv s1 .User h1_dbg h1_priv)]
      rw [esm_bind_ok hdisp]; dsimp only
      rw [esm_bind_ok hfetch]; rfl
    have hdel : (exception_delegatee (.E_Extension (.EXC_CHERI (.CapCheckType_Inst ()))) .User).run s1 = .ok .Machine s1 := by
      unfold exception_delegatee
      rw [esm_bind_ok (readReg_eval h1_med)]
      simp only [pure_bind]
      rw [esm_bind_ok (hs_eval s1 h1_misa)]
      rfl
    have htrack : ∀ (st : State),
        (∃ v, st.regs.get? Register.mstatus = some v) →
        (∃ v, st.regs.get? Register.mcause = some v) →
        (∃ v, st.regs.get? Register.mtval = some v) →
        st.regs.get? Register.mepc = some 0#64 →
        (track_trap .Machine).run st = .ok () st := by
      intro st ⟨ms, hms⟩ ⟨mc, hmc⟩ ⟨mt, hmt⟩ hme
      unfold track_trap long_csr_write_callback csr_name_write_callback
      simp only [bind_assoc, pure_bind]
      rw [esm_bind_ok (readReg_eval hms)]
      rw [esm_bind_ok (show (csr_name_map_backwards "mstatus").run st = .ok _ st from rfl)]
      rw [esm_bind_ok (readReg_eval hmc)]
      rw [esm_bind_ok (show (csr_name_map_backwards "mcause").run st = .ok _ st from rfl)]
      rw [esm_bind_ok (readReg_eval hmt)]
      rw [esm_bind_ok (show (csr_name_map_backwards "mtval").run st = .ok _ st from rfl)]
      rw [esm_bind_ok (readReg_eval hme)]
      rw [esm_bind_ok (show (csr_name_map_backwards "mepc").run st = .ok _ st from rfl)]; rfl
    have hptv : ∀ (st : State) (cause : BitVec 64),
        st.regs.get? Register.mtvec_y = some { root_cap with address := 0x80000000#64 } →
        st.regs.get? Register.debug_mode_active = some false →
        (prepare_trap_vector .Machine cause).run st =
          .ok 0x80000000#64 { st with regs := st.regs.insert Register.nextPCC { root_cap with address := 0x80000000#64 } } := by
      intro st cause htv hdb
      unfold prepare_trap_vector
      rw [esm_bind_ok (readReg_eval htv)]; dsimp only
      have hta : tvec_addr (Mk_Mtvec 0x80000000#64) cause = some 0x80000000#64 := rfl
      rw [hta]; dsimp only
      simp only [bind_assoc]
      rw [esm_bind_ok (readReg_eval hdb)]
      simp only [Functions.not, Bool.not_false, ↓reduceIte]
      have hsnpcc : (set_next_pcc { root_cap with address := 0x80000000#64 }).run st =
          .ok () { st with regs := st.regs.insert Register.nextPCC { root_cap with address := 0x80000000#64 } } :=
        CheriProofs.Tests.set_next_pcc_eval (c := { root_cap with address := 0x80000000#64 }) (b := 0) (t := 2 ^ 64) st rfl
      rw [esm_bind_ok hsnpcc]; rfl
    have hext : ∀ (st : State),
        st.regs.get? Register.debug_mode_active = some false →
        st.regs.get? Register.PCC = some null_cap →
        (handle_trap_extension .Machine 0x1000#64).run st =
          .ok () { st with regs := st.regs.insert Register.mepc_y { null_cap with address := legalize_xepc 0x1000#64 } } := by
      intro st hdb hpcc
      unfold handle_trap_extension set_mepc_y legalize_epc_y
      rw [esm_bind_ok (readReg_eval hdb)]
      simp only [Functions.not, Bool.not_false, ↓reduceIte]
      rw [esm_bind_ok (readReg_eval hpcc)]
      have hsca : (setCapAddr null_cap 0x1000#64).run st = .ok (true, { null_cap with address := 0x1000#64 }) st :=
        (pureSail_setCapAddr null_cap 0x1000#64).transfer (s := default) rfl st
      rw [esm_bind_ok hsca]; dsimp only
      have hconv : (convertInvalidAddrCap { null_cap with address := 0x1000#64 }).run st =
          .ok { null_cap with address := 0x1000#64 } st :=
        convertInvalidAddrCap_eval_valid { null_cap with address := 0x1000#64 } (by decide) (by rw [validAddr_eq_bv_test]; decide) st
      rw [esm_bind_ok hconv]; dsimp only
      have hscac : (setCapAddrChecked { null_cap with address := 0x1000#64 } (legalize_xepc 0x1000#64) true).run st =
          .ok { null_cap with address := legalize_xepc 0x1000#64 } st :=
        (pureSail_setCapAddrChecked { null_cap with address := 0x1000#64 } (legalize_xepc 0x1000#64) true).transfer (s := default) rfl st
      rw [esm_bind_ok hscac]; rfl
    have htrap_eval : ∃ s_th, (ext_handle_fetch_check_error ()).run s1 = .ok () s_th ∧
        s_th.regs.get? Register.hart_state = some (.HART_ACTIVE ()) ∧
        s_th.regs.get? Register.true_cur_privilege = some .Machine ∧
        s_th.regs.get? Register.nextPC = some 0x80000000#64 ∧
        s_th.regs.get? Register.nextPCC = some { root_cap with address := 0x80000000#64 } := by
      unfold ext_handle_fetch_check_error handle_cheri_exception exception_handler
        trap_handler set_mepc set_cur_privilege set_next_pc get_config_print_platform
      simp only [pure_bind, bind_assoc, convertInvalidAddrBits]
      rw [esm_bind_ok (hcur_priv s1 .User h1_dbg h1_priv)]
      rw [esm_bind_ok (readReg_eval h1_pc)]
      rw [esm_bind_ok hdel]; dsimp only
      simp only [bind_assoc]
      rw [esm_bind_ok (readReg_eval h1_mca)]
      rw [esm_bind_ok (show (writeReg Register.mcause _).run s1 = .ok () _ from rfl)]
      rw [esm_bind_ok (readReg_eval (by simp; rfl))]
      rw [esm_bind_ok (show (writeReg Register.mcause _).run _ = .ok () _ from rfl)]
      rw [esm_bind_ok (readReg_eval (by simpa [Std.ExtDHashMap.get?_insert] using h1_mst))]
      rw [esm_bind_ok (readReg_eval (by simpa [Std.ExtDHashMap.get?_insert] using h1_mst))]
      rw [esm_bind_ok (show (writeReg Register.mstatus _).run _ = .ok () _ from rfl)]
      rw [esm_bind_ok (readReg_eval (by simp; rfl))]
      rw [esm_bind_ok (show (writeReg Register.mstatus _).run _ = .ok () _ from rfl)]
      rw [esm_bind_ok (readReg_eval (by simp; rfl))]
      rw [esm_bind_ok (hcur_priv _ .User
        (by simp [Std.ExtDHashMap.get?_insert, h1_dbg])
        (by simp [Std.ExtDHashMap.get?_insert, h1_priv]))]
      rw [esm_bind_ok (show (writeReg Register.mstatus _).run _ = .ok () _ from rfl)]
      rw [esm_bind_ok (show (writeReg Register.mtval _).run _ = .ok () _ from rfl)]
      rw [esm_bind_ok (readReg_eval (by simpa [Std.ExtDHashMap.get?_insert] using h1_mepcy))]
      have hsc_mepc : ∀ (st : State), (setCapCSRAddr null_cap (legalize_xepc 0x1000#64)).run st =
          .ok { null_cap with address := legalize_xepc 0x1000#64 } st := fun st => by
        unfold setCapCSRAddr
        have hscac : (setCapAddrChecked null_cap (legalize_xepc 0x1000#64) false).run st =
            .ok { null_cap with address := legalize_xepc 0x1000#64 } st :=
          (pureSail_setCapAddrChecked null_cap (legalize_xepc 0x1000#64) false).transfer (s := default) rfl st
        rw [esm_bind_ok hscac]
        have hv : validAddr ({ null_cap with address := legalize_xepc 0x1000#64 } : Capability).address = true := by
          have hzca : hartSupports .Ext_Zca = true := by
            rw [hartSupports.eq_def]
          unfold legalize_xepc
          simp only [hzca, ↓reduceIte, validAddr_eq_bv_test]
          decide
        simp only [hv, _root_.orM, pure_bind, toBool, clearTagIf, Functions.not]
        rfl
      have hv4096 : validAddr 4096#64 = true := by rw [validAddr_eq_bv_test]; decide
      have hv8000 : validAddr 2147483648#64 = true := by rw [validAddr_eq_bv_test]; decide
      simp only [sys_invalid_addr_conversion, Functions.not, Bool.not_true, Bool.false_or,
                 hv4096, ↓reduceIte]
      rw [esm_bind_ok (hsc_mepc _)]
      rw [esm_bind_ok (show (writeReg Register.mepc_y _).run _ = .ok () _ from rfl)]
      rw [esm_bind_ok (show (writeReg Register.true_cur_privilege .Machine).run _ = .ok () _ from rfl)]
      rw [esm_bind_ok (htrack _ ?hms ?hmc ?hmt ?hme)]
      rw [esm_bind_ok (readReg_eval (by simp [Std.ExtDHashMap.get?_insert]; rfl))]
      rw [esm_bind_ok (hptv _ _
        (by simp [Std.ExtDHashMap.get?_insert, h1_mtvecy])
        (by simp [Std.ExtDHashMap.get?_insert, h1_dbg]))]
      rw [esm_bind_ok (hext _ ?hdb_e ?hpcc_e)]
      · simp only [hv8000, ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [Std.ExtDHashMap.get?_insert, h1_hs]
      · simp [Std.ExtDHashMap.get?_insert, h1_dbg]
      · simp [Std.ExtDHashMap.get?_insert, h1_pcc]
      · exact ⟨_, by simp [Std.ExtDHashMap.get?_insert]; rfl⟩
      · exact ⟨_, by simp [Std.ExtDHashMap.get?_insert]; rfl⟩
      · exact ⟨_, by simp [Std.ExtDHashMap.get?_insert]; rfl⟩
      · simp [Std.ExtDHashMap.get?_insert, h1_mep]
    obtain ⟨s_th, hth, hth_hs, hth_priv, hth_npc, hth_npcc⟩ := htrap_eval
    have hset_mtvec : (setCapAddrChecked { root_cap with address := 0x80000000#64 } 0x80000000#64 false).run s_th =
        .ok { root_cap with address := 0x80000000#64 } s_th :=
      (pureSail_setCapAddrChecked _ _ _).transfer (s := default) rfl s_th
    let s_trap : State := { s_th with regs := (s_th.regs.insert Register.PCC { root_cap with address := 0x80000000#64 }).insert Register.PC 0x80000000#64 }
    have htick_eval : (tick_pc ()).run s_th = .ok () s_trap := by
      unfold tick_pc
      rw [esm_bind_ok (readReg_eval hth_npcc)]
      rw [esm_bind_ok (readReg_eval hth_npc)]
      rw [esm_bind_ok hset_mtvec]; dsimp only
      rw [esm_bind_ok (show (writeReg Register.PCC { root_cap with address := 0x80000000#64 }).run s_th = .ok () _ from rfl)]; dsimp only
      rw [esm_bind_ok (readReg_eval (by simpa [Std.ExtDHashMap.get?_insert] using hth_npc))]
      rw [esm_bind_ok (show (writeReg Register.PC 0x80000000#64).run _ = .ok () s_trap from rfl)]
      rw [esm_bind_ok (readReg_eval (by simp [s_trap] : s_trap.regs.get? Register.PC = some 0x80000000#64))]
      rfl
    refine ⟨s_trap, ?_, by simpa [s_trap, Std.ExtDHashMap.get?_insert] using hth_priv,
      by simp [s_trap, Std.ExtDHashMap.get?_insert]⟩
    unfold try_step get_config_rvfi
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, _root_.andM, toBool]
    rw [esm_bind_ok (hcur_priv s0 .User h_dbg h_priv)]
    rw [esm_bind_ok hinc_eval]
    rw [esm_bind_ok (show (writeReg Register.minstret_increment inc).run s0 = .ok () s1 from rfl)]
    rw [esm_bind_ok (readReg_eval h1_hs)]
    rw [esm_bind_ok hrha]
    rw [esm_bind_ok hth]
    rw [esm_bind_ok (readReg_eval hth_hs)]
    rw [esm_bind_ok htick_eval]
    rfl
  obtain ⟨s_trap, hrun, hpriv_m, hpcc_m⟩ := hstep_run
  refine ⟨hinv0, s_trap, hrun, ?_, hpriv_m, hpcc_m⟩
  have hgran : GranuleClosed (fun _ => True) := fun _ _ _ _ => trivial
  have hbare := translationMode_of_bare_regs s0 h_mst h_satp
  let ctx : SandboxCtx (fun _ => True) (fun _ => True) noAsrAuth s0 :=
    SandboxCtx.ofBare hSvade htag hplat hgran hbare
      (authBoundedToVAddr_univ noAsrAuth) (authWriteBoundedToVAddr_univ noAsrAuth)
  rcases try_step_user_sandbox_trichotomy ctx 0 false s0 false s_trap hinv0 hrun with
    hstay | hent | htr
  · have hpe := hstay.core.privEq
    rw [hpriv_m, h_priv] at hpe
    cases hpe
  · have hpe := hent.mode.privilegeEq
    rw [hpriv_m, h_priv] at hpe
    cases hpe
  · exact htr

/-! ### 9. S-Mode Without ASR: `SFENCE.VMA` & `csrw satp` Counterexample -/

private def dummyTlbEntry : TLB_Entry :=
  { asid := 0#16, global := false, vpn := 1#45, levelMask := 0#45,
    ppn := 4#44, pte := 0x10CF#64, pteAddr := physaddr.Physaddr 0x12008#64 }

private def tlbWithOne : Vector (Option TLB_Entry) 64 :=
  (Vector.replicate 64 none).set 0 (some dummyTlbEntry)

private def supervisorSfenceState : State :=
  let r : Std.ExtDHashMap Register RegisterType := ∅
  let r := r.insert Register.debug_mode_active false
  let r := r.insert Register.true_cur_privilege .Supervisor
  let r := r.insert Register.mstatus bareMstatus
  let r := r.insert Register.satp 0x8000000000000010#64
  let r := r.insert Register.PCC null_cap
  let r := r.insert Register.nextPCC null_cap
  let r := r.insert Register.stidc null_cap
  let r := r.insert Register.utidc null_cap
  let r := r.insert Register.tlb tlbWithOne
  { (default : State) with regs := r, mem := ∅ }

/-- Test 9: Concrete S-mode `SFENCE.VMA (x0, x0)` without `PCC.ASR` retires, clears a live
    TLB entry, keeps `satp`, and preserves `SupervisorSandboxInv`. -/
theorem supervisor_sfence_vma_without_asr_preserves_sandbox (htag : TagRamContract) :
    let s0 := supervisorSfenceState
    let s' := { s0 with regs := s0.regs.insert Register.tlb (Vector.replicate 64 none) }
    SupervisorSandboxInv noAsrAuth sbPAddr s0 s0 ∧
    (execute (.Make_instruction_S (.SFENCE_VMA (zreg, zreg)))).run s0 = .ok RETIRE_SUCCESS s' ∧
    s'.regs.get? Register.tlb = some (Vector.replicate 64 none) ∧
    s'.regs.get? Register.satp = some 0x8000000000000010#64 ∧
    TlbSubset s0 s' ∧
    CtrlRegsEq s0 s' ∧
    MemTagsEqOutside sbPAddr s0 s' ∧
    SupervisorSandboxInv noAsrAuth sbPAddr s0 s' := by
  intro s0 s'
  have hdbg : s0.regs.get? Register.debug_mode_active = some false := by
    simp [s0, supervisorSfenceState, Std.ExtDHashMap.get?_insert]
  have hpriv : s0.regs.get? Register.true_cur_privilege = some .Supervisor := by
    simp [s0, supervisorSfenceState, Std.ExtDHashMap.get?_insert]
  have hmst : s0.regs.get? Register.mstatus = some bareMstatus := by
    simp [s0, supervisorSfenceState, Std.ExtDHashMap.get?_insert]
  have hsatp : s0.regs.get? Register.satp = some 0x8000000000000010#64 := by
    simp [s0, supervisorSfenceState, Std.ExtDHashMap.get?_insert]
  have hstidc : s0.regs.get? Register.stidc = some null_cap := by
    simp [s0, supervisorSfenceState, Std.ExtDHashMap.get?_insert]
  have htlb0 : s0.regs.get? Register.tlb = some tlbWithOne := by
    simp [s0, supervisorSfenceState]
  have htlb' : s'.regs.get? Register.tlb = some (Vector.replicate 64 none) := by
    simp [s']
  have hsatp' : s'.regs.get? Register.satp = some 0x8000000000000010#64 := by
    simpa [s', Std.ExtDHashMap.get?_insert] using hsatp
  have hwf_null : capWellFormed null_cap := capWellFormed_of_tag_false rfl
  have hcan_null : CapCanonical null_cap := capCanonical_null_cap
  have hram_empty : ∀ (st : State), st.mem = ∅ → RamCapsBoundedOn sbPAddr noAsrAuth st := by
    intro st hm addr v o _ _ _ hrb
    change (do
      let b ← PreSail.readByte addr.toNat
      let (bytes, bool) ← PreSail.readBytes 15 (addr.toNat + 1)
      have h : 8 * 15 + 8 = 8 * 16 := by omega
      pure (h ▸ bytes.append b, bool)).run st = _ at hrb
    sail_step hrb => b, s1, hb
    unfold PreSail.readByte at hb
    have hget : (get : SailM State).run st = .ok st st := rfl
    rw [esm_bind_ok hget] at hb
    simp [hm, throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hb
  have hram0 : RamCapsBoundedOn sbPAddr noAsrAuth s0 := hram_empty s0 rfl
  have hinv0 : SupervisorSandboxInv noAsrAuth sbPAddr s0 s0 := by
    have hreg_ins : ∀ {P : (r : Register) → RegisterType r → Prop}
        {m : Std.ExtDHashMap Register RegisterType} (r : Register) (v : RegisterType r),
        RegPredInv P { (default : State) with regs := m, mem := ∅ } → P r v →
        RegPredInv P { (default : State) with regs := m.insert r v, mem := ∅ } :=
      fun r v hm hv => regPredInv_insert hm r v hv
    have hemp : ∀ {P : (r : Register) → RegisterType r → Prop},
        RegPredInv P { (default : State) with regs := (∅ : Std.ExtDHashMap Register RegisterType), mem := ∅ } :=
      fun _ _ h => by simp at h
    refine ⟨⟨?_, ?_, fun _ _ => rfl, hram0, hdbg, hdbg, rfl, CtrlRegsEq.refl s0,
      TlbSubset.refl s0, MemTagsEqOutside.refl sbPAddr s0⟩, hpriv, ?_, rfl⟩
    · unfold s0 supervisorSfenceState; dsimp only
      repeat (first
        | exact hemp
        | (refine hreg_ins _ _ ?_ (by first | exact hwf_null | exact rfl | trivial)))
    · change RegPredInv (RegCapProp CapCanonical CapCanonical) s0
      unfold s0 supervisorSfenceState; dsimp only
      repeat (first
        | exact hemp
        | (refine hreg_ins _ _ ?_ (by first | exact hcan_null | trivial)))
    · intro c hg; rw [hstidc] at hg; cases hg; rfl
  have hflush : (flush_TLB none none).run s0 = .ok () s' := by
    unfold flush_TLB
    rw [esm_bind_ok (readReg_eval htlb0)]
    have hlen : ((Vector.length tlbWithOne : Int) -i 1) = 63 := by simp [Vector.length]
    rw [hlen]
    simp only [pure_bind, bind_pure]
    have hvec0 : vectorUpdate tlbWithOne 0 none = Vector.replicate 64 none := by
      apply Vector.ext; intro i hi
      cases i with
      | zero => simp [vectorUpdate, tlbWithOne]
      | succ j => simp [vectorUpdate, tlbWithOne]
    have hnone_at : ∀ i : Int, 0 ≤ i → i ≤ 63 →
        GetElem?.getElem! (Vector.replicate 64 (none : Option TLB_Entry)) i = none := by
      intro i h0 h63
      have hall : ∀ k : Fin 64, GetElem?.getElem! (Vector.replicate 64 (none : Option TLB_Entry)) (k.val : Int) = none := by
        decide
      have hi : (i.toNat : Int) = i := by omega
      rw [← hi]; exact hall ⟨i.toNat, by omega⟩
    have hloop_gen : ∀ (f : Int → Unit → SailM (ForInStep Unit)),
        (f 0 ()).run s0 = .ok (ForInStep.yield ()) s' →
        (∀ i : Int, 1 ≤ i → i ≤ 63 → (f i ()).run s' = .ok (ForInStep.yield ()) s') →
        (ForIn.forIn ({ start := 0, stop := 63, step := 1, step_pos := by decide } : _root_.IntRange) () f).run s0 = .ok () s' := by
      intro f hf0 hf1
      let r : _root_.IntRange := { start := 0, stop := 63, step := 1, step_pos := by decide }
      have hrest : ∀ (k : Nat) (i : Int) (hs : (i - r.start) % r.step = 0)
          (hge : 1 ≤ i) (hk : (r.stop - i + 1).toNat = k),
          (_root_.IntRange.forIn'.loop r (fun j _ acc => f j acc) () i hs).run s' = .ok () s' := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro i hs hge hk
          unfold _root_.IntRange.forIn'.loop
          by_cases hmem : i ∈ r
          · simp only [hmem, ↓reduceDIte]
            have hle : i ≤ 63 := (by simpa [r, Membership.mem] using hmem.1 : 0 ≤ i ∧ i ≤ 63).2
            rw [esm_bind_ok (hf1 i hge hle)]
            exact ih (r.stop - (i + r.step) + 1).toNat (by dsimp [r] at hk hle ⊢; omega)
              (i + r.step) _ (by dsimp [r]; omega) rfl
          · simp only [hmem, ↓reduceDIte]; rfl
      change (_root_.IntRange.forIn'.loop r (fun j _ acc => f j acc) () 0 (by simp [r])).run s0 = .ok () s'
      unfold _root_.IntRange.forIn'.loop
      simp only [show (0 : Int) ∈ r by decide, ↓reduceDIte]
      rw [esm_bind_ok hf0]
      exact hrest (r.stop - (0 + r.step) + 1).toNat (0 + r.step) _ (by decide) rfl
    refine hloop_gen _ ?_ ?_
    · rw [esm_bind_ok (readReg_eval htlb0)]
      rw [show GetElem?.getElem! tlbWithOne (0 : Int) = some dummyTlbEntry from rfl]
      simp only [show flush_TLB_Entry dummyTlbEntry none none = true from rfl, ↓reduceIte, bind_assoc]
      rw [esm_bind_ok (readReg_eval htlb0), show Int.toNat 0 = 0 from rfl, hvec0]
      rfl
    · intro i h1 h63
      rw [esm_bind_ok (readReg_eval htlb'), hnone_at i (by omega) h63]
      rfl
  have hexec : (execute (.Make_instruction_S (.SFENCE_VMA (zreg, zreg)))).run s0 = .ok RETIRE_SUCCESS s' := by
    dsimp only [execute]
    unfold execute_SFENCE_VMA
    have hcur : (cur_privilege ()).run s0 = .ok .Supervisor s0 := by
      unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
    simp only [show (zreg != zreg) = false by decide, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [esm_bind_ok hcur, esm_bind_ok (readReg_eval hmst)]
    change (do flush_TLB none none; pure RETIRE_SUCCESS).run s0 = .ok RETIRE_SUCCESS s'
    rw [esm_bind_ok hflush]; rfl
  have hsub : TlbSubset s0 s' := by
    intro i hi ent ⟨t, ht, hent⟩
    rw [htlb'] at ht; cases ht
    simp at hent
  have hctrl : CtrlRegsEq s0 s' := by
    refine ⟨fun r hr => ?_, ?_⟩
    · have hne : (Register.tlb == r) = false := by cases r <;> simp [isCtrlReg] at hr ⊢
      simp [s', Std.ExtDHashMap.get?_insert, hne]
    · simp [MstatusCtrlEq, s', Std.ExtDHashMap.get?_insert]
  have hmem : MemTagsEqOutside sbPAddr s0 s' :=
    ⟨fun _ _ => rfl, fun a _ b => htag.read_indep_regs_mem _ s0 s'.regs s0.mem b⟩
  have hinv' : SupervisorSandboxInv noAsrAuth sbPAddr s0 s' := by
    refine ⟨⟨?_, ?_, fun r hr => ?_, hram_empty s' rfl,
      by simp [s', Std.ExtDHashMap.get?_insert, hdbg], hdbg,
      by simp [s', Std.ExtDHashMap.get?_insert],
      hctrl, hsub, hmem⟩,
      by simp [s', Std.ExtDHashMap.get?_insert, hpriv],
      fun c hg => hinv0.stidcBounded c (by simpa [s', Std.ExtDHashMap.get?_insert] using hg),
      by simp [s', Std.ExtDHashMap.get?_insert]⟩
    · intro r v hget
      by_cases ht : r = Register.tlb
      · subst ht; exact trivial
      · have hne' : (Register.tlb == r) = false := beq_false_of_ne (Ne.symm ht)
        exact hinv0.core.bounded r v (by simpa [s', Std.ExtDHashMap.get?_insert, hne'] using hget)
    · intro r v hget
      by_cases ht : r = Register.tlb
      · subst ht; exact trivial
      · have hne' : (Register.tlb == r) = false := beq_false_of_ne (Ne.symm ht)
        exact hinv0.core.canonical r v (by simpa [s', Std.ExtDHashMap.get?_insert, hne'] using hget)
    · have hne : (Register.tlb == r) = false := by cases r <;> simp [isPersistentPrivCapCsr] at hr ⊢
      simp [s', Std.ExtDHashMap.get?_insert, hne]
  exact ⟨hinv0, hexec, htlb', hsatp', hsub, hctrl, hmem, hinv'⟩

private def supervisorAsrSatpState : State :=
  let r : Std.ExtDHashMap Register RegisterType := ∅
  let r := r.insert Register.debug_mode_active false
  let r := r.insert Register.true_cur_privilege .Supervisor
  let r := r.insert Register.mstatus bareMstatus
  let r := r.insert Register.misa 0x40000#64
  let r := r.insert Register.satp 0x8000000000000010#64
  let r := r.insert Register.PCC root_cap
  { (default : State) with regs := r, mem := ∅ }

/-- Test 10: Concrete S-mode state with `PCC = root_cap` (`ASR = true`) executes
    `csrw satp, x0`, mutating `satp` to `0#64` and breaking `CtrlRegsEq` and
    `SupervisorSandboxInv`. -/
theorem supervisor_with_asr_csrw_satp_breaks_sandbox :
    let s0 := supervisorAsrSatpState
    let instr : instruction := .Make_instruction_C (.CSRReg (0x180#12, zreg, zreg, .CSRRW))
    ∃ s',
      (execute instr).run s0 = .ok RETIRE_SUCCESS s' ∧
      s'.regs.get? Register.satp = some 0#64 ∧
      ¬ CtrlRegsEq s0 s' ∧
      ∀ Auth SandboxPAddr, ¬ SupervisorSandboxInv Auth SandboxPAddr s0 s' := by
  intro s0 instr
  have hdbg : s0.regs.get? Register.debug_mode_active = some false := by
    simp [s0, supervisorAsrSatpState, Std.ExtDHashMap.get?_insert]
  have hpriv : s0.regs.get? Register.true_cur_privilege = some .Supervisor := by
    simp [s0, supervisorAsrSatpState, Std.ExtDHashMap.get?_insert]
  have hmst : s0.regs.get? Register.mstatus = some bareMstatus := by
    simp [s0, supervisorAsrSatpState, Std.ExtDHashMap.get?_insert]
  have hmisa : s0.regs.get? Register.misa = some 0x40000#64 := by
    simp [s0, supervisorAsrSatpState, Std.ExtDHashMap.get?_insert]
  have hsatp : s0.regs.get? Register.satp = some 0x8000000000000010#64 := by
    simp [s0, supervisorAsrSatpState, Std.ExtDHashMap.get?_insert]
  have hpcc : s0.regs.get? Register.PCC = some root_cap := by
    simp [s0, supervisorAsrSatpState]
  have hcur : (cur_privilege ()).run s0 = .ok .Supervisor s0 := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]; exact readReg_eval hpriv
  have hhs_S : hartSupports .Ext_S = true := by rw [hartSupports]
  have hhs_Zicsr : hartSupports .Ext_Zicsr = true := by rw [hartSupports]
  have hhs_Sv39 : hartSupports .Ext_Sv39 = true := by rw [hartSupports]; rfl
  have hhs_Sv32 : hartSupports .Ext_Sv32 = false := by rw [hartSupports]; rfl
  have hS : (currentlyEnabled .Ext_S).run s0 = .ok true s0 := by
    rw [currentlyEnabled.eq_def]
    simp only [hhs_S, _root_.andM, toBool, pure_bind]
    rw [esm_bind_ok (readReg_eval hmisa)]
    simp only [show (_get_Misa_S 0x40000#64 == 1#1) = true by decide]
    rw [currentlyEnabled.eq_def]
    simp [hhs_Zicsr]
  have hSv39 : (currentlyEnabled .Ext_Sv39).run s0 = .ok true s0 := by
    rw [currentlyEnabled.eq_def]
    simp only [hhs_Sv39, _root_.andM, toBool, pure_bind]
    exact hS
  have hSvbare : (currentlyEnabled .Ext_Svbare).run s0 = .ok true s0 := by
    rw [currentlyEnabled.eq_def]; exact hS
  have hvmem_sup : (virtual_memory_supported ()).run s0 = .ok true s0 := by
    unfold virtual_memory_supported
    simp only [_root_.orM, toBool]
    have hSv32 : (currentlyEnabled .Ext_Sv32).run s0 = .ok false s0 := by
      rw [currentlyEnabled.eq_def]
      simp only [hhs_Sv32, _root_.andM, toBool, pure_bind]
      rfl
    rw [esm_bind_ok hSv32]
    dsimp only
    rw [esm_bind_ok hSv39]; rfl
  have hhas_asr : (pcc_access_system_regs ()).run s0 = .ok true s0 := by
    unfold pcc_access_system_regs
    rw [esm_bind_ok (readReg_eval hpcc)]
    have hb : (match (canASR root_cap).run default with | .ok b _ => b | .error _ _ => false) = true := by decide
    cases h : (canASR root_cap).run default with
    | error _ _ => rw [h] at hb; cases hb
    | ok b sd =>
      rw [h] at hb; dsimp only at hb; subst hb
      exact (pureSail_canASR root_cap).transfer h s0
  have hchk : (check_CSR 0x180#12 .Supervisor true).run s0 = .ok true s0 := by
    unfold check_CSR
    have hdef : (is_CSR_defined 0x180#12).run s0 = .ok true s0 := by
      have : is_CSR_defined 0x180#12 = currentlyEnabled .Ext_S := rfl
      rw [this]; exact hS
    have hasr : (check_CSR_ASR 0x180#12 true).run s0 = .ok true s0 := by
      rw [check_CSR_ASR_iff 0x180#12 true s0 true hhas_asr]; rfl
    have htvm : (check_TVM_SATP 0x180#12 .Supervisor).run s0 = .ok true s0 := by
      unfold check_TVM_SATP
      simp only [_root_.andM, toBool, show (0x180#12 == (0x180#12 : BitVec 12)) = true by decide,
        show (Privilege.Supervisor == Privilege.Supervisor) = true by decide, pure_bind, bind_assoc]
      rw [esm_bind_ok (readReg_eval hmst)]
      simp [show _get_Mstatus_TVM bareMstatus = 0#1 by decide]; rfl
    unfold _root_.andM toBool
    rw [esm_bind_ok hdef]; simp only [instToBoolBool]
    rw [show check_CSR_priv 0x180#12 .Supervisor = true by decide,
        show check_CSR_access 0x180#12 true = true by decide]
    simp only [pure_bind]
    rw [esm_bind_ok hasr, esm_bind_ok htvm]
    rw [esm_bind_ok (show (check_Counteren 0x180#12 .Supervisor).run s0 = .ok true s0 from rfl)]
    rw [esm_bind_ok (show (check_Stimecmp 0x180#12 .Supervisor).run s0 = .ok true s0 from rfl)]
    rfl
  let s1 : State := { s0 with regs := s0.regs.insert Register.satp 0#64 }
  have hcur_arch : (cur_architecture ()).run s0 = .ok .RV64 s0 := by
    unfold cur_architecture
    simp only [bind_assoc]
    rw [esm_bind_ok hcur]; dsimp only
    simp only [bind_assoc]
    rw [esm_bind_ok (readReg_eval hmst)]
    rfl
  have hleg : (legalize_satp .RV64 0x8000000000000010#64 0#64).run s0 = .ok 0#64 s0 := by
    unfold legalize_satp legalize_satp64
    simp only [show satpMode_of_bits .RV64 (_get_Satp64_Mode (Mk_Satp64 0#64)) = some .Bare from rfl]
    rw [esm_bind_ok hSvbare]
    simp only [_root_.andM, toBool, pure_bind]
    rw [esm_bind_ok hvmem_sup]
    have hze16 : ∀ hi : Int, zero_extend (m := 16) (Sail.BitVec.extractLsb (0#16 : BitVec 16) hi 0) = 0#16 := by
      intro hi; apply BitVec.eq_of_toNat_eq
      simp [zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb]
    have hze44 : ∀ hi : Int, zero_extend (m := 44) (Sail.BitVec.extractLsb (0#44 : BitVec 44) hi 0) = 0#44 := by
      intro hi; apply BitVec.eq_of_toNat_eq
      simp [zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb]
    have h0a : _get_Satp64_Asid (Mk_Satp64 0#64) = 0#16 := by decide
    have h0p : _get_Satp64_PPN (Mk_Satp64 0#64) = 0#44 := by decide
    simp only [h0a, h0p, hze16, hze44]
    rfl
  have hwr_satp : (write_CSR 0x180#12 0#64).run s0 = .ok (.Ok 0#64) s1 := by
    have hwr_eq : write_CSR 0x180#12 0#64 = (do
        writeReg Register.satp (← legalize_satp (← cur_architecture ()) (← readReg Register.satp) 0#64)
        pure (Ok (← readReg Register.satp))) := rfl
    rw [hwr_eq]
    rw [esm_bind_ok hcur_arch, esm_bind_ok (readReg_eval hsatp), esm_bind_ok hleg]
    rw [esm_bind_ok (show (writeReg Register.satp 0#64).run s0 = .ok () s1 from rfl)]
    rw [esm_bind_ok (readReg_eval (by simp [s1] : s1.regs.get? Register.satp = some 0#64))]
    rfl
  have hrun : (execute instr).run s0 = .ok RETIRE_SUCCESS s1 := by
    dsimp only [instr, execute]
    unfold execute_CSRReg doCSR
    rw [esm_bind_ok hcur,
        show (csrop.CSRRW == csrop.CSRRW || bne zreg zreg) = true by decide,
        esm_bind_ok hchk]
    simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               show (csrop.CSRRW == csrop.CSRRW && zreg == zreg) = true by decide]
    unfold handle_csr_op
    simp only [show is_ylen_csr 0x180#12 = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold default_handle_csr_op
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [esm_bind_ok (show (rX_bits zreg).run s0 = .ok 0#64 s0 from rfl)]
    rw [esm_bind_ok hwr_satp]; rfl
  have hsatp1 : s1.regs.get? Register.satp = some 0#64 := by simp [s1]
  have hnot_ctrl : ¬ CtrlRegsEq s0 s1 := by
    intro hctrl
    have heq := hctrl.1 Register.satp (by decide)
    rw [hsatp, hsatp1] at heq
    cases heq
  exact ⟨s1, hrun, hsatp1, hnot_ctrl, fun _ _ hinv => hnot_ctrl hinv.core.ctrl⟩

end CheriProofs.Tests.Sandboxing
