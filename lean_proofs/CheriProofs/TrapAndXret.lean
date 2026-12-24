/-
  CheriProofs.TrapAndXret
  =======================
  Formal proofs of RISC-V CHERI (RVY) trap, NMI, `MRET`/`SRET`, `xtvec`
  vector-range representability, and `PCC.address = PC` coupling properties
  against `riscv-priv-integration.adoc:23-113`.

  Main results:
  1. `handle_trap_extension_wf`, `handle_trap_extension_bounded_of_coupled`,
     `handle_trap_extension_debug_noop`, `handle_trap_extension_user_err`:
     well-formedness (unconditional), authority monotonicity under `PCC.address = pc`,
     and exact debug-mode / privilege behavior.
  2. `handle_nmi_extension_wf`, `handle_nmi_extension_installs_root_pcc`:
     NMI preserves `StateWellFormed`, installs `{ root_cap with address := handler_pc }`
     into `nextPCC`, and saves legalized `PCC` at `pc` into `mepc_y`.
  3. `prepare_xret_target_wf`, `prepare_xret_target_unseals_epc`,
     `prepare_trap_vector_does_not_unseal`:
     `MRET`/`SRET` (`prepare_xret_target`) preserves `StateWellFormed`, returns
     aligned `epc_y.address` (bit 0 cleared via `align_pc`), and ALWAYS unseals
     `nextPCC` (`nextPCC.sealed = false`); by contrast, `prepare_trap_vector`
     does NOT unseal `mtvec_y`/`stvec_y` (matching `riscv-priv-integration.adoc`).
  4. `legalize_tvec_y_clears_sealed_tag`, `tvec_y_vector_range_check_direct_iff`,
     `tvec_y_vector_range_check_vectored_spec`,
     `tvec_y_vector_range_check_direct_preserves_bounds`:
     sealed capabilities written to `mtvec_y`/`stvec_y` ALWAYS read back untagged;
     exact `Direct` vs `Vectored` representability across
     `[base, base + 4 * max_interrupt]`; and direct discharge of
     `prepare_trap_vector_bounded`'s representability obligation for `TV_Direct`.
  5. `PcPccCoupled`, `tick_pc_wf_and_coupled`, `force_pc_wf_and_coupled`:
     `tick_pc` and `force_pc` preserve `StateWellFormed` and establish
     `PCC.address = PC`.
-/

import CheriProofs.StateTransitions
import CheriProofs.CsrAndTraps
import LeanRV64D.RiscvInstsEnd

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 0. Local Helpers -/

theorem capWellFormed_root_cap : capWellFormed root_cap := by
  intro _
  unfold capIsMalformed boundsMalformed permsMalformed capReservedValid root_cap null_cap
  decide

private theorem set_next_pcc_inv (A : AllCapInv) (c : Capability) (hc : A.cap c) :
    PreservesInv A.inv (set_next_pcc c) (fun _ => True) := by
  unfold set_next_pcc
  exact PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap c)) fun _ hc' =>
    hc' ▸ A.writeY .nextPCC c hc

private theorem getCapBoundsBits_total (c : Capability) (hE : c.E ≥ 0) (s : State) :
    ∃ opt, (getCapBoundsBits c).run s = .ok opt s := by
  unfold getCapBoundsBits
  cases capIsMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hge : (c.E ≥b 0) = true := by
      show decide (c.E ≥ 0) = true; exact decide_eq_true hE
    have hass : (sail_assert (c.E ≥b 0) "Cap is malformed if E<0").run s = .ok () s := by
      simp only [sail_assert, PreSail.sail_assert, hge, ↓reduceIte]; rfl
    rw [esm_bind_ok hass]; exact ⟨_, rfl⟩
  · exact ⟨none, rfl⟩

private theorem getCapBounds_total (c : Capability) (hE : c.E ≥ 0) (s : State) :
    ∃ opt, (getCapBounds c).run s = .ok opt s := by
  unfold getCapBounds
  obtain ⟨opt, hopt⟩ := getCapBoundsBits_total c hE s
  rw [esm_bind_ok hopt]
  cases opt <;> exact ⟨_, rfl⟩

private theorem capBoundsEqual_total (c1 c2 : Capability) (hE1 : c1.E ≥ 0) (hE2 : c2.E ≥ 0) (s : State) :
    ∃ b, (capBoundsEqual c1 c2).run s = .ok b s := by
  unfold capBoundsEqual
  obtain ⟨b1, hb1⟩ := getCapBounds_total c1 hE1 s
  obtain ⟨b2, hb2⟩ := getCapBounds_total c2 hE2 s
  rw [esm_bind_ok hb1, esm_bind_ok hb2]
  cases b1 <;> cases b2 <;> exact ⟨_, rfl⟩

private theorem capBoundsInfinite_total (c : Capability) (hE : c.E ≥ 0) (s : State) :
    ∃ b, (capBoundsInfinite c).run s = .ok b s := by
  unfold capBoundsInfinite
  obtain ⟨opt, hopt⟩ := getCapBounds_total c hE s
  rw [esm_bind_ok hopt]
  cases opt <;> exact ⟨_, rfl⟩

private theorem convertInvalidAddrCap_eval (c : Capability) (hE : c.E ≥ 0) (s : State) :
    (convertInvalidAddrCap c).run s = .ok c s := by
  cases h : (convertInvalidAddrCap c).run s with
  | ok c' s' =>
    obtain ⟨hs', hc', _⟩ := pureSail_convertInvalidAddrCap c s c' s' h
    rw [hs', hc']
  | error e s' =>
    exfalso
    unfold convertInvalidAddrCap convertInvalidAddrBits validAddr at h
    dsimp only at h
    simp only [bne_self_eq_false, Bool.false_and, Functions.not, Bool.not_false,
               _root_.andM, pure_bind, toBool, Bool.true_or, Bool.or_true, bind_assoc] at h
    obtain ⟨b, hb⟩ := capBoundsInfinite_total c hE s
    rw [esm_bind_ok hb] at h; cases h

theorem set_next_pcc_eval (c : Capability) (hE : c.E ≥ 0) (s : State) :
    (set_next_pcc c).run s = .ok () { s with regs := s.regs.insert Register.nextPCC c } := by
  unfold set_next_pcc
  rw [esm_bind_ok (convertInvalidAddrCap_eval c hE s)]
  rfl

theorem set_next_pcc_ok_elim (c : Capability) (s s' : State)
    (h : (set_next_pcc c).run s = .ok () s') :
    s' = { s with regs := s.regs.insert Register.nextPCC c } := by
  unfold set_next_pcc at h
  sail_step h => c1, s1, h1
  obtain ⟨hs1, hc1, _⟩ := pureSail_convertInvalidAddrCap c s c1 s1 h1
  rw [hs1, hc1] at h
  exact writeReg_ok_elim h

/-! ### 1. `handle_trap_extension`: Well-Formedness, Authority Monotonicity, & Exact Semantics -/

/-- **`handle_trap_extension` Invariant Preservation** (generalized over `AllCapInv`). -/
theorem handle_trap_extension_wf_inv (A : AllCapInv) (hwf_cap : ∀ c, capWellFormed c → A.cap c)
    (p : Privilege) (pc : BitVec 64) :
    PreservesInv A.inv (handle_trap_extension p pc) (fun _ => True) := by
  unfold handle_trap_extension
  refine PreservesInv.bind (A.liftStateEq (StateEq.readReg Register.debug_mode_active)) fun dbg _ => ?_
  cases dbg with
  | true =>
    simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact PreservesInv.pure trivial
  | false =>
    simp only [Functions.not, Bool.not_false, ↓reduceIte]
    refine PreservesInv.bind (A.liftStateEq (StateEq.readReg Register.PCC)) fun pcc _ => ?_
    refine PreservesInv.bind (A.liftPure (pureSail_setCapAddr pcc pc)) fun ⟨_, newXepc⟩ _ => ?_
    cases p with
    | Machine => exact set_epc_y_inv A .mepc_y newXepc (fun c h _ => hwf_cap c h)
    | Supervisor => exact set_epc_y_inv A .sepc_y newXepc (fun c h _ => hwf_cap c h)
    | User => exact preservesInv_internal_error _ _ _ _

/-- **`handle_trap_extension` Well-Formedness**: For ANY target privilege `p` and trap `pc`,
    `handle_trap_extension p pc` preserves `StateWellFormed`. -/
theorem handle_trap_extension_wf (p : Privilege) (pc : BitVec 64) :
    PreservesWF (handle_trap_extension p pc) (fun _ => True) :=
  handle_trap_extension_wf_inv .wf (fun _ h => h) p pc

/-- **`handle_trap_extension` Authority Monotonicity under `PCC.address = pc`**:
    Whenever `AllCapsBoundedBy Auth s` holds and `pc = PCC.address` (the architectural
    `PCC`/`PC` coupling invariant on every instruction trap), `handle_trap_extension p pc`
    preserves `AllCapsBoundedBy Auth`. -/
theorem handle_trap_extension_bounded_of_coupled (Auth : AuthoritySet) (p : Privilege) (pc : BitVec 64)
    (s s' : State) (hinv : AllCapsBoundedBy Auth s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (handle_trap_extension p pc).run s = .ok () s') :
    AllCapsBoundedBy Auth s' := by
  unfold handle_trap_extension at hrun
  sail_step hrun => dbg, s1, hdbg
  obtain ⟨_, hs1⟩ := readReg_ok_elim hdbg; rw [hs1] at hrun
  cases dbg with
  | true =>
    simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    rw [← hrun.2]; exact hinv
  | false =>
    simp only [Functions.not, Bool.not_false, ↓reduceIte] at hrun
    sail_step hrun => pcc, s2, hpcc
    obtain ⟨hget_pcc, hs2⟩ := readReg_ok_elim hpcc; rw [hs2] at hrun
    have hpcc_auth : Auth.holds pcc := hinv Register.PCC pcc hget_pcc
    have haddr_eq : pcc.address = pc := hcoupled pcc hget_pcc
    sail_step hrun => pair, s3, hset
    obtain ⟨hs3, ⟨hnew, _⟩, _⟩ := pureSail_setCapAddr pcc pc s pair s3 hset
    rw [hs3] at hrun
    have hpair_eq : pair.2 = pcc := by
      rw [hnew, ← haddr_eq]
    cases p with
    | Machine =>
      have := set_mepc_y_bounded Auth pair.2 (hpair_eq ▸ hpcc_auth) s () s' hinv hrun
      exact this.1
    | Supervisor =>
      have := set_sepc_y_bounded Auth pair.2 (hpair_eq ▸ hpcc_auth) s () s' hinv hrun
      exact this.1
    | User => exact absurd hrun internal_error_not_ok

/-- In Debug Mode (`debug_mode_active = true`), `handle_trap_extension` is a complete no-op
    (never mutates `mepc_y` or `sepc_y`). -/
theorem handle_trap_extension_debug_noop (p : Privilege) (pc : BitVec 64) (s : State)
    (hdbg : s.regs.get? Register.debug_mode_active = some true) :
    (handle_trap_extension p pc).run s = .ok () s := by
  unfold handle_trap_extension
  have hr : (readReg Register.debug_mode_active).run s = .ok true s := by
    sail_run_simp; simp only [hdbg]; rfl
  rw [esm_bind_ok hr]
  rfl

/-- `handle_trap_extension` rejects `Privilege.User` (N-extension traps unsupported). -/
theorem handle_trap_extension_user_err (pc : BitVec 64) (s s' : State)
    (hdbg : s.regs.get? Register.debug_mode_active = some false) :
    (handle_trap_extension .User pc).run s ≠ .ok () s' := by
  intro hrun
  unfold handle_trap_extension at hrun
  have hr : (readReg Register.debug_mode_active).run s = .ok false s := by
    sail_run_simp; simp only [hdbg]; rfl
  rw [esm_bind_ok hr] at hrun
  simp only [Functions.not, Bool.not_false, ↓reduceIte] at hrun
  sail_step hrun => pcc, s1, hpcc
  sail_step hrun => pair, s2, hset
  exact internal_error_not_ok hrun

/-! ### 2. `handle_nmi_extension`: Well-Formedness & Exact Root-PCC Installation -/

/-- **`handle_nmi_extension` Invariant Preservation** (generalized over `AllCapInv`). -/
theorem handle_nmi_extension_wf_inv (A : AllCapInv) (hwf_cap : ∀ c, capWellFormed c → A.cap c)
    (pc handler_pc : BitVec 64) :
    PreservesInv A.inv (handle_nmi_extension pc handler_pc) (fun _ => True) := by
  unfold handle_nmi_extension
  refine PreservesInv.bind (A.liftPure (pureSail_setCapAddr root_cap handler_pc))
    fun ⟨_, nmi_pcc⟩ ⟨hnmi, _⟩ => ?_
  have hwf_nmi : capWellFormed nmi_pcc := by
    dsimp only at hnmi; rw [hnmi]; exact capWellFormed_with_address capWellFormed_root_cap handler_pc
  refine PreservesInv.bind (set_next_pcc_inv A nmi_pcc (hwf_cap _ hwf_nmi)) fun _ _ => ?_
  refine PreservesInv.bind (A.liftStateEq (StateEq.readReg Register.PCC)) fun pcc _ => ?_
  refine PreservesInv.bind (A.liftPure (pureSail_setCapAddr pcc pc)) fun ⟨_, newXepc⟩ _ => ?_
  exact set_epc_y_inv A .mepc_y newXepc (fun c h _ => hwf_cap c h)

/-- **`handle_nmi_extension` Well-Formedness**: NMI preserves `StateWellFormed`,
    constructing `nextPCC` from `root_cap` at `handler_pc` and saving legalized `PCC`
    at `pc` into `mepc_y`. -/
theorem handle_nmi_extension_wf (pc handler_pc : BitVec 64) :
    PreservesWF (handle_nmi_extension pc handler_pc) (fun _ => True) :=
  handle_nmi_extension_wf_inv .wf (fun _ h => h) pc handler_pc

/-- **Exact `handle_nmi_extension` Effect on `nextPCC`**:
    After `handle_nmi_extension pc handler_pc`, `nextPCC` holds `{ root_cap with address := handler_pc }`
    (tagged, unsealed, well-formed, full root authority). -/
theorem handle_nmi_extension_installs_root_pcc (pc handler_pc : BitVec 64)
    (s s' : State) (hrun : (handle_nmi_extension pc handler_pc).run s = .ok () s') :
    s'.regs.get? Register.nextPCC = some { root_cap with address := handler_pc } := by
  unfold handle_nmi_extension at hrun
  sail_step hrun => nmi_pair, s1, hnmi
  obtain ⟨hs1, ⟨hnmi_eq, _⟩, _⟩ := pureSail_setCapAddr root_cap handler_pc s nmi_pair s1 hnmi
  rw [hs1] at hrun
  have hE_nmi : nmi_pair.2.E ≥ 0 := by rw [hnmi_eq]; show root_cap.E ≥ 0; decide
  rw [esm_bind_ok (set_next_pcc_eval nmi_pair.2 hE_nmi s)] at hrun
  sail_step hrun => pcc, s2, hpcc
  obtain ⟨_, hs2⟩ := readReg_ok_elim hpcc; rw [hs2] at hrun
  sail_step hrun => epc_pair, s3, hepc
  obtain ⟨hs3, _, _⟩ := pureSail_setCapAddr pcc pc _ epc_pair s3 hepc; rw [hs3] at hrun
  unfold set_mepc_y at hrun
  sail_step hrun => v1, s4, hv1
  obtain ⟨hs4, _, _⟩ := pureSail_convertInvalidAddrCap epc_pair.2 _ v1 s4 hv1; rw [hs4] at hrun
  sail_step hrun => c', s5, hc'
  have hs5 : s5 = { s with regs := s.regs.insert Register.nextPCC nmi_pair.2 } := by
    unfold legalize_epc_y at hc'
    exact (pureSail_setCapAddrChecked_full v1 _ true).stateEq hc'
  rw [hs5] at hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs', hnmi_eq]
  have hne : (Register.mepc_y == Register.nextPCC) = false := rfl
  rw [Std.ExtDHashMap.get?_insert]
  simp only [hne, Bool.false_eq_true, ↓reduceDIte]
  rw [Std.ExtDHashMap.get?_insert_self]

/-! ### 3. `prepare_xret_target` vs `prepare_trap_vector`: Unsealing & Safety -/

/-- **`prepare_xret_target` Invariant Preservation** (generalized over `AllCapInv`). -/
theorem prepare_xret_target_wf_inv (A : AllCapInv) (hunseal : ∀ c, A.cap c → A.cap (unsealCap c))
    (p : Privilege) :
    PreservesInv A.inv (prepare_xret_target p) (fun _ => True) := by
  unfold prepare_xret_target
  refine PreservesInv.bind (P := A.cap) ?_ fun epc_y hcap => ?_
  · cases p with
    | Machine => exact get_epc_y_inv A .mepc_y
    | Supervisor => exact get_epc_y_inv A .sepc_y
    | User => exact preservesInv_internal_error _ _ _ _
  · refine PreservesInv.bind (set_next_pcc_inv A (unsealCap epc_y) (hunseal _ hcap)) fun _ _ => ?_
    exact PreservesInv.pure trivial

/-- **`prepare_xret_target` Well-Formedness**: `MRET` and `SRET` (`prepare_xret_target`)
    preserve `StateWellFormed` for `Machine` and `Supervisor` (and reject `User`). -/
theorem prepare_xret_target_wf (p : Privilege) :
    PreservesWF (prepare_xret_target p) (fun _ => True) :=
  prepare_xret_target_wf_inv .wf (fun _ => capWellFormed_unsealCap) p

/-- **`prepare_xret_target` Exact Unsealing & Return Address**:
    When `prepare_xret_target p` succeeds returning `ret_addr` and new state `s'`:
    1. `p ≠ Privilege.User`.
    2. `epc_y` comes from `get_mepc_y` (Machine) or `get_sepc_y` (Supervisor),
       with `ret_addr = epc_y.address` and bit 0 cleared (`BitVec.access ret_addr 0 = 0#1`).
    3. `nextPCC` in `s'` is `unsealCap epc_y`, so `nextPCC.sealed = false` ALWAYS
       (matching `riscv-priv-integration.adoc`: `mepc`/`sepc` are unsealed on `xRET`).
    4. Every other register is untouched. -/
theorem prepare_xret_target_unseals_epc (p : Privilege) (s s' : State) (ret_addr : BitVec 64)
    (hrun : (prepare_xret_target p).run s = .ok ret_addr s') :
    p ≠ Privilege.User ∧
    ∃ epc_y : Capability,
      (match p with | .Machine => (get_mepc_y ()).run s | .Supervisor => (get_sepc_y ()).run s | .User => .ok epc_y s) = .ok epc_y s ∧
      ret_addr = epc_y.address ∧
      BitVec.access ret_addr 0 = 0#1 ∧
      s' = { s with regs := s.regs.insert Register.nextPCC (unsealCap epc_y) } ∧
      (unsealCap epc_y).sealed = false := by
  unfold prepare_xret_target at hrun
  sail_step hrun => epc_y, s1, hepc
  have hpriv : p ≠ Privilege.User := by
    intro hu; subst hu; exact internal_error_not_ok hepc
  have hget_epc_spec : ∀ r : YlenReg,
      ∀ s0 c s1, (do let c1 ← r.read; let c2 ← r.read; setCapAddrChecked c1 (← align_pc c2.address) true).run s0 = .ok c s1 →
        s1 = s0 ∧ BitVec.access c.address 0 = 0#1 := fun r => by
    have hse : StateEq (do let c1 ← r.read; let c2 ← r.read; setCapAddrChecked c1 (← align_pc c2.address) true) :=
      StateEq.bind (by cases r <;> exact StateEq.readReg _) fun c1 =>
      StateEq.bind (by cases r <;> exact StateEq.readReg _) fun c2 =>
      StateEq.bind (stateEq_align_pc c2.address) fun al =>
      (pureSail_setCapAddrChecked_full c1 al true).toStateEq
    have hbit0 : PreservesRegs (do let c1 ← r.read; let c2 ← r.read; setCapAddrChecked c1 (← align_pc c2.address) true)
        (fun c => BitVec.access c.address 0 = 0#1) :=
      PreservesRegs.bind (by cases r <;> exact PreservesRegs.readReg _) fun c1 _ =>
      PreservesRegs.bind (by cases r <;> exact PreservesRegs.readReg _) fun c2 _ =>
      PreservesRegs.bind (preservesRegs_align_pc c2.address) fun al hal =>
      (pureSail_setCapAddrChecked_full c1 al true).toPreservesRegs.weaken fun _ ⟨_, _, haddr, _, _⟩ => haddr ▸ hal
    exact fun s0 c s1 hr => ⟨hse s0 c s1 hr, (hbit0 s0 c s1 hr).2⟩
  have ⟨hs1, hbit0⟩ : s1 = s ∧ BitVec.access epc_y.address 0 = 0#1 := by
    cases p with
    | User => exact absurd rfl hpriv
    | Machine => exact hget_epc_spec .mepc_y s epc_y s1 hepc
    | Supervisor => exact hget_epc_spec .sepc_y s epc_y s1 hepc
  rw [hs1] at hepc hrun
  sail_step hrun => _, s2, hset
  have hs2 := set_next_pcc_ok_elim (unsealCap epc_y) s s2 hset
  rw [hs2] at hrun
  obtain ⟨haddr, hs'⟩ := pure_ok_iff.mp hrun
  refine ⟨hpriv, epc_y, ?_, haddr.symm, haddr ▸ hbit0, hs'.symm, rfl⟩
  cases p with
  | Machine | Supervisor => exact hepc
  | User => exact absurd rfl hpriv

/-- **`prepare_xret_target` `IALIGN = 32` Enforcement**: When `Ext_Zca` is disabled,
    `prepare_xret_target p` clears bits `1:0` of the return address, and if the raw
    `mepc_y`/`sepc_y` capability is sealed with non-zero bits `1:0`, `nextPCC` is
    installed untagged. -/
theorem prepare_xret_target_ialign32 (p : Privilege) (s s' : State) (ret_addr : BitVec 64)
    (raw : Capability)
    (hno_zca : (currentlyEnabled .Ext_Zca).run s = .ok false s)
    (hraw : (match p with
      | .Machine => s.regs.get? Register.mepc_y
      | .Supervisor => s.regs.get? Register.sepc_y
      | .User => none) = some raw)
    (hrun : (prepare_xret_target p).run s = .ok ret_addr s') :
    p ≠ Privilege.User ∧
    Sail.BitVec.extractLsb ret_addr 1 0 = 0#2 ∧
    (raw.sealed = true → Sail.BitVec.extractLsb raw.address 1 0 ≠ 0#2 →
      (s'.regs.get? Register.nextPCC).map (·.tag) = some false) := by
  obtain ⟨hpriv, epc_y, hepc, rfl, _, hs', _⟩ := prepare_xret_target_unseals_epc p s s' ret_addr hrun
  cases p with
  | User => exact absurd rfl hpriv
  | Machine =>
    have hspec := read_ylen_csr_mepc_spec raw s s epc_y hepc
    obtain ⟨_, raw', zca, hraw', hzca', _, _, hbits10, _, _, _, hseal, _⟩ := hspec
    dsimp only at hraw
    rw [hraw] at hraw'; have hraw_eq : raw' = raw := (Option.some.inj hraw').symm; rw [hraw_eq] at hseal
    rw [hno_zca] at hzca'; cases hzca'
    refine ⟨hpriv, hbits10 rfl, fun hs hnz => ?_⟩
    have hne : Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2)) ≠ raw.address := by
      intro heq
      have h0 : Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2))) 1 0 = 0#2 := by
        change Sail.BitVec.extractLsb (BitVec.updateSubrange raw.address 1 0 0#2) 1 0 = 0#2
        simp only [Sail.BitVec.extractLsb, BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
      rw [heq] at h0; exact hnz h0
    rw [hs', Std.ExtDHashMap.get?_insert_self]
    simp [unsealCap, hseal hs hne]
  | Supervisor =>
    have hspec := read_ylen_csr_sepc_spec raw s s epc_y hepc
    obtain ⟨_, raw', zca, hraw', hzca', _, _, hbits10, _, _, _, hseal, _⟩ := hspec
    dsimp only at hraw
    rw [hraw] at hraw'; have hraw_eq : raw' = raw := (Option.some.inj hraw').symm; rw [hraw_eq] at hseal
    rw [hno_zca] at hzca'; cases hzca'
    refine ⟨hpriv, hbits10 rfl, fun hs hnz => ?_⟩
    have hne : Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2)) ≠ raw.address := by
      intro heq
      have h0 : Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2))) 1 0 = 0#2 := by
        change Sail.BitVec.extractLsb (BitVec.updateSubrange raw.address 1 0 0#2) 1 0 = 0#2
        simp only [Sail.BitVec.extractLsb, BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
      rw [heq] at h0; exact hnz h0
    rw [hs', Std.ExtDHashMap.get?_insert_self]
    simp [unsealCap, hseal hs hne]

/-- **Contrast with `prepare_xret_target`**: `prepare_trap_vector` installs
    `{ tvec with address := addr }` directly into `nextPCC` WITHOUT unsealing
    (matching `riscv-priv-integration.adoc`: `mtvec_y`/`stvec_y` are NOT unsealed on trap;
    instead `legalize_tvec_y` clears the tag of any sealed capability on CSR write). -/
theorem prepare_trap_vector_does_not_unseal (p : Privilege) (c : BitVec 64)
    (s : State) (tvec : Capability) (addr : BitVec 64)
    (hE : tvec.E ≥ 0)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (htvec : (match p with | .Machine => s.regs.get? Register.mtvec_y | .Supervisor => s.regs.get? Register.stvec_y | .User => none) = some tvec)
    (hta : tvec_addr (Mk_Mtvec tvec.address) c = some addr) :
    (prepare_trap_vector p c).run s =
      .ok addr { s with regs := s.regs.insert Register.nextPCC { tvec with address := addr } } := by
  have hdbg_r : (readReg Register.debug_mode_active).run s = .ok false s := by
    sail_run_simp; simp only [hdbg]; rfl
  cases p with
  | User => cases htvec
  | Machine =>
    have hread : (readReg Register.mtvec_y).run s = .ok tvec s := by
      sail_run_simp; simp only [htvec]; rfl
    unfold prepare_trap_vector
    rw [esm_bind_ok hread]; simp only [hta, bind_assoc]
    rw [esm_bind_ok hdbg_r]; simp only [Functions.not, Bool.not_false, ↓reduceIte]
    rw [esm_bind_ok (set_next_pcc_eval { tvec with address := addr } hE s)]; rfl
  | Supervisor =>
    have hread : (readReg Register.stvec_y).run s = .ok tvec s := by
      sail_run_simp; simp only [htvec]; rfl
    unfold prepare_trap_vector
    rw [esm_bind_ok hread]; simp only [hta, bind_assoc]
    rw [esm_bind_ok hdbg_r]; simp only [Functions.not, Bool.not_false, ↓reduceIte]
    rw [esm_bind_ok (set_next_pcc_eval { tvec with address := addr } hE s)]; rfl

/-! ### 4. `legalize_tvec_y` & `tvec_y_vector_range_check`: Direct vs Vectored Representability -/

/-- **Sealed Capability Written to `mtvec_y`/`stvec_y` Reads Back Untagged**
    (matching `riscv-priv-integration.adoc`):
    For ANY `o, v`, if `v.sealed = true`, then `legalize_tvec_y o v` ALWAYS produces
    an untagged capability (`t'.tag = false`). -/
theorem legalize_tvec_y_clears_sealed_tag (o v : Capability) (s : State) (t' : Capability) (s' : State)
    (hsealed : v.sealed = true)
    (hrun : (legalize_tvec_y o v).run s = .ok t' s') :
    t'.tag = false := by
  unfold legalize_tvec_y at hrun
  sail_step hrun => c1, s1, hc1
  obtain ⟨_, ⟨_, _, _, huns, _⟩, _⟩ := pureSail_setCapAddrChecked_full v (legalize_tvec (Mk_Mtvec o.address) v.address) false s c1 s1 hc1
  have hc1_untagged : c1.tag = false := by
    cases ht : c1.tag
    · rfl
    · exfalso
      have hc1_seal : c1.sealed = true := by
        unfold setCapAddrChecked at hc1
        sail_step hc1 => pr, sp, hpr
        obtain ⟨_, ⟨hpr2, _⟩, _⟩ := pureSail_setCapAddr v _ s pr sp hpr
        obtain ⟨heq, _⟩ := pure_ok_iff.mp hc1
        rw [← heq, clearTagIf, hpr2]; exact hsealed
      have := huns rfl ht
      rw [hc1_seal] at this; cases this
  obtain ⟨_, ⟨cond, hcond⟩⟩ := preservesRegs_tvec_y_vector_range_check c1 s1 t' s' hrun
  rw [hcond, clearTagIf, hc1_untagged]; rfl

private theorem mtvec_base_append_zero (a : BitVec 64) :
    (_get_Mtvec_Base (Mk_Mtvec a) +++ 0b00#2) = _update_Mtvec_Mode (Mk_Mtvec a) 0#2 := by
  change BitVec.append (BitVec.extractLsb' 2 62 a) 0#2 =
    (~~~((BitVec.allOnes 2).zeroExtend 64 <<< 0) &&& a) ||| ((0#2).zeroExtend 64 <<< 0)
  bv_decide

/-- **Exact `Direct` Mode Characterization of `tvec_y_vector_range_check`**:
    When `_get_Mtvec_Mode (Mk_Mtvec tvec.address) = 0b00#2` (`TV_Direct`) and `tvec.E ≥ 0`,
    `tvec_y_vector_range_check tvec` clears `tvec.tag` iff `base = tvec.address &&& ~3`
    is unrepresentable with respect to `tvec`, and preserves `tvec` unchanged otherwise. -/
theorem tvec_y_vector_range_check_direct_iff (tvec : Capability) (s : State)
    (hE : tvec.E ≥ 0)
    (hdir : _get_Mtvec_Mode (Mk_Mtvec tvec.address) = 0b00#2) :
    ∃ rep : Bool,
      (capBoundsEqual tvec { tvec with address := _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2 }).run s = .ok rep s ∧
      (tvec_y_vector_range_check tvec).run s = .ok (clearTagIf tvec !rep) s := by
  have hbase_run : (tvec_base_addr (Mk_Mtvec tvec.address)).run s =
      .ok (_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2) s := by
    unfold tvec_base_addr; rw [hdir]; rfl
  obtain ⟨rep, hrep⟩ := capBoundsEqual_total tvec { tvec with address := _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2 } hE hE s
  refine ⟨rep, hrep, ?_⟩
  unfold tvec_y_vector_range_check
  rw [esm_bind_ok hbase_run]
  have hset : (setCapAddr tvec (_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2)).run s =
      .ok (rep, { tvec with address := _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2 }) s := by
    unfold setCapAddr; rw [esm_bind_ok hrep]; rfl
  rw [esm_bind_ok hset]
  dsimp only
  have hmode : (_get_Mtvec_Mode (Mk_Mtvec (clearTagIf tvec (Functions.not rep)).address) !=
                trapVectorMode_bits_backwards TrapVectorMode.TV_Vector) = true := by
    change (_get_Mtvec_Mode (Mk_Mtvec tvec.address) != 0b01#2) = true
    rw [hdir]; decide
  simp only [hmode, ↓reduceIte]; rfl

/-- **Exact `Vectored` Mode Characterization of `tvec_y_vector_range_check`**:
    When `_get_Mtvec_Mode (Mk_Mtvec tvec.address) = 0b01#2` (`TV_Vector`) and `tvec.E ≥ 0`,
    `tvec_y_vector_range_check tvec` checks representability of BOTH:
    - the aligned vector base `base = _update_Mtvec_Mode tvec.address 0#2`, AND
    - the maximum interrupt entry `base + 4 * max_interrupt`
      (`13` = `Local_Counter_Overflow` when `Ext_Sscofpmf`, else `11` = `I_M_External`),
    clearing `tvec.tag` if EITHER endpoint is unrepresentable! -/
theorem tvec_y_vector_range_check_vectored_spec (tvec : Capability) (s : State)
    (hE : tvec.E ≥ 0)
    (hvec : _get_Mtvec_Mode (Mk_Mtvec tvec.address) = 0b01#2)
    (sscof : Bool) (hsscof : (currentlyEnabled .Ext_Sscofpmf).run s = .ok sscof s) :
    let base := _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2
    let max_cause_addr := ((_get_Mtvec_Base (Mk_Mtvec tvec.address)) +++ 0b00#2) +
      (if sscof then (13#64 <<< 2) else (11#64 <<< 2))
    ∃ rep1 rep2 : Bool,
      (capBoundsEqual tvec { tvec with address := base }).run s = .ok rep1 s ∧
      (capBoundsEqual (clearTagIf tvec !rep1) { (clearTagIf tvec !rep1) with address := max_cause_addr }).run s = .ok rep2 s ∧
      (tvec_y_vector_range_check tvec).run s =
        .ok (clearTagIf tvec (!(rep1 && rep2))) s := by
  have hbase_run : (tvec_base_addr (Mk_Mtvec tvec.address)).run s =
      .ok (_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2) s := by
    unfold tvec_base_addr; rw [hvec]; rfl
  obtain ⟨rep1, hrep1⟩ := capBoundsEqual_total tvec { tvec with address := _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2 } hE hE s
  let t1 := clearTagIf tvec !rep1
  have hE1 : t1.E ≥ 0 := hE
  let max_cause_addr := ((_get_Mtvec_Base (Mk_Mtvec tvec.address)) +++ 0b00#2) +
    (if sscof then (13#64 <<< 2) else (11#64 <<< 2))
  obtain ⟨rep2, hrep2⟩ := capBoundsEqual_total t1 { t1 with address := max_cause_addr } hE1 hE1 s
  refine ⟨rep1, rep2, hrep1, hrep2, ?_⟩
  unfold tvec_y_vector_range_check
  rw [esm_bind_ok hbase_run]
  have hset1 : (setCapAddr tvec (_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2)).run s =
      .ok (rep1, { tvec with address := _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2 }) s := by
    unfold setCapAddr; rw [esm_bind_ok hrep1]; rfl
  rw [esm_bind_ok hset1]
  dsimp only
  have hmode : (_get_Mtvec_Mode (Mk_Mtvec (clearTagIf tvec (Functions.not rep1)).address) !=
                trapVectorMode_bits_backwards TrapVectorMode.TV_Vector) = false := by
    change (_get_Mtvec_Mode (Mk_Mtvec tvec.address) != 0b01#2) = false
    rw [hvec]; decide
  simp only [hmode, Bool.false_eq_true, ↓reduceIte]
  rw [esm_bind_ok hsscof]
  have haddr_c : (clearTagIf tvec (Functions.not rep1)).address = tvec.address := rfl
  have hmax_tvec : tvec_addr (Mk_Mtvec tvec.address)
      (_update_Mcause_IsInterrupt
        (_update_Mcause_Cause (Mk_Mcause (zeros (n := 64)))
          (zero_extend (m := (64 -i 1)) (interruptType_to_bits
            (if sscof = true then InterruptType.Local_Counter_Overflow else InterruptType.I_M_External)))) 1#1) =
      some max_cause_addr := by
    unfold tvec_addr
    rw [hvec]
    cases sscof <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      change some (((_get_Mtvec_Base (Mk_Mtvec tvec.address)) +++ 0b00#2) + _) = some max_cause_addr
      congr 1)
  cases sscof <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hmax_tvec ⊢
    rw [haddr_c, hmax_tvec]
    simp only [pure_bind, Functions.not]
    have hset2 : (setCapAddr t1 max_cause_addr).run s = .ok (rep2, { t1 with address := max_cause_addr }) s := by
      unfold setCapAddr; rw [esm_bind_ok hrep2]; rfl
    rw [esm_bind_ok hset2]
    dsimp only
    have hor : ((pure (!rep2) <||> (do pure (!(← convertInvalidAddrCap { t1 with address := max_cause_addr }).tag))) : SailM Bool).run s =
        .ok (!(rep1 && rep2) || !tvec.tag) s := by
      unfold _root_.orM
      cases rep2
      · simp only [Bool.not_false, Bool.and_false, Bool.true_or]; rfl
      · simp only [Bool.not_true, Bool.and_true]
        change (do let x ← convertInvalidAddrCap { t1 with address := max_cause_addr }; pure (!x.tag)).run s = _
        rw [esm_bind_ok (convertInvalidAddrCap_eval { t1 with address := max_cause_addr } hE1 s)]
        cases rep1 <;> cases tvec <;> simp [t1, clearTagIf, Functions.not]
    rw [esm_bind_ok hor]
    cases rep1 <;> cases rep2 <;> cases tvec <;> simp [clearTagIf, Functions.not])

/-- **Connecting `tvec_y_vector_range_check` to `prepare_trap_vector` (`TV_Direct`)**:
    If a capability `tvec` in `TV_Direct` mode passes `tvec_y_vector_range_check` with
    `t'.tag = true`, then for EVERY cause `c`, `tvec_addr (Mk_Mtvec t'.address) c = some base`
    and `capBounds { t' with address := base } = capBounds t'` (directly discharging the
    representability premise of `prepare_trap_vector_bounded`). -/
theorem tvec_y_vector_range_check_direct_preserves_bounds (tvec t' : Capability) (c : BitVec 64)
    (s s' : State)
    (hdir : _get_Mtvec_Mode (Mk_Mtvec tvec.address) = 0b00#2)
    (hchk : (tvec_y_vector_range_check tvec).run s = .ok t' s')
    (htag : t'.tag = true) :
    ∃ base, tvec_addr (Mk_Mtvec t'.address) c = some base ∧
      capBounds { t' with address := base } = capBounds t' := by
  unfold tvec_y_vector_range_check at hchk
  have hbase_run : (tvec_base_addr (Mk_Mtvec tvec.address)).run s =
      .ok (_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2) s := by
    unfold tvec_base_addr; rw [hdir]; rfl
  rw [esm_bind_ok hbase_run] at hchk
  sail_step hchk => pr, s1, hset
  obtain ⟨hs1, ⟨hpr2, hrep⟩, _⟩ := pureSail_setCapAddr tvec (_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2) s pr s1 hset
  rw [hs1] at hchk
  have hmode : (_get_Mtvec_Mode (Mk_Mtvec (clearTagIf tvec (Functions.not pr.1)).address) !=
                trapVectorMode_bits_backwards TrapVectorMode.TV_Vector) = true := by
    change (_get_Mtvec_Mode (Mk_Mtvec tvec.address) != 0b01#2) = true
    rw [hdir]; decide
  simp only [hmode, ↓reduceIte] at hchk
  obtain ⟨ht'_eq, _⟩ := pure_ok_iff.mp hchk
  subst ht'_eq
  have hpr1 : pr.1 = true := by
    cases h : pr.1
    · rw [h] at htag; simp [clearTagIf, Functions.not] at htag
    · rfl
  have ht_eq : clearTagIf tvec (Functions.not pr.1) = tvec := by
    rw [hpr1]; cases tvec; simp [clearTagIf, Functions.not]
  rw [ht_eq]
  refine ⟨_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2, ?_, ?_⟩
  · unfold tvec_addr; rw [hdir, mtvec_base_append_zero]; rfl
  · obtain ⟨b, t, hb1, hb2, _, _⟩ := hrep hpr1
    rw [← hpr2, hb2, hb1]

/-! ### 5. `PCC.address = PC` Coupling & `AUIPC_capmode` Authority Monotonicity -/

/-- Architectural invariant coupling `PCC.address` with `PC`. -/
def PcPccCoupled (s : State) : Prop :=
  ∀ pc pcc, s.regs.get? Register.PC = some pc → s.regs.get? Register.PCC = some pcc →
    pcc.address = pc

/-- **`tick_pc` Preserves `StateWellFormed` and Establishes `PCC.address = PC`**:
    After `tick_pc ()`, `StateWellFormed s'` holds AND `PcPccCoupled s'` holds
    (with `PCC.address = PC = nextPC`, and `PCC.tag` cleared if `nextPCC` was
    unrepresentable, sealed, or malformed). -/
theorem tick_pc_wf_and_coupled (s s' : State)
    (hwf : StateWellFormed s)
    (hrun : (tick_pc ()).run s = .ok () s') :
    StateWellFormed s' ∧ PcPccCoupled s' := by
  unfold tick_pc at hrun
  sail_step hrun => npcc, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => npc, s2, h2; obtain ⟨hget_npc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => newPcc, s3, h3
  obtain ⟨hs3, ⟨hwf_new, _, haddr_new, _, _⟩, _⟩ := pureSail_setCapAddrChecked_full npcc npc false s newPcc s3 h3
  rw [hs3] at hrun
  sail_step hrun => _, s4, h4
  have hs4 := writeReg_ok_elim h4; rw [hs4] at hrun
  sail_step hrun => npc2, s5, h5; obtain ⟨hget_npc2, hs5⟩ := readReg_ok_elim h5; rw [hs5] at hrun
  have hnpc_eq : npc2 = npc := by
    have hne : (Register.PCC == Register.nextPC) = false := rfl
    simp only [Std.ExtDHashMap.get?_insert, hne, Bool.false_eq_true, ↓reduceDIte] at hget_npc2
    rw [hget_npc] at hget_npc2; cases hget_npc2; rfl
  rw [hnpc_eq] at hrun
  sail_step hrun => _, s6, h6
  have hs6 := writeReg_ok_elim h6; rw [hs6] at hrun
  sail_step hrun => pc_cb, s7, h7; obtain ⟨_, hs7⟩ := readReg_ok_elim h7; rw [hs7] at hrun
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']
  constructor
  · have hw1 : StateWellFormed { s with regs := s.regs.insert Register.PCC newPcc } :=
      (PreservesWF.writeReg Register.PCC newPcc hwf_new s () _ hwf rfl).1
    exact (PreservesWF.writeReg Register.PC npc trivial _ () _ hw1 rfl).1
  · intro pc pcc hpc hpcc
    simp only [Std.ExtDHashMap.get?_insert_self] at hpc
    have hpc_eq : pc = npc := by cases hpc; rfl
    have hne : (Register.PC == Register.PCC) = false := rfl
    rw [Std.ExtDHashMap.get?_insert] at hpcc
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hpcc
    rw [Std.ExtDHashMap.get?_insert_self] at hpcc
    have hpcc_eq : pcc = newPcc := by cases hpcc; rfl
    rw [hpcc_eq, hpc_eq, haddr_new]

/-- **`force_pc` Preserves `StateWellFormed` and Establishes `PCC.address = PC = addr`**. -/
theorem force_pc_wf_and_coupled (addr : BitVec 64) (s s' : State)
    (hwf : StateWellFormed s)
    (hrun : (force_pc addr).run s = .ok () s') :
    StateWellFormed s' ∧ PcPccCoupled s' ∧
    s'.regs.get? Register.PC = some (Sail.BitVec.truncate addr Functions.xlen) := by
  unfold force_pc at hrun
  sail_step hrun => _, s1, h1
  have hs1 := writeReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => pcc, s2, h2; obtain ⟨_, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => newPcc, s3, h3
  obtain ⟨hs3, ⟨hwf_new, _, haddr_new, _, _⟩, _⟩ :=
    pureSail_setCapAddrChecked_full pcc (Sail.BitVec.truncate addr Functions.xlen) false _ newPcc s3 h3
  rw [hs3] at hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs']
  have hne : (Register.PCC == Register.PC) = false := rfl
  have hself : (s.regs.insert Register.PC (Sail.BitVec.truncate addr Functions.xlen : RegisterType Register.PC)).get? Register.PC =
      some (Sail.BitVec.truncate addr Functions.xlen) := Std.ExtDHashMap.get?_insert_self
  refine ⟨?_, ?_, ?_⟩
  · have hw1 : StateWellFormed { s with regs := s.regs.insert Register.PC (Sail.BitVec.truncate addr Functions.xlen) } :=
      (PreservesWF.writeReg Register.PC (Sail.BitVec.truncate addr Functions.xlen) trivial s () _ hwf rfl).1
    exact (PreservesWF.writeReg Register.PCC newPcc hwf_new _ () _ hw1 rfl).1
  · intro pc pcc' hpc hpcc
    rw [Std.ExtDHashMap.get?_insert] at hpc
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hpc
    rw [hself] at hpc
    rw [Std.ExtDHashMap.get?_insert_self] at hpcc
    cases hpc; cases hpcc; exact haddr_new
  · rw [Std.ExtDHashMap.get?_insert]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    exact hself

end CheriProofs
