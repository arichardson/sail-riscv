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
import CheriProofs.NonCapEffect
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
  exact PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap c)) fun c' ⟨_, _, _, _, hwf', hcan', hle'⟩ =>
    A.writeY .nextPCC c' (A.downwardOf c' c hc hwf' hcan' hle')

private theorem getCapBoundsBits_total (c : Capability) (hE : c.E ≥ 0) (s : State) :
    ∃ opt, (getCapBoundsBits c).run s = .ok opt s := by
  unfold getCapBoundsBits
  cases capBoundsCheckMalformed c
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

theorem convertInvalidAddrCap_total (c : Capability) (hE : c.E ≥ 0) (s : State) :
    ∃ c', (convertInvalidAddrCap c).run s = .ok c' s := by
  unfold convertInvalidAddrCap; dsimp only
  simp only [sys_cheri_accurate_tag_clearing, Bool.false_and, Bool.or_false,
             _root_.andM, pure_bind, toBool]
  cases (Functions.not ((convertInvalidAddrBits c.address != c.address) && capIsSealed c))
  · exact ⟨_, rfl⟩
  · obtain ⟨inf, hinf⟩ := capBoundsInfinite_total c hE s
    simp only [bind_assoc, pure_bind]
    rw [esm_bind_ok hinf]
    exact ⟨_, rfl⟩

theorem convertInvalidAddrCap_eval_valid (c : Capability) (hE : c.E ≥ 0)
    (hv : validAddr c.address = true) (s : State) :
    (convertInvalidAddrCap c).run s = .ok c s := by
  have heq : convertInvalidAddrBits c.address = c.address := validAddr_convertInvalidAddrBits_eq c.address hv
  unfold convertInvalidAddrCap; dsimp only
  simp only [heq, bne_self_eq_false, Bool.false_and, Functions.not, Bool.not_false,
             hv, Bool.or_true, sys_cheri_accurate_tag_clearing, Bool.false_and, Bool.or_false,
             _root_.andM, pure_bind, toBool, bind_assoc]
  obtain ⟨inf, hinf⟩ := capBoundsInfinite_total c hE s
  rw [esm_bind_ok hinf]
  simp [clearTagIf, Functions.not]

theorem convertInvalidAddrCap_eval_root (a : BitVec 64) (s : State) :
    (convertInvalidAddrCap { root_cap with address := a }).run s =
      .ok { root_cap with address := convertInvalidAddrBits a } s := by
  let rc : Capability := { root_cap with address := a }
  have hinf : (capBoundsInfinite rc).run s = .ok true s := by
    have hbeq := capBounds_with_address_of_infinite root_cap a (capWellFormed_root_cap rfl) capCanonical_root_cap
      ⟨2 ^ 64, by decide, Nat.le_refl _⟩
    have hrc : capBounds rc = some (0, 2 ^ 64) := hbeq.trans (by decide)
    have hge : (rc.E ≥b 0) = true := by show (root_cap.E ≥b 0) = true; decide
    have hm : capIsMalformed rc = false := by
      change capIsMalformed root_cap = false; decide
    have hres : (getCapBounds rc).run s = .ok (some (0, 2 ^ 64)) s := by
      unfold capBounds at hrc
      unfold getCapBounds getCapBoundsBits at hrc ⊢
      simp only [capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm, Bool.false_eq_true, ↓reduceIte, hge, sail_assert, PreSail.sail_assert,
                 Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hrc ⊢
      exact congrArg (fun r => EStateM.Result.ok r s) hrc
    unfold capBoundsInfinite
    rw [esm_bind_ok hres]
    change (pure (decodedBoundsInfinite 0 (2 ^ 64)) : SailM Bool).run s = .ok true s
    rw [show decodedBoundsInfinite 0 (2 ^ 64) = true by decide]; rfl
  change (do
    let reducedAddr := convertInvalidAddrBits rc.address
    let addrModified := reducedAddr != rc.address
    let retainTag ← (pure (Functions.not (addrModified && capIsSealed rc))) <&&>
      (do pure ((← capBoundsInfinite rc) || (validAddr rc.address || (sys_cheri_accurate_tag_clearing && Functions.not addrModified))))
    let cap := { rc with address := reducedAddr }
    pure (clearTagIf cap (Functions.not retainTag))).run s =
    .ok { root_cap with address := convertInvalidAddrBits a } s
  have huns : capIsSealed rc = false := by
    change root_cap.sealed = false; decide
  dsimp only
  simp only [huns, Bool.and_false, Functions.not, Bool.not_false, sys_cheri_accurate_tag_clearing,
             Bool.false_and, Bool.or_false, _root_.andM, pure_bind, toBool, bind_assoc]
  rw [esm_bind_ok hinf]
  simp [rc, clearTagIf, Functions.not]

theorem set_next_pcc_eval (c : Capability) (hE : c.E ≥ 0)
    (hv : validAddr c.address = true) (s : State) :
    (set_next_pcc c).run s = .ok () { s with regs := s.regs.insert Register.nextPCC c } := by
  unfold set_next_pcc
  rw [esm_bind_ok (convertInvalidAddrCap_eval_valid c hE hv s)]
  rfl

theorem set_next_pcc_ok_elim (c : Capability) (s s' : State)
    (h : (set_next_pcc c).run s = .ok () s') :
    ∃ c', (convertInvalidAddrCap c).run s = .ok c' s ∧
      s' = { s with regs := s.regs.insert Register.nextPCC c' } := by
  unfold set_next_pcc at h
  sail_step h => c1, s1, h1
  have hs1 : s1 = s := (pureSail_convertInvalidAddrCap c).stateEq h1
  rw [hs1] at h1 h
  exact ⟨c1, h1, writeReg_ok_elim h⟩

/-! ### 1. `handle_trap_extension`: Well-Formedness, Authority Monotonicity, & Exact Semantics -/

/-- **`handle_trap_extension` Invariant Preservation** (generalized over `AllCapInv`). -/
theorem handle_trap_extension_wf_inv (A : AllCapInv) (hwf_cap : ∀ c, capWellFormed c → A.cap c)
    (hpcc_wf : ∀ s pcc, A.inv s → s.regs.get? Register.PCC = some pcc → capWellFormed pcc)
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
    refine PreservesInv.bind (P := capWellFormed)
      (fun st pcc st' hinv hrun => by obtain ⟨hg, rfl⟩ := readReg_ok_elim hrun; exact ⟨hinv, hpcc_wf st' pcc hinv hg⟩)
      fun pcc hpcc => ?_
    refine PreservesInv.bind (A.liftPure (pureSail_setCapAddr pcc pc)) fun ⟨_, newXepc⟩ ⟨hnew, _⟩ => ?_
    have hwf_new : capWellFormed newXepc := by
      dsimp only at hnew; rw [hnew]; exact capWellFormed_with_address hpcc pc
    cases p with
    | Machine => exact set_epc_y_inv A .mepc_y newXepc (fun c h _ _ => hwf_cap c (h hwf_new))
    | Supervisor => exact set_epc_y_inv A .sepc_y newXepc (fun c h _ _ => hwf_cap c (h hwf_new))
    | User => exact preservesInv_internal_error _ _ _ _

/-- **`handle_trap_extension` Well-Formedness**: For ANY target privilege `p` and trap `pc`,
    `handle_trap_extension p pc` preserves `StateWellFormed`. -/
theorem handle_trap_extension_wf (p : Privilege) (pc : BitVec 64) :
    PreservesWellFormed (handle_trap_extension p pc) (fun _ => True) :=
  handle_trap_extension_wf_inv .wf (fun _ h => h) (fun _ _ h hg => h _ _ hg) p pc

/-- **`handle_trap_extension` Authority Monotonicity under `PCC.address = pc`**:
    Whenever `AllCapsBoundedBy Auth s` holds and `pc = PCC.address` (the architectural
    `PCC`/`PC` coupling invariant on every instruction trap), `handle_trap_extension p pc`
    preserves `AllCapsBoundedBy Auth`. -/
theorem handle_trap_extension_bounded_of_coupled_strict (strictAuth : StrictAuthoritySet) (p : Privilege) (pc : BitVec 64)
    (s s' : State) (hinv : AllCapsStrictBoundedCanon strictAuth s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (handle_trap_extension p pc).run s = .ok () s') :
    AllCapsStrictBoundedCanon strictAuth s' := by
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
    have hpcc_auth : strictAuth.holds pcc := hinv.1 Register.PCC pcc hget_pcc
    have hpcc_can : CapCanonical pcc := hinv.2 Register.PCC pcc hget_pcc
    have haddr_eq : pcc.address = pc := hcoupled pcc hget_pcc
    sail_step hrun => pair, s3, hset
    obtain ⟨hs3, ⟨hnew, _⟩, _⟩ := pureSail_setCapAddr pcc pc s pair s3 hset
    rw [hs3] at hrun
    have hpair_eq : pair.2 = pcc := by
      rw [hnew, ← haddr_eq]
    cases p with
    | Machine =>
      exact (set_mepc_y_bounded_strict strictAuth pair.2 (hpair_eq ▸ hpcc_auth) (hpair_eq ▸ hpcc_can) s () s' hinv hrun).1
    | Supervisor =>
      exact (set_sepc_y_bounded_strict strictAuth pair.2 (hpair_eq ▸ hpcc_auth) (hpair_eq ▸ hpcc_can) s () s' hinv hrun).1
    | User => exact absurd hrun internal_error_not_ok

theorem handle_trap_extension_bounded_of_coupled (Auth : AuthoritySet) (p : Privilege) (pc : BitVec 64)
    (s s' : State) (hinv : AllCapsBoundedCanon Auth s)
    (hcoupled : ∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc)
    (hrun : (handle_trap_extension p pc).run s = .ok () s') :
    AllCapsBoundedCanon Auth s' :=
  handle_trap_extension_bounded_of_coupled_strict Auth.toStrict p pc s s' hinv hcoupled hrun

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
    (hpcc_wf : ∀ s pcc, A.inv s → s.regs.get? Register.PCC = some pcc → capWellFormed pcc)
    (pc handler_pc : BitVec 64) :
    PreservesInv A.inv (handle_nmi_extension pc handler_pc) (fun _ => True) := by
  unfold handle_nmi_extension
  refine PreservesInv.bind (A.liftPure (pureSail_setCapAddr root_cap handler_pc))
    fun ⟨_, nmi_pcc⟩ ⟨hnmi, _⟩ => ?_
  have hwf_nmi : capWellFormed nmi_pcc := by
    dsimp only at hnmi; rw [hnmi]; exact capWellFormed_with_address capWellFormed_root_cap handler_pc
  refine PreservesInv.bind (set_next_pcc_inv A nmi_pcc (hwf_cap _ hwf_nmi)) fun _ _ => ?_
  refine PreservesInv.bind (P := capWellFormed)
    (fun st pcc st' hinv hrun => by obtain ⟨hg, rfl⟩ := readReg_ok_elim hrun; exact ⟨hinv, hpcc_wf st' pcc hinv hg⟩)
    fun pcc hpcc => ?_
  refine PreservesInv.bind (A.liftPure (pureSail_setCapAddr pcc pc)) fun ⟨_, newXepc⟩ ⟨hnew, _⟩ => ?_
  have hwf_new : capWellFormed newXepc := by
    dsimp only at hnew; rw [hnew]; exact capWellFormed_with_address hpcc pc
  exact set_epc_y_inv A .mepc_y newXepc (fun c h _ _ => hwf_cap c (h hwf_new))

/-- **`handle_nmi_extension` Well-Formedness**: NMI preserves `StateWellFormed`,
    constructing `nextPCC` from `root_cap` at `handler_pc` and saving legalized `PCC`
    at `pc` into `mepc_y`. -/
theorem handle_nmi_extension_wf (pc handler_pc : BitVec 64) :
    PreservesWellFormed (handle_nmi_extension pc handler_pc) (fun _ => True) :=
  handle_nmi_extension_wf_inv .wf (fun _ h => h) (fun _ _ h hg => h _ _ hg) pc handler_pc

/-- **Exact `handle_nmi_extension` Effect on `nextPCC`**:
    After `handle_nmi_extension pc handler_pc`, `nextPCC` holds
    `{ root_cap with address := convertInvalidAddrBits handler_pc }`
    (tagged, unsealed, well-formed, full root authority). -/
theorem handle_nmi_extension_installs_root_pcc (pc handler_pc : BitVec 64)
    (s s' : State) (hrun : (handle_nmi_extension pc handler_pc).run s = .ok () s') :
    s'.regs.get? Register.nextPCC = some { root_cap with address := convertInvalidAddrBits handler_pc } := by
  unfold handle_nmi_extension at hrun
  sail_step hrun => nmi_pair, s1, hnmi
  obtain ⟨hs1, ⟨hnmi_eq, _⟩, _⟩ := pureSail_setCapAddr root_cap handler_pc s nmi_pair s1 hnmi
  rcases nmi_pair with ⟨_, nmi_pcc⟩
  dsimp only at hnmi_eq hrun
  rw [hs1, hnmi_eq] at hrun
  have hsn : (set_next_pcc { root_cap with address := handler_pc }).run s =
      .ok () { s with regs := s.regs.insert Register.nextPCC { root_cap with address := convertInvalidAddrBits handler_pc } } := by
    unfold set_next_pcc
    rw [esm_bind_ok (convertInvalidAddrCap_eval_root handler_pc s)]; rfl
  rw [esm_bind_ok hsn] at hrun
  sail_step hrun => pcc, s2, hpcc
  obtain ⟨_, hs2⟩ := readReg_ok_elim hpcc; rw [hs2] at hrun
  sail_step hrun => epc_pair, s3, hepc
  obtain ⟨hs3, _, _⟩ := pureSail_setCapAddr pcc pc _ epc_pair s3 hepc; rw [hs3] at hrun
  unfold set_mepc_y at hrun
  sail_step hrun => v1, s4, hv1
  have hs4 : s4 = { s with regs := s.regs.insert Register.nextPCC { root_cap with address := convertInvalidAddrBits handler_pc } } :=
    (pureSail_convertInvalidAddrCap epc_pair.2).stateEq hv1
  rw [hs4] at hrun
  sail_step hrun => c', s5, hc'
  have hs5 : s5 = { s with regs := s.regs.insert Register.nextPCC { root_cap with address := convertInvalidAddrBits handler_pc } } := by
    unfold legalize_epc_y at hc'
    exact (pureSail_setCapAddrChecked v1 _ true).stateEq hc'
  rw [hs5] at hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs']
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
    PreservesWellFormed (prepare_xret_target p) (fun _ => True) :=
  prepare_xret_target_wf_inv .wf (fun _ => capWellFormed_unsealCap) p

/-- **`prepare_xret_target` Exact Unsealing & Return Address**:
    When `prepare_xret_target p` succeeds returning `ret_addr` and new state `s'`:
    1. `p ≠ Privilege.User`.
    2. `epc_y` comes from `get_mepc_y` (Machine) or `get_sepc_y` (Supervisor),
       with `ret_addr = epc_y.address` and bit 0 cleared (`BitVec.access ret_addr 0 = 0#1`).
    3. `nextPCC` in `s'` is `conv` from `convertInvalidAddrCap (unsealCap epc_y)`,
       so `conv.sealed = false` ALWAYS and `conv.address = convertInvalidAddrBits epc_y.address`
       (matching `riscv-priv-integration.adoc`: `mepc`/`sepc` are unsealed on `xRET`).
    4. Every other register is untouched. -/
theorem prepare_xret_target_unseals_epc (p : Privilege) (s s' : State) (ret_addr : BitVec 64)
    (hrun : (prepare_xret_target p).run s = .ok ret_addr s') :
    p ≠ Privilege.User ∧
    ∃ (epc_y conv : Capability),
      (match p with | .Machine => (get_mepc_y ()).run s | .Supervisor => (get_sepc_y ()).run s | .User => .ok epc_y s) = .ok epc_y s ∧
      (convertInvalidAddrCap (unsealCap epc_y)).run s = .ok conv s ∧
      ret_addr = epc_y.address ∧
      BitVec.access ret_addr 0 = 0#1 ∧
      s' = { s with regs := s.regs.insert Register.nextPCC conv } ∧
      conv.sealed = false ∧
      conv.address = convertInvalidAddrBits epc_y.address := by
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
      (pureSail_setCapAddrChecked c1 al true).toStateEq
    have hbit0 : PreservesRegs (do let c1 ← r.read; let c2 ← r.read; setCapAddrChecked c1 (← align_pc c2.address) true)
        (fun c => BitVec.access c.address 0 = 0#1) :=
      PreservesRegs.bind (by cases r <;> exact PreservesRegs.readReg _) fun c1 _ =>
      PreservesRegs.bind (by cases r <;> exact PreservesRegs.readReg _) fun c2 _ =>
      PreservesRegs.bind (preservesRegs_align_pc c2.address) fun al hal =>
      (pureSail_setCapAddrChecked c1 al true).toPreservesRegs.weaken fun _ ⟨_, _, haddr, _, _⟩ => haddr ▸ hal
    exact fun s0 c s1 hr => ⟨hse s0 c s1 hr, (hbit0 s0 c s1 hr).2⟩
  have ⟨hs1, hbit0⟩ : s1 = s ∧ BitVec.access epc_y.address 0 = 0#1 := by
    cases p with
    | User => exact absurd rfl hpriv
    | Machine => exact hget_epc_spec .mepc_y s epc_y s1 hepc
    | Supervisor => exact hget_epc_spec .sepc_y s epc_y s1 hepc
  rw [hs1] at hepc hrun
  sail_step hrun => _, s2, hset
  obtain ⟨conv, hconv, hs2⟩ := set_next_pcc_ok_elim (unsealCap epc_y) s s2 hset
  obtain ⟨_, ⟨hconv_addr, _, hconv_seal, _⟩, _⟩ := pureSail_convertInvalidAddrCap (unsealCap epc_y) s conv s hconv
  rw [hs2] at hrun
  obtain ⟨haddr, hs'⟩ := pure_ok_iff.mp hrun
  refine ⟨hpriv, epc_y, conv, ?_, hconv, haddr.symm, haddr ▸ hbit0, hs'.symm, hconv_seal, hconv_addr⟩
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
  obtain ⟨hpriv, epc_y, conv, hepc, hconv, rfl, _, hs', _, _⟩ := prepare_xret_target_unseals_epc p s s' ret_addr hrun
  have hres : EpcReadResult raw epc_y false := by
    cases p with
    | User => exact absurd rfl hpriv
    | Machine =>
      obtain ⟨_, raw', zca, hraw', hzca', _, hres⟩ := read_ylen_csr_mepc_spec raw s s epc_y hepc
      dsimp only at hraw; rw [hraw] at hraw'
      rw [hno_zca] at hzca'; cases hzca'
      exact (Option.some.inj hraw').symm ▸ hres
    | Supervisor =>
      obtain ⟨_, raw', zca, hraw', hzca', _, hres⟩ := read_ylen_csr_sepc_spec raw s s epc_y hepc
      dsimp only at hraw; rw [hraw] at hraw'
      rw [hno_zca] at hzca'; cases hzca'
      exact (Option.some.inj hraw').symm ▸ hres
  refine ⟨hpriv, hres.ialign32_low_zero rfl, fun hseal hnz => ?_⟩
  rw [hs', Std.ExtDHashMap.get?_insert_self]
  obtain ⟨_, ⟨_, _, _, htag_imp, _⟩, _⟩ := pureSail_convertInvalidAddrCap (unsealCap epc_y) s conv s hconv
  have hconv_tag : conv.tag = false := by
    cases ht : conv.tag
    · rfl
    · have h := htag_imp ht
      simp [unsealCap, hres.sealed_cleared hseal (alignedPcAddr_ialign32_ne_of_low_nz hnz)] at h
  simp [hconv_tag]

/-- **Contrast with `prepare_xret_target`**: `prepare_trap_vector` installs
    the result of `convertInvalidAddrCap { tvec with address := addr }` directly into `nextPCC`
    WITHOUT unsealing (matching `riscv-priv-integration.adoc`: `mtvec_y`/`stvec_y` are NOT
    unsealed on trap; instead `legalize_tvec_y` clears the tag of any sealed capability on CSR write). -/
theorem prepare_trap_vector_does_not_unseal (p : Privilege) (c : BitVec 64)
    (s : State) (tvec : Capability) (addr : BitVec 64)
    (hE : tvec.E ≥ 0)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (htvec : (match p with | .Machine => s.regs.get? Register.mtvec_y | .Supervisor => s.regs.get? Register.stvec_y | .User => none) = some tvec)
    (hta : tvec_addr (Mk_Mtvec tvec.address) c = some addr) :
    ∃ conv, (convertInvalidAddrCap { tvec with address := addr }).run s = .ok conv s ∧
      conv.sealed = tvec.sealed ∧
      (prepare_trap_vector p c).run s =
        .ok addr { s with regs := s.regs.insert Register.nextPCC conv } := by
  obtain ⟨conv, hconv⟩ := convertInvalidAddrCap_total { tvec with address := addr } hE s
  obtain ⟨_, ⟨_, _, hseal, _⟩, _⟩ := pureSail_convertInvalidAddrCap { tvec with address := addr } s conv s hconv
  have hdbg_r : (readReg Register.debug_mode_active).run s = .ok false s := by
    sail_run_simp; simp only [hdbg]; rfl
  refine ⟨conv, hconv, hseal, ?_⟩
  cases p with
  | User => cases htvec
  | Machine =>
    have hread : (readReg Register.mtvec_y).run s = .ok tvec s := by
      sail_run_simp; simp only [htvec]; rfl
    unfold prepare_trap_vector
    rw [esm_bind_ok hread]; simp only [hta, bind_assoc]
    rw [esm_bind_ok hdbg_r]; simp only [Functions.not, Bool.not_false, ↓reduceIte]
    unfold set_next_pcc; simp only [bind_assoc]; rw [esm_bind_ok hconv]; rfl
  | Supervisor =>
    have hread : (readReg Register.stvec_y).run s = .ok tvec s := by
      sail_run_simp; simp only [htvec]; rfl
    unfold prepare_trap_vector
    rw [esm_bind_ok hread]; simp only [hta, bind_assoc]
    rw [esm_bind_ok hdbg_r]; simp only [Functions.not, Bool.not_false, ↓reduceIte]
    unfold set_next_pcc; simp only [bind_assoc]; rw [esm_bind_ok hconv]; rfl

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
  obtain ⟨_, ⟨_, _, _, huns, _⟩, _⟩ := pureSail_setCapAddrChecked v (legalize_tvec (Mk_Mtvec o.address) v.address) false s c1 s1 hc1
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
    ∃ (rep1 rep2 : Bool) (convCap : Capability),
      (capBoundsEqual tvec { tvec with address := base }).run s = .ok rep1 s ∧
      (capBoundsEqual (clearTagIf tvec !rep1) { (clearTagIf tvec !rep1) with address := max_cause_addr }).run s = .ok rep2 s ∧
      (convertInvalidAddrCap { (clearTagIf tvec !rep1) with address := max_cause_addr }).run s = .ok convCap s ∧
      (tvec_y_vector_range_check tvec).run s =
        .ok (clearTagIf tvec (!(rep1 && rep2 && convCap.tag))) s := by
  have hbase_run : (tvec_base_addr (Mk_Mtvec tvec.address)).run s =
      .ok (_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2) s := by
    unfold tvec_base_addr; rw [hvec]; rfl
  obtain ⟨rep1, hrep1⟩ := capBoundsEqual_total tvec { tvec with address := _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2 } hE hE s
  let t1 := clearTagIf tvec !rep1
  have hE1 : t1.E ≥ 0 := hE
  let max_cause_addr := ((_get_Mtvec_Base (Mk_Mtvec tvec.address)) +++ 0b00#2) +
    (if sscof then (13#64 <<< 2) else (11#64 <<< 2))
  obtain ⟨rep2, hrep2⟩ := capBoundsEqual_total t1 { t1 with address := max_cause_addr } hE1 hE1 s
  obtain ⟨convCap, hconvCap⟩ := convertInvalidAddrCap_total { t1 with address := max_cause_addr } hE1 s
  refine ⟨rep1, rep2, convCap, hrep1, hrep2, hconvCap, ?_⟩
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
    have hconv_tag : convCap.tag = true → rep1 = true ∧ tvec.tag = true := fun hct => by
      have h := (pureSail_convertInvalidAddrCap { t1 with address := max_cause_addr } s convCap s hconvCap).2.1.tagImplies hct
      cases rep1 <;> cases ht : tvec.tag <;> simp [t1, clearTagIf, Functions.not, ht] at h ⊢
    have hor : ((pure (!rep2) <||> (do pure (!(← convertInvalidAddrCap { t1 with address := max_cause_addr }).tag))) : SailM Bool).run s =
        .ok (!(rep1 && rep2 && convCap.tag) || !tvec.tag) s := by
      unfold _root_.orM
      cases rep2
      · simp only [Bool.not_false, Bool.and_false, Bool.false_and, Bool.true_or]; rfl
      · simp only [Bool.not_true, Bool.and_true]
        change (do let x ← convertInvalidAddrCap { t1 with address := max_cause_addr }; pure (!x.tag)).run s = _
        rw [esm_bind_ok hconvCap]
        cases rep1 <;> cases hct : convCap.tag <;> cases ht : tvec.tag <;> simp_all
    rw [esm_bind_ok hor]
    cases rep1 <;> cases rep2 <;> cases hct : convCap.tag <;> cases ht : tvec.tag <;>
      cases tvec <;> simp [clearTagIf, Functions.not] at ht hct hconv_tag ⊢ <;> simp_all)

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

/-! ### 5. `PCC.address = PC` Coupling & `tick_pc` / `force_pc` Preservation -/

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
  sail_step hrun => npcc, s1, h1; obtain ⟨hget_npcc, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => npc, s2, h2; obtain ⟨hget_npc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => newPcc, s3, h3
  obtain ⟨hs3, ⟨hwf_new, _, haddr_new, _, _⟩, _⟩ := pureSail_setCapAddrChecked npcc npc false s newPcc s3 h3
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
      (PreservesWellFormed.writeReg Register.PCC newPcc (hwf_new (hwf Register.nextPCC npcc hget_npcc)) s () _ hwf rfl).1
    exact (PreservesWellFormed.writeReg Register.PC npc trivial _ () _ hw1 rfl).1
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
  sail_step hrun => pcc, s2, h2; obtain ⟨hget_pcc, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => newPcc, s3, h3
  obtain ⟨hs3, ⟨hwf_new, _, haddr_new, _, _⟩, _⟩ :=
    pureSail_setCapAddrChecked pcc (Sail.BitVec.truncate addr Functions.xlen) false _ newPcc s3 h3
  rw [hs3] at hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs']
  have hne : (Register.PCC == Register.PC) = false := rfl
  have hself : (s.regs.insert Register.PC (Sail.BitVec.truncate addr Functions.xlen : RegisterType Register.PC)).get? Register.PC =
      some (Sail.BitVec.truncate addr Functions.xlen) := Std.ExtDHashMap.get?_insert_self
  have hw1 : StateWellFormed { s with regs := s.regs.insert Register.PC (Sail.BitVec.truncate addr Functions.xlen) } :=
    (PreservesWellFormed.writeReg Register.PC (Sail.BitVec.truncate addr Functions.xlen) trivial s () _ hwf rfl).1
  have hwf_pcc : capWellFormed pcc := hw1 Register.PCC pcc hget_pcc
  refine ⟨?_, ?_, ?_⟩
  · exact (PreservesWellFormed.writeReg Register.PCC newPcc (hwf_new hwf_pcc) _ () _ hw1 rfl).1
  · intro pc pcc' hpc hpcc
    rw [Std.ExtDHashMap.get?_insert] at hpc
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hpc
    rw [hself] at hpc
    rw [Std.ExtDHashMap.get?_insert_self] at hpcc
    cases hpc; cases hpcc; exact haddr_new
  · rw [Std.ExtDHashMap.get?_insert]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    exact hself

/-! ### 6. `TV_Vector` Convexity, `ValidTvec`, & Unconstrained Trap-Vector Monotonicity -/

private theorem capIsMalformed_false_parts' {c : Capability} (hm : capIsMalformed c = false) :
    boundsMalformed c = false ∧ permsMalformed c = false ∧ capReservedValid c = true := by
  unfold capIsMalformed at hm
  simp only [Bool.or_eq_false_iff, Functions.not, Bool.not_eq_false'] at hm
  exact ⟨hm.2.2, hm.2.1, hm.1⟩

/-- `NonCapStep` preserves `PcPccCoupled` because it fixes both `PC` and `PCC`. -/
theorem NonCapStep.preserves_pcPccCoupled {s s' : State}
    (hstep : NonCapStep s s') (hcouple : PcPccCoupled s) : PcPccCoupled s' := by
  intro pc pcc hpc hpcc
  rw [hstep.pc_eq] at hpc
  rcases hstep.1 Register.PCC rfl with hpcc_eq | huc
  · rw [hpcc_eq] at hpcc; exact hcouple pc pcc hpc hpcc
  · rcases huc with ⟨_, _, hfalse⟩; exact False.elim hfalse

/-- `currentlyEnabled .Ext_Sscofpmf` is statically `true` under RV64D config. -/
theorem currentlyEnabled_Ext_Sscofpmf_true (s : State) :
    (currentlyEnabled extension.Ext_Sscofpmf).run s = .ok true s := by
  have hz : (currentlyEnabled extension.Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports.eq_def]
  have hih : (currentlyEnabled extension.Ext_Zihpm).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp only [hartSupports.eq_def, _root_.andM]
    change (do let x ← pure true; if x then currentlyEnabled .Ext_Zicsr else pure false).run s = _
    simp only [pure_bind, ↓reduceIte]
    exact hz
  rw [currentlyEnabled.eq_def]
  simp only [hartSupports.eq_def, _root_.andM]
  change (do let x ← pure true; if x then currentlyEnabled .Ext_Zihpm else pure false).run s = _
  simp only [pure_bind, ↓reduceIte]
  exact hih

private theorem extractLsb_eq_bv' {w : Nat} (x : BitVec w) (hi lo : Nat) :
    Sail.BitVec.extractLsb x hi lo = (x >>> lo).setWidth (hi - lo + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
        BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

private theorem access_eq_bv' {w : Nat} (x : BitVec w) (i : Nat) :
    BitVec.access x i = (x >>> i).setWidth 1 := by
  ext j hj
  have hj0 : j = 0 := by omega
  subst hj0
  by_cases h : i < w
  · simp [BitVec.access, getElem!_pos, BitVec.getElem_ofBool, BitVec.getElem_setWidth, h]
  · have hle : w ≤ i := Nat.le_of_not_lt h
    simp only [BitVec.access, BitVec.getElem_ofBool, BitVec.getElem_setWidth,
               BitVec.getLsbD_ushiftRight, Nat.add_zero]
    rw [getElem!_def, BitVec.getElem?_eq_none hle]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hle))).symm

private theorem region_eq_of_add_eq (u m o : BitVec 64) (s : Nat)
    (hs_lo : s ≤ 63)
    (hm_lt : m.toNat < 2 ^ s)
    (ho_le : o.toNat ≤ m.toNat)
    (heq : (u + m) >>> s = u >>> s) :
    (u + o) >>> s = u >>> s := by
  have hS_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hW_eq : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
  have h2le : 2 ≤ 2 ^ (64 - s) := by
    have : 2 ^ 1 ≤ 2 ^ (64 - s) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hheq_nat : ((u.toNat + m.toNat) % 2 ^ 64) / 2 ^ s = u.toNat / 2 ^ s := by
    have := congrArg BitVec.toNat heq
    simpa [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow] using this
  have hno_wrap : u.toNat + m.toNat < 2 ^ 64 := by
    rcases Nat.lt_or_ge (u.toNat + m.toNat) (2 ^ 64) with hlt | hge
    · exact hlt
    · exfalso
      have hS_lt_W : 2 ^ s < 2 ^ 64 := by
        rw [hW_eq]
        calc 2 ^ s = 2 ^ s * 1 := (Nat.mul_one _).symm
          _ < 2 ^ s * 2 ^ (64 - s) := Nat.mul_lt_mul_of_pos_left (by omega) hS_pos
      have hmod : (u.toNat + m.toNat) % 2 ^ 64 = u.toNat + m.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by have := u.isLt; omega)]
      rw [hmod] at hheq_nat
      have hdiv_lhs : (u.toNat + m.toNat - 2 ^ 64) / 2 ^ s = 0 :=
        Nat.div_eq_of_lt (by have := u.isLt; omega)
      have hge1 : 1 * 2 ^ s ≤ u.toNat := by
        have : 2 ^ s * 2 ≤ 2 ^ 64 := by
          rw [hW_eq]; exact Nat.mul_le_mul_left _ h2le
        omega
      have hdiv_rhs : 1 ≤ u.toNat / 2 ^ s :=
        (Nat.le_div_iff_mul_le hS_pos).mpr hge1
      omega
  rw [Nat.mod_eq_of_lt hno_wrap] at hheq_nat
  have htarget_nat : ((u.toNat + o.toNat) % 2 ^ 64) / 2 ^ s = u.toNat / 2 ^ s := by
    rw [Nat.mod_eq_of_lt (by omega)]
    have hle1 : u.toNat / 2 ^ s ≤ (u.toNat + o.toNat) / 2 ^ s :=
      Nat.div_le_div_right (by omega)
    have hle2 : (u.toNat + o.toNat) / 2 ^ s ≤ (u.toNat + m.toNat) / 2 ^ s :=
      Nat.div_le_div_right (by omega)
    omega
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow] using htarget_nat

private theorem top1_eq_of_low64 (b0 t0 t0' : BitVec 65)
    (ht : t0.setWidth 64 = t0'.setWidth 64) :
    (let base2 : BitVec 2 := 0#1 +++ BitVec.join1 [BitVec.access b0 63]
     let top2 : BitVec 2 := Sail.BitVec.extractLsb t0 64 63
     if zopz0zK_u (top2 - base2) 0b01#2 then BitVec.update t0 64 (Complement.complement (BitVec.access t0 64)) else t0) =
    (let base2 : BitVec 2 := 0#1 +++ BitVec.join1 [BitVec.access b0 63]
     let top2 : BitVec 2 := Sail.BitVec.extractLsb t0' 64 63
     if zopz0zK_u (top2 - base2) 0b01#2 then BitVec.update t0' 64 (Complement.complement (BitVec.access t0' 64)) else t0') := by
  have hjoin1 : ∀ b : BitVec 1, BitVec.join1 [b] = b := by decide +revert
  have hgt2 : ∀ a b : BitVec 2, zopz0zK_u a b = decide (a > b) := by decide +revert
  simp only [extractLsb_eq_bv', access_eq_bv', hjoin1, hgt2,
             Complement.complement, decide_eq_true_eq, BitVec.update, Sail.BitVec.updateSubrange']
  bv_decide

private theorem a_top_sub_aHi_eq (a : BitVec 64) (R : BitVec 14) (e : Nat) (he : e ≤ 49) :
    (BitVec.addInt (a >>> (e + 14)) (-(if (a >>> e).setWidth 14 < R then (1 : Int) else 0))).setWidth (64 - (e + 14)) =
      ((a - (R.setWidth 64 <<< e)) >>> (e + 14)).setWidth (64 - (e + 14)) := by
  have hpow_s : 2 ^ (e + 14) = 2 ^ e * 2 ^ 14 := Nat.pow_add 2 e 14
  have hpow_W : 2 ^ 64 = 2 ^ (e + 14) * 2 ^ (64 - (e + 14)) := by rw [← Nat.pow_add]; congr 1; omega
  have hE_pos : 0 < 2 ^ e := Nat.two_pow_pos e
  have hS_pos : 0 < 2 ^ (e + 14) := Nat.two_pow_pos (e + 14)
  have hK_pos : 0 < 2 ^ (64 - (e + 14)) := Nat.two_pow_pos (64 - (e + 14))
  have hR_lt : R.toNat < 2 ^ 14 := R.isLt
  have hRs_lt_S : R.toNat * 2 ^ e < 2 ^ (e + 14) := by
    rw [hpow_s, Nat.mul_comm (2 ^ e)]; exact Nat.mul_lt_mul_of_pos_right hR_lt hE_pos
  have hS_lt_W : 2 ^ (e + 14) < 2 ^ 64 := by
    have h2 : 2 ≤ 2 ^ (64 - (e + 14)) := by
      have : 2 ^ 1 ≤ 2 ^ (64 - (e + 14)) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rw [hpow_W]
    calc 2 ^ (e + 14) = 2 ^ (e + 14) * 1 := (Nat.mul_one _).symm
      _ < 2 ^ (e + 14) * 2 ^ (64 - (e + 14)) := Nat.mul_lt_mul_of_pos_left (by omega) hS_pos
  have hRs_val : (R.setWidth 64 <<< e).toNat = R.toNat * 2 ^ e := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : R.toNat < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega)]
  have ha_decomp : a.toNat = (a.toNat / 2 ^ (e + 14)) * 2 ^ (e + 14) + a.toNat % 2 ^ (e + 14) := by
    have := Nat.div_add_mod a.toNat (2 ^ (e + 14))
    rw [Nat.mul_comm] at this; omega
  have hremS_decomp : a.toNat % 2 ^ (e + 14) =
      ((a.toNat % 2 ^ (e + 14)) / 2 ^ e) * 2 ^ e + (a.toNat % 2 ^ (e + 14)) % 2 ^ e := by
    have := Nat.div_add_mod (a.toNat % 2 ^ (e + 14)) (2 ^ e)
    rw [Nat.mul_comm] at this; omega
  have hremS_lt : a.toNat % 2 ^ (e + 14) < 2 ^ (e + 14) := Nat.mod_lt _ hS_pos
  have hL_lt : (a.toNat % 2 ^ (e + 14)) % 2 ^ e < 2 ^ e := Nat.mod_lt _ hE_pos
  have hM_lt : (a.toNat % 2 ^ (e + 14)) / 2 ^ e < 2 ^ 14 := by
    apply Nat.div_lt_of_lt_mul; rw [← hpow_s]; exact hremS_lt
  have hQ_lt : a.toNat / 2 ^ (e + 14) < 2 ^ (64 - (e + 14)) := by
    apply Nat.div_lt_of_lt_mul; rw [← hpow_W]; exact a.isLt
  have hamid_eq : ((a >>> e).setWidth 14).toNat = (a.toNat % 2 ^ (e + 14)) / 2 ^ e := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hae : a.toNat / 2 ^ e = (a.toNat / 2 ^ (e + 14)) * 2 ^ 14 + (a.toNat % 2 ^ (e + 14)) / 2 ^ e := by
      have hmul_eq : (a.toNat / 2 ^ (e + 14)) * 2 ^ (e + 14) =
          ((a.toNat / 2 ^ (e + 14)) * 2 ^ 14) * 2 ^ e := by
        rw [hpow_s, Nat.mul_comm (2 ^ e) (2 ^ 14), Nat.mul_assoc]
      have : a.toNat = ((a.toNat / 2 ^ (e + 14)) * 2 ^ 14 + (a.toNat % 2 ^ (e + 14)) / 2 ^ e) * 2 ^ e +
          (a.toNat % 2 ^ (e + 14)) % 2 ^ e := by
        rw [Nat.add_mul, ← hmul_eq, Nat.add_assoc, ← hremS_decomp, ← ha_decomp]
      calc a.toNat / 2 ^ e
          = (((a.toNat / 2 ^ (e + 14)) * 2 ^ 14 + (a.toNat % 2 ^ (e + 14)) / 2 ^ e) * 2 ^ e +
              (a.toNat % 2 ^ (e + 14)) % 2 ^ e) / 2 ^ e := by rw [← this]
        _ = (a.toNat / 2 ^ (e + 14)) * 2 ^ 14 + (a.toNat % 2 ^ (e + 14)) / 2 ^ e := by
              rw [Nat.mul_comm _ (2 ^ e), Nat.mul_add_div hE_pos, Nat.div_eq_of_lt hL_lt, Nat.add_zero]
    rw [hae, Nat.mul_comm _ (2 ^ 14), Nat.mul_add_mod, Nat.mod_eq_of_lt hM_lt]
  have htop_val : (a >>> (e + 14)).toNat = a.toNat / 2 ^ (e + 14) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsub_val : (a - (R.setWidth 64 <<< e)).toNat =
      (2 ^ 64 - R.toNat * 2 ^ e + a.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, hRs_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hsub_val]
  by_cases hlt : (a >>> e).setWidth 14 < R
  · rw [ite_eq_left hlt]
    have hlt_nat : (a.toNat % 2 ^ (e + 14)) / 2 ^ e < R.toNat := by
      rw [← hamid_eq]; exact BitVec.lt_def.mp hlt
    have hrem_lt_Rs : a.toNat % 2 ^ (e + 14) < R.toNat * 2 ^ e := by
      have : ((a.toNat % 2 ^ (e + 14)) / 2 ^ e + 1) * 2 ^ e ≤ R.toNat * 2 ^ e :=
        Nat.mul_le_mul_right _ hlt_nat
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hneg1 : BitVec.addInt (a >>> (e + 14)) (-1) = (a >>> (e + 14)) - 1#64 := by
      change (a >>> (e + 14)) + BitVec.ofInt 64 (-1) = (a >>> (e + 14)) - 1#64
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [hneg1, BitVec.toNat_sub, htop_val]
    have h1 : (1#64).toNat = 1 := rfl
    rw [h1]
    have hK_dvd : 2 ^ (64 - (e + 14)) ∣ 2 ^ 64 := by rw [hpow_W]; exact Nat.dvd_mul_left _ _
    rw [Nat.mod_mod_of_dvd _ hK_dvd]
    rcases Nat.eq_zero_or_pos (a.toNat / 2 ^ (e + 14)) with hQ0 | hQpos
    · rw [hQ0, Nat.add_zero]
      have hlhs : (2 ^ 64 - 1) % 2 ^ (64 - (e + 14)) = 2 ^ (64 - (e + 14)) - 1 := by
        have hK_pos' : 0 < 2 ^ (64 - (e + 14)) := hK_pos
        have : 2 ^ 64 = 2 ^ (64 - (e + 14)) * 2 ^ (e + 14) := by rw [hpow_W]; exact Nat.mul_comm _ _
        have hmul : 2 ^ (64 - (e + 14)) * (2 ^ (e + 14) - 1) + 2 ^ (64 - (e + 14)) = 2 ^ 64 := by
          rw [this, Nat.mul_sub_left_distrib, Nat.mul_one]
          exact Nat.sub_add_cancel (by
            calc 2 ^ (64 - (e + 14)) = 2 ^ (64 - (e + 14)) * 1 := (Nat.mul_one _).symm
              _ ≤ 2 ^ (64 - (e + 14)) * 2 ^ (e + 14) := Nat.mul_le_mul_left _ hS_pos)
        have hdecomp : 2 ^ 64 - 1 = 2 ^ (64 - (e + 14)) * (2 ^ (e + 14) - 1) + (2 ^ (64 - (e + 14)) - 1) := by
          omega
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hrem_eq : a.toNat = a.toNat % 2 ^ (e + 14) := by rw [ha_decomp, hQ0]; simp
      have hrhs_mod : (2 ^ 64 - R.toNat * 2 ^ e + a.toNat) % 2 ^ 64 =
          (2 ^ (64 - (e + 14)) - 1) * 2 ^ (e + 14) + (2 ^ (e + 14) - (R.toNat * 2 ^ e - a.toNat)) := by
        have hlt_W : 2 ^ 64 - R.toNat * 2 ^ e + a.toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt_W]
        have : (2 ^ (64 - (e + 14)) - 1) * 2 ^ (e + 14) + 2 ^ (e + 14) = 2 ^ 64 := by
          rw [hpow_W, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ (e + 14)) (2 ^ (64 - (e + 14)))]
          exact Nat.sub_add_cancel (by
            calc 2 ^ (e + 14) = 1 * 2 ^ (e + 14) := (Nat.one_mul _).symm
              _ ≤ 2 ^ (64 - (e + 14)) * 2 ^ (e + 14) := Nat.mul_le_mul_right _ hK_pos)
        omega
      rw [hrhs_mod, Nat.mul_comm (2 ^ (64 - (e + 14)) - 1), Nat.mul_add_div hS_pos,
          Nat.div_eq_of_lt (by omega), Nat.add_zero, hlhs, Nat.mod_eq_of_lt (by omega)]
      rfl
    · have hlhs : (2 ^ 64 - 1 + a.toNat / 2 ^ (e + 14)) % 2 ^ (64 - (e + 14)) =
          a.toNat / 2 ^ (e + 14) - 1 := by
        have hsub_eq : 2 ^ 64 - 1 + a.toNat / 2 ^ (e + 14) =
            2 ^ 64 + (a.toNat / 2 ^ (e + 14) - 1) := by omega
        rw [hsub_eq, hpow_W, Nat.mul_comm (2 ^ (e + 14)), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmul_sub : (a.toNat / 2 ^ (e + 14) - 1) * 2 ^ (e + 14) + 2 ^ (e + 14) =
          (a.toNat / 2 ^ (e + 14)) * 2 ^ (e + 14) := by
        rw [Nat.sub_mul, Nat.one_mul]
        exact Nat.sub_add_cancel (by
          calc 2 ^ (e + 14) = 1 * 2 ^ (e + 14) := (Nat.one_mul _).symm
            _ ≤ (a.toNat / 2 ^ (e + 14)) * 2 ^ (e + 14) := Nat.mul_le_mul_right _ hQpos)
      have hrhs_mod : (2 ^ 64 - R.toNat * 2 ^ e + a.toNat) % 2 ^ 64 =
          (a.toNat / 2 ^ (e + 14) - 1) * 2 ^ (e + 14) +
          (2 ^ (e + 14) - (R.toNat * 2 ^ e - a.toNat % 2 ^ (e + 14))) := by
        have hsub : 2 ^ 64 - R.toNat * 2 ^ e + a.toNat =
            2 ^ 64 + ((a.toNat / 2 ^ (e + 14) - 1) * 2 ^ (e + 14) +
                      (2 ^ (e + 14) - (R.toNat * 2 ^ e - a.toNat % 2 ^ (e + 14)))) := by omega
        rw [hsub, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
      have hdiv0 : (2 ^ (e + 14) - (R.toNat * 2 ^ e - a.toNat % 2 ^ (e + 14))) / 2 ^ (e + 14) = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [hrhs_mod, Nat.mul_comm (a.toNat / 2 ^ (e + 14) - 1), Nat.mul_add_div hS_pos, hdiv0]
      simp only [Nat.add_zero]
      have hQ1_lt : a.toNat / 2 ^ (e + 14) - 1 < 2 ^ (64 - (e + 14)) := by omega
      rw [Nat.mod_eq_of_lt hQ1_lt]
      exact hlhs
  · rw [ite_eq_right hlt]
    have hge_nat : R.toNat ≤ (a.toNat % 2 ^ (e + 14)) / 2 ^ e := by
      rw [← hamid_eq]; exact Nat.le_of_not_lt (fun h => hlt (BitVec.lt_def.mpr h))
    have hlhs : (BitVec.addInt (a >>> (e + 14)) (-0)).toNat = a.toNat / 2 ^ (e + 14) := by
      simp [BitVec.addInt, htop_val]
    rw [hlhs]
    have hge_Rs : R.toNat * 2 ^ e ≤ a.toNat % 2 ^ (e + 14) := by
      have : R.toNat * 2 ^ e ≤ ((a.toNat % 2 ^ (e + 14)) / 2 ^ e) * 2 ^ e :=
        Nat.mul_le_mul_right _ hge_nat
      omega
    have hrhs_mod : (2 ^ 64 - R.toNat * 2 ^ e + a.toNat) % 2 ^ 64 =
        (a.toNat / 2 ^ (e + 14)) * 2 ^ (e + 14) + (a.toNat % 2 ^ (e + 14) - R.toNat * 2 ^ e) := by
      have : 2 ^ 64 - R.toNat * 2 ^ e + a.toNat =
          2 ^ 64 + ((a.toNat / 2 ^ (e + 14)) * 2 ^ (e + 14) + (a.toNat % 2 ^ (e + 14) - R.toNat * 2 ^ e)) := by
        omega
      rw [this, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
    have hdiv0 : (a.toNat % 2 ^ (e + 14) - R.toNat * 2 ^ e) / 2 ^ (e + 14) = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hrhs_mod, Nat.mul_comm (a.toNat / 2 ^ (e + 14)), Nat.mul_add_div hS_pos, hdiv0]
    simp only [Nat.add_zero]

private theorem sw_sw {w m k : Nat} (x : BitVec w) (h : k ≤ m) :
    (x.setWidth m).setWidth k = x.setWidth k := by
  ext i hi
  simp [BitVec.getElem_setWidth, show i < m by omega]

private theorem append_setWidth_lo {w1 w2 k : Nat} (hi : BitVec w1) (lo : BitVec w2)
    (hk : k ≤ w2) : (hi +++ lo).setWidth k = lo.setWidth k := by
  ext i hi_lt
  simp only [BitVec.getElem_setWidth]
  change (hi ++ lo).getLsbD i = lo.getLsbD i
  rw [BitVec.getLsbD_append]
  have : i < w2 := by omega
  simp [this]

private theorem append_setWidth_eq {w1 w1' w2 k : Nat} (hi1 : BitVec w1) (hi2 : BitVec w1') (lo : BitVec w2)
    (hhi : hi1.setWidth (k - w2) = hi2.setWidth (k - w2)) :
    (hi1 +++ lo).setWidth k = (hi2 +++ lo).setWidth k := by
  ext i hi_lt
  simp only [BitVec.getElem_setWidth]
  change (hi1 ++ lo).getLsbD i = (hi2 ++ lo).getLsbD i
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases hlt : i < w2
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hsub : i - w2 < k - w2 := by omega
    have := congrArg (fun z => z.getLsbD (i - w2)) hhi
    simpa [BitVec.getLsbD_setWidth, hsub] using this

private theorem append_setWidth_hi_inj {w1 w2 : Nat} (hi1 hi2 : BitVec w1) (lo : BitVec w2)
    (hw : w2 ≤ 64) (heq : (hi1 +++ lo).setWidth 64 = (hi2 +++ lo).setWidth 64) :
    hi1.setWidth (64 - w2) = hi2.setWidth (64 - w2) := by
  ext j hj
  have hidx : w2 + j < 64 := by omega
  have hge : ¬(w2 + j < w2) := by omega
  have hsub : w2 + j - w2 = j := by omega
  have := congrArg (fun z => z.getLsbD (w2 + j)) heq
  simp only [BitVec.getLsbD_setWidth, hidx, decide_true, Bool.true_and] at this
  change (hi1 ++ lo).getLsbD (w2 + j) = (hi2 ++ lo).getLsbD (w2 + j) at this
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append] at this
  simp only [hge, ↓reduceIte, hsub] at this
  simp only [BitVec.getElem_setWidth]
  simpa [BitVec.getLsbD_eq_getElem, hj] using this

/-- **`TV_Vector` Bounds Convexity**: for any non-malformed canonical capability `tvec`
    with `E ∈ [0, 52]`, any base address `base`, any maximum offset `M < 2^14`, and any
    `off ≤ M`, if `capBounds` agrees at `base` and `base + M`, then it agrees at
    `base + off` as well. -/
theorem tvec_vector_bounds_convex (tvec : Capability) (base M off : BitVec 64)
    (hm : capIsMalformed tvec = false) (hcan : CapCanonical tvec)
    (hM_lt : M.toNat < 2 ^ 14) (hoff_le : off.toNat ≤ M.toNat)
    (hend : capBounds { tvec with address := base + M } = capBounds { tvec with address := base }) :
    capBounds { tvec with address := base + off } = capBounds { tvec with address := base } := by
  have ⟨hbm, _, _⟩ := capIsMalformed_false_parts' hm
  have hE_ge0 : 0 ≤ tvec.E := by
    cases hie : tvec.internal_exponent with
    | false =>
      have h0 : tvec.E = 0 := by unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.1
      rw [h0]; decide
    | true =>
      unfold boundsMalformed at hbm
      rw [hie] at hbm
      simp only [Bool.true_and, Bool.or_eq_false_iff] at hbm
      have hge : (tvec.E <b 0) = false := hbm.2.1
      change decide (tvec.E < 0) = false at hge
      exact Int.not_lt.mp (of_decide_eq_false hge)
  have hE_le52 : tvec.E ≤ 52 := by
    cases hie : tvec.internal_exponent with
    | false =>
      have h0 : tvec.E = 0 := by unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.1
      rw [h0]; decide
    | true =>
      unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.2.1
  have hge0_b : (tvec.E ≥b 0) = true := decide_eq_true hE_ge0
  have heval : ∀ x : BitVec 64,
      let R := tvec.B - (0b01#2 +++ (zeros (n := (Functions.cap_mantissa_width -i 2))))
      let a_mid := Sail.BitVec.truncate (shiftr x tvec.E) Functions.cap_mantissa_width
      let aHi := if zopz0zI_u a_mid R then (1 : Int) else 0
      let bHi := if zopz0zI_u tvec.B R then (1 : Int) else 0
      let tHi := if zopz0zI_u tvec.T R then (1 : Int) else 0
      let a_top := shiftr x (tvec.E +i Functions.cap_mantissa_width)
      let base0 : BitVec 65 := Sail.BitVec.truncate ((BitVec.addInt a_top (bHi -i aHi)) +++ (tvec.B +++ zeros (n := tvec.E))) 65
      let top0 : BitVec 65 := Sail.BitVec.truncate ((BitVec.addInt a_top (tHi -i aHi)) +++ (tvec.T +++ zeros (n := tvec.E))) 65
      let base2 : BitVec 2 := 0#1 +++ BitVec.join1 [BitVec.access base0 63]
      let top2 : BitVec 2 := Sail.BitVec.extractLsb top0 64 63
      let top1 : BitVec 65 := if (tvec.E <b 51) && zopz0zK_u (top2 - base2) 0b01#2
                              then BitVec.update top0 64 (Complement.complement (BitVec.access top0 64))
                              else top0
      capBounds { tvec with address := x } = some ((Sail.BitVec.extractLsb base0 63 0).toNat, top1.toNat) := by
    intro x
    unfold capBounds getCapBounds getCapBoundsBits
    have hm' : capIsMalformed { tvec with address := x } = false := hm
    simp only [capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm', Bool.false_eq_true, ↓reduceIte, hge0_b, sail_assert, PreSail.sail_assert,
               Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               Functions.cap_addr_width, Functions.cap_len_width, Functions.cap_max_E, BitVec.toNatInt]
    rfl
  let e : Nat := tvec.E.toNat
  have he_def : e = tvec.E.toNat := rfl
  have hE_eq : tvec.E = Int.ofNat e := (Int.toNat_of_nonneg hE_ge0).symm
  have he_le52 : e ≤ 52 := by
    have : Int.ofNat e ≤ Int.ofNat 52 := by rwa [← hE_eq]
    exact Int.ofNat_le.mp this
  have hmw : Functions.cap_mantissa_width = 14 := rfl
  by_cases he50 : e ≥ 50
  · have hlow_indep : ∀ (hi1 hi2 : BitVec 64) (M14 : BitVec 14),
        (Sail.BitVec.truncate (hi1 +++ (M14 +++ zeros (n := tvec.E))) 65).setWidth 64 =
        (Sail.BitVec.truncate (hi2 +++ (M14 +++ zeros (n := tvec.E))) 65).setWidth 64 := by
      intro hi1 hi2 M14
      change (BitVec.setWidth 65 (hi1 +++ (M14 +++ zeros (n := tvec.E)))).setWidth 64 =
             (BitVec.setWidth 65 (hi2 +++ (M14 +++ zeros (n := tvec.E)))).setWidth 64
      rw [sw_sw _ (by omega), sw_sw _ (by omega)]
      rw [append_setWidth_lo _ (M14 +++ zeros (n := tvec.E)) (by omega),
          append_setWidth_lo _ (M14 +++ zeros (n := tvec.E)) (by omega)]
    rw [heval (base + off), heval base]
    congr 1; congr 1
    · congr 1
      rw [extractLsb_eq_bv', extractLsb_eq_bv', BitVec.ushiftRight_zero, BitVec.ushiftRight_zero]
      exact hlow_indep _ _ tvec.B
    · dsimp only
      by_cases h51 : (tvec.E <b 51) = true
      · simp only [h51, Bool.true_and]
        have hb_eq := hlow_indep
          (BitVec.addInt (shiftr (base + off) (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.B (tvec.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0) -i
             (if zopz0zI_u (Sail.BitVec.truncate (shiftr (base + off) tvec.E) Functions.cap_mantissa_width)
                           (tvec.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0)))
          (BitVec.addInt (shiftr base (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.B (tvec.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0) -i
             (if zopz0zI_u (Sail.BitVec.truncate (shiftr base tvec.E) Functions.cap_mantissa_width)
                           (tvec.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0)))
          tvec.B
        have ht_eq := hlow_indep
          (BitVec.addInt (shiftr (base + off) (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.T (tvec.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0) -i
             (if zopz0zI_u (Sail.BitVec.truncate (shiftr (base + off) tvec.E) Functions.cap_mantissa_width)
                           (tvec.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0)))
          (BitVec.addInt (shiftr base (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.T (tvec.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0) -i
             (if zopz0zI_u (Sail.BitVec.truncate (shiftr base tvec.E) Functions.cap_mantissa_width)
                           (tvec.B - (0b01#2 +++ zeros (n := Functions.cap_mantissa_width -i 2))) then 1 else 0)))
          tvec.T
        have h63 : ∀ x y : BitVec 65, x.setWidth 64 = y.setWidth 64 → BitVec.access x 63 = BitVec.access y 63 := by
          intro x y hxy; rw [access_eq_bv', access_eq_bv']; ext j hj
          have hj0 : j = 0 := by omega
          subst hj0
          have := congrArg (fun z => z.getLsbD 63) hxy
          simpa [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight] using this
        have hb63 := h63 _ _ hb_eq
        exact congrArg BitVec.toNat (by
          rw [hb63]
          exact top1_eq_of_low64 _ _ _ ht_eq)
      · have h51f : (tvec.E <b 51) = false := Bool.eq_false_iff.mpr h51
        simp only [h51f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have he51 : e ≥ 51 := by
          have hge : 51 ≤ tvec.E := Int.not_lt.mp fun h => h51 (decide_eq_true h)
          rw [hE_eq] at hge
          exact Int.ofNat_le.mp hge
        congr 1
        change BitVec.setWidth 65 (_ +++ (tvec.T +++ zeros (n := tvec.E))) =
               BitVec.setWidth 65 (_ +++ (tvec.T +++ zeros (n := tvec.E)))
        rw [append_setWidth_lo _ (tvec.T +++ zeros (n := tvec.E)) (by simp; omega),
            append_setWidth_lo _ (tvec.T +++ zeros (n := tvec.E)) (by simp; omega)]
  · have he_le49 : e ≤ 49 := by omega
    let R : BitVec 14 := tvec.B - (0b01#2 +++ (zeros (n := (Functions.cap_mantissa_width -i 2))))
    let s : Nat := e + 14
    let u : BitVec 64 → BitVec 64 := fun x => x - (R.setWidth 64 <<< e)
    have hlow_eq : ∀ (x : BitVec 64) (M14 : BitVec 14) (c : Int) (_hc : c = 0 ∨ c = 1),
        let a_mid := Sail.BitVec.truncate (shiftr x tvec.E) Functions.cap_mantissa_width
        let aHi := if zopz0zI_u a_mid R then (1 : Int) else 0
        let a_top := shiftr x (tvec.E +i Functions.cap_mantissa_width)
        (Sail.BitVec.truncate ((BitVec.addInt a_top (c -i aHi)) +++ (M14 +++ zeros (n := tvec.E))) 65).setWidth 64 =
        ((BitVec.addInt (u x >>> s) c).setWidth (64 - s) +++ (M14 +++ zeros (n := tvec.E))).setWidth 64 := by
      intro x M14 c hc a_mid aHi a_top
      have hsub_eq : (BitVec.addInt a_top (c -i aHi)).setWidth (64 - s) =
          (BitVec.addInt (u x >>> s) c).setWidth (64 - s) := by
        have hadd_assoc : ∀ (z : BitVec 64) (c1 c2 : Int),
            (c1 = 0 ∨ c1 = 1) → (c2 = 0 ∨ c2 = 1) →
            BitVec.addInt z (c1 -i c2) = BitVec.addInt (BitVec.addInt z (-c2)) c1 := by
          intro z c1 c2 hc1 hc2
          rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
          · change z + BitVec.ofInt 64 0 = (z + BitVec.ofInt 64 0) + BitVec.ofInt 64 0; bv_decide
          · change z + BitVec.ofInt 64 (-1) = (z + BitVec.ofInt 64 (-1)) + BitVec.ofInt 64 0; bv_decide
          · change z + BitVec.ofInt 64 1 = (z + BitVec.ofInt 64 0) + BitVec.ofInt 64 1; bv_decide
          · change z + BitVec.ofInt 64 0 = (z + BitVec.ofInt 64 (-1)) + BitVec.ofInt 64 1; bv_decide
        have haHi_eq : aHi = if (x >>> e).setWidth 14 < R then 1 else 0 := by
          change (if zopz0zI_u ((x >>> tvec.E.toNat).setWidth 14) R then (1 : Int) else 0) = _
          rw [← he_def]
          unfold zopz0zI_u BitVec.toNatInt
          by_cases hlt : (x >>> e).setWidth 14 < R
          · have hlt' : (Int.ofNat ((x >>> e).setWidth 14).toNat <b Int.ofNat R.toNat) = true :=
              decide_eq_true (Int.ofNat_lt.mpr (BitVec.lt_def.mp hlt))
            simp only [hlt', hlt, ↓reduceIte]
          · have hge' : (Int.ofNat ((x >>> e).setWidth 14).toNat <b Int.ofNat R.toNat) = false :=
              decide_eq_false (fun h => hlt (BitVec.lt_def.mpr (Int.ofNat_lt.mp h)))
            simp only [hge', hlt, Bool.false_eq_true, ↓reduceIte]
        have haHi_01 : aHi = 0 ∨ aHi = 1 := by
          rw [haHi_eq]; by_cases h : (x >>> e).setWidth 14 < R <;> simp [h]
        have htop_eq : a_top = x >>> s := by
          change x >>> (tvec.E + 14).toNat = x >>> (e + 14)
          rw [hE_eq]; rfl
        rw [htop_eq, hadd_assoc _ c aHi hc haHi_01, haHi_eq]
        have hbase_sw := a_top_sub_aHi_eq x R e he_le49
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
        have h1 : ∀ (p q : BitVec 64), p.setWidth (64 - s) = q.setWidth (64 - s) →
            (BitVec.addInt p c).toNat % 2 ^ (64 - s) = (BitVec.addInt q c).toNat % 2 ^ (64 - s) := by
          intro p q hpq
          have hpn : p.toNat % 2 ^ (64 - s) = q.toNat % 2 ^ (64 - s) := by
            have := congrArg BitVec.toNat hpq
            simpa [BitVec.toNat_setWidth] using this
          have hdvd : 2 ^ (64 - s) ∣ 2 ^ 64 := by
            have : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
            rw [this]; exact Nat.dvd_mul_right _ _
          simp only [BitVec.addInt, BitVec.toNat_add]
          rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.add_mod (q.toNat), hpn]
        exact h1 _ _ hbase_sw
      change (BitVec.setWidth 65 ((BitVec.addInt a_top (c -i aHi)) +++ (M14 +++ zeros (n := tvec.E)))).setWidth 64 = _
      rw [sw_sw _ (by omega)]
      apply append_setWidth_eq
      have hws : 14 + tvec.E.toNat = s := by omega
      rw [show 64 - (14 + tvec.E.toNat) = 64 - s by rw [hws]]
      rw [sw_sw _ (by omega)]
      exact hsub_eq
    have hlow_base_eq : ∀ x : BitVec 64,
        let a_mid := Sail.BitVec.truncate (shiftr x tvec.E) Functions.cap_mantissa_width
        let aHi := if zopz0zI_u a_mid R then (1 : Int) else 0
        let bHi := if zopz0zI_u tvec.B R then (1 : Int) else 0
        let a_top := shiftr x (tvec.E +i Functions.cap_mantissa_width)
        (Sail.BitVec.truncate ((BitVec.addInt a_top (bHi -i aHi)) +++ (tvec.B +++ zeros (n := tvec.E))) 65).setWidth 64 =
        ((BitVec.addInt (u x >>> s) bHi).setWidth (64 - s) +++ (tvec.B +++ zeros (n := tvec.E))).setWidth 64 :=
      fun x => hlow_eq x tvec.B _ (by by_cases h : zopz0zI_u tvec.B R = true <;> simp [h])
    have hreg_end : u (base + M) >>> s = u base >>> s := by
      have h1 := heval (base + M)
      have h2 := heval base
      rw [h1, h2, Option.some.injEq, Prod.mk.injEq] at hend
      have hb_nat : (Sail.BitVec.extractLsb
          (Sail.BitVec.truncate ((BitVec.addInt (shiftr (base + M) (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.B R then 1 else 0) -i (if zopz0zI_u (Sail.BitVec.truncate (shiftr (base + M) tvec.E) Functions.cap_mantissa_width) R then 1 else 0))) +++ (tvec.B +++ zeros (n := tvec.E))) 65) 63 0).toNat =
          (Sail.BitVec.extractLsb
          (Sail.BitVec.truncate ((BitVec.addInt (shiftr base (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.B R then 1 else 0) -i (if zopz0zI_u (Sail.BitVec.truncate (shiftr base tvec.E) Functions.cap_mantissa_width) R then 1 else 0))) +++ (tvec.B +++ zeros (n := tvec.E))) 65) 63 0).toNat := hend.1
      have h_ex : ∀ v : BitVec 65, v.setWidth 64 = Sail.BitVec.extractLsb v 63 0 := fun v => by
        rw [extractLsb_eq_bv', BitVec.ushiftRight_zero]
      have hb_bv :
          ((BitVec.addInt (u (base + M) >>> s) (if zopz0zI_u tvec.B R then 1 else 0)).setWidth (64 - s) +++ (tvec.B +++ zeros (n := tvec.E))).setWidth 64 =
          ((BitVec.addInt (u base >>> s) (if zopz0zI_u tvec.B R then 1 else 0)).setWidth (64 - s) +++ (tvec.B +++ zeros (n := tvec.E))).setWidth 64 := by
        rw [← hlow_base_eq (base + M), ← hlow_base_eq base, h_ex, h_ex]
        exact BitVec.eq_of_toNat_eq hb_nat
      have hhi_eq :
          (BitVec.addInt (u (base + M) >>> s) (if zopz0zI_u tvec.B R then 1 else 0)).setWidth (64 - s) =
          (BitVec.addInt (u base >>> s) (if zopz0zI_u tvec.B R then 1 else 0)).setWidth (64 - s) := by
        have hinj := append_setWidth_hi_inj _ _ (tvec.B +++ zeros (n := tvec.E))
          (by change (if decide (64 = 32) = true then 10 else 14) + tvec.E.toNat ≤ 64; simp; omega) hb_bv
        have hws : 14 + tvec.E.toNat = s := by omega
        rw [show 64 - ((if decide (64 = 32) = true then 10 else 14) + tvec.E.toNat) = 64 - s by simp [hws]] at hinj
        rw [sw_sw _ (by omega), sw_sw _ (by omega)] at hinj
        exact hinj
      have hsw_eq : (u (base + M) >>> s).setWidth (64 - s) = (u base >>> s).setWidth (64 - s) := by
        apply BitVec.eq_of_toNat_eq
        have h := congrArg BitVec.toNat hhi_eq
        simp only [BitVec.toNat_setWidth, BitVec.addInt, BitVec.toNat_add] at h
        have hdvd : 2 ^ (64 - s) ∣ 2 ^ 64 := by
          have : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
          rw [this]; exact Nat.dvd_mul_right _ _
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h
        have hcancel : ∀ a b k m : Nat, 0 < m → (a + k) % m = (b + k) % m → a % m = b % m := by
          intro a b k m hm hab
          have hk : k % m < m := Nat.mod_lt k hm
          have h1 : ∀ x : Nat, ((x + k) % m + (m - k % m)) % m = x % m := fun x => by
            rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod x]
            have hsum : (k + (m - k % m)) % m = 0 := by
              by_cases h0 : k % m = 0
              · simp [h0]
              · rw [Nat.add_mod k, Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero h0)),
                    Nat.add_sub_cancel' (Nat.le_of_lt hk), Nat.mod_self]
            rw [hsum, Nat.add_zero, Nat.mod_mod]
          rw [← h1 a, hab, h1 b]
        simp only [BitVec.toNat_setWidth]
        exact hcancel _ _ _ _ (Nat.two_pow_pos _) h
      ext j hj
      by_cases hlt : j < 64 - s
      · have := congrArg (fun z => z.getLsbD j) hsw_eq
        simpa [BitVec.getElem_setWidth, hlt] using this
      · have hfalse : ∀ x : BitVec 64, x.getLsbD (s + j) = false := fun x =>
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [BitVec.getElem_ushiftRight, BitVec.getElem_ushiftRight, hfalse, hfalse]
    have hreg_off : u (base + off) >>> s = u base >>> s := by
      have hu_add : ∀ d : BitVec 64, u (base + d) = u base + d := fun d => by
        dsimp only [u]
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm d, ← BitVec.add_assoc]
      rw [hu_add off]
      apply region_eq_of_add_eq (u base) M off s (by omega)
      · exact Nat.lt_of_lt_of_le hM_lt (Nat.pow_le_pow_right (by omega) (by omega))
      · exact hoff_le
      · rw [← hu_add M]; exact hreg_end
    rw [heval (base + off), heval base]
    congr 1; congr 1
    · congr 1
      rw [extractLsb_eq_bv', extractLsb_eq_bv', BitVec.ushiftRight_zero, BitVec.ushiftRight_zero]
      rw [hlow_base_eq (base + off), hlow_base_eq base, hreg_off]
    · dsimp only
      have h51 : (tvec.E <b 51) = true := decide_eq_true (by
        change tvec.E < 51; rw [hE_eq]; exact Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt he_le49 (by decide)))
      simp only [h51, Bool.true_and]
      have hb_eq :
          (Sail.BitVec.truncate ((BitVec.addInt (shiftr (base + off) (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.B R then 1 else 0) -i (if zopz0zI_u (Sail.BitVec.truncate (shiftr (base + off) tvec.E) Functions.cap_mantissa_width) R then 1 else 0))) +++ (tvec.B +++ zeros (n := tvec.E))) 65).setWidth 64 =
          (Sail.BitVec.truncate ((BitVec.addInt (shiftr base (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.B R then 1 else 0) -i (if zopz0zI_u (Sail.BitVec.truncate (shiftr base tvec.E) Functions.cap_mantissa_width) R then 1 else 0))) +++ (tvec.B +++ zeros (n := tvec.E))) 65).setWidth 64 := by
        rw [hlow_base_eq (base + off), hlow_base_eq base, hreg_off]
      have ht_eq :
          (Sail.BitVec.truncate ((BitVec.addInt (shiftr (base + off) (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.T R then 1 else 0) -i (if zopz0zI_u (Sail.BitVec.truncate (shiftr (base + off) tvec.E) Functions.cap_mantissa_width) R then 1 else 0))) +++ (tvec.T +++ zeros (n := tvec.E))) 65).setWidth 64 =
          (Sail.BitVec.truncate ((BitVec.addInt (shiftr base (tvec.E +i Functions.cap_mantissa_width))
            ((if zopz0zI_u tvec.T R then 1 else 0) -i (if zopz0zI_u (Sail.BitVec.truncate (shiftr base tvec.E) Functions.cap_mantissa_width) R then 1 else 0))) +++ (tvec.T +++ zeros (n := tvec.E))) 65).setWidth 64 := by
        rw [hlow_eq (base + off) tvec.T _ (by by_cases h : zopz0zI_u tvec.T R = true <;> simp [h]),
            hlow_eq base tvec.T _ (by by_cases h : zopz0zI_u tvec.T R = true <;> simp [h]), hreg_off]
      have h63 : ∀ x y : BitVec 65, x.setWidth 64 = y.setWidth 64 → BitVec.access x 63 = BitVec.access y 63 := by
        intro x y hxy; rw [access_eq_bv', access_eq_bv']; ext j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have := congrArg (fun z => z.getLsbD 63) hxy
        simpa [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight] using this
      exact congrArg BitVec.toNat (by
        rw [h63 _ _ hb_eq]
        exact top1_eq_of_low64 _ _ _ ht_eq)

/-- A capability is a valid `mtvec_y`/`stvec_y` entry if whenever it is tagged:
    - it is unsealed,
    - its mode is `TV_Direct` (`0b00#2`) or `TV_Vector` (`0b01#2`),
    - `capBounds` is preserved at the aligned base address, and
    - if `TV_Vector`, `capBounds` is also preserved at `base + (13#64 <<< 2)`. -/
def ValidTvecCap (tvec : Capability) : Prop :=
  tvec.tag = true →
    tvec.sealed = false ∧
    (_get_Mtvec_Mode (Mk_Mtvec tvec.address) = 0b00#2 ∨
     _get_Mtvec_Mode (Mk_Mtvec tvec.address) = 0b01#2) ∧
    (let base := _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2
     capBounds { tvec with address := base } = capBounds tvec ∧
     (_get_Mtvec_Mode (Mk_Mtvec tvec.address) = 0b01#2 →
      capBounds { tvec with address := base + (13#64 <<< 2) } = capBounds tvec))

/-- State invariant asserting that both `mtvec_y` and `stvec_y` satisfy `ValidTvecCap`. -/
structure ValidTvec (s : State) : Prop where
  mtvec : ∀ v, s.regs.get? Register.mtvec_y = some v → ValidTvecCap v
  stvec : ∀ v, s.regs.get? Register.stvec_y = some v → ValidTvecCap v

private theorem capBoundsEqual_true_eq {c1 c2 : Capability} {s : State}
    (h : (capBoundsEqual c1 c2).run s = .ok true s) :
    capBounds c1 = capBounds c2 := by
  unfold capBoundsEqual at h
  sail_step h => b1, s1, h1
  obtain ⟨hs1, hb1⟩ := pureSail_getCapBounds c1 s b1 s1 h1
  rw [hs1] at h
  sail_step h => b2, s2, h2
  obtain ⟨hs2, hb2⟩ := pureSail_getCapBounds c2 s b2 s2 h2
  cases b1 with
  | none => simp at h
  | some p1 =>
    cases b2 with
    | none => simp at h
    | some p2 =>
      obtain ⟨heq, _⟩ := pure_ok_iff.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rw [hb1.1, hb2.1]
      rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
      simp_all

private theorem trapVectorMode_cases (m : BitVec 2) :
    m = 0b00#2 ∨ m = 0b01#2 ∨ trapVectorMode_bits_forwards m = TrapVectorMode.TV_Reserved := by
  have : ∀ x : BitVec 2, x = 0b00#2 ∨ x = 0b01#2 ∨ trapVectorMode_bits_forwards x = TrapVectorMode.TV_Reserved := by
    intro x
    have hx : x.toNat < 4 := x.isLt
    have hcases : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
      have : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
  exact this m

/-- Any successful `tvec_y_vector_range_check c` on a capability whose tag implies
    unsealed and non-malformed yields a capability satisfying `ValidTvecCap`. -/
theorem tvec_y_vector_range_check_validTvecCap (c t' : Capability) (s s' : State)
    (hsealed : c.tag = true → c.sealed = false)
    (hE : c.tag = true → c.E ≥ 0)
    (hrun : (tvec_y_vector_range_check c).run s = .ok t' s') :
    ValidTvecCap t' := by
  intro ht'
  have hmode_cases : _get_Mtvec_Mode (Mk_Mtvec c.address) = 0b00#2 ∨
                     _get_Mtvec_Mode (Mk_Mtvec c.address) = 0b01#2 := by
    unfold tvec_y_vector_range_check tvec_base_addr at hrun
    rcases trapVectorMode_cases (_get_Mtvec_Mode (Mk_Mtvec c.address)) with h0 | h1 | hres
    · exact Or.inl h0
    · exact Or.inr h1
    · rw [hres] at hrun; simp [internal_error, sail_assert, PreSail.sail_assert] at hrun
  have hct : c.tag = true := by
    unfold tvec_y_vector_range_check at hrun
    sail_step hrun => b, s1, hb
    sail_step hrun => pr, s2, hp
    by_cases hmode : ((_get_Mtvec_Mode (Mk_Mtvec (clearTagIf c (Functions.not pr.1)).address) !=
        trapVectorMode_bits_backwards TrapVectorMode.TV_Vector) = true)
    · simp only [hmode, ↓reduceIte] at hrun
      obtain ⟨rfl, _⟩ := pure_ok_iff.mp hrun
      exact (clearTagIf_tag_eq_true ht').1
    · have hmf := Bool.eq_false_iff.mpr hmode
      simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hrun
      sail_step hrun => mi, s3, _
      cases mi <;> simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hrun <;> (
        sail_step hrun => ma, s4, _
        sail_step hrun => pr2, s5, _
        sail_step hrun => b2, s6, _
        obtain ⟨rfl, _⟩ := pure_ok_iff.mp hrun
        exact (clearTagIf_tag_eq_true (clearTagIf_tag_eq_true ht').1).1)
  have ht'_eq : t' = c := by
    rcases hmode_cases with hdir | hvec
    · obtain ⟨rep, _, hchk⟩ := tvec_y_vector_range_check_direct_iff c s (hE hct) hdir
      rw [hchk] at hrun; cases hrun
      cases rep with
      | true => cases c; simp [clearTagIf, Functions.not]
      | false => simp [clearTagIf, Functions.not] at ht'
    · obtain ⟨rep1, rep2, convCap, _, _, _, hchk⟩ :=
        tvec_y_vector_range_check_vectored_spec c s (hE hct) hvec true (currentlyEnabled_Ext_Sscofpmf_true s)
      rw [hchk] at hrun; cases hrun
      cases rep1 <;> cases rep2 <;> cases hconv : convCap.tag <;>
        simp [clearTagIf, Functions.not, hct, hconv] at ht' ⊢
      cases c; dsimp only at hct; rw [hct]
  rw [ht'_eq] at hrun ht' ⊢
  refine ⟨hsealed hct, hmode_cases, ?_⟩
  rcases hmode_cases with hdir | hvec
  · obtain ⟨base, hta, hbd⟩ :=
      tvec_y_vector_range_check_direct_preserves_bounds c c 0#64 s s' hdir hrun ht'
    have hbase_eq : base = _update_Mtvec_Mode (Mk_Mtvec c.address) 0#2 := by
      unfold tvec_addr at hta; rw [hdir, mtvec_base_append_zero] at hta
      exact (Option.some.inj hta).symm
    subst hbase_eq
    exact ⟨hbd, fun hv => by rw [hdir] at hv; cases hv⟩
  · obtain ⟨rep1, rep2, convCap, hrep1, hrep2, _, hchk⟩ :=
      tvec_y_vector_range_check_vectored_spec c s (hE ht') hvec true (currentlyEnabled_Ext_Sscofpmf_true s)
    rw [hchk] at hrun
    injection hrun with hok _
    have htag_eq : (clearTagIf c (!(rep1 && rep2 && convCap.tag))).tag = true := by
      rw [hok]; exact ht'
    have hand : rep1 = true ∧ rep2 = true ∧ convCap.tag = true := by
      cases rep1 <;> cases rep2 <;> cases hconv : convCap.tag <;>
        simp [clearTagIf, Functions.not, ht', hconv] at htag_eq ⊢
    rcases hand with ⟨rfl, rfl, _⟩
    have hclr : clearTagIf c (!(true)) = c := by cases c; simp [clearTagIf, Functions.not]
    rw [hclr] at hrep2
    have hb1 : capBounds { c with address := _update_Mtvec_Mode (Mk_Mtvec c.address) 0#2 } = capBounds c :=
      (capBoundsEqual_true_eq hrep1).symm
    have hmax_eq : (_get_Mtvec_Base (Mk_Mtvec c.address)) +++ 0b00#2 =
        _update_Mtvec_Mode (Mk_Mtvec c.address) 0#2 :=
      mtvec_base_append_zero (Mk_Mtvec c.address)
    have hb2 : capBounds { c with address := _update_Mtvec_Mode (Mk_Mtvec c.address) 0#2 + (13#64 <<< 2) } = capBounds c := by
      simp only [↓reduceIte, hmax_eq] at hrep2
      exact (capBoundsEqual_true_eq hrep2).symm
    exact ⟨hb1, fun _ => hb2⟩

private theorem E_nonneg_of_wf_canon {c : Capability}
    (ht : c.tag = true) (hwf : capWellFormed c) (hcan : CapCanonical c) : c.E ≥ 0 := by
  have hm : capIsMalformed c = false := hwf ht
  have ⟨hbm, _, _⟩ := capIsMalformed_false_parts' hm
  cases hie : c.internal_exponent with
  | false =>
    have h0 : c.E = 0 := by unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.1
    rw [h0]; decide
  | true =>
    unfold boundsMalformed at hbm
    rw [hie] at hbm
    simp only [Bool.true_and, Bool.or_eq_false_iff] at hbm
    have hge : (c.E <b 0) = false := hbm.2.1
    change decide (c.E < 0) = false at hge
    exact Int.not_lt.mp (of_decide_eq_false hge)

private theorem E_nonneg_of_bounds_canon {c : Capability}
    (hbm : boundsMalformed c = false) (hcan : CapCanonical c) : c.E ≥ 0 := by
  cases hie : c.internal_exponent with
  | false =>
    have h0 : c.E = 0 := by unfold CapCanonical at hcan; rw [hie] at hcan; exact hcan.1
    rw [h0]; decide
  | true =>
    unfold boundsMalformed at hbm
    rw [hie] at hbm
    simp only [Bool.true_and, Bool.or_eq_false_iff] at hbm
    have hge : (c.E <b 0) = false := hbm.2.1
    change decide (c.E < 0) = false at hge
    exact Int.not_lt.mp (of_decide_eq_false hge)

private theorem setCapCSRAddr_props (old : Capability) (addr : BitVec 64) (s : State)
    (cm : Capability) (s' : State) (hcan_old : CapCanonical old)
    (hrun : (setCapCSRAddr old addr).run s = .ok cm s') :
    s' = s ∧ (cm.tag = true → boundsMalformed cm = false) ∧ CapCanonical cm ∧ (cm.tag = true → cm.sealed = false) := by
  unfold setCapCSRAddr at hrun
  sail_step hrun => c1, s1, h1
  have hbm1 := (pureSail_setCapAddrChecked_bounds_ok old addr false s c1 s1 h1).2.1
  obtain ⟨hs1, ⟨_, _, _, hseal1, hcan1⟩, _⟩ :=
    pureSail_setCapAddrChecked old addr false s c1 s1 h1
  rw [hs1] at hrun
  sail_step hrun => b1, s2, hb1
  have hs2 : s2 = s := by
    unfold _root_.orM at hb1
    simp only [pure_bind] at hb1
    cases hv : validAddr c1.address
    · simp only [hv] at hb1
      exact (pureSail_capBoundsInfinite c1 s b1 s2 hb1).1
    · simp only [hv] at hb1
      exact (pure_ok_iff.mp hb1).2.symm
  rw [hs2] at hrun
  obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
  refine ⟨rfl, ?_, hcan1 hcan_old, ?_⟩
  · intro ht; exact hbm1 (clearTagIf_tag_eq_true ht).1
  · intro ht; exact hseal1 rfl (clearTagIf_tag_eq_true ht).1

theorem set_mtvec_y_preserves_validTvec (value : Capability) (s s' : State)
    (hcan : CapCanonical value) (hvt : ValidTvec s) (hrun : (set_mtvec_y value).run s = .ok () s') :
    ValidTvec s' := by
  unfold set_mtvec_y legalize_tvec_y at hrun
  simp only [bind_assoc] at hrun
  sail_step hrun => old, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => v', s2, h2
  obtain ⟨hs2, ⟨_, _, _, _, _, hcan_v', _⟩, _⟩ := pureSail_convertInvalidAddrCap value s v' s2 h2
  rw [hs2] at hrun
  sail_step hrun => cm, s3, h3
  have hbm_cm := (pureSail_setCapAddrChecked_bounds_ok v' (legalize_tvec (Mk_Mtvec old.address) v'.address) false s cm s3 h3).2.1
  obtain ⟨hs3, ⟨_, _, _, hseal_cm, hcan_cm⟩, _⟩ :=
    pureSail_setCapAddrChecked v' (legalize_tvec (Mk_Mtvec old.address) v'.address) false s cm s3 h3
  rw [hs3] at hrun
  sail_step hrun => t', s4, h4
  have hvt' : ValidTvecCap t' :=
    tvec_y_vector_range_check_validTvecCap cm t' s s4 (hseal_cm rfl)
      (fun ht => E_nonneg_of_bounds_canon (hbm_cm ht) (hcan_cm (hcan_v' hcan))) h4
  have hs4 : s4 = s := stateEq_tvec_y_vector_range_check cm s t' s4 h4
  rw [hs4] at hrun
  rw [writeReg_ok_elim hrun]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · simp only [Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hv
    exact hv ▸ hvt'
  · have hne : (Register.mtvec_y == Register.stvec_y) = false := rfl
    rw [Std.ExtDHashMap.get?_insert] at hv
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hv
    exact hvt.stvec v hv

theorem set_stvec_y_preserves_validTvec (value : Capability) (s s' : State)
    (hcan : CapCanonical value) (hvt : ValidTvec s) (hrun : (set_stvec_y value).run s = .ok () s') :
    ValidTvec s' := by
  unfold set_stvec_y legalize_tvec_y at hrun
  simp only [bind_assoc] at hrun
  sail_step hrun => old, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => v', s2, h2
  obtain ⟨hs2, ⟨_, _, _, _, _, hcan_v', _⟩, _⟩ := pureSail_convertInvalidAddrCap value s v' s2 h2
  rw [hs2] at hrun
  sail_step hrun => cm, s3, h3
  have hbm_cm := (pureSail_setCapAddrChecked_bounds_ok v' (legalize_tvec (Mk_Mtvec old.address) v'.address) false s cm s3 h3).2.1
  obtain ⟨hs3, ⟨_, _, _, hseal_cm, hcan_cm⟩, _⟩ :=
    pureSail_setCapAddrChecked v' (legalize_tvec (Mk_Mtvec old.address) v'.address) false s cm s3 h3
  rw [hs3] at hrun
  sail_step hrun => t', s4, h4
  have hvt' : ValidTvecCap t' :=
    tvec_y_vector_range_check_validTvecCap cm t' s s4 (hseal_cm rfl)
      (fun ht => E_nonneg_of_bounds_canon (hbm_cm ht) (hcan_cm (hcan_v' hcan))) h4
  have hs4 : s4 = s := stateEq_tvec_y_vector_range_check cm s t' s4 h4
  rw [hs4] at hrun
  rw [writeReg_ok_elim hrun]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have hne : (Register.stvec_y == Register.mtvec_y) = false := rfl
    rw [Std.ExtDHashMap.get?_insert] at hv
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hv
    exact hvt.mtvec v hv
  · simp only [Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hv
    exact hv ▸ hvt'

theorem set_mtvec_preserves_validTvec (value : BitVec 64) (s s' : State)
    (hcan : StateCanonical s) (hvt : ValidTvec s) (hrun : (set_mtvec value).run s = .ok () s') :
    ValidTvec s' := by
  unfold set_mtvec at hrun
  sail_step hrun => old1, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  simp only [pure_bind] at hrun
  sail_step hrun => old2, s2, h2; obtain ⟨hget2, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => cm, s3, h3
  obtain ⟨hs3, hbm_cm, hcan_cm, hseal_cm⟩ := setCapCSRAddr_props old2 _ s cm s3 (hcan Register.mtvec_y old2 hget2) h3
  rw [hs3] at hrun
  sail_step hrun => t', s4, h4
  have hvt' : ValidTvecCap t' :=
    tvec_y_vector_range_check_validTvecCap cm t' s s4 hseal_cm
      (fun ht => E_nonneg_of_bounds_canon (hbm_cm ht) hcan_cm) h4
  have hs4 : s4 = s := stateEq_tvec_y_vector_range_check cm s t' s4 h4
  rw [hs4] at hrun
  rw [writeReg_ok_elim hrun]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · simp only [Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hv
    exact hv ▸ hvt'
  · have hne : (Register.mtvec_y == Register.stvec_y) = false := rfl
    rw [Std.ExtDHashMap.get?_insert] at hv
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hv
    exact hvt.stvec v hv

theorem set_stvec_preserves_validTvec (value : BitVec 64) (s s' : State)
    (hcan : StateCanonical s) (hvt : ValidTvec s) (hrun : (set_stvec value).run s = .ok () s') :
    ValidTvec s' := by
  unfold set_stvec at hrun
  sail_step hrun => old1, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  simp only [pure_bind] at hrun
  sail_step hrun => old2, s2, h2; obtain ⟨hget2, hs2⟩ := readReg_ok_elim h2; rw [hs2] at hrun
  sail_step hrun => cm, s3, h3
  obtain ⟨hs3, hbm_cm, hcan_cm, hseal_cm⟩ := setCapCSRAddr_props old2 _ s cm s3 (hcan Register.stvec_y old2 hget2) h3
  rw [hs3] at hrun
  sail_step hrun => t', s4, h4
  have hvt' : ValidTvecCap t' :=
    tvec_y_vector_range_check_validTvecCap cm t' s s4 hseal_cm
      (fun ht => E_nonneg_of_bounds_canon (hbm_cm ht) hcan_cm) h4
  have hs4 : s4 = s := stateEq_tvec_y_vector_range_check cm s t' s4 h4
  rw [hs4] at hrun
  rw [writeReg_ok_elim hrun]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have hne : (Register.stvec_y == Register.mtvec_y) = false := rfl
    rw [Std.ExtDHashMap.get?_insert] at hv
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hv
    exact hvt.mtvec v hv
  · simp only [Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hv
    exact hv ▸ hvt'

/-- **`prepare_trap_vector` Authority Monotonicity from `ValidTvec`**:
    For ANY privilege `p` and ANY valid `cause` (any exception, or any interrupt with
    cause code `≤ 13`), `prepare_trap_vector p cause` preserves both
    `AllCapsBoundedCanon Auth` and `ValidTvec`. -/
theorem prepare_trap_vector_bounded_of_validTvec_strict (strictAuth : StrictAuthoritySet)
    (p : Privilege) (cause : BitVec 64)
    (hcause : _get_Mcause_IsInterrupt (Mk_Mcause cause) = 0#1 ∨
              (_get_Mcause_Cause (Mk_Mcause cause)).toNat ≤ 13)
    (s : State) (addr : BitVec 64) (s' : State)
    (hinv : AllCapsStrictBoundedCanon strictAuth s) (hvt : ValidTvec s)
    (hrun : (prepare_trap_vector p cause).run s = .ok addr s') :
    AllCapsStrictBoundedCanon strictAuth s' ∧ ValidTvec s' := by
  unfold prepare_trap_vector at hrun
  have hread : ∃ tvec, tvec_addr (Mk_Mtvec tvec.address) cause = some addr ∧
      strictAuth.holds tvec ∧ CapCanonical tvec ∧ ValidTvecCap tvec ∧
      ((do
        if ((Functions.not (← readReg Register.debug_mode_active)) : Bool)
        then set_next_pcc { tvec with address := addr }
        else pure ()) : SailM Unit).run s = .ok () s' := by
    cases p with
    | User => simp [internal_error, sail_assert, PreSail.sail_assert] at hrun
    | Machine =>
      sail_step hrun => tvec, s1, h1; obtain ⟨hget, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
      cases hta : tvec_addr (Mk_Mtvec tvec.address) cause with
      | none => rw [hta] at hrun; simp [internal_error, sail_assert, PreSail.sail_assert] at hrun
      | some a =>
        rw [hta] at hrun
        have hbd : strictAuth.holds tvec := hinv.1 Register.mtvec_y tvec hget
        have hcan : CapCanonical tvec := hinv.2 Register.mtvec_y tvec hget
        sail_step hrun => _, s2, h2
        obtain ⟨ha_eq, hs2⟩ := pure_ok_iff.mp hrun
        subst ha_eq; subst hs2
        exact ⟨tvec, hta, hbd, hcan, hvt.mtvec tvec hget, h2⟩
    | Supervisor =>
      sail_step hrun => tvec, s1, h1; obtain ⟨hget, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
      cases hta : tvec_addr (Mk_Mtvec tvec.address) cause with
      | none => rw [hta] at hrun; simp [internal_error, sail_assert, PreSail.sail_assert] at hrun
      | some a =>
        rw [hta] at hrun
        have hbd : strictAuth.holds tvec := hinv.1 Register.stvec_y tvec hget
        have hcan : CapCanonical tvec := hinv.2 Register.stvec_y tvec hget
        sail_step hrun => _, s2, h2
        obtain ⟨ha_eq, hs2⟩ := pure_ok_iff.mp hrun
        subst ha_eq; subst hs2
        exact ⟨tvec, hta, hbd, hcan, hvt.stvec tvec hget, h2⟩
  obtain ⟨tvec, hta, hbd_tvec, hcan_tvec, hv_tvec, hrest⟩ := hread
  have hnew_bd : strictAuth.holds { tvec with address := addr } ∧ CapCanonical { tvec with address := addr } := by
    refine ⟨?_, hcan_tvec⟩
    by_cases ht : tvec.tag = true
    · obtain ⟨hseal, hmode, hbase_bd, hvec_bd⟩ := hv_tvec ht
      have hwf_t : capWellFormed tvec := strictAuth.wellFormed tvec hbd_tvec
      have hwf_n : capWellFormed { tvec with address := addr } := hwf_t
      have hbd_eq : capBounds { tvec with address := addr } = capBounds tvec := by
        unfold tvec_addr at hta
        have hbase_eq : (_get_Mtvec_Base (Mk_Mtvec tvec.address)) +++ 0b00#2 =
            _update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2 :=
          mtvec_base_append_zero (Mk_Mtvec tvec.address)
        rcases hmode with hdir | hvec
        · rw [hdir] at hta
          rw [← Option.some.inj hta, hbase_eq]; exact hbase_bd
        · rw [hvec] at hta
          by_cases hint : (_get_Mcause_IsInterrupt cause == 1#1) = true
          · simp only [hint, ↓reduceIte] at hta
            rw [← Option.some.inj hta, hbase_eq]
            have hcause_le : (_get_Mcause_Cause cause).toNat ≤ 13 := by
              rcases hcause with h0 | hle
              · exfalso
                change (_get_Mcause_IsInterrupt cause == 1#1) = true at hint
                change _get_Mcause_IsInterrupt cause = 0#1 at h0
                rw [h0] at hint; cases hint
              · exact hle
            let off : BitVec 64 := shiftl (zero_extend (m := 64) (_get_Mcause_Cause cause)) 2
            have hoff_le : off.toNat ≤ (13#64 <<< 2).toNat := by
              change (((_get_Mcause_Cause cause).setWidth 64) <<< 2).toNat ≤ 52
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
              have : (_get_Mcause_Cause cause).toNat % 2 ^ 64 = (_get_Mcause_Cause cause).toNat :=
                Nat.mod_eq_of_lt (by omega)
              rw [this]; omega
            rw [tvec_vector_bounds_convex tvec (_update_Mtvec_Mode (Mk_Mtvec tvec.address) 0#2)
                  (13#64 <<< 2) off (hwf_t ht) hcan_tvec (by decide) hoff_le
                  ((hvec_bd hvec).trans hbase_bd.symm)]
            exact hbase_bd
          · simp only [hint, Bool.false_eq_true, ↓reduceIte] at hta
            rw [← Option.some.inj hta, hbase_eq]; exact hbase_bd
      have hle : capLeqStrict { tvec with address := addr } tvec := by
        refine ⟨?_, fun _ hs => by rw [hseal] at hs; cases hs⟩
        intro _
        obtain ⟨b, t, hb⟩ : ∃ b t, capBounds tvec = some (b, t) := by
          have hm : capIsMalformed tvec = false := hwf_t ht
          have hE := E_nonneg_of_wf_canon ht hwf_t hcan_tvec
          have hge0_b : (tvec.E ≥b 0) = true := decide_eq_true hE
          unfold capBounds getCapBounds getCapBoundsBits
          simp only [capBoundsCheckMalformed_eq_false_of_capIsMalformed_false hm, Bool.false_eq_true, ↓reduceIte, hge0_b, sail_assert, PreSail.sail_assert,
                     Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
                     Functions.cap_addr_width, Functions.cap_len_width, Functions.cap_max_E, BitVec.toNatInt]
          exact ⟨_, _, rfl⟩
        obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf_t ht
        refine ⟨ht, hwf_n, hwf_t, ⟨b, t, b, t, hbd_eq.trans hb, hb, Nat.le_refl _, Nat.le_refl _⟩,
                ⟨packPerms p tvec.g tvec.sd_perms, packPerms p tvec.g tvec.sd_perms, hp, hp, permsLeq_refl _⟩,
                Nat.le_refl _, fun hs => by rw [hseal] at hs; cases hs⟩
      exact strictAuth.downward _ _ hbd_tvec hle
    · exact strictAuth.untagged _ (Bool.eq_false_iff.mpr ht)
  sail_step hrest => dbg, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrest
  cases dbg
  · simp only [Functions.not, Bool.not_false, ↓reduceIte] at hrest
    have hinv2 := set_next_pcc_inv (AllCapInv.strict strictAuth) { tvec with address := addr } hnew_bd s () s' hinv hrest
    refine ⟨hinv2.1, ?_⟩
    unfold set_next_pcc at hrest
    sail_step hrest => c', s2a, h2a
    obtain ⟨hs2a, _⟩ := pureSail_convertInvalidAddrCap { tvec with address := addr } s c' s2a h2a
    rw [hs2a] at hrest
    rw [writeReg_ok_elim hrest]
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have hne : (Register.nextPCC == Register.mtvec_y) = false := rfl
      rw [Std.ExtDHashMap.get?_insert] at hv
      simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hv
      exact hvt.mtvec v hv
    · have hne : (Register.nextPCC == Register.stvec_y) = false := rfl
      rw [Std.ExtDHashMap.get?_insert] at hv
      simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hv
      exact hvt.stvec v hv
  · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrest
    rw [← hs']; exact ⟨hinv, hvt⟩

theorem prepare_trap_vector_bounded_of_validTvec (Auth : AuthoritySet)
    (p : Privilege) (cause : BitVec 64)
    (hcause : _get_Mcause_IsInterrupt (Mk_Mcause cause) = 0#1 ∨
              (_get_Mcause_Cause (Mk_Mcause cause)).toNat ≤ 13)
    (s : State) (addr : BitVec 64) (s' : State)
    (hinv : AllCapsBoundedCanon Auth s) (hvt : ValidTvec s)
    (hrun : (prepare_trap_vector p cause).run s = .ok addr s') :
    AllCapsBoundedCanon Auth s' ∧ ValidTvec s' :=
  prepare_trap_vector_bounded_of_validTvec_strict Auth.toStrict p cause hcause s addr s' hinv hvt hrun

end CheriProofs
