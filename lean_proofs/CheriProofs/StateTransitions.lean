import CheriProofs.CapOps

/-!
# State Transitions: Register, PC/PCC, and Privilege Helpers

This module proves that the basic register-file and program-counter operations
of the CHERI-Alliance Sail RISC-V model preserve **both** core security
invariants:

1. **Capability Well-Formedness (`StateWellFormed`)**
2. **Unprivileged Monotonicity & System Register Isolation (`UnprivInv Auth s0`)**

To avoid duplicating every instruction proof across both invariants, Section 2
bundles their shared interface into `UnprivCapInv` with two instances
(`UnprivCapInv.wf` and `UnprivCapInv.unpriv Auth s0`). All concrete `*_wf` and
`*_unpriv` theorems follow as one-line corollaries.
-/

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Read-Only Queries & Callbacks (`PreservesRegs`) -/

theorem preservesRegs_reg_name_forwards (reg : regidx) :
    PreservesRegs (reg_name_forwards reg) (fun _ => True) := by
  cases reg with
  | Regidx i =>
    unfold reg_name_forwards; dsimp only
    split
    · exact PreservesRegs.pure trivial
    · split
      · exact PreservesRegs.pure trivial
      · intro s a s' hrun
        simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
              MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

theorem preservesRegs_xreg_write_callback (reg : regidx) (value : BitVec 64) :
    PreservesRegs (xreg_write_callback reg value) (fun _ => True) := by
  unfold xreg_write_callback
  exact PreservesRegs.bind (preservesRegs_reg_name_forwards reg) (fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_cur_privilege : PreservesRegs (cur_privilege ()) (fun _ => True) := by
  unfold cur_privilege
  refine PreservesRegs.bind (PreservesRegs.readReg _) fun dbg _ => ?_
  cases dbg
  · exact PreservesRegs.readReg _
  · exact PreservesRegs.pure trivial

theorem preservesRegs_currentlyEnabled_Zicsr :
    PreservesRegs (currentlyEnabled extension.Ext_Zicsr) (fun _ => True) := by
  rw [currentlyEnabled.eq_def]; exact PreservesRegs.pure trivial

theorem preservesRegs_currentlyEnabled_S :
    PreservesRegs (currentlyEnabled extension.Ext_S) (fun _ => True) := by
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ =>
      PreservesRegs.andM (PreservesRegs.pure trivial) preservesRegs_currentlyEnabled_Zicsr)

theorem preservesRegs_currentlyEnabled_Y :
    PreservesRegs (currentlyEnabled extension.Ext_Y) (fun _ => True) := by
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_feature_enabled_for_priv (p : Privilege) (m s : BitVec 1) :
    PreservesRegs (feature_enabled_for_priv p m s) (fun _ => True) := by
  cases p with
  | Machine | Supervisor => exact PreservesRegs.pure trivial
  | User =>
    unfold feature_enabled_for_priv
    exact PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind preservesRegs_currentlyEnabled_S fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_cheri_registers_enabled :
    PreservesRegs (cheri_registers_enabled ()) (fun _ => True) := by
  unfold cheri_registers_enabled
  refine PreservesRegs.bind (PreservesRegs.readReg _) fun dbg _ => ?_
  cases dbg
  · exact PreservesRegs.andM preservesRegs_currentlyEnabled_Y
      (PreservesRegs.bind preservesRegs_cur_privilege fun p _ =>
        PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ =>
          PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ =>
            preservesRegs_feature_enabled_for_priv p _ _)
  · exact PreservesRegs.pure trivial

theorem preservesRegs_effective_cheri_mode :
    PreservesRegs (effective_cheri_mode ()) (fun _ => True) := by
  unfold effective_cheri_mode
  refine PreservesRegs.bind preservesRegs_cheri_registers_enabled fun en _ => ?_
  cases en
  · exact PreservesRegs.pure trivial
  · exact PreservesRegs.bind (PreservesRegs.readReg _) fun pcc _ => preservesRegs_getCapMode pcc

theorem preservesRegs_rX_full (r : regno) : PreservesRegs (rX_full r) (fun _ => True) := by
  cases r with
  | Regno _ =>
    unfold rX_full; dsimp only; split
    · exact PreservesRegs.pure trivial
    all_goals exact PreservesRegs.readReg _

theorem preservesRegs_rX (r : regno) : PreservesRegs (rX r) (fun _ => True) := by
  unfold rX
  exact PreservesRegs.bind (preservesRegs_rX_full r) (fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_rX_bits (r : regidx) : PreservesRegs (rX_bits r) (fun _ => True) := by
  cases r; exact preservesRegs_rX _

/-! ### 2. Unified Unprivileged Invariant Interface (`UnprivCapInv`) -/

theorem capWellFormed_zero_reg : capWellFormed zero_reg := capWellFormed_null_cap
theorem auth_zero_reg (Auth : AuthoritySet) : Auth.holds zero_reg := Auth.untagged zero_reg rfl
theorem auth_regval_into_reg (Auth : AuthoritySet) (v : BitVec 64) :
    Auth.holds (regval_into_reg v) := Auth.untagged (regval_into_reg v) rfl

/-- Reading any GPR via `rX_full` preserves `StateWellFormed` and returns a well-formed cap. -/
theorem rX_full_wf (r : regno) : PreservesWF (rX_full r) capWellFormed := by
  cases r with
  | Regno _ =>
    unfold rX_full; dsimp only; split
    · exact PreservesInv.pure capWellFormed_zero_reg
    all_goals exact PreservesWF.readReg _

/-- Reading any GPR via `rX_full` under `UnprivInv Auth s0` returns a capability in `Auth.holds`. -/
theorem rX_full_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) :
    PreservesInv (UnprivInv Auth s0) (rX_full r) Auth.holds := by
  cases r with
  | Regno _ =>
    unfold rX_full; dsimp only; split
    · exact PreservesInv.pure (auth_zero_reg Auth)
    all_goals exact PreservesInv.readReg_unpriv Auth s0 _

/-- Writing a well-formed capability to a GPR via `wX_full` preserves `StateWellFormed`. -/
theorem wX_full_wf (r : regno) {v : Capability} (hv : capWellFormed v) :
    PreservesWF (wX_full r v) (fun _ => True) := by
  cases r with
  | Regno _ =>
    unfold wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply PreservesWF.writeReg; exact hv)

/-- Writing a capability in `Auth.holds` to a GPR via `wX_full` preserves
    `UnprivInv Auth s0` (both authority monotonicity AND privileged CSR isolation). -/
theorem wX_full_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno)
    {v : Capability} (hv : Auth.holds v) :
    PreservesInv (UnprivInv Auth s0) (wX_full r v) (fun _ => True) := by
  cases r with
  | Regno _ =>
    unfold wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply PreservesInv.writeReg_unpriv Auth s0 _ (by decide); exact hv)

/-- Bundled interface shared by `StateWellFormed` (`UnprivCapInv.wf`) and
    `UnprivInv Auth s0` (`UnprivCapInv.unpriv Auth s0`) so every unprivileged
    instruction proof is written once instead of duplicated. -/
structure UnprivCapInv where
  inv : State → Prop
  cap : Capability → Prop
  regOnly : RegOnlyInv inv
  untagged : ∀ c, c.tag = false → cap c
  downwardOf : ∀ c1 c2, cap c2 →
    (capWellFormed c2 → capWellFormed c1) →
    (capWellFormed c2 → (c2.tag = true → ∃ b t, capBounds c2 = some (b, t)) → capLeq c1 c2) →
    cap c1
  rX_full : ∀ r, PreservesInv inv (LeanRV64D.Functions.rX_full r) cap
  wX_full : ∀ r {v}, cap v → PreservesInv inv (LeanRV64D.Functions.wX_full r v) (fun _ => True)
  readPCC : PreservesInv inv (LeanRV64D.readReg Register.PCC) cap
  readNextPCC : PreservesInv inv (LeanRV64D.readReg Register.nextPCC) cap
  readDDC : PreservesInv inv (LeanRV64D.readReg Register.ddc) cap
  writePC : ∀ v, PreservesInv inv (LeanRV64D.writeReg Register.PC v) (fun _ => True)
  writeNextPC : ∀ v, PreservesInv inv (LeanRV64D.writeReg Register.nextPC v) (fun _ => True)
  writePCC : ∀ {v}, cap v → PreservesInv inv (LeanRV64D.writeReg Register.PCC v) (fun _ => True)
  writeNextPCC : ∀ {v}, cap v → PreservesInv inv (LeanRV64D.writeReg Register.nextPCC v) (fun _ => True)

namespace UnprivCapInv

def wf : UnprivCapInv where
  inv := StateWellFormed
  cap := capWellFormed
  regOnly := regOnly_stateWellFormed
  untagged _ h := capWellFormed_of_tag_false h
  downwardOf _ _ hc2 hwf _ := hwf hc2
  rX_full := rX_full_wf
  wX_full r {_} hv := wX_full_wf r hv
  readPCC := PreservesWF.readReg Register.PCC
  readNextPCC := PreservesWF.readReg Register.nextPCC
  readDDC := PreservesWF.readReg Register.ddc
  writePC v := PreservesWF.writeReg Register.PC v trivial
  writeNextPC v := PreservesWF.writeReg Register.nextPC v trivial
  writePCC {_} hv := PreservesWF.writeReg Register.PCC _ hv
  writeNextPCC {_} hv := PreservesWF.writeReg Register.nextPCC _ hv

def unpriv (Auth : AuthoritySet) (s0 : State) : UnprivCapInv where
  inv := UnprivInv Auth s0
  cap := Auth.holds
  regOnly := regOnly_unprivInv Auth s0
  untagged := Auth.untagged
  downwardOf c1 c2 hc2 _ hle :=
    Auth.downward c1 c2 hc2 (hle (Auth.wellFormed c2 hc2) (Auth.hasBounds c2 hc2))
  rX_full := rX_full_unpriv Auth s0
  wX_full r {_} hv := wX_full_unpriv Auth s0 r hv
  readPCC := PreservesInv.readReg_unpriv Auth s0 Register.PCC
  readNextPCC := PreservesInv.readReg_unpriv Auth s0 Register.nextPCC
  readDDC := PreservesInv.readReg_unpriv Auth s0 Register.ddc
  writePC v := PreservesInv.writeReg_unpriv Auth s0 Register.PC (by decide) v trivial
  writeNextPC v := PreservesInv.writeReg_unpriv Auth s0 Register.nextPC (by decide) v trivial
  writePCC {_} hv := PreservesInv.writeReg_unpriv Auth s0 Register.PCC (by decide) _ hv
  writeNextPCC {_} hv := PreservesInv.writeReg_unpriv Auth s0 Register.nextPCC (by decide) _ hv

theorem lift (U : UnprivCapInv) {α : Type} {m : SailM α} {P : α → Prop}
    (h : PreservesRegs m P) : PreservesInv U.inv m P :=
  h.toPreservesInv U.regOnly

theorem downward (U : UnprivCapInv) {c1 c2 : Capability} (hc2 : U.cap c2)
    (hwf : capWellFormed c1) (hle : capLeq c1 c2) : U.cap c1 :=
  U.downwardOf c1 c2 hc2 (fun _ => hwf) (fun _ _ => hle)

theorem clearTagIf_cap (U : UnprivCapInv) {c : Capability} (hc : U.cap c) (b : Bool) :
    U.cap (clearTagIf c b) := by
  cases b
  · simpa [clearTagIf, Functions.not] using hc
  · exact U.untagged _ (by simp [clearTagIf, Functions.not])

theorem rY (U : UnprivCapInv) (r : regno) : PreservesInv U.inv (LeanRV64D.Functions.rY r) U.cap :=
  U.rX_full r

theorem rY_bits (U : UnprivCapInv) (r : regidx) : PreservesInv U.inv (LeanRV64D.Functions.rY_bits r) U.cap := by
  cases r; exact U.rY _

theorem wY (U : UnprivCapInv) (r : regno) {v : Capability} (hv : U.cap v) :
    PreservesInv U.inv (LeanRV64D.Functions.wY r v) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold LeanRV64D.Functions.wY; dsimp only
    refine PreservesInv.bind (U.wX_full (regno.Regno n) hv) fun _ _ => ?_
    split
    · exact U.lift (preservesRegs_xreg_write_callback _ _)
    · exact PreservesInv.pure trivial

theorem wY_bits (U : UnprivCapInv) (r : regidx) {v : Capability} (hv : U.cap v) :
    PreservesInv U.inv (LeanRV64D.Functions.wY_bits r v) (fun _ => True) := by
  cases r; exact U.wY _ hv

theorem wX (U : UnprivCapInv) (r : regno) (v : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.wX r v) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold LeanRV64D.Functions.wX; dsimp only
    refine PreservesInv.bind (U.wX_full (regno.Regno n) (U.untagged _ rfl)) fun _ _ => ?_
    split
    · exact U.lift (preservesRegs_xreg_write_callback _ _)
    · exact PreservesInv.pure trivial

theorem wX_bits (U : UnprivCapInv) (r : regidx) (v : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.wX_bits r v) (fun _ => True) := by
  cases r; exact U.wX _ v

theorem set_next_pc (U : UnprivCapInv) (pc : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.set_next_pc pc) (fun _ => True) := by
  unfold LeanRV64D.Functions.set_next_pc; dsimp only; exact U.writeNextPC _

theorem set_next_pcc (U : UnprivCapInv) {pcc : Capability} (hpcc : U.cap pcc) :
    PreservesInv U.inv (LeanRV64D.Functions.set_next_pcc pcc) (fun _ => True) := by
  unfold LeanRV64D.Functions.set_next_pcc
  refine PreservesInv.bind (U.lift (preservesRegs_convertInvalidAddrCap pcc)) fun _ heq => ?_
  rw [heq]; exact U.writeNextPCC hpcc

theorem tick_pc (U : UnprivCapInv) :
    PreservesInv U.inv (LeanRV64D.Functions.tick_pc ()) (fun _ => True) := by
  unfold LeanRV64D.Functions.tick_pc
  refine PreservesInv.bind U.readNextPCC fun npcc hnpcc => ?_
  refine PreservesInv.bind (U.lift (PreservesRegs.readReg Register.nextPC)) fun npc _ => ?_
  refine PreservesInv.bind (U.lift (preservesRegs_setCapAddrChecked npcc npc false)) fun newPcc ⟨hwf, hle⟩ => ?_
  refine PreservesInv.bind (U.writePCC (U.downward hnpcc hwf hle)) fun _ _ => ?_
  refine PreservesInv.bind (U.lift (PreservesRegs.readReg Register.nextPC)) fun npc2 _ => ?_
  refine PreservesInv.bind (U.writePC npc2) fun _ _ => ?_
  refine PreservesInv.bind (U.lift (PreservesRegs.readReg Register.PC)) fun _ _ => ?_
  exact PreservesInv.pure trivial

theorem force_pc (U : UnprivCapInv) (pc : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.force_pc pc) (fun _ => True) := by
  unfold LeanRV64D.Functions.force_pc; dsimp only
  refine PreservesInv.bind (U.writePC _) fun _ _ => ?_
  refine PreservesInv.bind U.readPCC fun pcc hpcc => ?_
  refine PreservesInv.bind (U.lift (preservesRegs_setCapAddrChecked pcc _ false)) fun newPcc ⟨hwf, hle⟩ => ?_
  exact U.writePCC (U.downward hpcc hwf hle)

theorem get_cheri_mode_cap_addr (U : UnprivCapInv) (base_reg : regidx) (offset : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.get_cheri_mode_cap_addr base_reg offset)
      (fun res => U.cap res.1) := by
  unfold LeanRV64D.Functions.get_cheri_mode_cap_addr
  refine PreservesInv.bind (U.lift preservesRegs_effective_cheri_mode) fun mode _ => ?_
  cases mode with
  | CapPtrMode =>
    exact PreservesInv.bind (U.rY_bits base_reg) fun _ hc1 =>
      PreservesInv.bind (U.rY_bits base_reg) fun _ _ => PreservesInv.pure hc1
  | IntPtrMode =>
    exact PreservesInv.bind U.readDDC fun _ hddc =>
      PreservesInv.bind (U.lift (preservesRegs_rX_bits base_reg)) fun _ _ => PreservesInv.pure hddc

end UnprivCapInv

/-! ### 3. Concrete Corollaries (`StateWellFormed` & `UnprivInv Auth s0`) -/

theorem rY_wf (r : regno) : PreservesWF (rY r) capWellFormed := UnprivCapInv.wf.rY r
theorem rY_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) :
    PreservesInv (UnprivInv Auth s0) (rY r) Auth.holds := (UnprivCapInv.unpriv Auth s0).rY r

theorem rY_bits_wf (r : regidx) : PreservesWF (rY_bits r) capWellFormed := UnprivCapInv.wf.rY_bits r
theorem rY_bits_unpriv (Auth : AuthoritySet) (s0 : State) (r : regidx) :
    PreservesInv (UnprivInv Auth s0) (rY_bits r) Auth.holds := (UnprivCapInv.unpriv Auth s0).rY_bits r

theorem wY_wf (r : regno) {v : Capability} (hv : capWellFormed v) :
    PreservesWF (wY r v) (fun _ => True) := UnprivCapInv.wf.wY r hv
theorem wY_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) {v : Capability} (hv : Auth.holds v) :
    PreservesInv (UnprivInv Auth s0) (wY r v) (fun _ => True) := (UnprivCapInv.unpriv Auth s0).wY r hv

theorem wY_bits_wf (r : regidx) {v : Capability} (hv : capWellFormed v) :
    PreservesWF (wY_bits r v) (fun _ => True) := UnprivCapInv.wf.wY_bits r hv
theorem wY_bits_unpriv (Auth : AuthoritySet) (s0 : State) (r : regidx) {v : Capability} (hv : Auth.holds v) :
    PreservesInv (UnprivInv Auth s0) (wY_bits r v) (fun _ => True) := (UnprivCapInv.unpriv Auth s0).wY_bits r hv

theorem wX_wf (r : regno) (v : BitVec 64) : PreservesWF (wX r v) (fun _ => True) := UnprivCapInv.wf.wX r v
theorem wX_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) (v : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (wX r v) (fun _ => True) := (UnprivCapInv.unpriv Auth s0).wX r v

theorem wX_bits_wf (r : regidx) (v : BitVec 64) : PreservesWF (wX_bits r v) (fun _ => True) :=
  UnprivCapInv.wf.wX_bits r v
theorem wX_bits_unpriv (Auth : AuthoritySet) (s0 : State) (r : regidx) (v : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (wX_bits r v) (fun _ => True) := (UnprivCapInv.unpriv Auth s0).wX_bits r v

theorem set_next_pc_wf (pc : BitVec 64) : PreservesWF (set_next_pc pc) (fun _ => True) :=
  UnprivCapInv.wf.set_next_pc pc
theorem set_next_pc_unpriv (Auth : AuthoritySet) (s0 : State) (pc : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (set_next_pc pc) (fun _ => True) :=
  (UnprivCapInv.unpriv Auth s0).set_next_pc pc

theorem set_next_pcc_wf {pcc : Capability} (hpcc : capWellFormed pcc) :
    PreservesWF (set_next_pcc pcc) (fun _ => True) := UnprivCapInv.wf.set_next_pcc hpcc
theorem set_next_pcc_unpriv (Auth : AuthoritySet) (s0 : State) {pcc : Capability} (hpcc : Auth.holds pcc) :
    PreservesInv (UnprivInv Auth s0) (set_next_pcc pcc) (fun _ => True) :=
  (UnprivCapInv.unpriv Auth s0).set_next_pcc hpcc

theorem tick_pc_wf : PreservesWF (tick_pc ()) (fun _ => True) := UnprivCapInv.wf.tick_pc
theorem tick_pc_unpriv (Auth : AuthoritySet) (s0 : State) :
    PreservesInv (UnprivInv Auth s0) (tick_pc ()) (fun _ => True) :=
  (UnprivCapInv.unpriv Auth s0).tick_pc

theorem force_pc_wf (pc : BitVec 64) : PreservesWF (force_pc pc) (fun _ => True) :=
  UnprivCapInv.wf.force_pc pc
theorem force_pc_unpriv (Auth : AuthoritySet) (s0 : State) (pc : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (force_pc pc) (fun _ => True) :=
  (UnprivCapInv.unpriv Auth s0).force_pc pc

theorem get_cheri_mode_cap_addr_wf (base_reg : regidx) (offset : BitVec 64) :
    PreservesWF (get_cheri_mode_cap_addr base_reg offset) (fun res => capWellFormed res.1) :=
  UnprivCapInv.wf.get_cheri_mode_cap_addr base_reg offset

theorem get_cheri_mode_cap_addr_unpriv (Auth : AuthoritySet) (s0 : State)
    (base_reg : regidx) (offset : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (get_cheri_mode_cap_addr base_reg offset)
      (fun res => Auth.holds res.1) :=
  (UnprivCapInv.unpriv Auth s0).get_cheri_mode_cap_addr base_reg offset

/-! ### 4. CHERI CSR Legalizers -/

/-- `legalize_epc_y` uses `setCapAddrChecked`, so it always produces a well-formed capability
    bounded by the input capability. -/
theorem preservesRegs_legalize_epc_y (v : Capability) :
    PreservesRegs (legalize_epc_y v) (fun c' => capWellFormed c' ∧ capLeq c' v) := by
  unfold legalize_epc_y
  exact preservesRegs_setCapAddrChecked v _ true

end CheriProofs
