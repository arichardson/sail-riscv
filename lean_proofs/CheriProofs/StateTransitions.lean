import CheriProofs.CapOps

/-!
# State Transitions: Register, PC/PCC, and Privilege Helpers

This module proves that the basic register-file and program-counter operations
of the CHERI-Alliance Sail RISC-V model preserve **both** core security
invariants:

1. **Capability Well-Formedness (`StateWellFormed`)**: reading a GPR/PCC
   returns a well-formed capability, and writing a well-formed capability
   (or an integer via `wX`) preserves `StateWellFormed`.
2. **Unprivileged Monotonicity & System Register Isolation (`UnprivInv Auth s0`)**:
   - Reading any unprivileged capability register (`rX_full`, `rY`, `rY_bits`,
     `PCC`, `nextPCC`, `ddc`) returns a capability satisfying `Auth.holds`.
   - Writing any capability satisfying `Auth.holds` to a GPR or `PCC`/`nextPCC`
     preserves `StateBoundedBy Auth` **and** leaves all 9 privileged capability
     CSRs strictly unchanged (`PrivCsrsEq s0`).
   - Writing an integer via `wX` / `wX_bits` writes an untagged capability
     (`{ null_cap with address := v }`), which carries zero authority and always
     satisfies `Auth.holds`.
   - `tick_pc` and `force_pc` update `PCC` using `setCapAddrChecked`, which
     always produces a well-formed capability with `capLeq c' oldPCC`.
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
    unfold reg_name_forwards
    dsimp only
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
  exact PreservesRegs.bind (preservesRegs_reg_name_forwards reg)
    (fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_cur_privilege :
    PreservesRegs (cur_privilege ()) (fun _ => True) := by
  unfold cur_privilege
  refine PreservesRegs.bind (PreservesRegs.readReg _) ?_
  intro dbg _
  cases dbg
  · exact PreservesRegs.readReg _
  · exact PreservesRegs.pure trivial

theorem preservesRegs_currentlyEnabled_Zicsr :
    PreservesRegs (currentlyEnabled extension.Ext_Zicsr) (fun _ => True) := by
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.pure trivial

theorem preservesRegs_currentlyEnabled_S :
    PreservesRegs (currentlyEnabled extension.Ext_S) (fun _ => True) := by
  rw [currentlyEnabled.eq_def]
  refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
  refine PreservesRegs.bind (PreservesRegs.readReg _) ?_
  intro _ _
  exact PreservesRegs.andM (PreservesRegs.pure trivial) preservesRegs_currentlyEnabled_Zicsr

theorem preservesRegs_currentlyEnabled_Y :
    PreservesRegs (currentlyEnabled extension.Ext_Y) (fun _ => True) := by
  rw [currentlyEnabled.eq_def]
  refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
  exact PreservesRegs.bind (PreservesRegs.readReg _) (fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_feature_enabled_for_priv (p : Privilege) (m s : BitVec 1) :
    PreservesRegs (feature_enabled_for_priv p m s) (fun _ => True) := by
  cases p with
  | Machine => exact PreservesRegs.pure trivial
  | Supervisor => exact PreservesRegs.pure trivial
  | User =>
    unfold feature_enabled_for_priv
    refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
    exact PreservesRegs.bind preservesRegs_currentlyEnabled_S (fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_cheri_registers_enabled :
    PreservesRegs (cheri_registers_enabled ()) (fun _ => True) := by
  unfold cheri_registers_enabled
  refine PreservesRegs.bind (PreservesRegs.readReg _) ?_
  intro dbg _
  cases dbg
  · refine PreservesRegs.andM preservesRegs_currentlyEnabled_Y ?_
    refine PreservesRegs.bind preservesRegs_cur_privilege ?_
    intro p _
    refine PreservesRegs.bind (PreservesRegs.readReg _) ?_
    intro me _
    refine PreservesRegs.bind (PreservesRegs.readReg _) ?_
    intro se _
    exact preservesRegs_feature_enabled_for_priv p _ _
  · exact PreservesRegs.pure trivial

theorem preservesRegs_effective_cheri_mode :
    PreservesRegs (effective_cheri_mode ()) (fun _ => True) := by
  unfold effective_cheri_mode
  refine PreservesRegs.bind preservesRegs_cheri_registers_enabled ?_
  intro en _
  cases en
  · exact PreservesRegs.pure trivial
  · refine PreservesRegs.bind (PreservesRegs.readReg _) ?_
    intro pcc _
    exact preservesRegs_getCapMode pcc

/-! ### 2. General-Purpose Register Accessors (`rX_full`, `wX_full`, `rY`, `wY`, `rX`, `wX`) -/

theorem capWellFormed_zero_reg : capWellFormed zero_reg :=
  capWellFormed_null_cap

theorem auth_zero_reg (Auth : AuthoritySet) : Auth.holds zero_reg :=
  Auth.untagged zero_reg rfl

theorem auth_regval_into_reg (Auth : AuthoritySet) (v : BitVec 64) :
    Auth.holds (regval_into_reg v) :=
  Auth.untagged (regval_into_reg v) rfl

/-- Reading any GPR via `rX_full` preserves `StateWellFormed` and returns a well-formed cap. -/
theorem rX_full_wf (r : regno) :
    PreservesWF (rX_full r) capWellFormed := by
  cases r with
  | Regno n =>
    unfold rX_full
    dsimp only
    split
    · exact PreservesInv.pure capWellFormed_zero_reg
    all_goals exact PreservesWF.readReg _

/-- Reading any GPR via `rX_full` under `UnprivInv Auth s0` returns a capability in `Auth.holds`. -/
theorem rX_full_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) :
    PreservesInv (UnprivInv Auth s0) (rX_full r) Auth.holds := by
  cases r with
  | Regno n =>
    unfold rX_full
    dsimp only
    split
    · exact PreservesInv.pure (auth_zero_reg Auth)
    all_goals exact PreservesInv.readReg_unpriv Auth s0 _

theorem rY_wf (r : regno) : PreservesWF (rY r) capWellFormed := rX_full_wf r
theorem rY_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) :
    PreservesInv (UnprivInv Auth s0) (rY r) Auth.holds :=
  rX_full_unpriv Auth s0 r

theorem rY_bits_wf (r : regidx) : PreservesWF (rY_bits r) capWellFormed := by
  cases r; exact rY_wf _

theorem rY_bits_unpriv (Auth : AuthoritySet) (s0 : State) (r : regidx) :
    PreservesInv (UnprivInv Auth s0) (rY_bits r) Auth.holds := by
  cases r; exact rY_unpriv Auth s0 _

theorem preservesRegs_rX_full (r : regno) :
    PreservesRegs (rX_full r) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold rX_full
    dsimp only
    split
    · exact PreservesRegs.pure trivial
    all_goals exact PreservesRegs.readReg _

theorem preservesRegs_rX (r : regno) : PreservesRegs (rX r) (fun _ => True) := by
  unfold rX
  exact PreservesRegs.bind (preservesRegs_rX_full r) (fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_rX_bits (r : regidx) : PreservesRegs (rX_bits r) (fun _ => True) := by
  cases r; exact preservesRegs_rX _

/-- Writing a well-formed capability to a GPR via `wX_full` preserves `StateWellFormed`. -/
theorem wX_full_wf (r : regno) {v : Capability} (hv : capWellFormed v) :
    PreservesWF (wX_full r v) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold wX_full
    dsimp only
    split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply PreservesWF.writeReg; exact hv)

/-- Writing a capability in `Auth.holds` to a GPR via `wX_full` preserves
    `UnprivInv Auth s0` (both authority monotonicity AND privileged CSR isolation). -/
theorem wX_full_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno)
    {v : Capability} (hv : Auth.holds v) :
    PreservesInv (UnprivInv Auth s0) (wX_full r v) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold wX_full
    dsimp only
    split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply PreservesInv.writeReg_unpriv Auth s0 _ (by decide); exact hv)

theorem wY_wf (r : regno) {v : Capability} (hv : capWellFormed v) :
    PreservesWF (wY r v) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold wY
    dsimp only
    refine PreservesInv.bind (wX_full_wf (regno.Regno n) hv) ?_
    intro _ _
    split
    · exact (preservesRegs_xreg_write_callback _ _).toPreservesInv regOnly_stateWellFormed
    · exact PreservesInv.pure trivial

theorem wY_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno)
    {v : Capability} (hv : Auth.holds v) :
    PreservesInv (UnprivInv Auth s0) (wY r v) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold wY
    dsimp only
    refine PreservesInv.bind (wX_full_unpriv Auth s0 (regno.Regno n) hv) ?_
    intro _ _
    split
    · exact (preservesRegs_xreg_write_callback _ _).toPreservesInv (regOnly_unprivInv Auth s0)
    · exact PreservesInv.pure trivial

theorem wY_bits_wf (r : regidx) {v : Capability} (hv : capWellFormed v) :
    PreservesWF (wY_bits r v) (fun _ => True) := by
  cases r; exact wY_wf _ hv

theorem wY_bits_unpriv (Auth : AuthoritySet) (s0 : State) (r : regidx)
    {v : Capability} (hv : Auth.holds v) :
    PreservesInv (UnprivInv Auth s0) (wY_bits r v) (fun _ => True) := by
  cases r; exact wY_unpriv Auth s0 _ hv

theorem wX_wf (r : regno) (v : BitVec 64) :
    PreservesWF (wX r v) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold wX
    dsimp only
    refine PreservesInv.bind (wX_full_wf (regno.Regno n) (capWellFormed_regval_into_reg v)) ?_
    intro _ _
    split
    · exact (preservesRegs_xreg_write_callback _ _).toPreservesInv regOnly_stateWellFormed
    · exact PreservesInv.pure trivial

theorem wX_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) (v : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (wX r v) (fun _ => True) := by
  cases r with
  | Regno n =>
    unfold wX
    dsimp only
    refine PreservesInv.bind (wX_full_unpriv Auth s0 (regno.Regno n) (auth_regval_into_reg Auth v)) ?_
    intro _ _
    split
    · exact (preservesRegs_xreg_write_callback _ _).toPreservesInv (regOnly_unprivInv Auth s0)
    · exact PreservesInv.pure trivial

theorem wX_bits_wf (r : regidx) (v : BitVec 64) :
    PreservesWF (wX_bits r v) (fun _ => True) := by
  cases r; exact wX_wf _ v

theorem wX_bits_unpriv (Auth : AuthoritySet) (s0 : State) (r : regidx) (v : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (wX_bits r v) (fun _ => True) := by
  cases r; exact wX_unpriv Auth s0 _ v

/-! ### 3. Program Counter & PCC Accessors (`set_next_pc`, `set_next_pcc`, `tick_pc`, `force_pc`) -/

theorem set_next_pc_wf (pc : BitVec 64) :
    PreservesWF (set_next_pc pc) (fun _ => True) := by
  unfold set_next_pc
  dsimp only
  exact PreservesWF.writeReg Register.nextPC _ trivial

theorem set_next_pc_unpriv (Auth : AuthoritySet) (s0 : State) (pc : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (set_next_pc pc) (fun _ => True) := by
  unfold set_next_pc
  dsimp only
  exact PreservesInv.writeReg_unpriv Auth s0 Register.nextPC (by decide) _ trivial

theorem set_next_pcc_wf {pcc : Capability} (hpcc : capWellFormed pcc) :
    PreservesWF (set_next_pcc pcc) (fun _ => True) := by
  unfold set_next_pcc
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap pcc).toPreservesInv regOnly_stateWellFormed) ?_
  intro c' heq
  rw [heq]
  exact PreservesWF.writeReg Register.nextPCC pcc hpcc

theorem set_next_pcc_unpriv (Auth : AuthoritySet) (s0 : State)
    {pcc : Capability} (hpcc : Auth.holds pcc) :
    PreservesInv (UnprivInv Auth s0) (set_next_pcc pcc) (fun _ => True) := by
  unfold set_next_pcc
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap pcc).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro c' heq
  rw [heq]
  exact PreservesInv.writeReg_unpriv Auth s0 Register.nextPCC (by decide) pcc hpcc

theorem tick_pc_wf : PreservesWF (tick_pc ()) (fun _ => True) := by
  unfold tick_pc
  refine PreservesInv.bind (PreservesWF.readReg Register.nextPCC) ?_
  intro npcc _
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.nextPC).toPreservesInv regOnly_stateWellFormed) ?_
  intro npc _
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked npcc npc false).toPreservesInv regOnly_stateWellFormed) ?_
  intro newPcc ⟨hwf, _⟩
  refine PreservesInv.bind (PreservesWF.writeReg Register.PCC newPcc hwf) ?_
  intro _ _
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.nextPC).toPreservesInv regOnly_stateWellFormed) ?_
  intro npc2 _
  refine PreservesInv.bind (PreservesWF.writeReg Register.PC npc2 trivial) ?_
  intro _ _
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.PC).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  exact PreservesInv.pure trivial

theorem tick_pc_unpriv (Auth : AuthoritySet) (s0 : State) :
    PreservesInv (UnprivInv Auth s0) (tick_pc ()) (fun _ => True) := by
  unfold tick_pc
  refine PreservesInv.bind (PreservesInv.readReg_unpriv Auth s0 Register.nextPCC) ?_
  intro npcc hnpcc
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.nextPC).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro npc _
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked npcc npc false).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro newPcc ⟨_, hle⟩
  refine PreservesInv.bind
    (PreservesInv.writeReg_unpriv Auth s0 Register.PCC (by decide) newPcc
      (Auth.downward newPcc npcc hnpcc hle)) ?_
  intro _ _
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.nextPC).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro npc2 _
  refine PreservesInv.bind
    (PreservesInv.writeReg_unpriv Auth s0 Register.PC (by decide) npc2 trivial) ?_
  intro _ _
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.PC).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  exact PreservesInv.pure trivial

theorem force_pc_wf (pc : BitVec 64) : PreservesWF (force_pc pc) (fun _ => True) := by
  unfold force_pc
  dsimp only
  refine PreservesInv.bind (PreservesWF.writeReg Register.PC _ trivial) ?_
  intro _ _
  refine PreservesInv.bind (PreservesWF.readReg Register.PCC) ?_
  intro pcc _
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked pcc _ false).toPreservesInv regOnly_stateWellFormed) ?_
  intro newPcc ⟨hwf, _⟩
  exact PreservesWF.writeReg Register.PCC newPcc hwf

theorem force_pc_unpriv (Auth : AuthoritySet) (s0 : State) (pc : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (force_pc pc) (fun _ => True) := by
  unfold force_pc
  dsimp only
  refine PreservesInv.bind
    (PreservesInv.writeReg_unpriv Auth s0 Register.PC (by decide) _ trivial) ?_
  intro _ _
  refine PreservesInv.bind (PreservesInv.readReg_unpriv Auth s0 Register.PCC) ?_
  intro pcc hpcc
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked pcc _ false).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro newPcc ⟨_, hle⟩
  exact PreservesInv.writeReg_unpriv Auth s0 Register.PCC (by decide) newPcc
    (Auth.downward newPcc pcc hpcc hle)

/-! ### 4. Memory-Addressing Authority Helper (`get_cheri_mode_cap_addr`) -/

/-- `get_cheri_mode_cap_addr` reads either `rY_bits base_reg` (in CapPtrMode) or `ddc`
    (in IntPtrMode). Under `StateWellFormed`, the authorizing capability is well-formed. -/
theorem get_cheri_mode_cap_addr_wf (base_reg : regidx) (offset : BitVec 64) :
    PreservesWF (get_cheri_mode_cap_addr base_reg offset) (fun res => capWellFormed res.1) := by
  unfold get_cheri_mode_cap_addr
  refine PreservesInv.bind
    (preservesRegs_effective_cheri_mode.toPreservesInv regOnly_stateWellFormed) ?_
  intro mode _
  cases mode with
  | CapPtrMode =>
    refine PreservesInv.bind (rY_bits_wf base_reg) ?_
    intro c1 hc1
    refine PreservesInv.bind (rY_bits_wf base_reg) ?_
    intro _ _
    exact PreservesInv.pure hc1
  | IntPtrMode =>
    refine PreservesInv.bind (PreservesWF.readReg Register.ddc) ?_
    intro ddcVal hddc
    refine PreservesInv.bind
      ((preservesRegs_rX_bits base_reg).toPreservesInv regOnly_stateWellFormed) ?_
    intro _ _
    exact PreservesInv.pure hddc

/-- Under `UnprivInv Auth s0`, `get_cheri_mode_cap_addr` returns an authorizing capability
    in `Auth.holds` (since both GPRs and `ddc` are unprivileged registers). -/
theorem get_cheri_mode_cap_addr_unpriv (Auth : AuthoritySet) (s0 : State)
    (base_reg : regidx) (offset : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (get_cheri_mode_cap_addr base_reg offset)
      (fun res => Auth.holds res.1) := by
  unfold get_cheri_mode_cap_addr
  refine PreservesInv.bind
    (preservesRegs_effective_cheri_mode.toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro mode _
  cases mode with
  | CapPtrMode =>
    refine PreservesInv.bind (rY_bits_unpriv Auth s0 base_reg) ?_
    intro c1 hc1
    refine PreservesInv.bind (rY_bits_unpriv Auth s0 base_reg) ?_
    intro _ _
    exact PreservesInv.pure hc1
  | IntPtrMode =>
    refine PreservesInv.bind (PreservesInv.readReg_unpriv Auth s0 Register.ddc) ?_
    intro ddcVal hddc
    refine PreservesInv.bind
      ((preservesRegs_rX_bits base_reg).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro _ _
    exact PreservesInv.pure hddc

/-! ### 5. CHERI CSR Legalizers -/

/-- `legalize_epc_y` uses `setCapAddrChecked`, so it always produces a well-formed capability
    bounded by the input capability. -/
theorem preservesRegs_legalize_epc_y (v : Capability) :
    PreservesRegs (legalize_epc_y v) (fun c' => capWellFormed c' ∧ capLeq c' v) := by
  unfold legalize_epc_y
  exact preservesRegs_setCapAddrChecked v _ true

end CheriProofs
