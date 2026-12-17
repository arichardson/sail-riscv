/-
  CheriProofs.StateTransitions
  ============================
  Register-file, PC/PCC, and privilege helpers unified under `UnprivCapInv`
  (with `.wf` for `StateWellFormed` and `.unpriv Auth s0` for `UnprivInv Auth s0`).
-/

import CheriProofs.CapOps

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Read-Only Queries & Callbacks (`PreservesRegs`) -/

theorem preservesRegs_reg_name_forwards (reg : regidx) : PreservesRegs (reg_name_forwards reg) := by
  cases reg; unfold reg_name_forwards; dsimp only
  split
  · exact PreservesRegs.pure trivial
  · split
    · exact PreservesRegs.pure trivial
    · intro s a s' hrun; simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert,
        PreSail.sail_assert, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

theorem preservesRegs_xreg_write_callback (reg : regidx) (value : BitVec 64) :
    PreservesRegs (xreg_write_callback reg value) :=
  PreservesRegs.bind (preservesRegs_reg_name_forwards reg) fun _ _ => PreservesRegs.pure trivial

theorem preservesRegs_cur_privilege : PreservesRegs (cur_privilege ()) :=
  PreservesRegs.bind (PreservesRegs.readReg _) fun dbg _ => by
    cases dbg; exact PreservesRegs.readReg _; exact PreservesRegs.pure trivial

theorem preservesRegs_currentlyEnabled_Zicsr : PreservesRegs (currentlyEnabled extension.Ext_Zicsr) := by
  rw [currentlyEnabled.eq_def]; exact PreservesRegs.pure trivial

theorem preservesRegs_currentlyEnabled_S : PreservesRegs (currentlyEnabled extension.Ext_S) := by
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ =>
      PreservesRegs.andM (PreservesRegs.pure trivial) preservesRegs_currentlyEnabled_Zicsr)

theorem preservesRegs_currentlyEnabled_Y : PreservesRegs (currentlyEnabled extension.Ext_Y) := by
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_currentlyEnabled_C : PreservesRegs (currentlyEnabled extension.Ext_C) := by
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_currentlyEnabled_Zca : PreservesRegs (currentlyEnabled extension.Ext_Zca) := by
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind preservesRegs_currentlyEnabled_C fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_currentlyEnabled_Sscofpmf : PreservesRegs (currentlyEnabled extension.Ext_Sscofpmf) := by
  have hzihpm : PreservesRegs (currentlyEnabled extension.Ext_Zihpm) := by
    rw [currentlyEnabled.eq_def]
    exact PreservesRegs.andM (PreservesRegs.pure trivial) preservesRegs_currentlyEnabled_Zicsr
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial) hzihpm

theorem preservesRegs_feature_enabled_for_priv (p : Privilege) (m s : BitVec 1) :
    PreservesRegs (feature_enabled_for_priv p m s) := by
  cases p with
  | Machine | Supervisor => exact PreservesRegs.pure trivial
  | User =>
    unfold feature_enabled_for_priv
    exact PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind preservesRegs_currentlyEnabled_S fun _ _ => PreservesRegs.pure trivial)

theorem preservesRegs_cheri_registers_enabled : PreservesRegs (cheri_registers_enabled ()) :=
  PreservesRegs.bind (PreservesRegs.readReg _) fun dbg _ => by
    cases dbg
    · exact PreservesRegs.andM preservesRegs_currentlyEnabled_Y
        (PreservesRegs.bind preservesRegs_cur_privilege fun p _ =>
          PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ =>
            PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ =>
              preservesRegs_feature_enabled_for_priv p _ _)
    · exact PreservesRegs.pure trivial

theorem preservesRegs_effective_cheri_mode : PreservesRegs (effective_cheri_mode ()) :=
  PreservesRegs.bind preservesRegs_cheri_registers_enabled fun en _ => by
    cases en
    · exact PreservesRegs.pure trivial
    · exact PreservesRegs.bind (PreservesRegs.readReg _) fun pcc _ => (pureSail_getCapMode pcc).toPreservesRegs

theorem preservesRegs_rX_full (r : regno) : PreservesRegs (rX_full r) := by
  cases r; unfold rX_full; dsimp only; split
  · exact PreservesRegs.pure trivial
  all_goals exact PreservesRegs.readReg _

theorem preservesRegs_rX_bits (r : regidx) : PreservesRegs (rX_bits r) := by
  cases r; exact PreservesRegs.bind (preservesRegs_rX_full _) fun _ _ => PreservesRegs.pure trivial

/-! ### 2. Unified Unprivileged Invariant Interface (`UnprivCapInv`) -/

/-- Bundled interface shared by `StateWellFormed` (`UnprivCapInv.wf`) and
    `UnprivInv Auth s0` (`UnprivCapInv.unpriv Auth s0`). -/
structure UnprivCapInv where
  inv : State → Prop
  cap : Capability → Prop
  regOnly : RegOnlyInv inv
  untagged : ∀ c, c.tag = false → cap c
  downwardOf : ∀ c1 c2, cap c2 → CapMonotone c2 c1 → cap c1
  rX_full : ∀ r, PreservesInv inv (LeanRV64D.Functions.rX_full r) cap
  wX_full : ∀ r {v}, cap v → PreservesInv inv (LeanRV64D.Functions.wX_full r v)
  readPCC : PreservesInv inv (LeanRV64D.readReg Register.PCC) cap
  readNextPCC : PreservesInv inv (LeanRV64D.readReg Register.nextPCC) cap
  readDDC : PreservesInv inv (LeanRV64D.readReg Register.ddc) cap
  writePC : ∀ v, PreservesInv inv (LeanRV64D.writeReg Register.PC v)
  writeNextPC : ∀ v, PreservesInv inv (LeanRV64D.writeReg Register.nextPC v)
  writePCC : ∀ {v}, cap v → PreservesInv inv (LeanRV64D.writeReg Register.PCC v)
  writeNextPCC : ∀ {v}, cap v → PreservesInv inv (LeanRV64D.writeReg Register.nextPCC v)

private theorem rX_full_wf (r : regno) : PreservesWF (rX_full r) capWellFormed := by
  cases r; unfold rX_full; dsimp only; split
  · exact PreservesInv.pure capWellFormed_null_cap
  all_goals exact PreservesWF.readReg _

private theorem rX_full_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) :
    PreservesInv (UnprivInv Auth s0) (rX_full r) Auth.holds := by
  cases r; unfold rX_full; dsimp only; split
  · exact PreservesInv.pure (Auth.untagged zero_reg rfl)
  all_goals exact PreservesInv.readReg_unpriv Auth s0 _

private theorem wX_full_wf (r : regno) {v : Capability} (hv : capWellFormed v) :
    PreservesWF (wX_full r v) := by
  cases r; unfold wX_full; dsimp only; split
  · exact PreservesInv.pure trivial
  all_goals exact (by apply PreservesWF.writeReg; exact hv)

private theorem wX_full_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno)
    {v : Capability} (hv : Auth.holds v) : PreservesInv (UnprivInv Auth s0) (wX_full r v) := by
  cases r; unfold wX_full; dsimp only; split
  · exact PreservesInv.pure trivial
  all_goals exact (by apply PreservesInv.writeReg_unpriv Auth s0 _ (by decide); exact hv)

namespace UnprivCapInv

def wf : UnprivCapInv where
  inv := StateWellFormed
  cap := capWellFormed
  regOnly := regOnly_stateWellFormed
  untagged _ := capWellFormed_of_tag_false
  downwardOf _ _ hc2 hm := hm.1 hc2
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
  downwardOf c1 c2 hc2 hm :=
    Auth.downward c1 c2 hc2 (hm.2 (Auth.wellFormed c2 hc2) (Auth.hasBounds c2 hc2))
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
    (h : PreservesRegs m P) : PreservesInv U.inv m P := h.toPreservesInv U.regOnly

theorem liftPure (U : UnprivCapInv) {α : Type} {m : SailM α} {P : α → Prop}
    (h : PureSail m P) : PreservesInv U.inv m P := h.toPreservesInv U.regOnly

theorem downward (U : UnprivCapInv) {c1 c2 : Capability} (hc2 : U.cap c2)
    (hwf : capWellFormed c1) (hle : capLeq c1 c2) : U.cap c1 :=
  U.downwardOf c1 c2 hc2 ⟨fun _ => hwf, fun _ _ => hle⟩

theorem clearTagIf_cap (U : UnprivCapInv) {c : Capability} (hc : U.cap c) (b : Bool) :
    U.cap (clearTagIf c b) := by
  cases b
  · simpa [clearTagIf, Functions.not] using hc
  · exact U.untagged _ (by simp [clearTagIf, Functions.not])

theorem rY (U : UnprivCapInv) (r : regno) : PreservesInv U.inv (LeanRV64D.Functions.rY r) U.cap := U.rX_full r
theorem rY_bits (U : UnprivCapInv) (r : regidx) : PreservesInv U.inv (LeanRV64D.Functions.rY_bits r) U.cap := by
  cases r; exact U.rY _

theorem wY (U : UnprivCapInv) (r : regno) {v : Capability} (hv : U.cap v) :
    PreservesInv U.inv (LeanRV64D.Functions.wY r v) := by
  cases r with
  | Regno n =>
    unfold LeanRV64D.Functions.wY; dsimp only
    refine PreservesInv.bind (U.wX_full (regno.Regno n) hv) fun _ _ => ?_
    split
    · exact U.lift (preservesRegs_xreg_write_callback _ _)
    · exact PreservesInv.pure trivial

theorem wY_bits (U : UnprivCapInv) (r : regidx) {v : Capability} (hv : U.cap v) :
    PreservesInv U.inv (LeanRV64D.Functions.wY_bits r v) := by
  cases r; exact U.wY _ hv

theorem wX_bits (U : UnprivCapInv) (r : regidx) (v : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.wX_bits r v) := by
  cases r with
  | Regidx idx =>
    unfold LeanRV64D.Functions.wX_bits LeanRV64D.Functions.wX; dsimp only
    refine PreservesInv.bind (U.wX_full _ (U.untagged _ rfl)) fun _ _ => ?_
    split
    · exact U.lift (preservesRegs_xreg_write_callback _ _)
    · exact PreservesInv.pure trivial

theorem set_next_pc (U : UnprivCapInv) (pc : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.set_next_pc pc) := U.writeNextPC _

theorem set_next_pcc (U : UnprivCapInv) {pcc : Capability} (hpcc : U.cap pcc) :
    PreservesInv U.inv (LeanRV64D.Functions.set_next_pcc pcc) :=
  PreservesInv.bind (U.liftPure (pureSail_convertInvalidAddrCap pcc)) fun _ heq =>
    heq ▸ U.writeNextPCC hpcc

theorem tick_pc (U : UnprivCapInv) : PreservesInv U.inv (LeanRV64D.Functions.tick_pc ()) :=
  PreservesInv.bind U.readNextPCC fun npcc hnpcc =>
  PreservesInv.bind (U.lift (PreservesRegs.readReg Register.nextPC)) fun npc _ =>
  PreservesInv.bind (U.liftPure (pureSail_setCapAddrChecked_full npcc npc false)) fun _ ⟨hwf, hle, _⟩ =>
  PreservesInv.bind (U.writePCC (U.downward hnpcc hwf hle)) fun _ _ =>
  PreservesInv.bind (U.lift (PreservesRegs.readReg Register.nextPC)) fun npc2 _ =>
  PreservesInv.bind (U.writePC npc2) fun _ _ =>
  PreservesInv.bind (U.lift (PreservesRegs.readReg Register.PC)) fun _ _ =>
  PreservesInv.pure trivial

theorem force_pc (U : UnprivCapInv) (pc : BitVec 64) : PreservesInv U.inv (LeanRV64D.Functions.force_pc pc) :=
  PreservesInv.bind (U.writePC _) fun _ _ =>
  PreservesInv.bind U.readPCC fun pcc hpcc =>
  PreservesInv.bind (U.liftPure (pureSail_setCapAddrChecked_full pcc _ false)) fun _ ⟨hwf, hle, _⟩ =>
  U.writePCC (U.downward hpcc hwf hle)

theorem get_cheri_mode_cap_addr (U : UnprivCapInv) (base_reg : regidx) (offset : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.get_cheri_mode_cap_addr base_reg offset) (fun res => U.cap res.1) :=
  PreservesInv.bind (U.lift preservesRegs_effective_cheri_mode) fun mode _ => by
    cases mode with
    | CapPtrMode =>
      exact PreservesInv.bind (U.rY_bits base_reg) fun _ hc1 =>
        PreservesInv.bind (U.rY_bits base_reg) fun _ _ => PreservesInv.pure hc1
    | IntPtrMode =>
      exact PreservesInv.bind U.readDDC fun _ hddc =>
        PreservesInv.bind (U.lift (preservesRegs_rX_bits base_reg)) fun _ _ => PreservesInv.pure hddc

end UnprivCapInv

/-! ### 3. Read-After-Write Register Law (`wY_bits_read_eq`) & Corollaries -/

theorem writeReg_readReg_eq (r : Register) (c : RegisterType r) {s s' s'' : State} {v : RegisterType r}
    (hw : (LeanRV64D.writeReg r c).run s = EStateM.Result.ok () s')
    (hr : (LeanRV64D.readReg r).run s' = EStateM.Result.ok v s'') : v = c := by
  have hget := (readReg_ok_elim hr).1
  rw [writeReg_ok_elim hw] at hget
  simpa [Std.ExtDHashMap.get?_insert] using hget.symm

/-- Reading register `rd` immediately after `wY_bits rd c` returns either `null_cap` (when `rd = x0`)
    or `c` (when `rd = x1..x31`). -/
theorem wY_bits_read_eq (rd : regidx) (c : Capability) {s s' s'' : State} {v : Capability}
    (hw : (wY_bits rd c).run s = EStateM.Result.ok () s')
    (hr : (rY_bits rd).run s' = EStateM.Result.ok v s'') : v = null_cap ∨ v = c := by
  cases rd with
  | Regidx idx =>
    unfold wY_bits wY wX_full at hw; unfold rY_bits rY rX_full at hr; dsimp only at hw hr
    sail_step hw => _, s1, hwr
    have hregs : s'.regs = s1.regs := by
      split at hw
      · exact (preservesRegs_xreg_write_callback _ _ s1 () s' hw).1
      · exact congrArg SequentialState.regs (pure_ok_iff.mp hw).2.symm
    have hlt : idx.toNat < 32 := idx.isLt
    generalize h : idx.toNat = n at hlt
    have h1 : (BitVec.toNatInt idx).toNat = n := by simpa [BitVec.toNatInt] using h
    rw [h1] at hwr hr
    match n with
    | 0 => exact Or.inl (pure_ok_iff.mp hr).1.symm
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
      have hget := (readReg_ok_elim hr).1
      rw [hregs, writeReg_ok_elim hwr] at hget
      exact Or.inr (by simpa [Std.ExtDHashMap.get?_insert] using hget.symm)
    | n + 32 => omega

theorem rY_bits_unpriv (Auth : AuthoritySet) (s0 : State) (r : regidx) :
    PreservesInv (UnprivInv Auth s0) (rY_bits r) Auth.holds := (UnprivCapInv.unpriv Auth s0).rY_bits r

theorem wY_bits_unpriv (Auth : AuthoritySet) (s0 : State) (r : regidx) {v : Capability} (hv : Auth.holds v) :
    PreservesInv (UnprivInv Auth s0) (wY_bits r v) := (UnprivCapInv.unpriv Auth s0).wY_bits r hv

theorem set_next_pc_unpriv (Auth : AuthoritySet) (s0 : State) (pc : BitVec 64) :
    PreservesInv (UnprivInv Auth s0) (set_next_pc pc) := (UnprivCapInv.unpriv Auth s0).set_next_pc pc

end CheriProofs
