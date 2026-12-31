/-
  CheriProofs.Core.StateTransitions
  ============================
  Register-file, PC/PCC, and privilege helpers unified under `UnprivCapInv`
  (with `.wf` for `StateWellFormed` and `.unpriv Auth s0` for `UnprivInv Auth s0`).
-/

import CheriProofs.Core.CapOps

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Read-Only Queries & Callbacks (`StateEq` & `PreservesRegs`) -/

theorem stateEq_reg_name_forwards (reg : regidx) : StateEq (reg_name_forwards reg) := by
  cases reg; unfold reg_name_forwards; dsimp only
  split
  · exact StateEq.pure _
  · split
    · exact StateEq.pure _
    · intro s a s' hrun; simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert,
        PreSail.sail_assert, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

theorem stateEq_xreg_write_callback (reg : regidx) (value : BitVec 64) :
    StateEq (xreg_write_callback reg value) :=
  StateEq.bind (stateEq_reg_name_forwards reg) fun _ => StateEq.pure _

theorem preservesRegs_xreg_write_callback (reg : regidx) (value : BitVec 64) :
    PreservesRegs (xreg_write_callback reg value) :=
  (stateEq_xreg_write_callback reg value).toPreservesRegs

theorem stateEq_cur_privilege : StateEq (cur_privilege ()) :=
  StateEq.bind (StateEq.readReg _) fun dbg => by
    cases dbg; exact StateEq.readReg _; exact StateEq.pure _

private theorem stateEq_currentlyEnabled_aux :
    ∀ n : Nat,
      (∀ ext : extension, (currentlyEnabled_measure ext).toNat ≤ n → StateEq (currentlyEnabled ext)) ∧
      (3 ≤ n → StateEq (virtual_memory_supported ()))
  | 0 => by
    refine ⟨fun ext h => ?_, fun h => by omega⟩
    cases ext <;>
      first
      | (rw [currentlyEnabled.eq_def]; exact StateEq.pure _)
      | (rw [currentlyEnabled.eq_def]; exact StateEq.andM (StateEq.pure _)
          (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _))
      | (rw [currentlyEnabled.eq_def]; exact StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)
      | (exfalso; revert h; decide)
  | n + 1 => by
    obtain ⟨ih_ext, ih_vm⟩ := stateEq_currentlyEnabled_aux n
    have hZicsr : StateEq (currentlyEnabled .Ext_Zicsr) := by
      rw [currentlyEnabled.eq_def]; exact StateEq.pure _
    have hvm : 3 ≤ n + 1 → StateEq (virtual_memory_supported ()) := fun hn => by
      rw [virtual_memory_supported.eq_def]
      exact StateEq.orM (ih_ext .Ext_Sv32 (by simp [currentlyEnabled_measure]; omega))
        (StateEq.orM (ih_ext .Ext_Sv39 (by simp [currentlyEnabled_measure]; omega))
          (StateEq.orM (ih_ext .Ext_Sv48 (by simp [currentlyEnabled_measure]; omega))
            (ih_ext .Ext_Sv57 (by simp [currentlyEnabled_measure]; omega))))
    refine ⟨fun ext h => ?_, hvm⟩
    by_cases hle : (currentlyEnabled_measure ext).toNat ≤ n
    · exact ih_ext ext hle
    · cases ext <;>
        (simp only [currentlyEnabled_measure, Int.reduceToNat] at h hle;
         first
         | (exfalso; omega)
         | (rw [currentlyEnabled.eq_def];
            repeat
              first
              | exact StateEq.pure _
              | exact StateEq.readReg _
              | exact hZicsr
              | exact ih_ext _ (by simp [currentlyEnabled_measure]; omega)
              | exact ih_vm (by omega)
              | apply StateEq.andM
              | apply StateEq.orM
              | (apply StateEq.bind;
                 first | exact StateEq.readReg _ | exact ih_ext _ (by simp [currentlyEnabled_measure]; omega);
                 intro _)))

/-- Every `currentlyEnabled ext` query across all RISC-V extensions is read-only (`StateEq`). -/
theorem stateEq_currentlyEnabled (ext : extension) : StateEq (currentlyEnabled ext) :=
  (stateEq_currentlyEnabled_aux (currentlyEnabled_measure ext).toNat).1 ext (Nat.le_refl _)

theorem stateEq_virtual_memory_supported : StateEq (virtual_memory_supported ()) :=
  (stateEq_currentlyEnabled_aux 3).2 (Nat.le_refl 3)

theorem stateEq_feature_enabled_for_priv (p : Privilege) (m s : BitVec 1) :
    StateEq (feature_enabled_for_priv p m s) := by
  cases p with
  | Machine | Supervisor => exact StateEq.pure _
  | User =>
    unfold feature_enabled_for_priv
    exact StateEq.andM (StateEq.pure _)
      (StateEq.bind (stateEq_currentlyEnabled .Ext_S) fun _ => StateEq.pure _)

theorem stateEq_cheri_registers_enabled : StateEq (cheri_registers_enabled ()) :=
  StateEq.bind (StateEq.readReg _) fun dbg => by
    cases dbg
    · exact StateEq.andM (stateEq_currentlyEnabled .Ext_Y)
        (StateEq.bind stateEq_cur_privilege fun p =>
          StateEq.bind (StateEq.readReg _) fun _ =>
            StateEq.bind (StateEq.readReg _) fun _ =>
              stateEq_feature_enabled_for_priv p _ _)
    · exact StateEq.pure _

theorem stateEq_effective_cheri_mode : StateEq (effective_cheri_mode ()) :=
  StateEq.bind stateEq_cheri_registers_enabled fun en => by
    cases en
    · exact StateEq.pure _
    · exact StateEq.bind (StateEq.readReg _) fun pcc => (pureSail_getCapMode pcc).toStateEq

theorem stateEq_rX_full (r : regno) : StateEq (rX_full r) := by
  cases r; unfold rX_full; dsimp only; split
  · exact StateEq.pure _
  all_goals exact StateEq.readReg _

theorem stateEq_rX_bits (r : regidx) : StateEq (rX_bits r) := by
  cases r; exact StateEq.bind (stateEq_rX_full _) fun _ => StateEq.pure _

theorem stateEq_rY_bits (r : regidx) : StateEq (rY_bits r) := by
  cases r; exact stateEq_rX_full _

theorem stateEq_get_cheri_mode_cap_addr (base_reg : regidx) (offset : BitVec 64) :
    StateEq (get_cheri_mode_cap_addr base_reg offset) :=
  StateEq.bind stateEq_effective_cheri_mode fun mode => by
    cases mode with
    | CapPtrMode =>
      exact StateEq.bind (stateEq_rY_bits base_reg) fun _ =>
        StateEq.bind (stateEq_rY_bits base_reg) fun _ => StateEq.pure _
    | IntPtrMode =>
      exact StateEq.bind (StateEq.readReg _) fun _ =>
        StateEq.bind (stateEq_rX_bits base_reg) fun _ => StateEq.pure _

theorem preservesRegs_currentlyEnabled (ext : extension) : PreservesRegs (currentlyEnabled ext) :=
  (stateEq_currentlyEnabled ext).toPreservesRegs

theorem preservesRegs_rX_bits (r : regidx) : PreservesRegs (rX_bits r) :=
  (stateEq_rX_bits r).toPreservesRegs

theorem preservesRegs_rY_bits (r : regidx) : PreservesRegs (rY_bits r) :=
  (stateEq_rY_bits r).toPreservesRegs

/-! ### 2. Unified Unprivileged Invariant Interface (`UnprivCapInv`) -/

/-- Bundled interface shared by `StateWellFormed` (`UnprivCapInv.wf`),
    `UnprivInv Auth s0` (`UnprivCapInv.unpriv Auth s0`), and closed-loop
    `FullWellFormed` / `FullUnprivInv` invariants.
    `pccCap` allows `UnprivInv` to carry `PccNotSealed` on `PCC` (preserved by
    `tick_pc`/`force_pc` and required by `YMODESW`/`AUIPC_capmode`) without
    imposing any sealing constraint on `StateWellFormed`. -/
structure UnprivCapInv where
  inv : State → Prop
  cap : Capability → Prop
  pccCap : Capability → Prop
  pccToCap : ∀ {c}, pccCap c → cap c
  untagged : ∀ c, c.tag = false → CapCanonical c → cap c
  downwardOf : ∀ derived source, cap source → StrictCapDerivedFrom derived source → cap derived
  downwardOfCanon : ∀ derived source, cap source →
    (capWellFormed source → capWellFormed derived) →
    (CapCanonical source → CapCanonical derived) →
    (capWellFormed source → CapCanonical source →
      (source.tag = true → ∃ b t, capBounds source = some (b, t)) → capLeqStrict derived source) →
    cap derived
  downwardPair : ∀ c_out c_auth c_can, cap c_auth → cap c_can →
    capWellFormed c_out → (CapCanonical c_can → CapCanonical c_out) → capLeqStrict c_out c_auth → cap c_out
  downwardPcc : ∀ derived pcc, pccCap pcc →
    (capWellFormed pcc → capWellFormed derived) →
    (CapCanonical pcc → CapCanonical derived) →
    (capWellFormed pcc → (pcc.tag = true → ∃ b t, capBounds pcc = some (b, t)) →
      PccNotSealed pcc → capLeqStrict derived pcc) →
    cap derived
  rX_full : ∀ r, PreservesInv inv (LeanRV64D.Functions.rX_full r) cap
  wX_full : ∀ r {v}, cap v → PreservesInv inv (LeanRV64D.Functions.wX_full r v)
  readPCC : PreservesInv inv (LeanRV64D.readReg Register.PCC) pccCap
  readNextPCC : PreservesInv inv (LeanRV64D.readReg Register.nextPCC) cap
  readDDC : PreservesInv inv (LeanRV64D.readReg Register.ddc) cap
  writeNextPC : ∀ v, PreservesInv inv (LeanRV64D.writeReg Register.nextPC v)
  writeNextPCC : ∀ {v}, cap v → PreservesInv inv (LeanRV64D.writeReg Register.nextPCC v)

/-- Extra closure needed by `YPERMC` and capability loads/AMOs (`Zylg` clearing `G`
    on a tagged sealed capability). Always holds for `AuthoritySet`, and holds vacuously
    for `StrictAuthoritySet` when `sys_cheri_zylg = false`. -/
def ClosedUnderClearGlobal (U : UnprivCapInv) : Prop :=
  ∀ derived source, U.cap source → CapDerivedFrom derived source → U.cap derived

private theorem rX_full_wf (r : regno) : PreservesWellFormed (rX_full r) capWellFormed := by
  cases r; unfold rX_full; dsimp only; split
  · exact PreservesInv.pure capWellFormed_null_cap
  all_goals exact PreservesWellFormed.readReg _

private theorem rX_full_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno) :
    PreservesInv (UnprivInv Auth s0) (rX_full r) (fun c => Auth.holds c ∧ CapCanonical c) := by
  cases r; unfold rX_full; dsimp only; split
  · exact PreservesInv.pure ⟨Auth.untagged zero_reg rfl, capCanonical_null_cap⟩
  all_goals exact PreservesInv.readReg_unpriv Auth s0 _

private theorem wX_full_wf (r : regno) {v : Capability} (hv : capWellFormed v) :
    PreservesWellFormed (wX_full r v) := by
  cases r; unfold wX_full; dsimp only; split
  · exact PreservesInv.pure trivial
  all_goals exact (by apply PreservesWellFormed.writeReg; exact hv)

private theorem wX_full_unpriv (Auth : AuthoritySet) (s0 : State) (r : regno)
    {v : Capability} (hv : Auth.holds v ∧ CapCanonical v) : PreservesInv (UnprivInv Auth s0) (wX_full r v) := by
  cases r; unfold wX_full; dsimp only; split
  · exact PreservesInv.pure trivial
  all_goals exact (by apply PreservesInv.writeReg_unpriv Auth s0 _ (by decide); exact hv.1; exact hv.2)

namespace UnprivCapInv

def wf : UnprivCapInv where
  inv := StateWellFormed
  cap := capWellFormed
  pccCap := capWellFormed
  pccToCap h := h
  untagged _ h _ := capWellFormed_of_tag_false h
  downwardOf _ _ hc2 hm := hm.preservesWellFormed hc2
  downwardOfCanon _ _ hc2 hwf _ _ := hwf hc2
  downwardPair _ _ _ _ _ hwf _ _ := hwf
  downwardPcc _ _ hpcc hwf _ _ := hwf hpcc
  rX_full := rX_full_wf
  wX_full r {_} hv := wX_full_wf r hv
  readPCC := PreservesWellFormed.readReg Register.PCC
  readNextPCC := PreservesWellFormed.readReg Register.nextPCC
  readDDC := PreservesWellFormed.readReg Register.ddc
  writeNextPC v := PreservesWellFormed.writeReg Register.nextPC v trivial
  writeNextPCC {_} hv := PreservesWellFormed.writeReg Register.nextPCC _ hv

theorem wf_clearG : ClosedUnderClearGlobal UnprivCapInv.wf := fun _ _ hc2 hm => hm.preservesWellFormed hc2

def unpriv (Auth : AuthoritySet) (s0 : State) : UnprivCapInv where
  inv := UnprivInv Auth s0
  cap c := Auth.holds c ∧ CapCanonical c
  pccCap c := (Auth.holds c ∧ PccNotSealed c) ∧ CapCanonical c
  pccToCap h := ⟨h.1.1, h.2⟩
  untagged c h hcan := ⟨Auth.untagged c h, hcan⟩
  downwardOf derived source hsource hm :=
    ⟨Auth.downward derived source hsource.1
      (hm.authorityLeStrict (Auth.wellFormed source hsource.1) (Auth.hasBounds source hsource.1)).toCapLeq,
     hm.preservesCanonical hsource.2⟩
  downwardOfCanon derived source hsource _ hcan hle :=
    ⟨Auth.downward derived source hsource.1
      (hle (Auth.wellFormed source hsource.1) hsource.2 (Auth.hasBounds source hsource.1)).toCapLeq,
     hcan hsource.2⟩
  downwardPair _ _ _ ha hc _ hcan hle := ⟨Auth.downward _ _ ha.1 hle.toCapLeq, hcan hc.2⟩
  downwardPcc derived pcc hpcc _ hcan hle :=
    ⟨Auth.downward derived pcc hpcc.1.1
      (hle (Auth.wellFormed pcc hpcc.1.1) (Auth.hasBounds pcc hpcc.1.1) hpcc.1.2).toCapLeq,
     hcan hpcc.2⟩
  rX_full := rX_full_unpriv Auth s0
  wX_full r {_} hv := wX_full_unpriv Auth s0 r hv
  readPCC := PreservesInv.readReg_unpriv Auth s0 Register.PCC
  readNextPCC := PreservesInv.readReg_unpriv Auth s0 Register.nextPCC
  readDDC := PreservesInv.readReg_unpriv Auth s0 Register.ddc
  writeNextPC v := PreservesInv.writeReg_unpriv Auth s0 Register.nextPC (by decide) v trivial trivial
  writeNextPCC {_} hv := PreservesInv.writeReg_unpriv Auth s0 Register.nextPCC (by decide) _ hv.1 hv.2

theorem unpriv_clearG (Auth : AuthoritySet) (s0 : State) : ClosedUnderClearGlobal (UnprivCapInv.unpriv Auth s0) :=
  fun derived source hsource hm =>
    ⟨Auth.downward derived source hsource.1
      (hm.authorityLe (Auth.wellFormed source hsource.1) (Auth.hasBounds source hsource.1)),
     hm.preservesCanonical hsource.2⟩

theorem liftStateEq (U : UnprivCapInv) {α : Type} {m : SailM α}
    (h : StateEq m) : PreservesInv U.inv m := h.toPreservesInv

theorem liftPure (U : UnprivCapInv) {α : Type} {m : SailM α} {P : α → Prop}
    (h : PureSail m P) : PreservesInv U.inv m P := h.toPreservesInvAny

theorem downward (U : UnprivCapInv) {c1 c2 : Capability} (hc2 : U.cap c2)
    (hwf : capWellFormed c1) (hcan : CapCanonical c2 → CapCanonical c1) (hle : capLeqStrict c1 c2) : U.cap c1 :=
  U.downwardOf c1 c2 hc2 ⟨fun _ => hwf, hcan, fun _ _ => hle⟩

theorem clearTagIf_cap (U : UnprivCapInv) {c : Capability} (hc : U.cap c) (b : Bool) :
    U.cap (clearTagIf c b) := by
  cases b
  · simpa [clearTagIf, Functions.not] using hc
  · exact U.downward hc (capWellFormed_of_tag_false (by simp [clearTagIf, Functions.not])) id
      (capLeqStrict_of_untagged (by simp [clearTagIf, Functions.not]) c)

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
    · exact U.liftStateEq (stateEq_xreg_write_callback _ _)
    · exact PreservesInv.pure trivial

theorem wY_bits (U : UnprivCapInv) (r : regidx) {v : Capability} (hv : U.cap v) :
    PreservesInv U.inv (LeanRV64D.Functions.wY_bits r v) := by
  cases r; exact U.wY _ hv

theorem wX_bits (U : UnprivCapInv) (r : regidx) (v : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.wX_bits r v) := by
  cases r with
  | Regidx idx =>
    unfold LeanRV64D.Functions.wX_bits LeanRV64D.Functions.wX; dsimp only
    refine PreservesInv.bind (U.wX_full _ (U.untagged _ rfl capCanonical_null_cap)) fun _ _ => ?_
    split
    · exact U.liftStateEq (stateEq_xreg_write_callback _ _)
    · exact PreservesInv.pure trivial

theorem set_next_pc (U : UnprivCapInv) (pc : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.set_next_pc pc) := U.writeNextPC _

theorem set_next_pcc (U : UnprivCapInv) {pcc : Capability} (hpcc : U.cap pcc) :
    PreservesInv U.inv (LeanRV64D.Functions.set_next_pcc pcc) :=
  PreservesInv.bind (U.liftPure (pureSail_convertInvalidAddrCap pcc)) fun c' hspec =>
    U.writeNextPCC (U.downwardOfCanon c' pcc hpcc hspec.preservesWellFormed hspec.preservesCanonical
      hspec.authorityLeStrict)

theorem tick_pc (U : UnprivCapInv)
    (hwritePC : ∀ v, PreservesInv U.inv (LeanRV64D.writeReg Register.PC v))
    (hwritePCC : ∀ {v}, U.cap v → PccNotSealed v → PreservesInv U.inv (LeanRV64D.writeReg Register.PCC v)) :
    PreservesInv U.inv (LeanRV64D.Functions.tick_pc ()) :=
  PreservesInv.bind U.readNextPCC fun npcc hnpcc =>
  PreservesInv.bind (U.liftStateEq (StateEq.readReg Register.nextPC)) fun npc _ =>
  PreservesInv.bind (U.liftPure (pureSail_setCapAddrChecked npcc npc false)) fun _ hspec =>
  PreservesInv.bind (hwritePCC (U.downwardOf _ npcc hnpcc
    ⟨hspec.preservesWellFormed, hspec.preservesCanonical, fun hw _ => hspec.authorityLeStrict hw⟩)
    (hspec.unsealedWhenDisallowed rfl)) fun _ _ =>
  PreservesInv.bind (U.liftStateEq (StateEq.readReg Register.nextPC)) fun npc2 _ =>
  PreservesInv.bind (hwritePC npc2) fun _ _ =>
  PreservesInv.bind (U.liftStateEq (StateEq.readReg Register.PC)) fun _ _ =>
  PreservesInv.pure trivial

theorem force_pc (U : UnprivCapInv)
    (hwritePC : ∀ v, PreservesInv U.inv (LeanRV64D.writeReg Register.PC v))
    (hwritePCC : ∀ {v}, U.cap v → PccNotSealed v → PreservesInv U.inv (LeanRV64D.writeReg Register.PCC v))
    (pc : BitVec 64) : PreservesInv U.inv (LeanRV64D.Functions.force_pc pc) :=
  PreservesInv.bind (hwritePC _) fun _ _ =>
  PreservesInv.bind U.readPCC fun pcc hpcc =>
  PreservesInv.bind (U.liftPure (pureSail_setCapAddrChecked pcc _ false)) fun _ hspec =>
  hwritePCC (U.downwardOf _ pcc (U.pccToCap hpcc)
    ⟨hspec.preservesWellFormed, hspec.preservesCanonical, fun hw _ => hspec.authorityLeStrict hw⟩)
    (hspec.unsealedWhenDisallowed rfl)

theorem get_cheri_mode_cap_addr (U : UnprivCapInv) (base_reg : regidx) (offset : BitVec 64) :
    PreservesInv U.inv (LeanRV64D.Functions.get_cheri_mode_cap_addr base_reg offset) (fun res => U.cap res.1) :=
  PreservesInv.bind (U.liftStateEq stateEq_effective_cheri_mode) fun mode _ => by
    cases mode with
    | CapPtrMode =>
      exact PreservesInv.bind (U.rY_bits base_reg) fun _ hc1 =>
        PreservesInv.bind (U.rY_bits base_reg) fun _ _ => PreservesInv.pure hc1
    | IntPtrMode =>
      exact PreservesInv.bind U.readDDC fun _ hddc =>
        PreservesInv.bind (U.liftStateEq (stateEq_rX_bits base_reg)) fun _ _ => PreservesInv.pure hddc

end UnprivCapInv

/-! ### 3. Read-After-Write Register Law (`wY_bits_read_eq`) -/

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

end CheriProofs
