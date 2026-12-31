/-
  CheriProofs.CsrAndTraps
  =======================
  Formal security proofs for CHERI capability CSRs (`mtvec`, `stvec`, `mepc`, `sepc`,
  `mscratch`, `sscratch`, `ddc`, `mtidc`, `stidc`, `utidc`), CSR access/ASR/enable
  checks, and trap-vector transitions, unified under `AllCapInv`.
-/

import CheriProofs.Core.StateTransitions
import LeanRV64D.RiscvInstsZicsr

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Full-State Authority Bound (`AllCapsBoundedBy`) & `AllCapInv` Interface -/

abbrev AllCapRegBounded (Auth : AuthoritySet) : (r : Register) → RegisterType r → Prop :=
  RegCapProp Auth.holds Auth.holds

abbrev AllCapsBoundedBy (Auth : AuthoritySet) : State → Prop :=
  RegPredInv (AllCapRegBounded Auth)

theorem writeReg_allBounded (Auth : AuthoritySet) (r : Register) (v : RegisterType r)
    (hv : AllCapRegBounded Auth r v) : PreservesInv (AllCapsBoundedBy Auth) (writeReg r v) :=
  writeReg_regPred (AllCapRegBounded Auth) r v hv

theorem readReg_allBounded (Auth : AuthoritySet) (r : Register) :
    PreservesInv (AllCapsBoundedBy Auth) (readReg r) (AllCapRegBounded Auth r) :=
  readReg_regPred (AllCapRegBounded Auth) r

inductive YlenReg where
  | mtvec_y | stvec_y | mepc_y | sepc_y | mscratch_y | sscratch_y | ddc | mtidc | stidc | utidc | nextPCC
  deriving DecidableEq

abbrev YlenReg.read : YlenReg → SailM Capability
  | .mtvec_y => readReg .mtvec_y | .stvec_y => readReg .stvec_y
  | .mepc_y => readReg .mepc_y | .sepc_y => readReg .sepc_y
  | .mscratch_y => readReg .mscratch_y | .sscratch_y => readReg .sscratch_y
  | .ddc => readReg .ddc | .mtidc => readReg .mtidc
  | .stidc => readReg .stidc | .utidc => readReg .utidc | .nextPCC => readReg .nextPCC

abbrev YlenReg.write : YlenReg → Capability → SailM Unit
  | .mtvec_y, v => writeReg .mtvec_y v | .stvec_y, v => writeReg .stvec_y v
  | .mepc_y, v => writeReg .mepc_y v | .sepc_y, v => writeReg .sepc_y v
  | .mscratch_y, v => writeReg .mscratch_y v | .sscratch_y, v => writeReg .sscratch_y v
  | .ddc, v => writeReg .ddc v | .mtidc, v => writeReg .mtidc v
  | .stidc, v => writeReg .stidc v | .utidc, v => writeReg .utidc v | .nextPCC, v => writeReg .nextPCC v

abbrev AllCapsBoundedCanon (Auth : AuthoritySet) (s : State) : Prop :=
  AllCapsBoundedBy Auth s ∧ StateCanonical s

/-- Interface bundling a state invariant with read/write preservation across all 10 YLEN capability CSRs. -/
structure AllCapInv where
  inv : State → Prop
  cap : Capability → Prop
  downward : ∀ c1 c2, cap c2 → capWellFormed c1 → (CapCanonical c2 → CapCanonical c1) → capLeqStrict c1 c2 → cap c1
  downwardOf : ∀ c1 c2, cap c2 →
    (capWellFormed c2 → capWellFormed c1) →
    (CapCanonical c2 → CapCanonical c1) →
    (capWellFormed c2 → CapCanonical c2 →
      (c2.tag = true → ∃ b t, capBounds c2 = some (b, t)) → capLeqStrict c1 c2) →
    cap c1
  readY : ∀ r : YlenReg, PreservesInv inv r.read cap
  writeY : ∀ (r : YlenReg) (v : Capability), cap v → PreservesInv inv (r.write v)

def AllCapInv.wf : AllCapInv where
  inv := StateWellFormed
  cap := capWellFormed
  downward _ _ _ hwf _ _ := hwf
  downwardOf _ _ hc2 hwf _ _ := hwf hc2
  readY r := by cases r <;> apply PreservesWellFormed.readReg
  writeY r v hv := by cases r <;> (apply PreservesWellFormed.writeReg; exact hv)

def AllCapInv.bounded (Auth : AuthoritySet) : AllCapInv where
  inv := AllCapsBoundedCanon Auth
  cap c := Auth.holds c ∧ CapCanonical c
  downward c1 c2 hc2 _ hcan hle := ⟨Auth.downward c1 c2 hc2.1 hle.1, hcan hc2.2⟩
  downwardOf c1 c2 hc2 _ hcan hle :=
    ⟨Auth.downward c1 c2 hc2.1 (hle (Auth.wellFormed c2 hc2.1) hc2.2 (Auth.hasBounds c2 hc2.1)).1, hcan hc2.2⟩
  readY r := by
    cases r <;> exact fun s c s' ⟨hb, hc⟩ hrun => by
      obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
      exact ⟨⟨hb, hc⟩, hb _ _ hget, hc _ _ hget⟩
  writeY r v hv := by
    have hwr : ∀ (reg : Register) (val : RegisterType reg),
        AllCapRegBounded Auth reg val → RegCapProp CapCanonical CapCanonical reg val →
        PreservesInv (AllCapsBoundedCanon Auth) (writeReg reg val) :=
      fun reg val hb hc s _ s' ⟨hsb, hsc⟩ hrun =>
        ⟨⟨(writeReg_regPred (AllCapRegBounded Auth) reg val hb s () s' hsb hrun).1,
          (writeReg_regPred (RegCapProp CapCanonical CapCanonical) reg val hc s () s' hsc hrun).1⟩, trivial⟩
    cases r with
    | mtvec_y => exact hwr .mtvec_y v hv.1 hv.2
    | stvec_y => exact hwr .stvec_y v hv.1 hv.2
    | mepc_y => exact hwr .mepc_y v hv.1 hv.2
    | sepc_y => exact hwr .sepc_y v hv.1 hv.2
    | mscratch_y => exact hwr .mscratch_y v hv.1 hv.2
    | sscratch_y => exact hwr .sscratch_y v hv.1 hv.2
    | ddc => exact hwr .ddc v hv.1 hv.2
    | mtidc => exact hwr .mtidc v hv.1 hv.2
    | stidc => exact hwr .stidc v hv.1 hv.2
    | utidc => exact hwr .utidc v hv.1 hv.2
    | nextPCC => exact hwr .nextPCC v hv.1 hv.2

abbrev AllCapRegStrictBounded (strictAuth : StrictAuthoritySet) : (r : Register) → RegisterType r → Prop :=
  RegCapProp strictAuth.holds strictAuth.holds

abbrev AllCapsStrictBoundedBy (strictAuth : StrictAuthoritySet) : State → Prop :=
  RegPredInv (AllCapRegStrictBounded strictAuth)

abbrev AllCapsStrictBoundedCanon (strictAuth : StrictAuthoritySet) (s : State) : Prop :=
  AllCapsStrictBoundedBy strictAuth s ∧ StateCanonical s

def AllCapInv.strict (strictAuth : StrictAuthoritySet) : AllCapInv where
  inv := AllCapsStrictBoundedCanon strictAuth
  cap c := strictAuth.holds c ∧ CapCanonical c
  downward c1 c2 hc2 _ hcan hle := ⟨strictAuth.downward c1 c2 hc2.1 hle, hcan hc2.2⟩
  downwardOf c1 c2 hc2 _ hcan hle :=
    ⟨strictAuth.downward c1 c2 hc2.1 (hle (strictAuth.wellFormed c2 hc2.1) hc2.2 (strictAuth.hasBounds c2 hc2.1)), hcan hc2.2⟩
  readY r := by
    cases r <;> exact fun s c s' ⟨hb, hc⟩ hrun => by
      obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
      exact ⟨⟨hb, hc⟩, hb _ _ hget, hc _ _ hget⟩
  writeY r v hv := by
    have hwr : ∀ (reg : Register) (val : RegisterType reg),
        AllCapRegStrictBounded strictAuth reg val → RegCapProp CapCanonical CapCanonical reg val →
        PreservesInv (AllCapsStrictBoundedCanon strictAuth) (writeReg reg val) :=
      fun reg val hb hc s _ s' ⟨hsb, hsc⟩ hrun =>
        ⟨⟨(writeReg_regPred (AllCapRegStrictBounded strictAuth) reg val hb s () s' hsb hrun).1,
          (writeReg_regPred (RegCapProp CapCanonical CapCanonical) reg val hc s () s' hsc hrun).1⟩, trivial⟩
    cases r with
    | mtvec_y => exact hwr .mtvec_y v hv.1 hv.2
    | stvec_y => exact hwr .stvec_y v hv.1 hv.2
    | mepc_y => exact hwr .mepc_y v hv.1 hv.2
    | sepc_y => exact hwr .sepc_y v hv.1 hv.2
    | mscratch_y => exact hwr .mscratch_y v hv.1 hv.2
    | sscratch_y => exact hwr .sscratch_y v hv.1 hv.2
    | ddc => exact hwr .ddc v hv.1 hv.2
    | mtidc => exact hwr .mtidc v hv.1 hv.2
    | stidc => exact hwr .stidc v hv.1 hv.2
    | utidc => exact hwr .utidc v hv.1 hv.2
    | nextPCC => exact hwr .nextPCC v hv.1 hv.2

theorem AllCapInv.liftStateEq (A : AllCapInv) {α : Type} {m : SailM α}
    (h : StateEq m) : PreservesInv A.inv m := h.toPreservesInv

theorem AllCapInv.liftPure (A : AllCapInv) {α : Type} {m : SailM α} {P : α → Prop}
    (h : PureSail m P) : PreservesInv A.inv m P := h.toPreservesInvAny

/-! ### 2. Pure CSR & Alignment Helpers -/

private theorem capLeqStrict_clearTagIf_trans {c v : Capability} (hle : capLeqStrict c v) (cond : Bool) :
    capLeqStrict (clearTagIf c cond) v :=
  ⟨fun ht' => by
    obtain ⟨ht, hcond⟩ := clearTagIf_tag_eq_true ht'
    rw [show clearTagIf c cond = c by cases c; simp [clearTagIf, Functions.not, hcond]]
    exact hle.1 ht,
   fun ht' hs => by
    obtain ⟨ht, hcond⟩ := clearTagIf_tag_eq_true ht'
    rw [show clearTagIf c cond = c by cases c; simp [clearTagIf, Functions.not, hcond]]
    exact hle.2 ht hs⟩

theorem stateEq_align_pc (addr : BitVec 64) : StateEq (align_pc addr) :=
  StateEq.bind (stateEq_currentlyEnabled .Ext_Zca) fun b => by cases b <;> exact StateEq.pure _

theorem preservesRegs_align_pc (addr : BitVec 64) :
    PreservesRegs (align_pc addr) (fun a => BitVec.access a 0 = 0#1) :=
  PreservesRegs.bind (preservesRegs_currentlyEnabled .Ext_Zca) fun b _ => by
    cases b with
    | true =>
      exact PreservesRegs.pure (by
        have h : (BitVec.update addr 0 0#1)[0] = false := by simp only [BitVec.update, Sail.BitVec.updateSubrange']; bv_decide
        simp [BitVec.access, h])
    | false =>
      exact PreservesRegs.pure (by
        have h : (BitVec.updateSubrange addr 1 0 (zeros (n := 2)))[0] = false := by
          change (BitVec.updateSubrange addr 1 0 0#2)[0] = false
          simp only [BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
        simp [BitVec.access, h])

private theorem stateEq_tvec_base_addr (m : BitVec 64) : StateEq (tvec_base_addr m) := by
  unfold tvec_base_addr
  cases trapVectorMode_bits_forwards (_get_Mtvec_Mode m)
  · exact StateEq.pure _
  · exact StateEq.pure _
  · exact StateEq.internal_error _ _ _

private theorem preservesRegs_tvec_base_addr (m : BitVec 64) : PreservesRegs (tvec_base_addr m) :=
  (stateEq_tvec_base_addr m).toPreservesRegs

def isYlenCsrAddr (csr : BitVec 12) : Prop :=
  csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨ csr = 0x105#12 ∨ csr = 0x140#12 ∨
  csr = 0x141#12 ∨ csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12

theorem stateEq_csr_id_write_callback_ylen (csr : BitVec 12) (addr : BitVec 64)
    (h : isYlenCsrAddr csr) : StateEq (csr_id_write_callback csr addr) := by
  unfold csr_id_write_callback
  have ⟨_, hname⟩ : ∃ name, csr_name_map_forwards csr = pure name := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  rw [hname]; exact StateEq.bind (StateEq.pure _) fun _ => StateEq.pure _

/-! ### 3. `mtvec` / `stvec` (`tvec_y_vector_range_check`, `legalize_tvec_y`, `set_mtvec*`, `set_stvec*`) -/

theorem stateEq_tvec_y_vector_range_check (tvec : Capability) :
    StateEq (tvec_y_vector_range_check tvec) := by
  unfold tvec_y_vector_range_check
  refine StateEq.bind (stateEq_tvec_base_addr (Mk_Mtvec tvec.address)) fun baseAddr =>
    StateEq.bind (pureSail_setCapAddr tvec baseAddr).toStateEq fun ⟨_, _⟩ => ?_
  dsimp only; split
  · exact StateEq.pure _
  · refine StateEq.bind (stateEq_currentlyEnabled .Ext_Sscofpmf) fun b => ?_
    cases b <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine StateEq.bind ?_ fun maxAddr =>
        StateEq.bind (pureSail_setCapAddr _ maxAddr).toStateEq fun ⟨_, c⟩ => ?_
      · cases tvec_addr _ _
        · exact StateEq.internal_error _ _ _
        · exact StateEq.pure _
      · dsimp only
        exact StateEq.bind (StateEq.orM (StateEq.pure _)
          (StateEq.bind (pureSail_convertInvalidAddrCap c).toStateEq fun _ => StateEq.pure _))
          fun _ => StateEq.pure _)

theorem preservesRegs_tvec_y_vector_range_check (tvec : Capability) :
    PreservesRegs (tvec_y_vector_range_check tvec) (fun t' => ∃ cond : Bool, t' = clearTagIf tvec cond) := by
  unfold tvec_y_vector_range_check
  refine PreservesRegs.bind (preservesRegs_tvec_base_addr (Mk_Mtvec tvec.address)) fun baseAddr _ =>
    PreservesRegs.bind (preservesRegs_setCapAddr tvec baseAddr) fun ⟨rep1, _⟩ _ => ?_
  dsimp only; split
  · exact PreservesRegs.pure ⟨Functions.not rep1, rfl⟩
  · refine PreservesRegs.bind (preservesRegs_currentlyEnabled .Ext_Sscofpmf) fun b _ => ?_
    cases b <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine PreservesRegs.bind (P := fun _ => True) ?_ fun maxAddr _ =>
        PreservesRegs.bind (preservesRegs_setCapAddr _ maxAddr) fun ⟨_, c⟩ _ => ?_
      · cases tvec_addr _ _
        · exact preservesRegs_internal_error _ _ _ _
        · exact PreservesRegs.pure trivial
      · dsimp only
        exact PreservesRegs.bind (PreservesRegs.orM (PreservesRegs.pure trivial)
          (PreservesRegs.bind (pureSail_convertInvalidAddrCap c).toPreservesRegs fun _ _ => PreservesRegs.pure trivial))
          fun cond2 _ => PreservesRegs.pure ⟨Functions.not rep1 || cond2,
            by cases tvec; simp [clearTagIf, Functions.not, Bool.not_or, Bool.and_assoc]⟩)

theorem stateEq_legalize_tvec_y (o v : Capability) : StateEq (legalize_tvec_y o v) := by
  unfold legalize_tvec_y
  exact StateEq.bind (pureSail_setCapAddrChecked v _ false).toStateEq fun c1 =>
    stateEq_tvec_y_vector_range_check c1

theorem preservesRegs_legalize_tvec_y (o v : Capability) :
    PreservesRegs (legalize_tvec_y o v)
      (fun t' => (capWellFormed v → capWellFormed t') ∧ (t'.tag = true → t'.sealed = false) ∧
        (capWellFormed v → capLeqStrict t' v) ∧ (CapCanonical v → CapCanonical t')) := by
  unfold legalize_tvec_y
  refine PreservesRegs.bind (pureSail_setCapAddrChecked v _ false).toPreservesRegs
    fun c1 ⟨hwf1, hle1, _, huns1, hcan1⟩ =>
    (preservesRegs_tvec_y_vector_range_check c1).weaken fun _ ⟨cond, ht'⟩ => by
      subst ht'
      exact ⟨fun hwfv => capWellFormed_clearTagIf (hwf1 hwfv) cond,
             fun ht => huns1 rfl (clearTagIf_tag_eq_true ht).1,
             fun hwfv => capLeqStrict_clearTagIf_trans (hle1 hwfv) cond,
             fun hc => by unfold clearTagIf; exact hcan1 hc⟩

theorem set_tvec_y_inv (A : AllCapInv) (r : YlenReg) (value : Capability)
    (hdown : ∀ c, (capWellFormed value → capWellFormed c) → (CapCanonical value → CapCanonical c) →
      (capWellFormed value → CapCanonical value →
        (value.tag = true → ∃ b t, capBounds value = some (b, t)) → capLeqStrict c value) → A.cap c) :
    PreservesInv A.inv
      (do let old ← r.read; let v1 ← convertInvalidAddrCap value; let t' ← legalize_tvec_y old v1; r.write t') :=
  PreservesInv.bind (A.readY r) fun _ _ =>
  PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap value)) fun v1 ⟨_, _, _, _, hwf1, hcan1, hle1⟩ =>
  PreservesInv.bind (PreservesInv.ofStateEq (stateEq_legalize_tvec_y _ v1) (preservesRegs_legalize_tvec_y _ v1))
    fun t' ⟨hwf', _, hle', hcan'⟩ =>
    A.writeY r t' (hdown t' (fun hwfv => hwf' (hwf1 hwfv)) (fun hc => hcan' (hcan1 hc))
      (fun hwfv hcv hb => capLeqStrict_trans (hle' (hwf1 hwfv)) (hle1 hwfv hcv hb)))

theorem set_tvec_xlen_inv (A : AllCapInv) (r : YlenReg) (value : BitVec 64) :
    PreservesInv A.inv
      (do let old1 ← r.read; let new_addr := legalize_tvec (Mk_Mtvec old1.address) (convertInvalidAddrBits value)
          let old2 ← r.read; let c1 ← setCapCSRAddr old2 new_addr
          let t' ← tvec_y_vector_range_check c1; r.write t') :=
  PreservesInv.bind (A.readY r) fun _ _ => PreservesInv.bind (A.readY r) fun old2 hold2 =>
  PreservesInv.bind (A.liftPure (pureSail_setCapCSRAddr old2 _)) fun c1 ⟨hwf1, hle1, hcan1⟩ =>
  PreservesInv.bind (PreservesInv.ofStateEq (stateEq_tvec_y_vector_range_check c1) (preservesRegs_tvec_y_vector_range_check c1))
    fun _ ⟨cond, ht'⟩ => by
    subst ht'
    exact A.writeY r _ (A.downwardOf _ old2 hold2
      (fun hwf2 => capWellFormed_clearTagIf (hwf1 hwf2) cond)
      (fun hc => by unfold clearTagIf; exact hcan1 hc)
      (fun hwf2 _ _ => capLeqStrict_clearTagIf_trans (hle1 hwf2) cond))

theorem set_mtvec_y_wf (value : Capability) (hval : capWellFormed value) :
    PreservesWellFormed (set_mtvec_y value) (fun _ => True) :=
  set_tvec_y_inv .wf .mtvec_y value fun _ hwf _ _ => hwf hval
theorem set_stvec_y_wf (value : Capability) (hval : capWellFormed value) :
    PreservesWellFormed (set_stvec_y value) (fun _ => True) :=
  set_tvec_y_inv .wf .stvec_y value fun _ hwf _ _ => hwf hval
theorem set_mtvec_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) (hcan : CapCanonical value) :
    PreservesInv (AllCapsBoundedCanon Auth) (set_mtvec_y value) (fun _ => True) :=
  set_tvec_y_inv (.bounded Auth) .mtvec_y value fun c _ hcc hle =>
    ⟨Auth.downward c value hv (hle (Auth.wellFormed value hv) hcan (Auth.hasBounds value hv)).1, hcc hcan⟩
theorem set_stvec_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) (hcan : CapCanonical value) :
    PreservesInv (AllCapsBoundedCanon Auth) (set_stvec_y value) (fun _ => True) :=
  set_tvec_y_inv (.bounded Auth) .stvec_y value fun c _ hcc hle =>
    ⟨Auth.downward c value hv (hle (Auth.wellFormed value hv) hcan (Auth.hasBounds value hv)).1, hcc hcan⟩

theorem set_mtvec_wf (value : BitVec 64) : PreservesWellFormed (set_mtvec value) (fun _ => True) :=
  set_tvec_xlen_inv .wf .mtvec_y value
theorem set_mtvec_bounded (Auth : AuthoritySet) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedCanon Auth) (set_mtvec value) (fun _ => True) :=
  set_tvec_xlen_inv (.bounded Auth) .mtvec_y value
theorem set_stvec_wf (value : BitVec 64) : PreservesWellFormed (set_stvec value) (fun _ => True) :=
  set_tvec_xlen_inv .wf .stvec_y value
theorem set_stvec_bounded (Auth : AuthoritySet) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedCanon Auth) (set_stvec value) (fun _ => True) :=
  set_tvec_xlen_inv (.bounded Auth) .stvec_y value

/-! ### 4. `prepare_trap_vector` (`mtvec_y` / `stvec_y` → `nextPCC`) -/

theorem prepare_trap_vector_inv (A : AllCapInv) (p : Privilege) (c : BitVec 64)
    (hstep : ∀ tvec addr, tvec_addr (Mk_Mtvec tvec.address) c = some addr →
      A.cap tvec → A.cap { tvec with address := addr }) :
    PreservesInv A.inv (prepare_trap_vector p c) := by
  unfold prepare_trap_vector
  refine PreservesInv.bind (P := A.cap) ?_ fun tvec htvec => ?_
  · cases p with
    | Machine => exact A.readY .mtvec_y
    | Supervisor => exact A.readY .stvec_y
    | User => exact preservesInv_internal_error _ _ _ _
  · cases hta : tvec_addr (Mk_Mtvec tvec.address) c with
    | none => exact preservesInv_internal_error _ _ _ _
    | some addr =>
      refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
      refine PreservesInv.bind (A.liftStateEq (StateEq.readReg Register.debug_mode_active)) fun dbg _ => ?_
      cases dbg
      · simp only [Functions.not, Bool.not_false, ↓reduceIte]
        exact PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap _)) fun c' ⟨_, _, _, _, hwf', hcan', hle'⟩ =>
          A.writeY .nextPCC c' (A.downwardOf c' _ (hstep tvec addr hta htvec) hwf' hcan' hle')
      · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact PreservesInv.pure trivial

theorem prepare_trap_vector_wf (p : Privilege) (c : BitVec 64) :
    PreservesWellFormed (prepare_trap_vector p c) (fun _ => True) :=
  prepare_trap_vector_inv .wf p c fun _ addr _ htvec => capWellFormed_with_address htvec addr

theorem prepare_trap_vector_bounded (Auth : AuthoritySet) (p : Privilege) (c : BitVec 64)
    (hpre : ∀ tvec addr, tvec_addr (Mk_Mtvec tvec.address) c = some addr →
      tvec.tag = true → Auth.holds tvec →
      tvec.sealed = false ∧ capBounds { tvec with address := addr } = capBounds tvec) :
    PreservesInv (AllCapsBoundedCanon Auth) (prepare_trap_vector p c) (fun _ => True) :=
  prepare_trap_vector_inv (.bounded Auth) p c fun tvec addr hta htvec =>
    ⟨Auth.downward _ tvec htvec.1 fun ht => by
      have ⟨huns, hb_eq⟩ := hpre tvec addr hta ht htvec.1
      have hwf := Auth.wellFormed tvec htvec.1
      obtain ⟨b, t, hbt⟩ := Auth.hasBounds tvec htvec.1 ht
      obtain ⟨p0, hp0, _⟩ := capPackedPerms_some_of_wf hwf ht
      exact ⟨ht, capWellFormed_with_address hwf addr, hwf,
             ⟨b, t, b, t, hb_eq.trans hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
             ⟨_, _, hp0, hp0, permsLeq_refl _⟩, Nat.le_refl _, fun hs => by rw [huns] at hs; cases hs⟩,
     htvec.2⟩

/-! ### 5. `mepc` / `sepc` Read & Write Legalization -/

theorem get_epc_y_inv (A : AllCapInv) (r : YlenReg) :
    PreservesInv A.inv (do let c1 ← r.read; let c2 ← r.read; setCapAddrChecked c1 (← align_pc c2.address) true) A.cap :=
  PreservesInv.bind (A.readY r) fun c1 hc1 => PreservesInv.bind (A.readY r) fun c2 _ =>
  PreservesInv.bind (PreservesInv.ofStateEq (stateEq_align_pc c2.address) (preservesRegs_align_pc c2.address)) fun al _ =>
  (A.liftPure (pureSail_setCapAddrChecked c1 al true)).weaken fun c' ⟨hwf', hle, _, _, hcan'⟩ =>
    A.downwardOf c' c1 hc1 hwf' hcan' (fun hwf _ _ => hle hwf)

theorem get_mepc_y_wf : PreservesWellFormed (get_mepc_y ()) capWellFormed := get_epc_y_inv .wf .mepc_y
theorem get_sepc_y_wf : PreservesWellFormed (get_sepc_y ()) capWellFormed := get_epc_y_inv .wf .sepc_y
theorem get_mepc_y_bounded (Auth : AuthoritySet) :
    PreservesInv (AllCapsBoundedCanon Auth) (get_mepc_y ()) (fun c => Auth.holds c ∧ CapCanonical c) :=
  get_epc_y_inv (.bounded Auth) .mepc_y
theorem get_sepc_y_bounded (Auth : AuthoritySet) :
    PreservesInv (AllCapsBoundedCanon Auth) (get_sepc_y ()) (fun c => Auth.holds c ∧ CapCanonical c) :=
  get_epc_y_inv (.bounded Auth) .sepc_y

theorem get_mepc_y_aligns_bit0 : PreservesRegs (get_mepc_y ()) (fun c => BitVec.access c.address 0 = 0#1) :=
  PreservesRegs.bind (PreservesRegs.readReg Register.mepc_y) fun c1 _ =>
  PreservesRegs.bind (PreservesRegs.readReg Register.mepc_y) fun c2 _ =>
  PreservesRegs.bind (preservesRegs_align_pc c2.address) fun al hal =>
  (pureSail_setCapAddrChecked c1 al true).toPreservesRegs.weaken fun _ ⟨_, _, haddr, _, _⟩ => haddr ▸ hal

theorem set_epc_y_inv (A : AllCapInv) (r : YlenReg) (value : Capability)
    (hdown : ∀ c, (capWellFormed value → capWellFormed c) → (CapCanonical value → CapCanonical c) →
      (capWellFormed value → CapCanonical value →
        (value.tag = true → ∃ b t, capBounds value = some (b, t)) → capLeqStrict c value) → A.cap c) :
    PreservesInv A.inv (do let v1 ← convertInvalidAddrCap value; let c' ← legalize_epc_y v1; r.write c') :=
  PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap value)) fun v1 ⟨_, _, _, _, hwf1, hcan1, hle1⟩ => by
    unfold legalize_epc_y
    exact PreservesInv.bind (A.liftPure (pureSail_setCapAddrChecked v1 _ true)) fun c' ⟨hwf', hle', _, _, hcan'⟩ =>
      A.writeY r c' (hdown c' (fun hwfv => hwf' (hwf1 hwfv)) (fun hc => hcan' (hcan1 hc))
        (fun hwfv hcv hb => capLeqStrict_trans (hle' (hwf1 hwfv)) (hle1 hwfv hcv hb)))

theorem set_mepc_y_wf (value : Capability) (hval : capWellFormed value) :
    PreservesWellFormed (set_mepc_y value) (fun _ => True) :=
  set_epc_y_inv .wf .mepc_y value fun _ hwf _ _ => hwf hval
theorem set_sepc_y_wf (value : Capability) (hval : capWellFormed value) :
    PreservesWellFormed (set_sepc_y value) (fun _ => True) :=
  set_epc_y_inv .wf .sepc_y value fun _ hwf _ _ => hwf hval
theorem set_mepc_y_bounded_strict (strictAuth : StrictAuthoritySet) (value : Capability) (hv : strictAuth.holds value) (hcan : CapCanonical value) :
    PreservesInv (AllCapsStrictBoundedCanon strictAuth) (set_mepc_y value) (fun _ => True) :=
  set_epc_y_inv (.strict strictAuth) .mepc_y value fun c _ hcc hle =>
    ⟨strictAuth.downward c value hv (hle (strictAuth.wellFormed value hv) hcan (strictAuth.hasBounds value hv)), hcc hcan⟩
theorem set_sepc_y_bounded_strict (strictAuth : StrictAuthoritySet) (value : Capability) (hv : strictAuth.holds value) (hcan : CapCanonical value) :
    PreservesInv (AllCapsStrictBoundedCanon strictAuth) (set_sepc_y value) (fun _ => True) :=
  set_epc_y_inv (.strict strictAuth) .sepc_y value fun c _ hcc hle =>
    ⟨strictAuth.downward c value hv (hle (strictAuth.wellFormed value hv) hcan (strictAuth.hasBounds value hv)), hcc hcan⟩
theorem set_mepc_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) (hcan : CapCanonical value) :
    PreservesInv (AllCapsBoundedCanon Auth) (set_mepc_y value) (fun _ => True) :=
  set_mepc_y_bounded_strict Auth.toStrict value hv hcan
theorem set_sepc_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) (hcan : CapCanonical value) :
    PreservesInv (AllCapsBoundedCanon Auth) (set_sepc_y value) (fun _ => True) :=
  set_sepc_y_bounded_strict Auth.toStrict value hv hcan

abbrev csrMEPC : BitVec 12 := 0x341#12
abbrev csrSEPC : BitVec 12 := 0x141#12

/-- Target address produced by `align_pc`: clears bit 0 when `Ext_Zca` is enabled,
    or bits `1:0` (`IALIGN = 32`) when `Ext_Zca` is disabled. -/
abbrev alignedPcAddr (zca : Bool) (addr : BitVec 64) : BitVec 64 :=
  if zca then BitVec.update addr 0 0#1
  else Sail.BitVec.updateSubrange addr 1 0 (zeros (n := 2))

/-- Properties guaranteed when reading `mepc_y` or `sepc_y` via `get_mepc_y`/`get_sepc_y`. -/
structure EpcReadResult (raw c' : Capability) (zca : Bool) : Prop where
  addr_aligned : c'.address = alignedPcAddr zca raw.address
  bit0_zero : BitVec.access c'.address 0 = 0#1
  ialign32_low_zero : zca = false → Sail.BitVec.extractLsb c'.address 1 0 = 0#2
  wellFormed : capWellFormed raw → capWellFormed c'
  authority_le : capWellFormed raw → capLeq c' raw
  sealed_cleared : raw.sealed = true → alignedPcAddr zca raw.address ≠ raw.address → c'.tag = false
  unchanged_identity :
    raw.tag = true → capWellFormed raw → (∃ b t, capBounds raw = some (b, t)) →
      alignedPcAddr zca raw.address = raw.address → c' = raw

/-- Exact `align_pc` specification: clears bit 0 when `Ext_Zca` is enabled and
    clears bits `1:0` (`IALIGN = 32`) when `Ext_Zca` is disabled. -/
theorem align_pc_spec (addr : BitVec 64) (s : State) (zca : Bool)
    (hzca : (currentlyEnabled .Ext_Zca).run s = .ok zca s) :
    (align_pc addr).run s = .ok (alignedPcAddr zca addr) s ∧
    BitVec.access (alignedPcAddr zca addr) 0 = 0#1 ∧
    (zca = false → Sail.BitVec.extractLsb (alignedPcAddr zca addr) 1 0 = 0#2) := by
  unfold align_pc alignedPcAddr
  rw [esm_bind_ok hzca]
  cases zca with
  | true =>
    refine ⟨rfl, ?_, fun h => by cases h⟩
    have h : (BitVec.update addr 0 0#1)[0] = false := by
      simp only [BitVec.update, Sail.BitVec.updateSubrange']; bv_decide
    simp [BitVec.access, h]
  | false =>
    refine ⟨rfl, ?_, fun _ => ?_⟩
    · have h : (BitVec.updateSubrange addr 1 0 (zeros (n := 2)))[0] = false := by
        change (BitVec.updateSubrange addr 1 0 0#2)[0] = false
        simp only [BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
      simp [BitVec.access, h]
    · change Sail.BitVec.extractLsb (BitVec.updateSubrange addr 1 0 0#2) 1 0 = 0#2
      simp only [Sail.BitVec.extractLsb, BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide

/-- Under `IALIGN = 32` (`Ext_Zca = false`), aligning an address with non-zero bits
    `1:0` strictly changes the address. -/
theorem alignedPcAddr_ialign32_ne_of_low_nz {addr : BitVec 64}
    (hnz : Sail.BitVec.extractLsb addr 1 0 ≠ 0#2) :
    alignedPcAddr false addr ≠ addr := by
  intro heq
  have h0 : Sail.BitVec.extractLsb (alignedPcAddr false addr) 1 0 = 0#2 := by
    change Sail.BitVec.extractLsb (BitVec.updateSubrange addr 1 0 0#2) 1 0 = 0#2
    simp only [Sail.BitVec.extractLsb, BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
  rw [heq] at h0
  exact hnz h0

private theorem setCapAddrChecked_sealed_changed_clears_tag
    (raw : Capability) (addr : BitVec 64) (allowSealed : Bool)
    (s s' : State) (c' : Capability)
    (hseal : raw.sealed = true) (hne : addr ≠ raw.address)
    (hrun : (setCapAddrChecked raw addr allowSealed).run s = .ok c' s') :
    c'.tag = false := by
  unfold setCapAddrChecked at hrun
  sail_step hrun => pair, s1, hp
  obtain ⟨_, ⟨hnew, _⟩, _⟩ := pureSail_setCapAddr raw addr s pair s1 hp
  obtain ⟨hc', _⟩ := pure_ok_iff.mp hrun
  rw [← hc', hnew]
  simp only [clearTagIf, capIsSealed, hseal, bne_iff_ne.mpr hne, Functions.not,
             Bool.true_or, Bool.or_true, Bool.true_and, Bool.not_true, Bool.and_false]

private theorem setCapAddrChecked_unchanged_eq
    (raw : Capability) (s s' : State) (c' : Capability)
    (htag : raw.tag = true) (hwf : capWellFormed raw)
    (hb : ∃ b t, capBounds raw = some (b, t))
    (hrun : (setCapAddrChecked raw raw.address true).run s = .ok c' s') :
    c' = raw := by
  obtain ⟨b, t, hbt⟩ := hb
  have hgb_def : (getCapBounds raw).run default = .ok (some (b, t)) default := by
    unfold capBounds at hbt
    cases h : (getCapBounds raw).run default with
    | error _ _ => rw [h] at hbt; cases hbt
    | ok res sd =>
      rw [h] at hbt; cases hbt
      rw [(pureSail_getCapBounds raw).stateEq h]
  have hgb : (getCapBounds raw).run s = .ok (some (b, t)) s :=
    (pureSail_getCapBounds raw).transfer hgb_def s
  unfold setCapAddrChecked setCapAddr capBoundsEqual at hrun
  sail_step hrun => pair, s1, hp
  sail_step hp => rep, s2, hrep
  rw [esm_bind_ok hgb, esm_bind_ok hgb] at hrep
  have hrep_true : rep = true := by simpa using (pure_ok_iff.mp hrep).1.symm
  obtain ⟨hpair_eq, _⟩ := pure_ok_iff.mp hp
  obtain ⟨hc', _⟩ := pure_ok_iff.mp hrun
  rw [← hc', ← hpair_eq, hrep_true]
  simp only [clearTagIf, capBoundsCheckMalformed_eq_false_of_capIsMalformed_false (hwf htag), bne_self_eq_false, Functions.not,
             Bool.not_true, Bool.or_false, Bool.and_false, Bool.not_false, Bool.and_true]

private theorem get_epc_y_spec (m_read : SailM Capability) (get_reg : State → Option Capability)
    (hm_ok : ∀ s v s', m_read.run s = .ok v s' → get_reg s = some v ∧ s' = s)
    (hm_eval : ∀ s v, get_reg s = some v → m_read.run s = .ok v s)
    (s s' : State) (c' : Capability)
    (hrun : (do
      let c1 ← m_read
      let c2 ← m_read
      setCapAddrChecked c1 (← align_pc c2.address) true).run s = .ok c' s') :
    s' = s ∧
    ∃ raw zca,
      get_reg s = some raw ∧
      (currentlyEnabled .Ext_Zca).run s = .ok zca s ∧
      (do align_pc (← m_read).address).run s = .ok (alignedPcAddr zca raw.address) s ∧
      EpcReadResult raw c' zca := by
  sail_step hrun => c1, s1, hc1
  obtain ⟨hraw, hs1⟩ := hm_ok s c1 s1 hc1; rw [hs1] at hrun
  sail_step hrun => c2, s2, hc2
  obtain ⟨hc2_eq, hs2⟩ := hm_ok s c2 s2 hc2; rw [hs2] at hrun
  rw [hraw] at hc2_eq; rw [(Option.some.inj hc2_eq).symm] at hrun
  sail_step hrun => al, s3, hal
  rw [stateEq_align_pc c1.address s al s3 hal] at hrun hal
  obtain ⟨zca, s4, hzca⟩ : ∃ zca s4, (currentlyEnabled .Ext_Zca).run s = .ok zca s4 := by
    unfold align_pc at hal; exact ⟨_, _, (bind_ok_elim hal).choose_spec.choose_spec.1⟩
  rw [stateEq_currentlyEnabled .Ext_Zca s zca s4 hzca] at hzca
  obtain ⟨hal_eq, hbit0, hbits10⟩ := align_pc_spec c1.address s zca hzca
  rw [hal_eq] at hal
  cases hal
  obtain ⟨hs', ⟨hwf', hle, haddr, _, _⟩, _⟩ := pureSail_setCapAddrChecked c1 _ true s c' s' hrun
  refine ⟨hs', c1, zca, hraw, hzca, ?_, ?_⟩
  · rw [esm_bind_ok (hm_eval s c1 hraw)]; exact hal_eq
  · exact {
      addr_aligned := haddr
      bit0_zero := haddr ▸ hbit0
      ialign32_low_zero := fun hz => haddr ▸ hbits10 hz
      wellFormed := hwf'
      authority_le := fun hwf => (hle hwf).toCapLeq
      sealed_cleared := fun hseal hne =>
        setCapAddrChecked_sealed_changed_clears_tag c1 _ true s s' c' hseal hne hrun
      unchanged_identity := fun htag hwf hb heq =>
        setCapAddrChecked_unchanged_eq c1 s s' c' htag hwf hb (heq ▸ hrun)
    }

/-- Exact `read_ylen_csr 0x341` (`mepc_y`) specification, enforcing `align_pc`
    (`IALIGN = 32` when `Ext_Zca` is disabled) and clearing the tag on sealed
    capabilities whose address changes on read. -/
theorem read_ylen_csr_mepc_spec (w : Capability) (s s' : State) (c' : Capability)
    (hrun : (read_ylen_csr csrMEPC w).run s = .ok c' s') :
    s' = s ∧
    ∃ raw zca,
      s.regs.get? Register.mepc_y = some raw ∧
      (currentlyEnabled .Ext_Zca).run s = .ok zca s ∧
      (get_mepc ()).run s = .ok (alignedPcAddr zca raw.address) s ∧
      EpcReadResult raw c' zca :=
  get_epc_y_spec (readReg Register.mepc_y) (fun st => st.regs.get? Register.mepc_y)
    (fun _ _ _ => readReg_ok_elim) (fun _ _ => readReg_eval) s s' c' hrun

/-- Exact `read_ylen_csr 0x141` (`sepc_y`) specification, enforcing `align_pc`
    (`IALIGN = 32` when `Ext_Zca` is disabled) and clearing the tag on sealed
    capabilities whose address changes on read. -/
theorem read_ylen_csr_sepc_spec (w : Capability) (s s' : State) (c' : Capability)
    (hrun : (read_ylen_csr csrSEPC w).run s = .ok c' s') :
    s' = s ∧
    ∃ raw zca,
      s.regs.get? Register.sepc_y = some raw ∧
      (currentlyEnabled .Ext_Zca).run s = .ok zca s ∧
      (get_sepc ()).run s = .ok (alignedPcAddr zca raw.address) s ∧
      EpcReadResult raw c' zca :=
  get_epc_y_spec (readReg Register.sepc_y) (fun st => st.regs.get? Register.sepc_y)
    (fun _ _ _ => readReg_ok_elim) (fun _ _ => readReg_eval) s s' c' hrun

/-! ### 6. All 10 YLEN CSRs (`write_ylen_csr`, `write_ylen_csr_with_xlen`) -/

private theorem csr_ret_inv (A : AllCapInv) {csr : BitVec 12} (r : YlenReg) (m : SailM Unit)
    (hcsr : isYlenCsrAddr csr) (hm : PreservesInv A.inv m) :
    PreservesInv A.inv (do m; r.read) (fun _ => isYlenCsrAddr csr) :=
  PreservesInv.bind hm fun _ _ => (A.readY r).weaken fun _ _ => hcsr

theorem write_ylen_csr_inv (A : AllCapInv) (csr : BitVec 12) (value : Capability)
    (hstripped : A.cap { value with tag := (value.tag && Functions.not
      (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed value)) }) :
    PreservesInv A.inv (write_ylen_csr csr value) := by
  unfold write_ylen_csr
  let stripped := { value with tag := (value.tag && Functions.not
    (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed value)) }
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    A.liftStateEq (stateEq_csr_id_write_callback_ylen csr res.address hcsr)
  have hd : ∀ c, (capWellFormed stripped → capWellFormed c) → (CapCanonical stripped → CapCanonical c) →
      (capWellFormed stripped → CapCanonical stripped →
        (stripped.tag = true → ∃ b t, capBounds stripped = some (b, t)) → capLeqStrict c stripped) →
      A.cap c := fun c hw hcc hl => A.downwardOf c stripped hstripped hw hcc hl
  split
  · exact csr_ret_inv A .mtvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_y_inv A .mtvec_y stripped hd)
  · exact csr_ret_inv A .mscratch_y _ (by simp [isYlenCsrAddr]) (A.writeY .mscratch_y stripped hstripped)
  · exact csr_ret_inv A .mepc_y _ (by simp [isYlenCsrAddr]) (set_epc_y_inv A .mepc_y stripped hd)
  · exact csr_ret_inv A .stvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_y_inv A .stvec_y stripped hd)
  · exact csr_ret_inv A .sscratch_y _ (by simp [isYlenCsrAddr]) (A.writeY .sscratch_y stripped hstripped)
  · exact csr_ret_inv A .sepc_y _ (by simp [isYlenCsrAddr]) (set_epc_y_inv A .sepc_y stripped hd)
  · exact csr_ret_inv A .ddc _ (by simp [isYlenCsrAddr])
      (PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap stripped)) fun c' ⟨_, _, _, _, hwf', hcan', hle'⟩ =>
        A.writeY .ddc c' (A.downwardOf c' stripped hstripped hwf' hcan' hle'))
  · exact csr_ret_inv A .mtidc _ (by simp [isYlenCsrAddr]) (A.writeY .mtidc stripped hstripped)
  · exact csr_ret_inv A .stidc _ (by simp [isYlenCsrAddr]) (A.writeY .stidc stripped hstripped)
  · exact csr_ret_inv A .utidc _ (by simp [isYlenCsrAddr]) (A.writeY .utidc stripped hstripped)
  · exact preservesInv_internal_error _ _ _ _

theorem write_ylen_csr_wf (csr : BitVec 12) (value : Capability) (hval : capWellFormed value) :
    PreservesWellFormed (write_ylen_csr csr value) (fun _ => True) := by
  refine write_ylen_csr_inv .wf csr value fun ht => ?_
  simp only [Bool.and_eq_true] at ht
  exact hval ht.1

theorem write_ylen_csr_wf_full (hfull : sys_cheri_minimal_integrity_checks = false)
    (csr : BitVec 12) (value : Capability) :
    PreservesWellFormed (write_ylen_csr csr value) (fun _ => True) := by
  refine write_ylen_csr_inv .wf csr value fun ht => ?_
  simp only [hfull, Functions.not, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at ht
  exact ht.2

theorem write_ylen_csr_bounded (Auth : AuthoritySet) (csr : BitVec 12) (value : Capability)
    (hv : Auth.holds value) (hcan : CapCanonical value) :
    PreservesInv (AllCapsBoundedCanon Auth) (write_ylen_csr csr value) (fun _ => True) := by
  refine write_ylen_csr_inv (.bounded Auth) csr value ⟨?_, ?_⟩
  · cases (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed value)
    · have : { value with tag := value.tag && Functions.not false } = value := by cases value; simp [Functions.not]
      rw [this]; exact hv
    · exact Auth.untagged _ (by simp [Functions.not])
  · exact hcan

theorem write_ylen_csr_with_xlen_inv (A : AllCapInv) (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv A.inv (write_ylen_csr_with_xlen csr value) := by
  unfold write_ylen_csr_with_xlen
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    A.liftStateEq (stateEq_csr_id_write_callback_ylen csr res.address hcsr)
  have haddr : ∀ (r : YlenReg) (a : BitVec 64), PreservesInv A.inv (do let c ← r.read; r.write (← setCapAddrChecked c a false)) :=
    fun r a => PreservesInv.bind (A.readY r) fun c hc =>
      PreservesInv.bind (A.liftPure (pureSail_setCapAddrChecked c a false)) fun c' ⟨hwf', hle, _, _, hcan'⟩ =>
        A.writeY r c' (A.downwardOf c' c hc hwf' hcan' fun hw _ _ => hle hw)
  have hcsr_addr : ∀ (r : YlenReg) (a : BitVec 64), PreservesInv A.inv (do let c ← r.read; r.write (← setCapCSRAddr c a)) :=
    fun r a => PreservesInv.bind (A.readY r) fun c hc =>
      PreservesInv.bind (A.liftPure (pureSail_setCapCSRAddr c a)) fun c' ⟨hwf', hle, hcan'⟩ =>
        A.writeY r c' (A.downwardOf c' c hc hwf' hcan' fun hw _ _ => hle hw)
  split
  · exact csr_ret_inv A .mtvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_xlen_inv A .mtvec_y value)
  · exact csr_ret_inv A .mscratch_y _ (by simp [isYlenCsrAddr]) (haddr .mscratch_y value)
  · exact csr_ret_inv A .mepc_y _ (by simp [isYlenCsrAddr]) (hcsr_addr .mepc_y _)
  · exact csr_ret_inv A .stvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_xlen_inv A .stvec_y value)
  · exact csr_ret_inv A .sscratch_y _ (by simp [isYlenCsrAddr]) (haddr .sscratch_y value)
  · exact csr_ret_inv A .sepc_y _ (by simp [isYlenCsrAddr]) (hcsr_addr .sepc_y _)
  · exact csr_ret_inv A .ddc _ (by simp [isYlenCsrAddr]) (hcsr_addr .ddc _)
  · exact csr_ret_inv A .mtidc _ (by simp [isYlenCsrAddr]) (haddr .mtidc value)
  · exact csr_ret_inv A .stidc _ (by simp [isYlenCsrAddr]) (haddr .stidc value)
  · exact csr_ret_inv A .utidc _ (by simp [isYlenCsrAddr]) (haddr .utidc value)
  · exact preservesInv_internal_error _ _ _ _

theorem write_ylen_csr_with_xlen_wf (csr : BitVec 12) (value : BitVec 64) :
    PreservesWellFormed (write_ylen_csr_with_xlen csr value) (fun _ => True) :=
  write_ylen_csr_with_xlen_inv .wf csr value

theorem write_ylen_csr_with_xlen_bounded (Auth : AuthoritySet) (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedCanon Auth) (write_ylen_csr_with_xlen csr value) (fun _ => True) :=
  write_ylen_csr_with_xlen_inv (.bounded Auth) csr value

/-! ### 7. CHERI Exception Delegation in `medeleg` -/

abbrev csrMEDELEG : BitVec 12 := 0x302#12

/-- Exact exception-cause bit positions for the 5 CHERI exception types
    (`Inst = 32`, `Ld = 33`, `St = 34`, `Pte Ld = 35`, `Pte St = 36`). -/
theorem num_of_cheri_exception_spec :
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_Inst ()))) = 32 ∧
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_Ld ()))) = 33 ∧
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_St ()))) = 34 ∧
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_Pte .CheriPage_Ld))) = 35 ∧
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_Pte .CheriPage_St))) = 36 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem bit_to_bool_eq (b : BitVec 1) : bit_to_bool b = (b == 1#1) := by
  revert b; decide

private theorem bit1_and_eq_one (a b : BitVec 1) :
    ((a &&& b) == 1#1) = ((a == 1#1) && (b == 1#1)) := by bv_decide

private theorem bv64_access_nat (x : BitVec 64) (i : Nat) (h : i < 64) :
    BitVec.access x (i : Int) = BitVec.ofBool x[i] := by
  simp [BitVec.access, getElem!_pos x i h]

private theorem legalize_medeleg_eq (o v : BitVec 64) :
    legalize_medeleg o v = ~~~(1#64 <<< 11) &&& (v &&& sys_medeleg_writable_bits ()) := by
  unfold legalize_medeleg _update_Medeleg_MEnvCall Mk_Medeleg
  generalize sys_medeleg_writable_bits () = w
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  bv_decide

/-- `legalize_medeleg` preserves every bit `i < 64` except bit `11` (`MEnvCall`),
    masked only by `sys_medeleg_writable_bits ()`. -/
theorem legalize_medeleg_bit (o v : BitVec 64) (i : Nat) (hlt : i < 64) (hne : i ≠ 11) :
    BitVec.access (legalize_medeleg o v) (i : Int) =
      (BitVec.access v (i : Int) &&& BitVec.access (sys_medeleg_writable_bits ()) (i : Int)) := by
  rw [legalize_medeleg_eq, bv64_access_nat _ i hlt, bv64_access_nat _ i hlt, bv64_access_nat _ i hlt]
  have h11 : (~~~(1#64 <<< 11) : BitVec 64)[i] = true := by
    rw [BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat,
        show (1#64 <<< 11 : BitVec 64).toNat = 2 ^ 11 from rfl, Nat.testBit_two_pow]
    simp [hne.symm]
  simp only [BitVec.getElem_and, h11, Bool.true_and]
  cases v[i] <;> cases (sys_medeleg_writable_bits ())[i] <;> rfl

/-- `legalize_medeleg` preserves each CHERI exception bit (`32..36`) masked only by
    `sys_medeleg_writable_bits ()`, while hardwiring bit `11` (`MEnvCall`) to `0#1`. -/
theorem legalize_medeleg_cheri_bit (cc : CapCheckType) (o v : BitVec 64) :
    let idx := num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))
    BitVec.access (legalize_medeleg o v) idx =
      (BitVec.access v idx &&& BitVec.access (sys_medeleg_writable_bits ()) idx) ∧
    BitVec.access (legalize_medeleg o v) 11 = 0#1 := by
  have h11 : BitVec.access (legalize_medeleg o v) 11 = 0#1 := by
    change BitVec.access (legalize_medeleg o v) ((11 : Nat) : Int) = 0#1
    rw [legalize_medeleg_eq, bv64_access_nat _ 11 (by decide)]
    generalize sys_medeleg_writable_bits () = w
    bv_decide
  refine ⟨?_, h11⟩
  cases cc with
  | CapCheckType_Inst _ => exact legalize_medeleg_bit o v 32 (by decide) (by decide)
  | CapCheckType_Ld _   => exact legalize_medeleg_bit o v 33 (by decide) (by decide)
  | CapCheckType_St _   => exact legalize_medeleg_bit o v 34 (by decide) (by decide)
  | CapCheckType_Pte pt =>
    cases pt with
    | CheriPage_Ld => exact legalize_medeleg_bit o v 35 (by decide) (by decide)
    | CheriPage_St => exact legalize_medeleg_bit o v 36 (by decide) (by decide)

/-- Exact `exception_delegatee` behavior for CHERI exceptions when taken from
    `User` or `Supervisor` mode (`p ≠ .Machine`). -/
theorem exception_delegatee_cheri_spec (cc : CapCheckType) (p : Privilege)
    (s : State) (m : BitVec 64) (s_en : Bool)
    (hp : p ≠ .Machine)
    (hm : s.regs.get? Register.medeleg = some m)
    (hs : (currentlyEnabled .Ext_S).run s = .ok s_en s) :
    let idx := num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))
    (exception_delegatee (.E_Extension (.EXC_CHERI cc)) p).run s =
      .ok (if s_en && (BitVec.access m idx == 1#1) then .Supervisor else .Machine) s := by
  dsimp only
  unfold exception_delegatee
  rw [esm_bind_ok (readReg_eval hm), pure_bind, esm_bind_ok hs, bit_to_bool_eq]
  cases (s_en && (BitVec.access m (num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))) == 1#1)) <;>
    cases p <;> first | exact absurd rfl hp | rfl

/-- `currentlyEnabled .Ext_S` depends only on `Register.misa`. -/
private theorem currentlyEnabled_S_of_misa_eq {s1 s2 : State} {s_en : Bool}
    (hmisa : s2.regs.get? Register.misa = s1.regs.get? Register.misa)
    (hs : (currentlyEnabled .Ext_S).run s1 = .ok s_en s1) :
    (currentlyEnabled .Ext_S).run s2 = .ok s_en s2 := by
  unfold currentlyEnabled at hs ⊢
  cases hsup : hartSupports .Ext_S
  · rw [hsup] at hs; simp only [andM_pure_false] at hs ⊢
    obtain ⟨rfl, _⟩ := pure_ok_iff.mp hs; rfl
  · rw [hsup] at hs; simp only [andM_pure_true] at hs ⊢
    sail_step hs => mv, sm, hmv
    obtain ⟨hget, hsm⟩ := readReg_ok_elim hmv; rw [hsm] at hs
    rw [esm_bind_ok (readReg_eval (by rw [hmisa, hget]))]
    rcases andM_ok_elim hs with ⟨hbit, rfl⟩ | ⟨st, hbit, hz⟩
    · rw [(pure_ok_iff.mp hbit).1]; exact andM_pure_false
    · obtain ⟨hb, hst⟩ := pure_ok_iff.mp hbit
      rw [hb, andM_pure_true]
      rw [← hst] at hz
      unfold currentlyEnabled at hz ⊢
      rw [(pure_ok_iff.mp hz).1]; rfl

/-- **End-to-End `medeleg` Delegation for CHERI Exceptions**: Writing `v` to
    `medeleg` (`0x302`) via `write_CSR` and then computing `exception_delegatee`
    for any CHERI exception `cc` from privilege `p ≠ .Machine` delegates to
    `Supervisor` iff `Ext_S` is enabled, bit `idx` of `v` is `1#1`, and bit `idx`
    of `sys_medeleg_writable_bits ()` is `1#1`. -/
theorem write_medeleg_delegates_cheri_exception (cc : CapCheckType) (p : Privilege)
    (s : State) (old v : BitVec 64) (s_en : Bool)
    (hp : p ≠ .Machine)
    (hold : s.regs.get? Register.medeleg = some old)
    (hs : (currentlyEnabled .Ext_S).run s = .ok s_en s) :
    let idx := num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))
    let m' := legalize_medeleg old v
    let s1 := { s with regs := s.regs.insert Register.medeleg m' }
    (write_CSR csrMEDELEG v).run s = .ok (.Ok m') s1 ∧
    (exception_delegatee (.E_Extension (.EXC_CHERI cc)) p).run s1 =
      .ok (if s_en && (BitVec.access v idx == 1#1) &&
              (BitVec.access (sys_medeleg_writable_bits ()) idx == 1#1)
           then .Supervisor else .Machine) s1 := by
  intro idx m' s1
  have hw : (write_CSR csrMEDELEG v).run s = .ok (.Ok m') s1 := by
    change (do
      writeReg Register.medeleg (legalize_medeleg (← readReg Register.medeleg) v)
      pure (Ok (← readReg Register.medeleg))).run s = .ok (.Ok m') s1
    rw [esm_bind_ok (readReg_eval hold),
        esm_bind_ok (show (writeReg Register.medeleg m').run s = .ok () s1 from rfl),
        esm_bind_ok (readReg_eval (v := m') (by simp [s1, Std.ExtDHashMap.get?_insert_self]))]
    rfl
  have hs1 : (currentlyEnabled .Ext_S).run s1 = .ok s_en s1 :=
    currentlyEnabled_S_of_misa_eq
      (by simp [s1, Std.ExtDHashMap.get?_insert, show (Register.medeleg == Register.misa) = false from rfl])
      hs
  have hdel := exception_delegatee_cheri_spec cc p s1 m' s_en hp
    (by simp [s1, Std.ExtDHashMap.get?_insert_self]) hs1
  have hand : (BitVec.access m' idx == 1#1) =
      ((BitVec.access v idx == 1#1) && (BitVec.access (sys_medeleg_writable_bits ()) idx == 1#1)) := by
    change (BitVec.access (legalize_medeleg old v) idx == 1#1) = _
    rw [(legalize_medeleg_cheri_bit cc old v).1, bit1_and_eq_one]
  change (exception_delegatee (.E_Extension (.EXC_CHERI cc)) p).run s1 =
      .ok (if s_en && (BitVec.access m' idx == 1#1) then .Supervisor else .Machine) s1 at hdel
  rw [hand, ← Bool.and_assoc] at hdel
  exact ⟨hw, hdel⟩

end CheriProofs
