/-
  CheriProofs.CsrAndTraps
  =======================
  Formal security proofs for CHERI capability CSRs (`mtvec`, `stvec`, `mepc`, `sepc`,
  `mscratch`, `sscratch`, `ddc`, `mtidc`, `stidc`, `utidc`), CSR access/ASR/enable
  checks, and trap-vector transitions, unified under `AllCapInv`.
-/

import CheriProofs.StateTransitions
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

structure AllCapInv where
  inv : State → Prop
  cap : Capability → Prop
  untagged : ∀ c, c.tag = false → cap c
  downward : ∀ c1 c2, cap c2 → capWellFormed c1 → capLeq c1 c2 → cap c1
  readY : ∀ r : YlenReg, PreservesInv inv r.read cap
  writeY : ∀ (r : YlenReg) (v : Capability), cap v → PreservesInv inv (r.write v)

def AllCapInv.wf : AllCapInv where
  inv := StateWellFormed
  cap := capWellFormed
  untagged _ := capWellFormed_of_tag_false
  downward _ _ _ hwf _ := hwf
  readY r := by cases r <;> apply PreservesWF.readReg
  writeY r v hv := by cases r <;> (apply PreservesWF.writeReg; exact hv)

def AllCapInv.bounded (Auth : AuthoritySet) : AllCapInv where
  inv := AllCapsBoundedBy Auth
  cap := Auth.holds
  untagged := Auth.untagged
  downward c1 c2 hc2 _ hle := Auth.downward c1 c2 hc2 hle
  readY r := by cases r <;> apply readReg_allBounded Auth
  writeY r v hv := by cases r <;> (apply writeReg_allBounded Auth; exact hv)

theorem AllCapInv.liftStateEq (A : AllCapInv) {α : Type} {m : SailM α}
    (h : StateEq m) : PreservesInv A.inv m := h.toPreservesInv

theorem AllCapInv.liftPure (A : AllCapInv) {α : Type} {m : SailM α} {P : α → Prop}
    (h : PureSail m P) : PreservesInv A.inv m P := h.toPreservesInvAny

/-! ### 2. Pure CSR & Alignment Helpers -/

private theorem capLeq_clearTagIf_trans {c v : Capability} (hle : capLeq c v) (cond : Bool) :
    capLeq (clearTagIf c cond) v := fun ht' => by
  obtain ⟨ht, hcond⟩ := clearTagIf_tag_eq_true ht'
  rw [show clearTagIf c cond = c by cases c; simp [clearTagIf, Functions.not, hcond]]
  exact hle ht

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

private def isYlenCsrAddr (csr : BitVec 12) : Prop :=
  csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨ csr = 0x105#12 ∨ csr = 0x140#12 ∨
  csr = 0x141#12 ∨ csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12

private theorem stateEq_csr_id_write_callback_ylen (csr : BitVec 12) (addr : BitVec 64)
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
  exact StateEq.bind (pureSail_setCapAddrChecked_full v _ false).toStateEq fun c1 =>
    stateEq_tvec_y_vector_range_check c1

theorem preservesRegs_legalize_tvec_y (o v : Capability) :
    PreservesRegs (legalize_tvec_y o v)
      (fun t' => capWellFormed t' ∧ (t'.tag = true → t'.sealed = false) ∧ capLeq t' v) := by
  unfold legalize_tvec_y
  refine PreservesRegs.bind (pureSail_setCapAddrChecked_full v _ false).toPreservesRegs
    fun c1 ⟨hwf1, hle1, _, huns1, _⟩ =>
    (preservesRegs_tvec_y_vector_range_check c1).weaken fun _ ⟨cond, ht'⟩ => by
      subst ht'
      exact ⟨capWellFormed_clearTagIf hwf1 cond, fun ht => huns1 rfl (clearTagIf_tag_eq_true ht).1,
             capLeq_clearTagIf_trans hle1 cond⟩

private theorem set_tvec_y_inv (A : AllCapInv) (r : YlenReg) (value : Capability)
    (hdown : ∀ c, capWellFormed c → capLeq c value → A.cap c) :
    PreservesInv A.inv
      (do let old ← r.read; let v1 ← convertInvalidAddrCap value; let t' ← legalize_tvec_y old v1; r.write t') :=
  PreservesInv.bind (A.readY r) fun _ _ =>
  PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap value)) fun _ hv1 => by
    subst hv1
    exact PreservesInv.bind (PreservesInv.ofStateEq (stateEq_legalize_tvec_y _ _) (preservesRegs_legalize_tvec_y _ _))
      fun t' ⟨hwf', _, hle⟩ => A.writeY r t' (hdown t' hwf' hle)

private theorem set_tvec_xlen_inv (A : AllCapInv) (r : YlenReg) (value : BitVec 64) :
    PreservesInv A.inv
      (do let old1 ← r.read; let new_addr := legalize_tvec (Mk_Mtvec old1.address) value
          let old2 ← r.read; let c1 ← setCapCSRAddr old2 new_addr
          let t' ← tvec_y_vector_range_check c1; r.write t') :=
  PreservesInv.bind (A.readY r) fun _ _ => PreservesInv.bind (A.readY r) fun old2 hold2 =>
  PreservesInv.bind (A.liftPure (pureSail_setCapCSRAddr old2 _)) fun c1 ⟨hwf1, hle1, _⟩ =>
  PreservesInv.bind (PreservesInv.ofStateEq (stateEq_tvec_y_vector_range_check c1) (preservesRegs_tvec_y_vector_range_check c1))
    fun _ ⟨cond, ht'⟩ => by
    subst ht'
    exact A.writeY r _ (A.downward _ old2 hold2 (capWellFormed_clearTagIf hwf1 cond) (capLeq_clearTagIf_trans hle1 cond))

theorem set_mtvec_y_wf (value : Capability) : PreservesWF (set_mtvec_y value) (fun _ => True) :=
  set_tvec_y_inv .wf .mtvec_y value fun _ hwf _ => hwf
theorem set_stvec_y_wf (value : Capability) : PreservesWF (set_stvec_y value) (fun _ => True) :=
  set_tvec_y_inv .wf .stvec_y value fun _ hwf _ => hwf
theorem set_mtvec_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_mtvec_y value) (fun _ => True) :=
  set_tvec_y_inv (.bounded Auth) .mtvec_y value fun c _ hle => Auth.downward c value hv hle
theorem set_stvec_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_stvec_y value) (fun _ => True) :=
  set_tvec_y_inv (.bounded Auth) .stvec_y value fun c _ hle => Auth.downward c value hv hle

theorem set_mtvec_wf (value : BitVec 64) : PreservesWF (set_mtvec value) (fun _ => True) :=
  set_tvec_xlen_inv .wf .mtvec_y value
theorem set_mtvec_bounded (Auth : AuthoritySet) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedBy Auth) (set_mtvec value) (fun _ => True) :=
  set_tvec_xlen_inv (.bounded Auth) .mtvec_y value
theorem set_stvec_wf (value : BitVec 64) : PreservesWF (set_stvec value) (fun _ => True) :=
  set_tvec_xlen_inv .wf .stvec_y value
theorem set_stvec_bounded (Auth : AuthoritySet) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedBy Auth) (set_stvec value) (fun _ => True) :=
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
        exact PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap _)) fun _ hc' =>
          hc' ▸ A.writeY .nextPCC _ (hstep tvec addr hta htvec)
      · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact PreservesInv.pure trivial

theorem prepare_trap_vector_wf (p : Privilege) (c : BitVec 64) :
    PreservesWF (prepare_trap_vector p c) (fun _ => True) :=
  prepare_trap_vector_inv .wf p c fun _ addr _ htvec => capWellFormed_with_address htvec addr

theorem prepare_trap_vector_bounded (Auth : AuthoritySet) (p : Privilege) (c : BitVec 64)
    (hpre : ∀ tvec addr, tvec_addr (Mk_Mtvec tvec.address) c = some addr →
      tvec.tag = true → Auth.holds tvec →
      tvec.sealed = false ∧ capBounds { tvec with address := addr } = capBounds tvec) :
    PreservesInv (AllCapsBoundedBy Auth) (prepare_trap_vector p c) (fun _ => True) :=
  prepare_trap_vector_inv (.bounded Auth) p c fun tvec addr hta htvec =>
    Auth.downward _ tvec htvec fun ht => by
      have ⟨huns, hb_eq⟩ := hpre tvec addr hta ht htvec
      have hwf := Auth.wellFormed tvec htvec
      obtain ⟨b, t, hbt⟩ := Auth.hasBounds tvec htvec ht
      obtain ⟨p0, hp0, _⟩ := capPackedPerms_some_of_wf hwf ht
      exact ⟨ht, capWellFormed_with_address hwf addr, hwf,
             ⟨b, t, b, t, hb_eq.trans hbt, hbt, Nat.le_refl _, Nat.le_refl _⟩,
             ⟨_, _, hp0, hp0, permsLeq_refl _⟩, Nat.le_refl _, fun hs => by rw [huns] at hs; cases hs⟩

/-! ### 5. `mepc` / `sepc` Read & Write Legalization -/

theorem get_epc_y_inv (A : AllCapInv) (r : YlenReg) :
    PreservesInv A.inv (do let c1 ← r.read; let c2 ← r.read; setCapAddrChecked c1 (← align_pc c2.address) true) A.cap :=
  PreservesInv.bind (A.readY r) fun c1 hc1 => PreservesInv.bind (A.readY r) fun c2 _ =>
  PreservesInv.bind (PreservesInv.ofStateEq (stateEq_align_pc c2.address) (preservesRegs_align_pc c2.address)) fun al _ =>
  (A.liftPure (pureSail_setCapAddrChecked_full c1 al true)).weaken fun c' ⟨hwf', hle, _⟩ => A.downward c' c1 hc1 hwf' hle

theorem get_mepc_y_wf : PreservesWF (get_mepc_y ()) capWellFormed := get_epc_y_inv .wf .mepc_y
theorem get_sepc_y_wf : PreservesWF (get_sepc_y ()) capWellFormed := get_epc_y_inv .wf .sepc_y
theorem get_mepc_y_bounded (Auth : AuthoritySet) : PreservesInv (AllCapsBoundedBy Auth) (get_mepc_y ()) Auth.holds :=
  get_epc_y_inv (.bounded Auth) .mepc_y
theorem get_sepc_y_bounded (Auth : AuthoritySet) : PreservesInv (AllCapsBoundedBy Auth) (get_sepc_y ()) Auth.holds :=
  get_epc_y_inv (.bounded Auth) .sepc_y

theorem get_mepc_y_aligns_bit0 : PreservesRegs (get_mepc_y ()) (fun c => BitVec.access c.address 0 = 0#1) :=
  PreservesRegs.bind (PreservesRegs.readReg Register.mepc_y) fun c1 _ =>
  PreservesRegs.bind (PreservesRegs.readReg Register.mepc_y) fun c2 _ =>
  PreservesRegs.bind (preservesRegs_align_pc c2.address) fun al hal =>
  (pureSail_setCapAddrChecked_full c1 al true).toPreservesRegs.weaken fun _ ⟨_, _, haddr, _, _⟩ => haddr ▸ hal

theorem set_epc_y_inv (A : AllCapInv) (r : YlenReg) (value : Capability)
    (hdown : ∀ c, capWellFormed c → capLeq c value → A.cap c) :
    PreservesInv A.inv (do let v1 ← convertInvalidAddrCap value; let c' ← legalize_epc_y v1; r.write c') :=
  PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap value)) fun _ hv1 => by
    subst hv1; unfold legalize_epc_y
    exact PreservesInv.bind (A.liftPure (pureSail_setCapAddrChecked_full _ _ true)) fun c' ⟨hwf', hle, _⟩ =>
      A.writeY r c' (hdown c' hwf' hle)

theorem set_mepc_y_wf (value : Capability) : PreservesWF (set_mepc_y value) (fun _ => True) :=
  set_epc_y_inv .wf .mepc_y value fun _ hwf _ => hwf
theorem set_sepc_y_wf (value : Capability) : PreservesWF (set_sepc_y value) (fun _ => True) :=
  set_epc_y_inv .wf .sepc_y value fun _ hwf _ => hwf
theorem set_mepc_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_mepc_y value) (fun _ => True) :=
  set_epc_y_inv (.bounded Auth) .mepc_y value fun c _ hle => Auth.downward c value hv hle
theorem set_sepc_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_sepc_y value) (fun _ => True) :=
  set_epc_y_inv (.bounded Auth) .sepc_y value fun c _ hle => Auth.downward c value hv hle

/-- Exact `align_pc` specification: clears bit 0 when `Ext_Zca` is enabled and
    clears bits `1:0` (`IALIGN = 32`) when `Ext_Zca` is disabled. -/
theorem align_pc_spec (addr : BitVec 64) (s : State) (zca : Bool)
    (hzca : (currentlyEnabled .Ext_Zca).run s = .ok zca s) :
    let al := if zca then BitVec.update addr 0 0#1
              else Sail.BitVec.updateSubrange addr 1 0 (zeros (n := 2))
    (align_pc addr).run s = .ok al s ∧
    BitVec.access al 0 = 0#1 ∧
    (zca = false → Sail.BitVec.extractLsb al 1 0 = 0#2) := by
  unfold align_pc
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

private theorem read_epc_y_spec_core (raw : Capability) (s s' : State) (c' : Capability)
    (zca : Bool)
    (hzca : (currentlyEnabled .Ext_Zca).run s = .ok zca s)
    (hrun : (do
      let al ← align_pc raw.address
      setCapAddrChecked raw al true).run s = .ok c' s') :
    let al := if zca then BitVec.update raw.address 0 0#1
              else Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2))
    s' = s ∧
    c'.address = al ∧
    BitVec.access c'.address 0 = 0#1 ∧
    (zca = false → Sail.BitVec.extractLsb c'.address 1 0 = 0#2) ∧
    capWellFormed c' ∧
    capLeq c' raw ∧
    (raw.sealed = true → al ≠ raw.address → c'.tag = false) ∧
    (raw.tag = true → capWellFormed raw → (∃ b t, capBounds raw = some (b, t)) →
      al = raw.address → c' = raw) := by
  intro al
  obtain ⟨hal, hbit0, hbits10⟩ := align_pc_spec raw.address s zca hzca
  change (align_pc raw.address >>= fun a => setCapAddrChecked raw a true).run s = .ok c' s' at hrun
  rw [esm_bind_ok hal] at hrun
  have hfull := pureSail_setCapAddrChecked_full raw al true s c' s' hrun
  obtain ⟨hs', ⟨hwf', hle, haddr, _, _⟩, _⟩ := hfull
  have hsealed_tag : raw.sealed = true → al ≠ raw.address → c'.tag = false := by
    intro hseal hne
    unfold setCapAddrChecked at hrun
    sail_step hrun => pair, s1, hp
    obtain ⟨_, ⟨hnew, _⟩, _⟩ := pureSail_setCapAddr raw al s pair s1 hp
    obtain ⟨hc', _⟩ := pure_ok_iff.mp hrun
    rw [← hc', hnew]
    dsimp only [al] at hne
    have hneq : ((if zca then BitVec.update raw.address 0 0#1
                  else Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2))) != raw.address) = true :=
      bne_iff_ne.mpr hne
    simp only [clearTagIf, capIsSealed, hseal, hneq, Functions.not,
               Bool.true_or, Bool.or_true, Bool.true_and, Bool.not_true, Bool.and_false]
  have hself : raw.tag = true → capWellFormed raw → (∃ b t, capBounds raw = some (b, t)) →
      al = raw.address → c' = raw := by
    intro htag hwf ⟨b, t, hbt⟩ hal_eq
    unfold setCapAddrChecked at hrun
    sail_step hrun => pair, s1, hp
    dsimp only [al] at hal_eq
    have hsame : { raw with address := if zca then BitVec.update raw.address 0 0#1
                                       else Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2)) } = raw := by
      rw [hal_eq]
    obtain ⟨hpair1, hpair2⟩ : pair.1 = true ∧ pair.2 = raw := by
      unfold setCapAddr at hp
      sail_step hp => rep, s2, hrep
      obtain ⟨hpair_eq, _⟩ := pure_ok_iff.mp hp
      rw [← hpair_eq, hsame]
      have hrep_true : rep = true := by
        unfold capBoundsEqual at hrep
        have hgb_def : (getCapBounds raw).run default = .ok (some (b, t)) default := by
          unfold capBounds at hbt
          cases h : (getCapBounds raw).run default with
          | error _ _ => rw [h] at hbt; cases hbt
          | ok res sd =>
            rw [h] at hbt; cases hbt
            have hsd := (pureSail_getCapBounds raw).stateEq h
            rw [hsd]
        have hgb : (getCapBounds raw).run s = .ok (some (b, t)) s :=
          (pureSail_getCapBounds raw).transfer hgb_def s
        rw [hsame, esm_bind_ok hgb, esm_bind_ok hgb] at hrep
        simpa using (pure_ok_iff.mp hrep).1.symm
      exact ⟨hrep_true, rfl⟩
    obtain ⟨hc', _⟩ := pure_ok_iff.mp hrun
    rw [← hc', hpair1, hpair2]
    have hm : capIsMalformed raw = false := hwf htag
    have hbeq : ((if zca then BitVec.update raw.address 0 0#1
                  else Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2))) != raw.address) = false := by
      rw [hal_eq]; exact bne_self_eq_false _
    simp only [clearTagIf, hm, hbeq, Functions.not,
               Bool.not_true, Bool.or_false, Bool.and_false, Bool.not_false, Bool.and_true]
  exact ⟨hs', haddr, haddr ▸ hbit0, fun h => haddr ▸ hbits10 h, hwf', hle, hsealed_tag, hself⟩

/-- Exact `read_ylen_csr 0x341` (`mepc_y`) specification, enforcing `align_pc`
    (`IALIGN = 32` when `Ext_Zca` is disabled) and clearing the tag on sealed
    capabilities whose address changes on read. -/
theorem read_ylen_csr_mepc_spec (w : Capability) (s s' : State) (c' : Capability)
    (hrun : (read_ylen_csr 0x341#12 w).run s = .ok c' s') :
    s' = s ∧
    ∃ raw zca,
      let al := if zca then BitVec.update raw.address 0 0#1
                else Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2))
      s.regs.get? Register.mepc_y = some raw ∧
      (currentlyEnabled .Ext_Zca).run s = .ok zca s ∧
      c'.address = al ∧
      BitVec.access c'.address 0 = 0#1 ∧
      (zca = false → Sail.BitVec.extractLsb c'.address 1 0 = 0#2) ∧
      (get_mepc ()).run s = .ok al s ∧
      capWellFormed c' ∧
      capLeq c' raw ∧
      (raw.sealed = true → al ≠ raw.address → c'.tag = false) ∧
      (raw.tag = true → capWellFormed raw → (∃ b t, capBounds raw = some (b, t)) →
        al = raw.address → c' = raw) := by
  change (get_mepc_y ()).run s = .ok c' s' at hrun
  unfold get_mepc_y at hrun
  sail_step hrun => c1, s1, hc1
  obtain ⟨hraw, hs1⟩ := readReg_ok_elim hc1
  rw [hs1] at hrun
  sail_step hrun => c2, s2, hc2
  obtain ⟨hc2_eq, hs2⟩ := readReg_ok_elim hc2
  rw [hs2] at hrun
  have hc2_raw : c2 = c1 := by rw [hraw] at hc2_eq; exact (Option.some.inj hc2_eq).symm
  rw [hc2_raw] at hrun
  sail_step hrun => al, s3, hal
  have hs3 := stateEq_align_pc c1.address s al s3 hal
  rw [hs3] at hrun hal
  obtain ⟨zca, s4, hzca⟩ : ∃ zca s4, (currentlyEnabled .Ext_Zca).run s = .ok zca s4 := by
    unfold align_pc at hal; exact ⟨_, _, (bind_ok_elim hal).choose_spec.choose_spec.1⟩
  have hs4 := stateEq_currentlyEnabled .Ext_Zca s zca s4 hzca
  rw [hs4] at hzca
  have hcore := read_epc_y_spec_core c1 s s' c' zca hzca (by rw [esm_bind_ok hal]; exact hrun)
  obtain ⟨hs', haddr, hbit0, hbits10, hwf', hle, hseal, hself⟩ := hcore
  have hget_mepc : (get_mepc ()).run s =
      .ok (if zca then BitVec.update c1.address 0 0#1
           else Sail.BitVec.updateSubrange c1.address 1 0 (zeros (n := 2))) s := by
    unfold get_mepc
    rw [esm_bind_ok (readReg_eval hraw)]
    exact (align_pc_spec c1.address s zca hzca).1
  exact ⟨hs', c1, zca, hraw, hzca, haddr, hbit0, hbits10, hget_mepc, hwf', hle, hseal, hself⟩

/-- Exact `read_ylen_csr 0x141` (`sepc_y`) specification, enforcing `align_pc`
    (`IALIGN = 32` when `Ext_Zca` is disabled) and clearing the tag on sealed
    capabilities whose address changes on read. -/
theorem read_ylen_csr_sepc_spec (w : Capability) (s s' : State) (c' : Capability)
    (hrun : (read_ylen_csr 0x141#12 w).run s = .ok c' s') :
    s' = s ∧
    ∃ raw zca,
      let al := if zca then BitVec.update raw.address 0 0#1
                else Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2))
      s.regs.get? Register.sepc_y = some raw ∧
      (currentlyEnabled .Ext_Zca).run s = .ok zca s ∧
      c'.address = al ∧
      BitVec.access c'.address 0 = 0#1 ∧
      (zca = false → Sail.BitVec.extractLsb c'.address 1 0 = 0#2) ∧
      (get_sepc ()).run s = .ok al s ∧
      capWellFormed c' ∧
      capLeq c' raw ∧
      (raw.sealed = true → al ≠ raw.address → c'.tag = false) ∧
      (raw.tag = true → capWellFormed raw → (∃ b t, capBounds raw = some (b, t)) →
        al = raw.address → c' = raw) := by
  change (get_sepc_y ()).run s = .ok c' s' at hrun
  unfold get_sepc_y at hrun
  sail_step hrun => c1, s1, hc1
  obtain ⟨hraw, hs1⟩ := readReg_ok_elim hc1
  rw [hs1] at hrun
  sail_step hrun => c2, s2, hc2
  obtain ⟨hc2_eq, hs2⟩ := readReg_ok_elim hc2
  rw [hs2] at hrun
  have hc2_raw : c2 = c1 := by rw [hraw] at hc2_eq; exact (Option.some.inj hc2_eq).symm
  rw [hc2_raw] at hrun
  sail_step hrun => al, s3, hal
  have hs3 := stateEq_align_pc c1.address s al s3 hal
  rw [hs3] at hrun hal
  obtain ⟨zca, s4, hzca⟩ : ∃ zca s4, (currentlyEnabled .Ext_Zca).run s = .ok zca s4 := by
    unfold align_pc at hal; exact ⟨_, _, (bind_ok_elim hal).choose_spec.choose_spec.1⟩
  have hs4 := stateEq_currentlyEnabled .Ext_Zca s zca s4 hzca
  rw [hs4] at hzca
  have hcore := read_epc_y_spec_core c1 s s' c' zca hzca (by rw [esm_bind_ok hal]; exact hrun)
  obtain ⟨hs', haddr, hbit0, hbits10, hwf', hle, hseal, hself⟩ := hcore
  have hget_sepc : (get_sepc ()).run s =
      .ok (if zca then BitVec.update c1.address 0 0#1
           else Sail.BitVec.updateSubrange c1.address 1 0 (zeros (n := 2))) s := by
    unfold get_sepc
    rw [esm_bind_ok (readReg_eval hraw)]
    exact (align_pc_spec c1.address s zca hzca).1
  exact ⟨hs', c1, zca, hraw, hzca, haddr, hbit0, hbits10, hget_sepc, hwf', hle, hseal, hself⟩

/-! ### 6. All 10 YLEN CSRs (`write_ylen_csr`, `write_ylen_csr_with_xlen`) -/

private theorem csr_ret_inv (A : AllCapInv) {csr : BitVec 12} (r : YlenReg) (m : SailM Unit)
    (hcsr : isYlenCsrAddr csr) (hm : PreservesInv A.inv m) :
    PreservesInv A.inv (do m; r.read) (fun _ => isYlenCsrAddr csr) :=
  PreservesInv.bind hm fun _ _ => (A.readY r).weaken fun _ _ => hcsr

theorem write_ylen_csr_inv (A : AllCapInv) (csr : BitVec 12) (value : Capability)
    (hstripped : A.cap { value with tag := (value.tag && Functions.not
      (boundsMalformed value || (permsMalformed value || Functions.not (capReservedValid value)))) }) :
    PreservesInv A.inv (write_ylen_csr csr value) := by
  unfold write_ylen_csr
  let stripped := { value with tag := (value.tag && Functions.not
    (boundsMalformed value || (permsMalformed value || Functions.not (capReservedValid value)))) }
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    A.liftStateEq (stateEq_csr_id_write_callback_ylen csr res.address hcsr)
  have hd : ∀ c, capWellFormed c → capLeq c stripped → A.cap c := fun c hw hl => A.downward c stripped hstripped hw hl
  split
  · exact csr_ret_inv A .mtvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_y_inv A .mtvec_y stripped hd)
  · exact csr_ret_inv A .mscratch_y _ (by simp [isYlenCsrAddr]) (A.writeY .mscratch_y stripped hstripped)
  · exact csr_ret_inv A .mepc_y _ (by simp [isYlenCsrAddr]) (set_epc_y_inv A .mepc_y stripped hd)
  · exact csr_ret_inv A .stvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_y_inv A .stvec_y stripped hd)
  · exact csr_ret_inv A .sscratch_y _ (by simp [isYlenCsrAddr]) (A.writeY .sscratch_y stripped hstripped)
  · exact csr_ret_inv A .sepc_y _ (by simp [isYlenCsrAddr]) (set_epc_y_inv A .sepc_y stripped hd)
  · exact csr_ret_inv A .ddc _ (by simp [isYlenCsrAddr])
      (PreservesInv.bind (A.liftPure (pureSail_convertInvalidAddrCap stripped)) fun _ hc' => hc' ▸ A.writeY .ddc stripped hstripped)
  · exact csr_ret_inv A .mtidc _ (by simp [isYlenCsrAddr]) (A.writeY .mtidc stripped hstripped)
  · exact csr_ret_inv A .stidc _ (by simp [isYlenCsrAddr]) (A.writeY .stidc stripped hstripped)
  · exact csr_ret_inv A .utidc _ (by simp [isYlenCsrAddr]) (A.writeY .utidc stripped hstripped)
  · exact preservesInv_internal_error _ _ _ _

theorem write_ylen_csr_wf (csr : BitVec 12) (value : Capability) :
    PreservesWF (write_ylen_csr csr value) (fun _ => True) := by
  refine write_ylen_csr_inv .wf csr value fun ht => ?_
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
  change capIsMalformed value = false
  unfold capIsMalformed; simp [Functions.not, ht.2.1, ht.2.2.1, ht.2.2.2]

theorem write_ylen_csr_bounded (Auth : AuthoritySet) (csr : BitVec 12) (value : Capability)
    (hv : Auth.holds value) : PreservesInv (AllCapsBoundedBy Auth) (write_ylen_csr csr value) (fun _ => True) := by
  refine write_ylen_csr_inv (.bounded Auth) csr value ?_
  cases (boundsMalformed value || (permsMalformed value || Functions.not (capReservedValid value)))
  · have : { value with tag := value.tag && Functions.not false } = value := by cases value; simp [Functions.not]
    rw [this]; exact hv
  · exact Auth.untagged _ (by simp [Functions.not])

theorem write_ylen_csr_with_xlen_inv (A : AllCapInv) (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv A.inv (write_ylen_csr_with_xlen csr value) := by
  unfold write_ylen_csr_with_xlen
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    A.liftStateEq (stateEq_csr_id_write_callback_ylen csr res.address hcsr)
  have haddr : ∀ (r : YlenReg) (a : BitVec 64), PreservesInv A.inv (do let c ← r.read; r.write (← setCapAddrChecked c a false)) :=
    fun r a => PreservesInv.bind (A.readY r) fun c hc =>
      PreservesInv.bind (A.liftPure (pureSail_setCapAddrChecked_full c a false)) fun c' ⟨hwf', hle, _⟩ =>
        A.writeY r c' (A.downward c' c hc hwf' hle)
  have hcsr_addr : ∀ (r : YlenReg) (a : BitVec 64), PreservesInv A.inv (do let c ← r.read; r.write (← setCapCSRAddr c a)) :=
    fun r a => PreservesInv.bind (A.readY r) fun c hc =>
      PreservesInv.bind (A.liftPure (pureSail_setCapCSRAddr c a)) fun c' ⟨hwf', hle, _⟩ =>
        A.writeY r c' (A.downward c' c hc hwf' hle)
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
    PreservesWF (write_ylen_csr_with_xlen csr value) (fun _ => True) :=
  write_ylen_csr_with_xlen_inv .wf csr value

theorem write_ylen_csr_with_xlen_bounded (Auth : AuthoritySet) (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedBy Auth) (write_ylen_csr_with_xlen csr value) (fun _ => True) :=
  write_ylen_csr_with_xlen_inv (.bounded Auth) csr value

/-! ### 7. CHERI Exception Delegation in `medeleg` -/

/-- Exact exception-cause bit positions for the 5 CHERI exception types
    (`Inst = 32`, `Ld = 33`, `St = 34`, `Pte Ld = 35`, `Pte St = 36`). -/
theorem num_of_cheri_exception_spec :
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_Inst ()))) = 32 ∧
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_Ld ()))) = 33 ∧
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_St ()))) = 34 ∧
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_Pte .CheriPage_Ld))) = 35 ∧
    num_of_ExceptionType (.E_Extension (.EXC_CHERI (.CapCheckType_Pte .CheriPage_St))) = 36 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem bitvec1_eq_0_or_1 (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by bv_decide

private theorem bv64_access_nat (x : BitVec 64) (i : Nat) (h : i < 64) :
    BitVec.access x (i : Int) = BitVec.ofBool x[i] := by
  simp [BitVec.access, getElem!_pos x i h]

/-- `legalize_medeleg` preserves each CHERI exception bit (`32..36`) masked only by
    `sys_medeleg_writable_bits ()`, while hardwiring bit `11` (`MEnvCall`) to `0#1`. -/
theorem legalize_medeleg_cheri_bit (cc : CapCheckType) (o v : BitVec 64) :
    let idx := num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))
    BitVec.access (legalize_medeleg o v) idx =
      (BitVec.access v idx &&& BitVec.access (sys_medeleg_writable_bits ()) idx) ∧
    BitVec.access (legalize_medeleg o v) 11 = 0#1 := by
  have h11 : BitVec.access (legalize_medeleg o v) 11 = 0#1 := by
    unfold legalize_medeleg _update_Medeleg_MEnvCall Mk_Medeleg
    generalize sys_medeleg_writable_bits () = w
    change BitVec.access (BitVec.updateSubrange (v &&& w) 11 11 0#1) ((11 : Nat) : Int) = 0#1
    rw [bv64_access_nat _ 11 (by decide)]
    simp only [BitVec.updateSubrange, Sail.BitVec.updateSubrange']
    bv_decide
  refine ⟨?_, h11⟩
  have hbit : ∀ (i : Nat), i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 →
      BitVec.access (legalize_medeleg o v) (i : Int) =
        (BitVec.access v (i : Int) &&& BitVec.access (sys_medeleg_writable_bits ()) (i : Int)) := by
    intro i hi
    unfold legalize_medeleg _update_Medeleg_MEnvCall Mk_Medeleg
    generalize sys_medeleg_writable_bits () = w
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> (
      rw [bv64_access_nat _ _ (by decide), bv64_access_nat _ _ (by decide), bv64_access_nat _ _ (by decide)]
      simp only [BitVec.updateSubrange, Sail.BitVec.updateSubrange']
      bv_decide)
  cases cc with
  | CapCheckType_Inst _ => exact hbit 32 (Or.inl rfl)
  | CapCheckType_Ld _ => exact hbit 33 (Or.inr (Or.inl rfl))
  | CapCheckType_St _ => exact hbit 34 (Or.inr (Or.inr (Or.inl rfl)))
  | CapCheckType_Pte pt =>
    cases pt with
    | CheriPage_Ld => exact hbit 35 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | CheriPage_St => exact hbit 36 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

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
  unfold exception_delegatee
  rw [esm_bind_ok (readReg_eval hm)]
  simp only [pure_bind]
  rw [esm_bind_ok hs]
  have hbit : bit_to_bool (BitVec.access m (num_of_ExceptionType (.E_Extension (.EXC_CHERI cc)))) =
      (BitVec.access m (num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))) == 1#1) := by
    rcases bitvec1_eq_0_or_1 (BitVec.access m (num_of_ExceptionType (.E_Extension (.EXC_CHERI cc)))) with h | h <;>
      (rw [h]; decide)
  rw [hbit]
  cases (s_en && (BitVec.access m (num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))) == 1#1)) <;>
    cases p <;> first | exact absurd rfl hp | rfl

private theorem currentlyEnabled_S_insert_medeleg (s : State) (m : BitVec 64) (s_en : Bool)
    (hs : (currentlyEnabled .Ext_S).run s = .ok s_en s) :
    (currentlyEnabled .Ext_S).run { s with regs := s.regs.insert Register.medeleg m } =
      .ok s_en { s with regs := s.regs.insert Register.medeleg m } := by
  have hmisa_eq : ({ s with regs := s.regs.insert Register.medeleg m }).regs.get? Register.misa =
      s.regs.get? Register.misa := by
    rw [Std.ExtDHashMap.get?_insert]
    have hne : (Register.medeleg == Register.misa) = false := rfl
    simp [hne]
  unfold currentlyEnabled at hs ⊢
  cases hsup : hartSupports .Ext_S
  · rw [hsup] at hs
    simp only [andM_pure_false] at hs ⊢
    obtain ⟨rfl, _⟩ := pure_ok_iff.mp hs
    rfl
  · rw [hsup] at hs
    simp only [andM_pure_true] at hs ⊢
    sail_step hs => mv, sm, hmv
    obtain ⟨hget, hsm⟩ := readReg_ok_elim hmv
    rw [hsm] at hs
    have hmv' : (readReg Register.misa).run { s with regs := s.regs.insert Register.medeleg m } =
        .ok mv { s with regs := s.regs.insert Register.medeleg m } :=
      readReg_eval (by rw [hmisa_eq, hget])
    rw [esm_bind_ok hmv']
    rcases andM_ok_elim hs with ⟨hbit, rfl⟩ | ⟨s1, hbit, hz⟩
    · obtain ⟨hb, _⟩ := pure_ok_iff.mp hbit
      rw [hb]; exact andM_pure_false
    · obtain ⟨hb, hs1⟩ := pure_ok_iff.mp hbit
      rw [hb] at ⊢
      rw [← hs1] at hz
      rw [andM_pure_true]
      unfold currentlyEnabled at hz ⊢
      obtain ⟨hz_eq, _⟩ := pure_ok_iff.mp hz
      rw [hz_eq]; rfl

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
    (write_CSR 0x302#12 v).run s = .ok (.Ok m') s1 ∧
    (exception_delegatee (.E_Extension (.EXC_CHERI cc)) p).run s1 =
      .ok (if s_en && (BitVec.access v idx == 1#1) &&
              (BitVec.access (sys_medeleg_writable_bits ()) idx == 1#1)
           then .Supervisor else .Machine) s1 := by
  intro idx m' s1
  have hw : (write_CSR 0x302#12 v).run s = .ok (.Ok m') s1 := by
    change (do
      writeReg Register.medeleg (legalize_medeleg (← readReg Register.medeleg) v)
      pure (Ok (← readReg Register.medeleg))).run s = .ok (.Ok m') s1
    rw [esm_bind_ok (readReg_eval hold)]
    have hwr : (writeReg Register.medeleg m').run s = .ok () s1 := rfl
    rw [esm_bind_ok hwr]
    have hrnew : (readReg Register.medeleg).run s1 = .ok m' s1 :=
      readReg_eval (by simp [s1, Std.ExtDHashMap.get?_insert_self])
    rw [esm_bind_ok hrnew]
    rfl
  have hs1 := currentlyEnabled_S_insert_medeleg s m' s_en hs
  have hdel := exception_delegatee_cheri_spec cc p s1 m' s_en hp
    (by simp [s1, Std.ExtDHashMap.get?_insert_self]) hs1
  have hbit := (legalize_medeleg_cheri_bit cc old v).1
  have hand_eq : (BitVec.access m' idx == 1#1) =
      ((BitVec.access v idx == 1#1) && (BitVec.access (sys_medeleg_writable_bits ()) idx == 1#1)) := by
    change (BitVec.access (legalize_medeleg old v) idx == 1#1) = _
    rw [hbit]
    rcases bitvec1_eq_0_or_1 (BitVec.access v idx) with h1 | h1 <;>
    rcases bitvec1_eq_0_or_1 (BitVec.access (sys_medeleg_writable_bits ()) idx) with h2 | h2 <;>
    (rw [h1, h2]; decide)
  change (exception_delegatee (.E_Extension (.EXC_CHERI cc)) p).run s1 =
      .ok (if s_en && (BitVec.access m' idx == 1#1) then .Supervisor else .Machine) s1 at hdel
  rw [hand_eq, ← Bool.and_assoc] at hdel
  exact ⟨hw, hdel⟩

end CheriProofs
