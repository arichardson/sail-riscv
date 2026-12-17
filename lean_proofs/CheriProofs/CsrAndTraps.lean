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

theorem regOnly_allCapsBoundedBy (Auth : AuthoritySet) : RegOnlyInv (AllCapsBoundedBy Auth) :=
  regOnly_regPred (AllCapRegBounded Auth)

theorem allCapsBoundedBy_to_stateBoundedBy {Auth : AuthoritySet} {s : State}
    (h : AllCapsBoundedBy Auth s)
    (hpcc : ∀ pcc, s.regs.get? Register.PCC = some pcc → PccNotSealed pcc) :
    StateBoundedBy Auth s := fun r v hget => by
  have hr := h r v hget
  cases r with
  | PCC => exact ⟨hr, hpcc v hget⟩
  | _ => first | exact hr | exact Auth.wellFormed v hr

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

/-! ### 5. `mepc` / `sepc` Read & Write Legalization (PR #20 `d335160`) -/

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

/-! ### 7. ASR Gating & TID CSR Enables -/

theorem check_CSR_ASR_priv_requires_asr (csr : BitVec 12) (isWrite : Bool)
    (hnot_u : check_CSR_priv csr Privilege.User = false)
    (hnot_tid : ∀ s b s', (is_zstid_csr csr).run s = EStateM.Result.ok b s' → b = false) :
    ∀ s res s', (check_CSR_ASR csr isWrite).run s = EStateM.Result.ok res s' → res = true →
      ∃ s1, (pcc_access_system_regs ()).run s1 = EStateM.Result.ok true s' := by
  intro s res s' hrun hres
  unfold check_CSR_ASR at hrun
  sail_step hrun => b, s1, htid
  have hb := hnot_tid s b s1 htid; subst hb
  simp only [Bool.false_eq_true, ↓reduceIte, hnot_u, Functions.not, Bool.not_false, pure_bind] at hrun
  sail_step hrun => a, s2, hasr
  obtain ⟨ha, rfl⟩ := pure_ok_iff.mp hrun
  simp only [Bool.not_true, Bool.or_false] at ha
  subst hres; rw [ha] at hasr; exact ⟨s1, hasr⟩

theorem mtvec_stvec_user_priv_denied :
    check_CSR_priv 0x305#12 Privilege.User = false ∧ check_CSR_priv 0x105#12 Privilege.User = false ∧
    check_CSR_priv 0x341#12 Privilege.User = false ∧ check_CSR_priv 0x141#12 Privilege.User = false ∧
    check_CSR_priv 0x340#12 Privilege.User = false ∧ check_CSR_priv 0x140#12 Privilege.User = false := by decide

theorem is_CSR_defined_ddc_eq : is_CSR_defined 0x03F#12 = cheri_registers_enabled () := rfl
theorem is_CSR_defined_mtidc_eq : is_CSR_defined 0x37F#12 = cheri_registers_enabled () := rfl
theorem is_CSR_defined_stidc_eq :
    is_CSR_defined 0x17F#12 = ((cheri_registers_enabled ()) <&&> (do (currentlyEnabled extension.Ext_S))) := rfl
theorem is_CSR_defined_utidc_eq :
    is_CSR_defined 0x07F#12 = ((cheri_registers_enabled ()) <&&> (do (currentlyEnabled extension.Ext_U))) := rfl

end CheriProofs
