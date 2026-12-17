/-
  CheriProofs.CsrAndTraps
  =======================
  Formal security proofs for CHERI capability CSRs (`mtvec`, `stvec`, `mepc`, `sepc`,
  `mscratch`, `sscratch`, `ddc`, `mtidc`, `stidc`, `utidc`), CSR access/ASR/enable
  checks (`check_CSR_ASR`, `is_CSR_defined`, `write_ylen_csr`, `write_ylen_csr_with_xlen`),
  and trap/xRET transitions (`prepare_trap_vector`, `get_mepc_y`, `get_sepc_y`).

  Each CSR accessor and writer is proved **once** generically over `AllCapInv`
  (instantiated for both `StateWellFormed` and `AllCapsBoundedBy Auth`), with all
  concrete `*_wf` and `*_bounded` theorems as one-line corollaries.
-/

import CheriProofs.StateTransitions
import LeanRV64D.RiscvInstsZicsr

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Full-State Authority Bound (`AllCapsBoundedBy`) & `AllCapInv` Interface -/

/-- Stronger per-register authority predicate: EVERY capability register in the machine
    (GPRs, `PCC`, `nextPCC`, `ddc`, AND all 9 privileged capability CSRs) lies in `Auth`. -/
def AllCapRegBounded (Auth : AuthoritySet) : (r : Register) → RegisterType r → Prop
  | .x1, c | .x2, c | .x3, c | .x4, c | .x5, c | .x6, c | .x7, c | .x8, c
  | .x9, c | .x10, c | .x11, c | .x12, c | .x13, c | .x14, c | .x15, c | .x16, c
  | .x17, c | .x18, c | .x19, c | .x20, c | .x21, c | .x22, c | .x23, c | .x24, c
  | .x25, c | .x26, c | .x27, c | .x28, c | .x29, c | .x30, c | .x31, c
  | .PCC, c | .nextPCC, c | .ddc, c
  | .mtvec_y, c | .stvec_y, c | .mepc_y, c | .sepc_y, c
  | .mscratch_y, c | .sscratch_y, c | .mtidc, c | .stidc, c | .utidc, c => Auth.holds c
  | _, _ => True

/-- Every capability register in `s` (both unprivileged and privileged CSRs) is bounded by `Auth`. -/
def AllCapsBoundedBy (Auth : AuthoritySet) (s : State) : Prop :=
  ∀ (r : Register) (v : RegisterType r), s.regs.get? r = some v → AllCapRegBounded Auth r v

theorem regOnly_allCapsBoundedBy (Auth : AuthoritySet) : RegOnlyInv (AllCapsBoundedBy Auth) :=
  fun _ _ hregs h r v hget => h r v (hregs ▸ hget)

theorem allCapsBoundedBy_to_stateBoundedBy {Auth : AuthoritySet} {s : State}
    (h : AllCapsBoundedBy Auth s) : StateBoundedBy Auth s := by
  intro r v hget
  have hr := h r v hget
  cases r with
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 | x16
  | x17 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31
  | PCC | nextPCC | ddc => exact hr
  | mtvec_y | stvec_y | mepc_y | sepc_y | mscratch_y | sscratch_y | mtidc | stidc | utidc =>
    exact Auth.wellFormed v hr
  | _ => trivial

theorem writeReg_allBounded (Auth : AuthoritySet) (r : Register)
    (v : RegisterType r) (hv : AllCapRegBounded Auth r v) :
    PreservesInv (AllCapsBoundedBy Auth) (writeReg r v) (fun _ => True) := by
  intro s _ s' hinv hrun
  simp only [LeanRV64D.writeReg, PreSail.writeReg, EStateM.run, modify, modifyGet,
             MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hrun
  obtain ⟨_, rfl⟩ := hrun
  refine ⟨fun r' v' hget => ?_, trivial⟩
  dsimp only at hget; rw [Std.ExtDHashMap.get?_insert] at hget
  split at hget
  · rename_i hbeq; have heq : r = r' := by simpa [beq_iff_eq] using hbeq
    subst heq; simp only [cast_eq, Option.some.injEq] at hget; subst hget; exact hv
  · exact hinv r' v' hget

theorem readReg_allBounded (Auth : AuthoritySet) (r : Register) :
    PreservesInv (AllCapsBoundedBy Auth) (readReg r) (fun v => AllCapRegBounded Auth r v) := by
  intro s v s' hinv hrun
  obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
  exact ⟨hinv, hinv r v hget⟩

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

/-- Bundled full-state capability invariant shared by `StateWellFormed` (`AllCapInv.wf`)
    and `AllCapsBoundedBy Auth` (`AllCapInv.bounded Auth`). -/
structure AllCapInv where
  inv : State → Prop
  cap : Capability → Prop
  regOnly : RegOnlyInv inv
  untagged : ∀ c, c.tag = false → cap c
  downward : ∀ c1 c2, cap c2 → capWellFormed c1 → capLeq c1 c2 → cap c1
  readY : ∀ r : YlenReg, PreservesInv inv r.read cap
  writeY : ∀ (r : YlenReg) (v : Capability), cap v → PreservesInv inv (r.write v) (fun _ => True)

def AllCapInv.wf : AllCapInv where
  inv := StateWellFormed
  cap := capWellFormed
  regOnly := regOnly_stateWellFormed
  untagged _ h := capWellFormed_of_tag_false h
  downward _ _ _ hwf _ := hwf
  readY r := by cases r <;> apply PreservesWF.readReg
  writeY r v hv := by cases r <;> (apply PreservesWF.writeReg; exact hv)

def AllCapInv.bounded (Auth : AuthoritySet) : AllCapInv where
  inv := AllCapsBoundedBy Auth
  cap := Auth.holds
  regOnly := regOnly_allCapsBoundedBy Auth
  untagged := Auth.untagged
  downward c1 c2 hc2 _ hle := Auth.downward c1 c2 hc2 hle
  readY r := by cases r <;> apply readReg_allBounded Auth
  writeY r v hv := by cases r <;> (apply writeReg_allBounded Auth; exact hv)

theorem AllCapInv.lift (A : AllCapInv) {α : Type} {m : SailM α} {P : α → Prop}
    (h : PreservesRegs m P) : PreservesInv A.inv m P := h.toPreservesInv A.regOnly

/-! ### 2. Pure CSR & Alignment Helpers -/

private theorem capLeq_clearTagIf_trans {c v : Capability} (hle : capLeq c v) (cond : Bool) :
    capLeq (clearTagIf c cond) v := by
  intro ht'
  unfold clearTagIf at ht'
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true'] at ht'
  have heq : clearTagIf c cond = c := by cases c; simp [clearTagIf, Functions.not, ht'.2]
  rw [heq]; exact hle ht'.1

/-- `setCapAddrChecked c addr false` ALWAYS produces an unsealed capability
    whenever the output tag is set (because `allowSealedUnchanged = false`). -/
theorem preservesRegs_setCapAddrChecked_unsealed (c : Capability) (addr : BitVec 64) :
    PreservesRegs (setCapAddrChecked c addr false)
      (fun c' => capWellFormed c' ∧ (c'.tag = true → c'.sealed = false) ∧ capLeq c' c) := by
  intro s c' s' hrun
  have ⟨hs, hwf, hle⟩ := preservesRegs_setCapAddrChecked c addr false s c' s' hrun
  refine ⟨hs, hwf, fun ht' => ?_, hle⟩
  unfold setCapAddrChecked at hrun
  sail_step hrun => p, s1, hset
  have ⟨_, hnew, _⟩ := preservesRegs_setCapAddr c addr s p s1 hset
  obtain ⟨rfl, _⟩ := pure_ok_iff.mp hrun
  unfold clearTagIf capIsSealed at ht' ⊢
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff] at ht'
  rw [hnew]
  rcases ht'.2.2.1 with h | h
  · exact h
  · simp at h

private theorem preservesRegs_internal_error {α : Type} (f : String) (l : Int) (msg : String) (P : α → Prop) :
    PreservesRegs (internal_error f l msg : SailM α) P :=
  fun _ _ _ h => False.elim (internal_error_not_ok h)

private theorem preservesInv_internal_error {I : State → Prop} {α : Type} (f : String) (l : Int) (msg : String) (P : α → Prop) :
    PreservesInv I (internal_error f l msg : SailM α) P :=
  fun _ _ _ _ h => False.elim (internal_error_not_ok h)

private theorem preservesRegs_currentlyEnabled_Sscofpmf :
    PreservesRegs (currentlyEnabled extension.Ext_Sscofpmf) (fun _ => True) := by
  have hzicsr : PreservesRegs (currentlyEnabled extension.Ext_Zicsr) (fun _ => True) := by
    rw [currentlyEnabled.eq_def]; exact PreservesRegs.pure trivial
  have hzihpm : PreservesRegs (currentlyEnabled extension.Ext_Zihpm) (fun _ => True) := by
    rw [currentlyEnabled.eq_def]; exact PreservesRegs.andM (PreservesRegs.pure trivial) hzicsr
  rw [currentlyEnabled.eq_def]; exact PreservesRegs.andM (PreservesRegs.pure trivial) hzihpm

private theorem preservesRegs_currentlyEnabled_Zca_csr :
    PreservesRegs (currentlyEnabled extension.Ext_Zca) (fun _ => True) := by
  have hc : PreservesRegs (currentlyEnabled extension.Ext_C) (fun _ => True) := by
    rw [currentlyEnabled.eq_def]
    exact PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ => PreservesRegs.pure trivial)
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind hc fun _ _ => PreservesRegs.pure trivial)

/-- `align_pc` preserves registers and clears bit 0. -/
theorem preservesRegs_align_pc (addr : BitVec 64) :
    PreservesRegs (align_pc addr) (fun a => BitVec.access a 0 = 0#1) := by
  unfold align_pc
  refine PreservesRegs.bind preservesRegs_currentlyEnabled_Zca_csr fun b _ => ?_
  cases b with
  | true =>
    refine PreservesRegs.pure (Q := fun a => BitVec.access a 0 = 0#1) ?_
    have hbit : (BitVec.update addr 0 0#1)[0] = false := by
      simp only [BitVec.update, Sail.BitVec.updateSubrange']; bv_decide
    simp [BitVec.access, hbit]
  | false =>
    refine PreservesRegs.pure (Q := fun a => BitVec.access a 0 = 0#1) ?_
    have hbit : (BitVec.updateSubrange addr 1 0 (zeros (n := 2)))[0] = false := by
      change (BitVec.updateSubrange addr 1 0 0#2)[0] = false
      simp only [BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
    simp [BitVec.access, hbit]

private theorem preservesRegs_tvec_base_addr (m : BitVec 64) :
    PreservesRegs (tvec_base_addr m) (fun _ => True) := by
  unfold tvec_base_addr
  cases trapVectorMode_bits_forwards (_get_Mtvec_Mode m)
  · exact PreservesRegs.pure trivial
  · exact PreservesRegs.pure trivial
  · exact preservesRegs_internal_error _ _ _ _

private def isYlenCsrAddr (csr : BitVec 12) : Prop :=
  csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
  csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
  csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12

private theorem preservesRegs_csr_id_write_callback_ylen (csr : BitVec 12) (addr : BitVec 64)
    (h : isYlenCsrAddr csr) : PreservesRegs (csr_id_write_callback csr addr) (fun _ => True) := by
  unfold csr_id_write_callback
  have ⟨_, hname⟩ : ∃ name, csr_name_map_forwards csr = pure name := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨"mtvec", rfl⟩
    · exact ⟨"mscratch", rfl⟩
    · exact ⟨"mepc", rfl⟩
    · exact ⟨"stvec", rfl⟩
    · exact ⟨"sscratch", rfl⟩
    · exact ⟨"sepc", rfl⟩
    · exact ⟨"ddc", rfl⟩
    · exact ⟨"mtidc", rfl⟩
    · exact ⟨"stidc", rfl⟩
    · exact ⟨"utidc", rfl⟩
  rw [hname]
  exact PreservesRegs.bind (PreservesRegs.pure (Q := fun _ => True) trivial) fun _ _ => PreservesRegs.pure trivial

/-! ### 3. `mtvec` / `stvec` (`tvec_y_vector_range_check`, `legalize_tvec_y`, `set_mtvec*`, `set_stvec*`) -/

/-- `tvec_y_vector_range_check tvec` preserves registers and ONLY ever clears `tvec.tag`. -/
theorem preservesRegs_tvec_y_vector_range_check (tvec : Capability) :
    PreservesRegs (tvec_y_vector_range_check tvec) (fun t' => ∃ cond : Bool, t' = clearTagIf tvec cond) := by
  unfold tvec_y_vector_range_check
  refine PreservesRegs.bind (preservesRegs_tvec_base_addr (Mk_Mtvec tvec.address)) fun baseAddr _ => ?_
  refine PreservesRegs.bind (preservesRegs_setCapAddr tvec baseAddr) fun ⟨rep1, _⟩ _ => ?_
  dsimp only; split
  · exact PreservesRegs.pure ⟨Functions.not rep1, rfl⟩
  · refine PreservesRegs.bind preservesRegs_currentlyEnabled_Sscofpmf fun b _ => ?_
    cases b <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine PreservesRegs.bind (P := fun _ => True) ?_ fun maxAddr _ => ?_
      · cases tvec_addr _ _ with
        | some _ => exact PreservesRegs.pure trivial
        | none => exact preservesRegs_internal_error _ _ _ _
      · refine PreservesRegs.bind (preservesRegs_setCapAddr _ maxAddr) fun ⟨_, c⟩ _ => ?_
        dsimp only
        refine PreservesRegs.bind
          (PreservesRegs.orM (PreservesRegs.pure trivial)
            (PreservesRegs.bind (preservesRegs_convertInvalidAddrCap c) fun _ _ => PreservesRegs.pure trivial)) fun cond2 _ => ?_
        exact PreservesRegs.pure ⟨Functions.not rep1 || cond2,
          by cases tvec; simp [clearTagIf, Functions.not, Bool.not_or, Bool.and_assoc]⟩)

/-- **Input-Agnostic `mtvec` / `stvec` Legalization Theorem**:
    For ANY old `o` and ANY input `v` (even malformed or sealed!), `legalize_tvec_y o v`
    returns a well-formed, unsealed-if-tagged capability `t'` with `capLeq t' v`. -/
theorem preservesRegs_legalize_tvec_y (o v : Capability) :
    PreservesRegs (legalize_tvec_y o v)
      (fun t' => capWellFormed t' ∧ (t'.tag = true → t'.sealed = false) ∧ capLeq t' v) := by
  unfold legalize_tvec_y
  refine PreservesRegs.bind (preservesRegs_setCapAddrChecked_unsealed v _) fun c1 ⟨hwf1, huns1, hle1⟩ => ?_
  refine (preservesRegs_tvec_y_vector_range_check c1).weaken fun t' ⟨cond, ht'⟩ => ?_
  subst ht'
  refine ⟨capWellFormed_clearTagIf hwf1 cond, fun ht => ?_, capLeq_clearTagIf_trans hle1 cond⟩
  unfold clearTagIf at ht; simp only [Bool.and_eq_true] at ht; exact huns1 ht.1

private theorem set_tvec_y_inv (A : AllCapInv) (r : YlenReg) (value : Capability) (hv : A.cap value) :
    PreservesInv A.inv
      (do let old ← r.read; let v1 ← convertInvalidAddrCap value
          let t' ← legalize_tvec_y old v1; r.write t') (fun _ => True) := by
  refine PreservesInv.bind (A.readY r) fun _ _ => ?_
  refine PreservesInv.bind (A.lift (preservesRegs_convertInvalidAddrCap value)) fun v1 hv1 => ?_
  subst hv1
  refine PreservesInv.bind (A.lift (preservesRegs_legalize_tvec_y _ v1)) fun t' ⟨hwf', _, hle⟩ => ?_
  exact A.writeY r t' (A.downward t' v1 hv hwf' hle)

private theorem set_tvec_xlen_inv (A : AllCapInv) (r : YlenReg) (value : BitVec 64) :
    PreservesInv A.inv
      (do let old1 ← r.read
          let new_addr := legalize_tvec (Mk_Mtvec old1.address) value
          let old2 ← r.read
          let c1 ← setCapCSRAddr old2 new_addr
          let t' ← tvec_y_vector_range_check c1
          r.write t') (fun _ => True) := by
  refine PreservesInv.bind (A.readY r) fun _ _ => ?_
  refine PreservesInv.bind (A.readY r) fun old2 hold2 => ?_
  refine PreservesInv.bind (A.lift (preservesRegs_setCapCSRAddr old2 _)) fun c1 ⟨hwf1, hle1⟩ => ?_
  refine PreservesInv.bind (A.lift (preservesRegs_tvec_y_vector_range_check c1)) fun t' ⟨cond, ht'⟩ => ?_
  subst ht'
  exact A.writeY r _ (A.downward _ old2 hold2 (capWellFormed_clearTagIf hwf1 cond) (capLeq_clearTagIf_trans hle1 cond))

theorem set_mtvec_y_wf (value : Capability) : PreservesWF (set_mtvec_y value) (fun _ => True) := by
  unfold set_mtvec_y
  refine PreservesInv.bind (PreservesWF.readReg Register.mtvec_y) fun _ _ => ?_
  refine PreservesInv.bind (AllCapInv.wf.lift (preservesRegs_convertInvalidAddrCap value)) fun v1 _ => ?_
  refine PreservesInv.bind (AllCapInv.wf.lift (preservesRegs_legalize_tvec_y _ v1)) fun t' ⟨hwf', _, _⟩ => ?_
  exact PreservesWF.writeReg Register.mtvec_y t' hwf'

theorem set_stvec_y_wf (value : Capability) : PreservesWF (set_stvec_y value) (fun _ => True) := by
  unfold set_stvec_y
  refine PreservesInv.bind (PreservesWF.readReg Register.stvec_y) fun _ _ => ?_
  refine PreservesInv.bind (AllCapInv.wf.lift (preservesRegs_convertInvalidAddrCap value)) fun v1 _ => ?_
  refine PreservesInv.bind (AllCapInv.wf.lift (preservesRegs_legalize_tvec_y _ v1)) fun t' ⟨hwf', _, _⟩ => ?_
  exact PreservesWF.writeReg Register.stvec_y t' hwf'

theorem set_mtvec_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_mtvec_y value) (fun _ => True) :=
  set_tvec_y_inv (.bounded Auth) .mtvec_y value hv

theorem set_stvec_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_stvec_y value) (fun _ => True) :=
  set_tvec_y_inv (.bounded Auth) .stvec_y value hv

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

private theorem set_next_pcc_allInv (A : AllCapInv) {pcc : Capability} (hpcc : A.cap pcc) :
    PreservesInv A.inv (set_next_pcc pcc) (fun _ => True) := by
  unfold set_next_pcc
  refine PreservesInv.bind (A.lift (preservesRegs_convertInvalidAddrCap pcc)) fun c' hc' => ?_
  subst hc'; exact A.writeY .nextPCC c' hpcc

/-- `prepare_trap_vector` ALWAYS preserves `StateWellFormed`. -/
theorem prepare_trap_vector_wf (p : Privilege) (c : BitVec 64) :
    PreservesWF (prepare_trap_vector p c) (fun _ => True) := by
  unfold prepare_trap_vector
  refine PreservesInv.bind (P := capWellFormed) ?_ fun tvec htvec => ?_
  · cases p with
    | Machine => exact PreservesWF.readReg Register.mtvec_y
    | Supervisor => exact PreservesWF.readReg Register.stvec_y
    | User => exact preservesInv_internal_error _ _ _ _
  · cases tvec_addr (Mk_Mtvec tvec.address) c with
    | none => exact preservesInv_internal_error _ _ _ _
    | some addr =>
      refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
      refine PreservesInv.bind (AllCapInv.wf.lift (PreservesRegs.readReg Register.debug_mode_active)) fun dbg _ => ?_
      cases dbg
      · simp only [Functions.not, Bool.not_false, ↓reduceIte]
        exact set_next_pcc_wf (capWellFormed_with_address htvec addr)
      · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact PreservesInv.pure trivial

/-- **Trap-Vector Monotonicity Precondition**:
    Because `prepare_trap_vector` writes `{ tvec with address := addr }` WITHOUT calling
    `setCapAddrChecked`, preserving `AllCapsBoundedBy Auth` requires `hpre` (unsealed +
    representable target address, maintained by `tvec_y_vector_range_check`). -/
theorem prepare_trap_vector_bounded (Auth : AuthoritySet) (p : Privilege) (c : BitVec 64)
    (hpre : ∀ tvec addr,
      tvec_addr (Mk_Mtvec tvec.address) c = some addr →
      tvec.tag = true → Auth.holds tvec →
      tvec.sealed = false ∧ capBounds { tvec with address := addr } = capBounds tvec) :
    PreservesInv (AllCapsBoundedBy Auth) (prepare_trap_vector p c) (fun _ => True) := by
  unfold prepare_trap_vector
  refine PreservesInv.bind (P := Auth.holds) ?_ fun tvec htvec => ?_
  · cases p with
    | Machine => exact readReg_allBounded Auth Register.mtvec_y
    | Supervisor => exact readReg_allBounded Auth Register.stvec_y
    | User => exact preservesInv_internal_error _ _ _ _
  · cases hta : tvec_addr (Mk_Mtvec tvec.address) c with
    | none => exact preservesInv_internal_error _ _ _ _
    | some addr =>
      have hauth' : Auth.holds { tvec with address := addr } := by
        refine Auth.downward _ tvec htvec fun ht => ?_
        have ⟨huns, hb_eq⟩ := hpre tvec addr hta ht htvec
        have hwf := Auth.wellFormed tvec htvec
        obtain ⟨b, t, hbt⟩ := Auth.hasBounds tvec htvec ht
        obtain ⟨p0, hp0, _⟩ := capPackedPerms_some_of_wf hwf ht
        exact ⟨ht, capWellFormed_with_address hwf addr, hwf,
               ⟨b, t, b, t, hb_eq.trans hbt, hbt, Nat.le_refl b, Nat.le_refl t⟩,
               ⟨_, _, hp0, hp0, permsLeq_refl _⟩, Nat.le_refl _, fun hs => by rw [huns] at hs; cases hs⟩
      refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
      refine PreservesInv.bind ((AllCapInv.bounded Auth).lift (PreservesRegs.readReg Register.debug_mode_active)) fun dbg _ => ?_
      cases dbg
      · simp only [Functions.not, Bool.not_false, ↓reduceIte]; exact set_next_pcc_allInv (.bounded Auth) hauth'
      · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact PreservesInv.pure trivial

/-! ### 5. `mepc` / `sepc` Read & Write Legalization (PR #20 `d335160`) -/

private theorem get_epc_y_inv (A : AllCapInv) (r : YlenReg) :
    PreservesInv A.inv (do let c1 ← r.read; let c2 ← r.read; setCapAddrChecked c1 (← align_pc c2.address) true) A.cap := by
  refine PreservesInv.bind (A.readY r) fun c1 hc1 => ?_
  refine PreservesInv.bind (A.readY r) fun c2 _ => ?_
  refine PreservesInv.bind (A.lift (preservesRegs_align_pc c2.address)) fun al _ => ?_
  exact (A.lift (preservesRegs_setCapAddrChecked c1 al true)).weaken
    fun c' ⟨hwf', hle⟩ => A.downward c' c1 hc1 hwf' hle

theorem get_mepc_y_wf : PreservesWF (get_mepc_y ()) capWellFormed := get_epc_y_inv .wf .mepc_y
theorem get_sepc_y_wf : PreservesWF (get_sepc_y ()) capWellFormed := get_epc_y_inv .wf .sepc_y
theorem get_mepc_y_bounded (Auth : AuthoritySet) : PreservesInv (AllCapsBoundedBy Auth) (get_mepc_y ()) Auth.holds :=
  get_epc_y_inv (.bounded Auth) .mepc_y
theorem get_sepc_y_bounded (Auth : AuthoritySet) : PreservesInv (AllCapsBoundedBy Auth) (get_sepc_y ()) Auth.holds :=
  get_epc_y_inv (.bounded Auth) .sepc_y

/-- `get_mepc_y` returns a capability whose address has bit 0 cleared (PR #20 `d335160`). -/
theorem get_mepc_y_aligns_bit0 :
    PreservesRegs (get_mepc_y ()) (fun c => BitVec.access c.address 0 = 0#1) := by
  unfold get_mepc_y
  refine PreservesRegs.bind (PreservesRegs.readReg Register.mepc_y) fun c1 _ => ?_
  refine PreservesRegs.bind (PreservesRegs.readReg Register.mepc_y) fun c2 _ => ?_
  refine PreservesRegs.bind (preservesRegs_align_pc c2.address) fun al hal => ?_
  exact (preservesRegs_setCapAddrChecked_full c1 al true).weaken fun _ ⟨_, _, haddr⟩ => by rw [haddr]; exact hal

private theorem set_epc_y_inv (A : AllCapInv) (r : YlenReg) (value : Capability) (hv : A.cap value) :
    PreservesInv A.inv
      (do let v1 ← convertInvalidAddrCap value; let c' ← legalize_epc_y v1; r.write c')
      (fun _ => True) := by
  unfold legalize_epc_y
  refine PreservesInv.bind (A.lift (preservesRegs_convertInvalidAddrCap value)) fun v1 hv1 => ?_
  subst hv1
  refine PreservesInv.bind (A.lift (preservesRegs_setCapAddrChecked v1 _ true)) fun c' ⟨hwf', hle⟩ => ?_
  exact A.writeY r c' (A.downward c' v1 hv hwf' hle)

theorem set_mepc_y_wf (value : Capability) : PreservesWF (set_mepc_y value) (fun _ => True) := by
  unfold set_mepc_y legalize_epc_y
  refine PreservesInv.bind (AllCapInv.wf.lift (preservesRegs_convertInvalidAddrCap value)) fun v1 _ => ?_
  refine PreservesInv.bind (AllCapInv.wf.lift (preservesRegs_setCapAddrChecked v1 _ true)) fun c' ⟨hwf', _⟩ => ?_
  exact PreservesWF.writeReg Register.mepc_y c' hwf'

theorem set_sepc_y_wf (value : Capability) : PreservesWF (set_sepc_y value) (fun _ => True) := by
  unfold set_sepc_y legalize_epc_y
  refine PreservesInv.bind (AllCapInv.wf.lift (preservesRegs_convertInvalidAddrCap value)) fun v1 _ => ?_
  refine PreservesInv.bind (AllCapInv.wf.lift (preservesRegs_setCapAddrChecked v1 _ true)) fun c' ⟨hwf', _⟩ => ?_
  exact PreservesWF.writeReg Register.sepc_y c' hwf'

theorem set_mepc_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_mepc_y value) (fun _ => True) :=
  set_epc_y_inv (.bounded Auth) .mepc_y value hv

theorem set_sepc_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_sepc_y value) (fun _ => True) :=
  set_epc_y_inv (.bounded Auth) .sepc_y value hv

/-! ### 6. All 10 YLEN CSRs (`write_ylen_csr`, `write_ylen_csr_with_xlen`) -/

private theorem write_ylen_csr_inv (A : AllCapInv) (csr : BitVec 12) (value : Capability)
    (hstripped : A.cap { value with tag := (value.tag && Functions.not
      (boundsMalformed value || (permsMalformed value || Functions.not (capReservedValid value)))) }) :
    PreservesInv A.inv (write_ylen_csr csr value) (fun _ => True) := by
  unfold write_ylen_csr
  let stripped := { value with tag := (value.tag && Functions.not
    (boundsMalformed value || (permsMalformed value || Functions.not (capReservedValid value)))) }
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    A.lift (preservesRegs_csr_id_write_callback_ylen csr res.address hcsr)
  have hret : ∀ (r : YlenReg) (m : SailM Unit),
      isYlenCsrAddr csr → PreservesInv A.inv m (fun _ => True) →
      PreservesInv A.inv (do m; r.read) (fun _ => isYlenCsrAddr csr) :=
    fun r m hcsr hm => PreservesInv.bind hm fun _ _ => (A.readY r).weaken fun _ _ => hcsr
  split
  · exact hret .mtvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_y_inv A .mtvec_y stripped hstripped)
  · exact hret .mscratch_y _ (by simp [isYlenCsrAddr]) (A.writeY .mscratch_y stripped hstripped)
  · exact hret .mepc_y _ (by simp [isYlenCsrAddr]) (set_epc_y_inv A .mepc_y stripped hstripped)
  · exact hret .stvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_y_inv A .stvec_y stripped hstripped)
  · exact hret .sscratch_y _ (by simp [isYlenCsrAddr]) (A.writeY .sscratch_y stripped hstripped)
  · exact hret .sepc_y _ (by simp [isYlenCsrAddr]) (set_epc_y_inv A .sepc_y stripped hstripped)
  · refine hret .ddc _ (by simp [isYlenCsrAddr]) ?_
    unfold set_ddc
    refine PreservesInv.bind (A.lift (preservesRegs_convertInvalidAddrCap stripped)) fun _ hc' => ?_
    rw [hc']; exact A.writeY .ddc stripped hstripped
  · exact hret .mtidc _ (by simp [isYlenCsrAddr]) (A.writeY .mtidc stripped hstripped)
  · exact hret .stidc _ (by simp [isYlenCsrAddr]) (A.writeY .stidc stripped hstripped)
  · exact hret .utidc _ (by simp [isYlenCsrAddr]) (A.writeY .utidc stripped hstripped)
  · exact preservesInv_internal_error _ _ _ _

/-- **Input-Agnostic Well-Formedness for ALL 10 YLEN CSR Writes**:
    Even if `value` is malformed, `write_ylen_csr csr value` strips its tag before writing. -/
theorem write_ylen_csr_wf (csr : BitVec 12) (value : Capability) :
    PreservesWF (write_ylen_csr csr value) (fun _ => True) := by
  refine write_ylen_csr_inv .wf csr value fun ht => ?_
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true',
             Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
  change capIsMalformed value = false
  unfold capIsMalformed; simp [Functions.not, ht.2.1, ht.2.2.1, ht.2.2.2]

/-- **Full-State Monotonicity for ALL 10 YLEN CSR Writes**. -/
theorem write_ylen_csr_bounded (Auth : AuthoritySet) (csr : BitVec 12) (value : Capability)
    (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (write_ylen_csr csr value) (fun _ => True) := by
  refine write_ylen_csr_inv (.bounded Auth) csr value ?_
  cases hst : (boundsMalformed value || (permsMalformed value || Functions.not (capReservedValid value)))
  · have : { value with tag := value.tag && Functions.not false } = value := by cases value; simp [Functions.not]
    rw [this]; exact hv
  · exact Auth.untagged _ (by simp [Functions.not])

private theorem write_ylen_csr_with_xlen_inv (A : AllCapInv) (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv A.inv (write_ylen_csr_with_xlen csr value) (fun _ => True) := by
  unfold write_ylen_csr_with_xlen
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    A.lift (preservesRegs_csr_id_write_callback_ylen csr res.address hcsr)
  have hret : ∀ (r : YlenReg) (m : SailM Unit),
      isYlenCsrAddr csr → PreservesInv A.inv m (fun _ => True) →
      PreservesInv A.inv (do m; r.read) (fun _ => isYlenCsrAddr csr) :=
    fun r m hcsr hm => PreservesInv.bind hm fun _ _ => (A.readY r).weaken fun _ _ => hcsr
  have haddr : ∀ (r : YlenReg) (a : BitVec 64),
      PreservesInv A.inv (do let c ← r.read; r.write (← setCapAddrChecked c a false)) (fun _ => True) :=
    fun r a => PreservesInv.bind (A.readY r) fun c hc =>
      PreservesInv.bind (A.lift (preservesRegs_setCapAddrChecked c a false)) fun c' ⟨hwf', hle⟩ =>
        A.writeY r c' (A.downward c' c hc hwf' hle)
  have hcsr_addr : ∀ (r : YlenReg) (a : BitVec 64),
      PreservesInv A.inv (do let c ← r.read; r.write (← setCapCSRAddr c a)) (fun _ => True) :=
    fun r a => PreservesInv.bind (A.readY r) fun c hc =>
      PreservesInv.bind (A.lift (preservesRegs_setCapCSRAddr c a)) fun c' ⟨hwf', hle⟩ =>
        A.writeY r c' (A.downward c' c hc hwf' hle)
  split
  · exact hret .mtvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_xlen_inv A .mtvec_y value)
  · exact hret .mscratch_y _ (by simp [isYlenCsrAddr]) (haddr .mscratch_y value)
  · exact hret .mepc_y _ (by simp [isYlenCsrAddr]) (hcsr_addr .mepc_y _)
  · exact hret .stvec_y _ (by simp [isYlenCsrAddr]) (set_tvec_xlen_inv A .stvec_y value)
  · exact hret .sscratch_y _ (by simp [isYlenCsrAddr]) (haddr .sscratch_y value)
  · exact hret .sepc_y _ (by simp [isYlenCsrAddr]) (hcsr_addr .sepc_y _)
  · exact hret .ddc _ (by simp [isYlenCsrAddr]) (hcsr_addr .ddc _)
  · exact hret .mtidc _ (by simp [isYlenCsrAddr]) (haddr .mtidc value)
  · exact hret .stidc _ (by simp [isYlenCsrAddr]) (haddr .stidc value)
  · exact hret .utidc _ (by simp [isYlenCsrAddr]) (haddr .utidc value)
  · exact preservesInv_internal_error _ _ _ _

/-- **Well-Formedness for ALL 10 XLEN Writes to YLEN CSRs** (`write_ylen_csr_with_xlen`). -/
theorem write_ylen_csr_with_xlen_wf (csr : BitVec 12) (value : BitVec 64) :
    PreservesWF (write_ylen_csr_with_xlen csr value) (fun _ => True) :=
  write_ylen_csr_with_xlen_inv .wf csr value

/-- **Full-State Monotonicity for ALL 10 XLEN Writes to YLEN CSRs** (`write_ylen_csr_with_xlen`). -/
theorem write_ylen_csr_with_xlen_bounded (Auth : AuthoritySet) (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedBy Auth) (write_ylen_csr_with_xlen csr value) (fun _ => True) :=
  write_ylen_csr_with_xlen_inv (.bounded Auth) csr value

/-! ### 7. ASR Gating & TID CSR Enables (PR #30 `b583aa5`, PR #46 `aba69b1`, `575248c`) -/

/-- **Theorem (CHERI-MIPS Property 3 — `ASR` Enforcement, catching PR #30 `b583aa5`)**:
    For ANY non-Zstid CSR whose minimum privilege is above User, `check_CSR_ASR csr isWrite`
    returns `true` ONLY IF `pcc_access_system_regs ()` (`canASR PCC`) is `true`! -/
theorem check_CSR_ASR_priv_requires_asr (csr : BitVec 12) (isWrite : Bool)
    (hnot_u : check_CSR_priv csr Privilege.User = false)
    (hnot_tid : ∀ s b s', (is_zstid_csr csr).run s = EStateM.Result.ok b s' → b = false) :
    ∀ s res s',
      (check_CSR_ASR csr isWrite).run s = EStateM.Result.ok res s' →
      res = true →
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
    check_CSR_priv 0x305#12 Privilege.User = false ∧
    check_CSR_priv 0x105#12 Privilege.User = false ∧
    check_CSR_priv 0x341#12 Privilege.User = false ∧
    check_CSR_priv 0x141#12 Privilege.User = false ∧
    check_CSR_priv 0x340#12 Privilege.User = false ∧
    check_CSR_priv 0x140#12 Privilege.User = false := by decide

theorem is_CSR_defined_ddc_eq : is_CSR_defined 0x03F#12 = cheri_registers_enabled () := rfl
theorem is_CSR_defined_mtidc_eq : is_CSR_defined 0x37F#12 = cheri_registers_enabled () := rfl
theorem is_CSR_defined_stidc_eq :
    is_CSR_defined 0x17F#12 = ((cheri_registers_enabled ()) <&&> (do (currentlyEnabled extension.Ext_S))) := rfl
theorem is_CSR_defined_utidc_eq :
    is_CSR_defined 0x07F#12 = ((cheri_registers_enabled ()) <&&> (do (currentlyEnabled extension.Ext_U))) := rfl

end CheriProofs
