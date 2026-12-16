/-
  CheriProofs.CsrAndTraps
  =======================
  Formal security proofs for CHERI capability CSRs (`mtvec`, `stvec`, `mepc`, `sepc`,
  `mscratch`, `sscratch`, `ddc`, `mtidc`, `stidc`, `utidc`), CSR access/ASR/enable
  checks (`check_CSR_ASR`, `is_CSR_defined`, `write_ylen_csr`, `write_ylen_csr_with_xlen`),
  and trap/xRET transitions (`prepare_trap_vector`, `get_mepc_y`, `get_sepc_y`).

  Directly addresses:
  - `mtvec` / `stvec` (`set_mtvec`, `set_mtvec_y`, `legalize_tvec_y`,
    `tvec_y_vector_range_check`, `prepare_trap_vector`), including the exact
    representability and unsealedness precondition that `prepare_trap_vector`'s
    `{ tvec with address := addr }` relies on.
  - Past bug fixes:
    - PR #20 (`d335160`): read-side alignment legalization in `get_mepc_y` / `get_sepc_y`.
    - PR #30 (`b583aa5`): `check_CSR_ASR` enforcing `ASR` on privileged CSRs.
    - PR #46 (`aba69b1`) & `575248c`: `is_CSR_defined` gating `stidc`/`utidc`/`mtidc`/`ddc`.
-/

import CheriProofs.StateTransitions
import LeanRV64D.RiscvInstsZicsr

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Full-State Authority Bound (`AllCapsBoundedBy`, covering GPRs + ALL 10 YLEN CSRs) -/

/-- Stronger per-register authority predicate: EVERY capability register in the machine
    (GPRs, `PCC`, `nextPCC`, `ddc`, AND all 9 privileged capability CSRs `mtvec_y`, `stvec_y`,
    `mepc_y`, `sepc_y`, `mscratch_y`, `sscratch_y`, `mtidc`, `stidc`, `utidc`) lies in `Auth`. -/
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

theorem regOnly_allCapsBoundedBy (Auth : AuthoritySet) :
    RegOnlyInv (AllCapsBoundedBy Auth) := by
  intro s1 s2 hregs h r v hget
  rw [← hregs] at hget
  exact h r v hget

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
  dsimp only at hget
  rw [Std.ExtDHashMap.get?_insert] at hget
  split at hget
  · rename_i hbeq
    have heq : r = r' := by simpa [beq_iff_eq] using hbeq
    subst heq
    simp only [cast_eq, Option.some.injEq] at hget
    subst hget
    exact hv
  · exact hinv r' v' hget

theorem readReg_allBounded (Auth : AuthoritySet) (r : Register) :
    PreservesInv (AllCapsBoundedBy Auth) (readReg r) (fun v => AllCapRegBounded Auth r v) := by
  intro s v s' hinv hrun
  simp only [LeanRV64D.readReg, PreSail.readReg, EStateM.run, Bind.bind, EStateM.bind,
             get, getThe, MonadStateOf.get, EStateM.get] at hrun
  cases hget : s.regs.get? r with
  | none =>
    rw [hget] at hrun
    simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
  | some val =>
    rw [hget] at hrun
    simp only [Pure.pure, EStateM.pure] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hinv, hinv r v hget⟩

/-- Helper: `clearTagIf` composes cleanly on the left of `capLeq`. -/
private theorem capLeq_clearTagIf_trans {c v : Capability} (hle : capLeq c v) (cond : Bool) :
    capLeq (clearTagIf c cond) v := by
  intro ht'
  unfold clearTagIf at ht'
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true'] at ht'
  obtain ⟨ht, hcond⟩ := ht'
  have heq : clearTagIf c cond = c := by
    cases c; simp [clearTagIf, Functions.not, hcond]
  rw [heq]
  exact hle ht

/-- Helper: `setCapAddrChecked c addr false` ALWAYS produces an unsealed capability
    whenever the output tag is set (because `allowSealedUnchanged = false`). -/
theorem preservesRegs_setCapAddrChecked_unsealed (c : Capability) (addr : BitVec 64) :
    PreservesRegs (setCapAddrChecked c addr false)
      (fun c' => capWellFormed c' ∧ (c'.tag = true → c'.sealed = false) ∧ capLeq c' c) := by
  intro s c' s' hrun
  have ⟨hs, hwf, hle⟩ := preservesRegs_setCapAddrChecked c addr false s c' s' hrun
  refine ⟨hs, hwf, ?_, hle⟩
  intro ht'
  unfold setCapAddrChecked at hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hrun
  cases hset : (setCapAddr c addr) s with
  | error _ _ => rw [hset] at hrun; cases hrun
  | ok p s1 =>
    have ⟨_, hnew, _⟩ := preservesRegs_setCapAddr c addr s p s1 hset
    rw [hset] at hrun
    cases hrun
    unfold clearTagIf capIsSealed at ht'
    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true',
               Bool.or_eq_false_iff, Bool.and_eq_false_iff] at ht'
    obtain ⟨_, _, hseal_f, _⟩ := ht'
    have hcs : c.sealed = false := by
      cases hseal_f with
      | inl h => exact h
      | inr h => simp at h
    rw [hnew]
    exact hcs

private theorem preservesRegs_internal_error {α : Type} (f : String) (l : Int) (msg : String)
    (P : α → Prop) : PreservesRegs (internal_error f l msg : SailM α) P := by
  intro s a s' hrun
  unfold internal_error at hrun
  simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
        throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

private theorem preservesInv_internal_error {I : State → Prop} {α : Type}
    (f : String) (l : Int) (msg : String) (P : α → Prop) :
    PreservesInv I (internal_error f l msg : SailM α) P := by
  intro s a s' _ hrun
  exact False.elim ((preservesRegs_internal_error f l msg (fun _ => False) s a s' hrun).2)

private theorem preservesRegs_currentlyEnabled_Sscofpmf :
    PreservesRegs (currentlyEnabled extension.Ext_Sscofpmf) (fun _ => True) := by
  have hzicsr : PreservesRegs (currentlyEnabled extension.Ext_Zicsr) (fun _ => True) := by
    rw [currentlyEnabled.eq_def]
    exact PreservesRegs.pure (Q := fun _ => True) trivial
  have hzihpm : PreservesRegs (currentlyEnabled extension.Ext_Zihpm) (fun _ => True) := by
    rw [currentlyEnabled.eq_def]
    exact PreservesRegs.andM (PreservesRegs.pure trivial) hzicsr
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial) hzihpm

private theorem preservesRegs_currentlyEnabled_Zca_csr :
    PreservesRegs (currentlyEnabled extension.Ext_Zca) (fun _ => True) := by
  have hc : PreservesRegs (currentlyEnabled extension.Ext_C) (fun _ => True) := by
    rw [currentlyEnabled.eq_def]
    refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
    exact PreservesRegs.bind (PreservesRegs.readReg _) (fun _ _ => PreservesRegs.pure trivial)
  rw [currentlyEnabled.eq_def]
  refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
  exact PreservesRegs.bind hc (fun _ _ => PreservesRegs.pure trivial)

/-- Helper: `align_pc` preserves registers and clears bit 0. -/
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
    have hz : (zeros (n := 2)) = 0#2 := rfl
    have hbit : (BitVec.updateSubrange addr 1 0 (zeros (n := 2)))[0] = false := by
      rw [hz]; simp only [BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
    simp [BitVec.access, hbit]

private theorem preservesRegs_tvec_base_addr (m : BitVec 64) :
    PreservesRegs (tvec_base_addr m) (fun _ => True) := by
  unfold tvec_base_addr
  cases trapVectorMode_bits_forwards (_get_Mtvec_Mode m)
  · exact PreservesRegs.pure trivial
  · exact PreservesRegs.pure trivial
  · exact preservesRegs_internal_error _ _ _ _

private theorem preservesRegs_hex_bits_12_forwards (reg : BitVec 12) :
    PreservesRegs (hex_bits_12_forwards reg) (fun _ => True) := by
  unfold hex_bits_12_forwards
  dsimp only
  split
  · exact PreservesRegs.pure trivial
  · intro s a s' hrun
    simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
          throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

private def isYlenCsrAddr (csr : BitVec 12) : Prop :=
  csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
  csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
  csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12

private theorem preservesRegs_csr_id_write_callback_ylen (csr : BitVec 12) (addr : BitVec 64)
    (h : isYlenCsrAddr csr) :
    PreservesRegs (csr_id_write_callback csr addr) (fun _ => True) := by
  unfold csr_id_write_callback
  have hpure : ∃ name, csr_name_map_forwards csr = pure name := by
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
  rcases hpure with ⟨_, hname⟩
  rw [hname]
  exact PreservesRegs.bind (PreservesRegs.pure (Q := fun _ => True) trivial) fun _ _ =>
    PreservesRegs.pure (Q := fun _ => True) trivial

/-! ### 2. `mtvec` / `stvec` (`tvec_y_vector_range_check`, `legalize_tvec_y`, `set_mtvec*`, `set_stvec*`) -/

/-- `tvec_y_vector_range_check tvec` preserves registers and ONLY ever clears `tvec.tag`
    (never mutates address, bounds, permissions, sealing, or reserved bits!). -/
theorem preservesRegs_tvec_y_vector_range_check (tvec : Capability) :
    PreservesRegs (tvec_y_vector_range_check tvec)
      (fun t' => ∃ cond : Bool, t' = clearTagIf tvec cond) := by
  unfold tvec_y_vector_range_check
  refine PreservesRegs.bind (preservesRegs_tvec_base_addr (Mk_Mtvec tvec.address)) fun baseAddr _ => ?_
  refine PreservesRegs.bind (preservesRegs_setCapAddr tvec baseAddr) fun p _ => ?_
  rcases p with ⟨rep1, _⟩
  dsimp only
  split
  · exact PreservesRegs.pure ⟨Functions.not rep1, rfl⟩
  · refine PreservesRegs.bind preservesRegs_currentlyEnabled_Sscofpmf fun b _ => ?_
    cases b <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine PreservesRegs.bind (P := fun _ => True) ?_ fun maxAddr _ => ?_
      · cases tvec_addr _ _ with
        | some _ => exact PreservesRegs.pure trivial
        | none => exact preservesRegs_internal_error _ _ _ _
      · refine PreservesRegs.bind (preservesRegs_setCapAddr _ maxAddr) fun p2 _ => ?_
        rcases p2 with ⟨rep2, c⟩
        dsimp only
        refine PreservesRegs.bind
          (PreservesRegs.orM (PreservesRegs.pure trivial)
            (PreservesRegs.bind (preservesRegs_convertInvalidAddrCap c) fun _ _ =>
              PreservesRegs.pure trivial)) fun cond2 _ => ?_
        refine PreservesRegs.pure ⟨Functions.not rep1 || cond2, ?_⟩
        cases tvec; simp [clearTagIf, Functions.not, Bool.not_or, Bool.and_assoc])

/-- **Input-Agnostic `mtvec` / `stvec` Legalization Theorem**:
    For ANY old `o` and ANY input capability `v` (even malformed or sealed!),
    `legalize_tvec_y o v` returns a capability `t'` that is:
    1. **Well-formed** (`capWellFormed t'`, no assumption on `v`!),
    2. **Unsealed whenever tagged** (`t'.tag = true → t'.sealed = false`), and
    3. **Monotonic** (`capLeq t' v`). -/
theorem preservesRegs_legalize_tvec_y (o v : Capability) :
    PreservesRegs (legalize_tvec_y o v)
      (fun t' => capWellFormed t' ∧ (t'.tag = true → t'.sealed = false) ∧ capLeq t' v) := by
  unfold legalize_tvec_y
  refine PreservesRegs.bind (preservesRegs_setCapAddrChecked_unsealed v _) fun c1 ⟨hwf1, huns1, hle1⟩ => ?_
  refine (preservesRegs_tvec_y_vector_range_check c1).weaken fun t' ⟨cond, ht'⟩ => ?_
  subst ht'
  refine ⟨capWellFormed_clearTagIf hwf1 cond, ?_, capLeq_clearTagIf_trans hle1 cond⟩
  intro ht
  unfold clearTagIf at ht
  simp only [Bool.and_eq_true] at ht
  exact huns1 ht.1

theorem set_mtvec_y_wf (value : Capability) :
    PreservesWF (set_mtvec_y value) (fun _ => True) := by
  unfold set_mtvec_y
  refine PreservesInv.bind (PreservesWF.readReg Register.mtvec_y) fun old _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap value).toPreservesInv regOnly_stateWellFormed) fun v1 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_legalize_tvec_y old v1).toPreservesInv regOnly_stateWellFormed) fun t' ⟨hwf', _, _⟩ => ?_
  exact PreservesWF.writeReg Register.mtvec_y t' hwf'

theorem set_mtvec_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_mtvec_y value) (fun _ => True) := by
  unfold set_mtvec_y
  refine PreservesInv.bind (readReg_allBounded Auth Register.mtvec_y) fun old _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap value).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun v1 hv1 => ?_
  subst hv1
  refine PreservesInv.bind
    ((preservesRegs_legalize_tvec_y old v1).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun t' ⟨_, _, hle⟩ => ?_
  exact writeReg_allBounded Auth Register.mtvec_y t' (Auth.downward t' v1 hv hle)

theorem set_stvec_y_wf (value : Capability) :
    PreservesWF (set_stvec_y value) (fun _ => True) := by
  unfold set_stvec_y
  refine PreservesInv.bind (PreservesWF.readReg Register.stvec_y) fun old _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap value).toPreservesInv regOnly_stateWellFormed) fun v1 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_legalize_tvec_y old v1).toPreservesInv regOnly_stateWellFormed) fun t' ⟨hwf', _, _⟩ => ?_
  exact PreservesWF.writeReg Register.stvec_y t' hwf'

theorem set_stvec_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_stvec_y value) (fun _ => True) := by
  unfold set_stvec_y
  refine PreservesInv.bind (readReg_allBounded Auth Register.stvec_y) fun old _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap value).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun v1 hv1 => ?_
  subst hv1
  refine PreservesInv.bind
    ((preservesRegs_legalize_tvec_y old v1).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun t' ⟨_, _, hle⟩ => ?_
  exact writeReg_allBounded Auth Register.stvec_y t' (Auth.downward t' v1 hv hle)

theorem set_mtvec_wf (value : BitVec 64) :
    PreservesWF (set_mtvec value) (fun _ => True) := by
  unfold set_mtvec
  refine PreservesInv.bind (PreservesWF.readReg Register.mtvec_y) fun old1 _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (PreservesWF.readReg Register.mtvec_y) fun old2 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_setCapCSRAddr old2 _).toPreservesInv regOnly_stateWellFormed) fun c1 ⟨hwf1, _⟩ => ?_
  refine PreservesInv.bind
    ((preservesRegs_tvec_y_vector_range_check c1).toPreservesInv regOnly_stateWellFormed) fun t' ⟨cond, ht'⟩ => ?_
  subst ht'
  exact PreservesWF.writeReg Register.mtvec_y _ (capWellFormed_clearTagIf hwf1 cond)

theorem set_mtvec_bounded (Auth : AuthoritySet) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedBy Auth) (set_mtvec value) (fun _ => True) := by
  unfold set_mtvec
  refine PreservesInv.bind (readReg_allBounded Auth Register.mtvec_y) fun old1 _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (readReg_allBounded Auth Register.mtvec_y) fun old2 hold2 => ?_
  refine PreservesInv.bind
    ((preservesRegs_setCapCSRAddr old2 _).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c1 ⟨_, hle1⟩ => ?_
  refine PreservesInv.bind
    ((preservesRegs_tvec_y_vector_range_check c1).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun t' ⟨cond, ht'⟩ => ?_
  subst ht'
  exact writeReg_allBounded Auth Register.mtvec_y _
    (Auth.downward _ old2 hold2 (capLeq_clearTagIf_trans hle1 cond))

theorem set_stvec_wf (value : BitVec 64) :
    PreservesWF (set_stvec value) (fun _ => True) := by
  unfold set_stvec
  refine PreservesInv.bind (PreservesWF.readReg Register.stvec_y) fun old1 _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (PreservesWF.readReg Register.stvec_y) fun old2 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_setCapCSRAddr old2 _).toPreservesInv regOnly_stateWellFormed) fun c1 ⟨hwf1, _⟩ => ?_
  refine PreservesInv.bind
    ((preservesRegs_tvec_y_vector_range_check c1).toPreservesInv regOnly_stateWellFormed) fun t' ⟨cond, ht'⟩ => ?_
  subst ht'
  exact PreservesWF.writeReg Register.stvec_y _ (capWellFormed_clearTagIf hwf1 cond)

theorem set_stvec_bounded (Auth : AuthoritySet) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedBy Auth) (set_stvec value) (fun _ => True) := by
  unfold set_stvec
  refine PreservesInv.bind (readReg_allBounded Auth Register.stvec_y) fun old1 _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (readReg_allBounded Auth Register.stvec_y) fun old2 hold2 => ?_
  refine PreservesInv.bind
    ((preservesRegs_setCapCSRAddr old2 _).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c1 ⟨_, hle1⟩ => ?_
  refine PreservesInv.bind
    ((preservesRegs_tvec_y_vector_range_check c1).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun t' ⟨cond, ht'⟩ => ?_
  subst ht'
  exact writeReg_allBounded Auth Register.stvec_y _
    (Auth.downward _ old2 hold2 (capLeq_clearTagIf_trans hle1 cond))

/-! ### 3. `prepare_trap_vector` (`mtvec_y` / `stvec_y` → `nextPCC`) -/

/-- `prepare_trap_vector` ALWAYS preserves `StateWellFormed` (changing `address` alone
    never introduces reserved bits or malformed bounds/permissions). -/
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
      refine PreservesInv.bind
        ((PreservesRegs.readReg Register.debug_mode_active).toPreservesInv regOnly_stateWellFormed) fun dbg _ => ?_
      cases dbg
      · simp only [Functions.not, Bool.not_false, ↓reduceIte]
        exact set_next_pcc_wf (capWellFormed_with_address htvec addr)
      · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact PreservesInv.pure trivial

private theorem set_next_pcc_allBounded (Auth : AuthoritySet) {pcc : Capability}
    (hpcc : Auth.holds pcc) :
    PreservesInv (AllCapsBoundedBy Auth) (set_next_pcc pcc) (fun _ => True) := by
  unfold set_next_pcc
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap pcc).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' hc' => ?_
  subst hc'
  exact writeReg_allBounded Auth Register.nextPCC c' hpcc

/-- **Trap-Vector Monotonicity Precondition**:
    Because `prepare_trap_vector` blindly writes `{ tvec with address := addr }` WITHOUT
    calling `setCapAddrChecked`, preserving `AllCapsBoundedBy Auth` on trap entry requires
    explicitly that whenever `tvec` is tagged:
    1. `tvec` is unsealed (`tvec.sealed = false`, maintained by `set_mtvec*`/`set_stvec*`), and
    2. `capBounds { tvec with address := addr } = capBounds tvec` (representability of `addr`
       in `tvec`, maintained by `tvec_y_vector_range_check` for all valid interrupt causes). -/
theorem prepare_trap_vector_bounded (Auth : AuthoritySet) (p : Privilege) (c : BitVec 64)
    (hpre : ∀ tvec addr,
      tvec_addr (Mk_Mtvec tvec.address) c = some addr →
      tvec.tag = true →
      Auth.holds tvec →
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
      have hle : capLeq { tvec with address := addr } tvec := by
        intro ht
        have ⟨huns, hb_eq⟩ := hpre tvec addr hta ht htvec
        have hwf := Auth.wellFormed tvec htvec
        obtain ⟨b, t, hbt⟩ := Auth.hasBounds tvec htvec ht
        obtain ⟨p0, hp0, _⟩ := capPackedPerms_some_of_wf hwf ht
        exact ⟨ht, capWellFormed_with_address hwf addr, hwf,
               ⟨b, t, b, t, hb_eq.trans hbt, hbt, Nat.le_refl b, Nat.le_refl t⟩,
               ⟨_, _, hp0, hp0, permsLeq_refl _⟩,
               Nat.le_refl _, fun hs => by rw [huns] at hs; cases hs⟩
      have hauth' : Auth.holds { tvec with address := addr } := Auth.downward _ tvec htvec hle
      refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
      refine PreservesInv.bind
        ((PreservesRegs.readReg Register.debug_mode_active).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun dbg _ => ?_
      cases dbg
      · simp only [Functions.not, Bool.not_false, ↓reduceIte]
        exact set_next_pcc_allBounded Auth hauth'
      · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact PreservesInv.pure trivial

/-! ### 4. `mepc` / `sepc` Read & Write Legalization (PR #20 `d335160`) -/

theorem get_mepc_y_wf :
    PreservesWF (get_mepc_y ()) (fun c => capWellFormed c) := by
  unfold get_mepc_y
  refine PreservesInv.bind (PreservesWF.readReg Register.mepc_y) fun c1 _ => ?_
  refine PreservesInv.bind (PreservesWF.readReg Register.mepc_y) fun c2 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_align_pc c2.address).toPreservesInv regOnly_stateWellFormed) fun al _ => ?_
  exact ((preservesRegs_setCapAddrChecked c1 al true).toPreservesInv regOnly_stateWellFormed).weaken
    fun _ ⟨hwf', _⟩ => hwf'

theorem get_sepc_y_wf :
    PreservesWF (get_sepc_y ()) (fun c => capWellFormed c) := by
  unfold get_sepc_y
  refine PreservesInv.bind (PreservesWF.readReg Register.sepc_y) fun c1 _ => ?_
  refine PreservesInv.bind (PreservesWF.readReg Register.sepc_y) fun c2 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_align_pc c2.address).toPreservesInv regOnly_stateWellFormed) fun al _ => ?_
  exact ((preservesRegs_setCapAddrChecked c1 al true).toPreservesInv regOnly_stateWellFormed).weaken
    fun _ ⟨hwf', _⟩ => hwf'

theorem get_mepc_y_bounded (Auth : AuthoritySet) :
    PreservesInv (AllCapsBoundedBy Auth) (get_mepc_y ()) (fun c => Auth.holds c) := by
  unfold get_mepc_y
  refine PreservesInv.bind (readReg_allBounded Auth Register.mepc_y) fun c1 hc1 => ?_
  refine PreservesInv.bind (readReg_allBounded Auth Register.mepc_y) fun c2 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_align_pc c2.address).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun al _ => ?_
  exact ((preservesRegs_setCapAddrChecked c1 al true).toPreservesInv (regOnly_allCapsBoundedBy Auth)).weaken
    fun c' ⟨_, hle⟩ => Auth.downward c' c1 hc1 hle

theorem get_sepc_y_bounded (Auth : AuthoritySet) :
    PreservesInv (AllCapsBoundedBy Auth) (get_sepc_y ()) (fun c => Auth.holds c) := by
  unfold get_sepc_y
  refine PreservesInv.bind (readReg_allBounded Auth Register.sepc_y) fun c1 hc1 => ?_
  refine PreservesInv.bind (readReg_allBounded Auth Register.sepc_y) fun c2 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_align_pc c2.address).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun al _ => ?_
  exact ((preservesRegs_setCapAddrChecked c1 al true).toPreservesInv (regOnly_allCapsBoundedBy Auth)).weaken
    fun c' ⟨_, hle⟩ => Auth.downward c' c1 hc1 hle

/-- `get_mepc_y` returns a capability whose address has bit 0 cleared, enforcing read-side
    alignment legalization (PR #20 `d335160`). -/
theorem get_mepc_y_aligns_bit0 :
    PreservesRegs (get_mepc_y ()) (fun c => BitVec.access c.address 0 = 0#1) := by
  unfold get_mepc_y
  refine PreservesRegs.bind (PreservesRegs.readReg Register.mepc_y) fun c1 _ => ?_
  refine PreservesRegs.bind (PreservesRegs.readReg Register.mepc_y) fun c2 _ => ?_
  refine PreservesRegs.bind (preservesRegs_align_pc c2.address) fun al hal => ?_
  exact (preservesRegs_setCapAddrChecked_full c1 al true).weaken fun c' ⟨_, _, haddr⟩ => by
    rw [haddr]; exact hal

theorem set_mepc_y_wf (value : Capability) :
    PreservesWF (set_mepc_y value) (fun _ => True) := by
  unfold set_mepc_y legalize_epc_y
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap value).toPreservesInv regOnly_stateWellFormed) fun v1 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked v1 _ true).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
  exact PreservesWF.writeReg Register.mepc_y c' hwf'

theorem set_sepc_y_wf (value : Capability) :
    PreservesWF (set_sepc_y value) (fun _ => True) := by
  unfold set_sepc_y legalize_epc_y
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap value).toPreservesInv regOnly_stateWellFormed) fun v1 _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked v1 _ true).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
  exact PreservesWF.writeReg Register.sepc_y c' hwf'

theorem set_mepc_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_mepc_y value) (fun _ => True) := by
  unfold set_mepc_y legalize_epc_y
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap value).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun v1 hv1 => ?_
  subst hv1
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked v1 _ true).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
  exact writeReg_allBounded Auth Register.mepc_y c' (Auth.downward c' v1 hv hle)

theorem set_sepc_y_bounded (Auth : AuthoritySet) (value : Capability) (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (set_sepc_y value) (fun _ => True) := by
  unfold set_sepc_y legalize_epc_y
  refine PreservesInv.bind
    ((preservesRegs_convertInvalidAddrCap value).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun v1 hv1 => ?_
  subst hv1
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked v1 _ true).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
  exact writeReg_allBounded Auth Register.sepc_y c' (Auth.downward c' v1 hv hle)

/-! ### 5. All 10 YLEN CSRs (`write_ylen_csr`, `write_ylen_csr_with_xlen`) -/

/-- **Input-Agnostic Well-Formedness for ALL 10 YLEN CSR Writes**:
    Even if `value` is malformed (bad bounds, bad perms, or non-zero reserved bits),
    `write_ylen_csr csr value` strips its tag before writing ANY of the 10 YLEN CSRs
    (`mtvec`, `mscratch`, `mepc`, `stvec`, `sscratch`, `sepc`, `ddc`, `mtidc`, `stidc`, `utidc`)
    and therefore ALWAYS preserves `StateWellFormed`! -/
theorem write_ylen_csr_wf (csr : BitVec 12) (value : Capability) :
    PreservesWF (write_ylen_csr csr value) (fun _ => True) := by
  unfold write_ylen_csr
  let stripTag := boundsMalformed value || (permsMalformed value || Functions.not (capReservedValid value))
  let stripped := { value with tag := value.tag && Functions.not stripTag }
  have hwf_val : capWellFormed stripped := by
    intro ht
    simp only [stripped, stripTag, Bool.and_eq_true, Functions.not, Bool.not_eq_true',
               Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
    have hsame : capIsMalformed stripped = capIsMalformed value := rfl
    rw [hsame]
    unfold capIsMalformed
    simp [Functions.not, ht.2.1, ht.2.2.1, ht.2.2.2]
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    (preservesRegs_csr_id_write_callback_ylen csr res.address hcsr).toPreservesInv regOnly_stateWellFormed
  split
  · exact PreservesInv.bind (set_mtvec_y_wf _) fun _ _ => (PreservesWF.readReg Register.mtvec_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (PreservesWF.writeReg Register.mscratch_y stripped hwf_val)
      fun _ _ => (PreservesWF.readReg Register.mscratch_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (set_mepc_y_wf _) fun _ _ => (PreservesWF.readReg Register.mepc_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (set_stvec_y_wf _) fun _ _ => (PreservesWF.readReg Register.stvec_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (PreservesWF.writeReg Register.sscratch_y stripped hwf_val)
      fun _ _ => (PreservesWF.readReg Register.sscratch_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (set_sepc_y_wf _) fun _ _ => (PreservesWF.readReg Register.sepc_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.ddc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_ddc
    refine PreservesInv.bind
      ((preservesRegs_convertInvalidAddrCap stripped).toPreservesInv regOnly_stateWellFormed) fun c' hc' => ?_
    rw [hc']
    exact PreservesWF.writeReg Register.ddc stripped hwf_val
  · exact PreservesInv.bind (PreservesWF.writeReg Register.mtidc stripped hwf_val)
      fun _ _ => (PreservesWF.readReg Register.mtidc).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (PreservesWF.writeReg Register.stidc stripped hwf_val)
      fun _ _ => (PreservesWF.readReg Register.stidc).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (PreservesWF.writeReg Register.utidc stripped hwf_val)
      fun _ _ => (PreservesWF.readReg Register.utidc).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact preservesInv_internal_error _ _ _ _

/-- **Full-State Monotonicity for ALL 10 YLEN CSR Writes**:
    Writing any capability `value ∈ Auth` to any YLEN CSR preserves `AllCapsBoundedBy Auth`. -/
theorem write_ylen_csr_bounded (Auth : AuthoritySet) (csr : BitVec 12) (value : Capability)
    (hv : Auth.holds value) :
    PreservesInv (AllCapsBoundedBy Auth) (write_ylen_csr csr value) (fun _ => True) := by
  unfold write_ylen_csr
  let stripTag := boundsMalformed value || (permsMalformed value || Functions.not (capReservedValid value))
  let stripped := { value with tag := value.tag && Functions.not stripTag }
  have hval : Auth.holds stripped := by
    cases hst : stripTag
    · have heq : stripped = value := by
        cases value; simp [stripped, hst, Functions.not]
      rw [heq]; exact hv
    · exact Auth.untagged stripped (by simp [stripped, hst, Functions.not])
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    (preservesRegs_csr_id_write_callback_ylen csr res.address hcsr).toPreservesInv (regOnly_allCapsBoundedBy Auth)
  split
  · exact PreservesInv.bind (set_mtvec_y_bounded Auth _ hval) fun _ _ => (readReg_allBounded Auth Register.mtvec_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (writeReg_allBounded Auth Register.mscratch_y stripped hval)
      fun _ _ => (readReg_allBounded Auth Register.mscratch_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (set_mepc_y_bounded Auth _ hval) fun _ _ => (readReg_allBounded Auth Register.mepc_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (set_stvec_y_bounded Auth _ hval) fun _ _ => (readReg_allBounded Auth Register.stvec_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (writeReg_allBounded Auth Register.sscratch_y stripped hval)
      fun _ _ => (readReg_allBounded Auth Register.sscratch_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (set_sepc_y_bounded Auth _ hval) fun _ _ => (readReg_allBounded Auth Register.sepc_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.ddc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_ddc
    refine PreservesInv.bind
      ((preservesRegs_convertInvalidAddrCap stripped).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' hc' => ?_
    rw [hc']
    exact writeReg_allBounded Auth Register.ddc stripped hval
  · exact PreservesInv.bind (writeReg_allBounded Auth Register.mtidc stripped hval)
      fun _ _ => (readReg_allBounded Auth Register.mtidc).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (writeReg_allBounded Auth Register.stidc stripped hval)
      fun _ _ => (readReg_allBounded Auth Register.stidc).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact PreservesInv.bind (writeReg_allBounded Auth Register.utidc stripped hval)
      fun _ _ => (readReg_allBounded Auth Register.utidc).weaken fun _ _ => by simp [isYlenCsrAddr]
  · exact preservesInv_internal_error _ _ _ _

/-- **Well-Formedness for ALL 10 XLEN Writes to YLEN CSRs** (`write_ylen_csr_with_xlen`). -/
theorem write_ylen_csr_with_xlen_wf (csr : BitVec 12) (value : BitVec 64) :
    PreservesWF (write_ylen_csr_with_xlen csr value) (fun _ => True) := by
  unfold write_ylen_csr_with_xlen
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    (preservesRegs_csr_id_write_callback_ylen csr res.address hcsr).toPreservesInv regOnly_stateWellFormed
  split
  · exact PreservesInv.bind (set_mtvec_wf value) fun _ _ => (PreservesWF.readReg Register.mtvec_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.mscratch_y).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_mscratch
    refine PreservesInv.bind (PreservesWF.readReg Register.mscratch_y) fun c _ => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
    exact PreservesWF.writeReg Register.mscratch_y c' hwf'
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.mepc_y).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_mepc
    refine PreservesInv.bind (PreservesWF.readReg Register.mepc_y) fun c _ => ?_
    refine PreservesInv.bind ((preservesRegs_setCapCSRAddr c _).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
    exact PreservesWF.writeReg Register.mepc_y c' hwf'
  · exact PreservesInv.bind (set_stvec_wf value) fun _ _ => (PreservesWF.readReg Register.stvec_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.sscratch_y).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_sscratch
    refine PreservesInv.bind (PreservesWF.readReg Register.sscratch_y) fun c _ => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
    exact PreservesWF.writeReg Register.sscratch_y c' hwf'
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.sepc_y).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_sepc
    refine PreservesInv.bind (PreservesWF.readReg Register.sepc_y) fun c _ => ?_
    refine PreservesInv.bind ((preservesRegs_setCapCSRAddr c _).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
    exact PreservesWF.writeReg Register.sepc_y c' hwf'
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.ddc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_ddc_xlen
    refine PreservesInv.bind (PreservesWF.readReg Register.ddc) fun c _ => ?_
    refine PreservesInv.bind ((preservesRegs_setCapCSRAddr c _).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
    exact PreservesWF.writeReg Register.ddc c' hwf'
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.mtidc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_mtidc_xlen
    refine PreservesInv.bind (PreservesWF.readReg Register.mtidc) fun c _ => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
    exact PreservesWF.writeReg Register.mtidc c' hwf'
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.stidc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_stidc_xlen
    refine PreservesInv.bind (PreservesWF.readReg Register.stidc) fun c _ => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
    exact PreservesWF.writeReg Register.stidc c' hwf'
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (PreservesWF.readReg Register.utidc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_utidc_xlen
    refine PreservesInv.bind (PreservesWF.readReg Register.utidc) fun c _ => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv regOnly_stateWellFormed) fun c' ⟨hwf', _⟩ => ?_
    exact PreservesWF.writeReg Register.utidc c' hwf'
  · exact preservesInv_internal_error _ _ _ _

/-- **Full-State Monotonicity for ALL 10 XLEN Writes to YLEN CSRs** (`write_ylen_csr_with_xlen`). -/
theorem write_ylen_csr_with_xlen_bounded (Auth : AuthoritySet) (csr : BitVec 12) (value : BitVec 64) :
    PreservesInv (AllCapsBoundedBy Auth) (write_ylen_csr_with_xlen csr value) (fun _ => True) := by
  unfold write_ylen_csr_with_xlen
  refine PreservesInv.bind (P := fun _ => isYlenCsrAddr csr) ?_ fun res hcsr =>
    (preservesRegs_csr_id_write_callback_ylen csr res.address hcsr).toPreservesInv (regOnly_allCapsBoundedBy Auth)
  split
  · exact PreservesInv.bind (set_mtvec_bounded Auth value) fun _ _ => (readReg_allBounded Auth Register.mtvec_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.mscratch_y).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_mscratch
    refine PreservesInv.bind (readReg_allBounded Auth Register.mscratch_y) fun c hc => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
    exact writeReg_allBounded Auth Register.mscratch_y c' (Auth.downward c' c hc hle)
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.mepc_y).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_mepc
    refine PreservesInv.bind (readReg_allBounded Auth Register.mepc_y) fun c hc => ?_
    refine PreservesInv.bind ((preservesRegs_setCapCSRAddr c _).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
    exact writeReg_allBounded Auth Register.mepc_y c' (Auth.downward c' c hc hle)
  · exact PreservesInv.bind (set_stvec_bounded Auth value) fun _ _ => (readReg_allBounded Auth Register.stvec_y).weaken fun _ _ => by simp [isYlenCsrAddr]
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.sscratch_y).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_sscratch
    refine PreservesInv.bind (readReg_allBounded Auth Register.sscratch_y) fun c hc => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
    exact writeReg_allBounded Auth Register.sscratch_y c' (Auth.downward c' c hc hle)
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.sepc_y).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_sepc
    refine PreservesInv.bind (readReg_allBounded Auth Register.sepc_y) fun c hc => ?_
    refine PreservesInv.bind ((preservesRegs_setCapCSRAddr c _).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
    exact writeReg_allBounded Auth Register.sepc_y c' (Auth.downward c' c hc hle)
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.ddc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_ddc_xlen
    refine PreservesInv.bind (readReg_allBounded Auth Register.ddc) fun c hc => ?_
    refine PreservesInv.bind ((preservesRegs_setCapCSRAddr c _).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
    exact writeReg_allBounded Auth Register.ddc c' (Auth.downward c' c hc hle)
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.mtidc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_mtidc_xlen
    refine PreservesInv.bind (readReg_allBounded Auth Register.mtidc) fun c hc => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
    exact writeReg_allBounded Auth Register.mtidc c' (Auth.downward c' c hc hle)
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.stidc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_stidc_xlen
    refine PreservesInv.bind (readReg_allBounded Auth Register.stidc) fun c hc => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
    exact writeReg_allBounded Auth Register.stidc c' (Auth.downward c' c hc hle)
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => (readReg_allBounded Auth Register.utidc).weaken fun _ _ => by simp [isYlenCsrAddr]
    unfold set_utidc_xlen
    refine PreservesInv.bind (readReg_allBounded Auth Register.utidc) fun c hc => ?_
    refine PreservesInv.bind ((preservesRegs_setCapAddrChecked c value false).toPreservesInv (regOnly_allCapsBoundedBy Auth)) fun c' ⟨_, hle⟩ => ?_
    exact writeReg_allBounded Auth Register.utidc c' (Auth.downward c' c hc hle)
  · exact preservesInv_internal_error _ _ _ _

/-! ### 6. ASR Gating & TID CSR Enables (PR #30 `b583aa5`, PR #46 `aba69b1`, `575248c`) -/

/-- **Theorem (CHERI-MIPS Property 3 — `ASR` Enforcement for `mtvec`, `stvec`, `mepc`, `sepc`,
    `mscratch`, `sscratch`, catching PR #30 `b583aa5`)**:
    For ANY non-Zstid CSR whose minimum privilege is above User (`check_CSR_priv csr User = false`,
    including `mtvec = 0x305`, `stvec = 0x105`, `mepc = 0x341`, `sepc = 0x141`,
    `mscratch = 0x340`, `sscratch = 0x140`), `check_CSR_ASR csr isWrite` returns `true`
    ONLY IF `pcc_access_system_regs ()` (`canASR PCC`) is `true`! -/
theorem check_CSR_ASR_priv_requires_asr (csr : BitVec 12) (isWrite : Bool)
    (hnot_u : check_CSR_priv csr Privilege.User = false)
    (hnot_tid : ∀ s b s', (is_zstid_csr csr).run s = EStateM.Result.ok b s' → b = false) :
    ∀ s res s',
      (check_CSR_ASR csr isWrite).run s = EStateM.Result.ok res s' →
      res = true →
      ∃ s1, (pcc_access_system_regs ()).run s1 = EStateM.Result.ok true s' := by
  intro s res s' hrun hres
  unfold check_CSR_ASR at hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases htid : (is_zstid_csr csr) s with
  | error _ _ => rw [htid] at hrun; cases hrun
  | ok b s1 =>
    rw [htid] at hrun
    have hb : b = false := hnot_tid s b s1 htid
    subst hb
    simp only [Bool.false_eq_true, ↓reduceIte, hnot_u, Functions.not, Bool.not_false,
               Pure.pure, EStateM.pure, EStateM.bind] at hrun
    cases hasr : (pcc_access_system_regs ()) s1 with
    | error _ _ => rw [hasr] at hrun; cases hrun
    | ok a s2 =>
      rw [hasr] at hrun
      simp only [Bool.not_true, Bool.or_false] at hrun
      cases hrun
      subst hres
      exact ⟨s1, hasr⟩

theorem mtvec_stvec_user_priv_denied :
    check_CSR_priv 0x305#12 Privilege.User = false ∧
    check_CSR_priv 0x105#12 Privilege.User = false ∧
    check_CSR_priv 0x341#12 Privilege.User = false ∧
    check_CSR_priv 0x141#12 Privilege.User = false ∧
    check_CSR_priv 0x340#12 Privilege.User = false ∧
    check_CSR_priv 0x140#12 Privilege.User = false := by
  decide

theorem is_CSR_defined_ddc_eq :
    is_CSR_defined 0x03F#12 = cheri_registers_enabled () := rfl

theorem is_CSR_defined_mtidc_eq :
    is_CSR_defined 0x37F#12 = cheri_registers_enabled () := rfl

theorem is_CSR_defined_stidc_eq :
    is_CSR_defined 0x17F#12 =
      ((cheri_registers_enabled ()) <&&> (do (currentlyEnabled extension.Ext_S))) := rfl

theorem is_CSR_defined_utidc_eq :
    is_CSR_defined 0x07F#12 =
      ((cheri_registers_enabled ()) <&&> (do (currentlyEnabled extension.Ext_U))) := rfl

end CheriProofs
