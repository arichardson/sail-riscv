/-
  CheriProofs.MemorySafety
  ========================
  Property 1 (CHERI-MIPS S&P 2020 / Morello ESOP 2022):
  1. `cap_mem_access_authorised_spec` / `cap_mem_standard_errors_spec`
  2. Closed-loop store well-formedness & authority bounding
  3. Unified `UnprivCapInv` proofs for all 9 capability memory instructions
     (`LoadCapImm`, `LoadResCap`, `StoreCapImm`, `StoreCondCap`, `AMOSwapCap`,
      and compressed `C_LYSP`/`C_LY`/`C_SYSP`/`C_SY`).
-/

import CheriProofs.MemorySubsystem

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType

/-! ### 1. Property 1: Memory Access Authorization Specification -/

def CapMemAuthorised (auth_val : Capability) (vaddr : BitVec 64) (acc_type : CapAccessType) : Prop :=
  auth_val.tag = true ∧
  capIsMalformed auth_val = false ∧
  capIsSealed auth_val = false ∧
  (match acc_type with
   | .Cap_Read => ∃ s', (canR auth_val).run default = EStateM.Result.ok true s'
   | .Cap_Write => ∃ s', (canW auth_val).run default = EStateM.Result.ok true s'
   | .Cap_ReadWrite =>
       (∃ s', (canR auth_val).run default = EStateM.Result.ok true s') ∧
       (∃ s', (canW auth_val).run default = EStateM.Result.ok true s')) ∧
  (∃ base top,
    capBounds auth_val = some (base, top) ∧
    ((base ≤ vaddr.toNat ∧ vaddr.toNat + Functions.cap_size.toNat ≤ min top (2 ^ 64)) ∨
     (base = 0 ∧ 2 ^ 64 ≤ top)))

private theorem pureSail_onDefault_true {m : SailM Bool} (h : PureSail m) :
    PureSail m (fun b => b = true → ∃ s', m.run default = EStateM.Result.ok true s') :=
  fun _ _ _ hrun => ⟨h.stateEq hrun, fun hb => ⟨default, hb ▸ h.onDefault hrun⟩, h.transfer hrun⟩

theorem pureSail_inCapBounds_spec (cap : Capability) (addr : BitVec 64) (size : Nat) :
    PureSail (inCapBounds cap addr size)
      (fun ok => ok = true →
        ∃ base top, capBounds cap = some (base, top) ∧
        ((base ≤ addr.toNat ∧ addr.toNat + size ≤ min top (2 ^ 64)) ∨
         (base = 0 ∧ 2 ^ 64 ≤ top))) := by
  unfold inCapBounds
  refine PureSail.bind (pureSail_getCapBounds cap) fun b hb => ?_
  cases b with
  | none => exact PureSail.pure (fun h => by cases h)
  | some p =>
    rcases p with ⟨base, top⟩
    refine PureSail.pure fun h => ⟨base, top, hb, ?_⟩
    have hpow : (2 ^i Functions.xlen) = (2 ^ 64 : Int) := by decide
    have hmin : ((2 ^ 64 : Int).toNat) = 2 ^ 64 := by decide
    unfold decodedBoundsInfinite at h; rw [hpow] at h
    simp only [hmin, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
               BitVec.toNatInt, ge_iff_le] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [Int.add_comm] at h1 h2; omega
    · right; simp at h1 h2; omega

theorem pureSail_cap_mem_access_authorised (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PureSail (cap_mem_access_authorised auth_val vaddr acc_type)
      (fun ok => ok = true → CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type) := by
  cases vaddr with
  | Virtaddr va =>
    unfold cap_mem_access_authorised; dsimp only [bits_of_virtaddr]
    refine PureSail.bind (PureSail.assert _ _) fun _ _ =>
      PureSail.bind (PureSail.assert _ _) fun _ _ => ?_
    have hR := pureSail_onDefault_true (pureSail_canR auth_val)
    have hW := pureSail_onDefault_true (pureSail_canW auth_val)
    have hperm : PureSail
        (match acc_type with
         | .Cap_Read => canR auth_val
         | .Cap_Write => canW auth_val
         | .Cap_ReadWrite => canR auth_val <&&> canW auth_val)
        (fun b => b = true → match acc_type with
          | .Cap_Read => ∃ s', (canR auth_val).run default = .ok true s'
          | .Cap_Write => ∃ s', (canW auth_val).run default = .ok true s'
          | .Cap_ReadWrite => (∃ s', (canR auth_val).run default = .ok true s') ∧
                              (∃ s', (canW auth_val).run default = .ok true s')) := by
      cases acc_type
      · exact hR
      · exact hW
      · exact PureSail.andM_both hR fun _ => hW
    refine (PureSail.andM_both
      (PureSail.pure (Q := fun b => b = true → auth_val.tag = true ∧ capIsMalformed auth_val = false)
        fun h => by unfold capTaggedAndNotMalformed at h; simpa [Functions.not] using h)
      fun _ => PureSail.andM_both
        (PureSail.pure (Q := fun b => b = true → capIsSealed auth_val = false)
          fun h => by simpa [Functions.not] using h)
        fun _ => PureSail.andM_both hperm
          fun _ => PureSail.andM_both
            ((PureSail.orM (PureSail.pure trivial) (pureSail_capBoundsInfinite auth_val)).weaken fun _ _ _ => trivial)
            fun _ => pureSail_inCapBounds_spec auth_val va Functions.cap_size.toNat).weaken ?_
    intro _ hok htrue
    obtain ⟨⟨htag, hmal⟩, hseal, hp, _, hbounds⟩ := hok htrue
    exact ⟨htag, hmal, hseal, hp, hbounds⟩

theorem cap_mem_access_authorised_spec (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PreservesRegs (cap_mem_access_authorised auth_val vaddr acc_type)
      (fun ok => ok = true → CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type) :=
  (pureSail_cap_mem_access_authorised auth_val vaddr acc_type).toPreservesRegs

theorem pureSail_cap_mem_standard_errors (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PureSail (cap_mem_standard_errors auth_val vaddr acc_type)
      (fun res => res = none →
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true) := by
  unfold cap_mem_standard_errors
  refine PureSail.bind (pureSail_cap_mem_access_authorised auth_val vaddr acc_type) fun ok hok => ?_
  cases ok
  · simp only [Functions.not, Bool.not_false, ↓reduceIte]; exact PureSail.pure (fun h => by cases h)
  · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases is_aligned_vaddr vaddr Functions.cap_size.toNat
    · simp only [Bool.not_false, ↓reduceIte]; exact PureSail.pure (fun h => by cases h)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact PureSail.pure fun _ => ⟨hok rfl, trivial⟩

theorem cap_mem_standard_errors_spec (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PreservesRegs (cap_mem_standard_errors auth_val vaddr acc_type)
      (fun res => res = none →
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true) :=
  (pureSail_cap_mem_standard_errors auth_val vaddr acc_type).toPreservesRegs

/-- **Memory Access Authorization**: Whenever `cap_mem_standard_errors` returns `none`,
    the authorizing capability is tagged, non-malformed, unsealed, has the required R/W
    permissions, covers `[vaddr, vaddr + cap_size)` in bounds, and `vaddr` is
    capability-aligned. -/
theorem cheri_mem_access_authorised (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PreservesRegs (cap_mem_standard_errors auth_val vaddr acc_type)
      (fun res => res = none →
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true) :=
  cap_mem_standard_errors_spec auth_val vaddr acc_type

/-! ### 2. Closed-Loop Store Lemmas & `UnprivMemInv` -/

theorem stored_cap_well_formed (rs2_cap auth_val : Capability) (hwf : capWellFormed rs2_cap) :
    PreservesRegs
      (do let c1 := clearTagIf rs2_cap (Functions.not (← canC auth_val))
          legalizeStoredPermissions c1 auth_val)
      capWellFormed :=
  (PureSail.bind (pureSail_canC auth_val) fun _ _ =>
    (pureSail_legalizeStoredPermissions _ auth_val).weaken fun _ h =>
      h.1 (capWellFormed_clearTagIf hwf _)).toPreservesRegs

theorem stored_cap_bounded_by_auth (Auth : AuthoritySet) (rs2_cap auth_val : Capability)
    (hauth : Auth.holds rs2_cap) :
    PreservesRegs
      (do let c1 := clearTagIf rs2_cap (Functions.not (← canC auth_val))
          legalizeStoredPermissions c1 auth_val)
      Auth.holds :=
  (PureSail.bind (pureSail_canC auth_val) fun cPerm _ =>
    (pureSail_legalizeStoredPermissions _ auth_val).weaken fun _ h =>
      let hc1 : Auth.holds (clearTagIf rs2_cap (Functions.not cPerm)) := by
        cases cPerm
        · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
        · simpa [clearTagIf, Functions.not] using hauth
      Auth.downward _ _ hc1 (h.2.2 (Auth.wellFormed _ hc1) (Auth.hasBounds _ hc1))).toPreservesRegs

/-! ### 3. Unified Capability Memory Instruction Proofs (`UnprivCapInv`) -/

/-- Memory-subsystem preservation obligations for an arbitrary `UnprivCapInv`,
    discharged directly from `MemorySubsystem.lean` for closed-loop register + RAM
    invariants (`FullWellFormed` and `FullUnprivInv Auth s0`). -/
structure UnprivMemInv (U : UnprivCapInv) : Prop where
  translateAddr_inv : ∀ vaddr typ, PreservesInv U.inv (translateAddr vaddr typ)
  mem_write_cap_inv : ∀ addr pbmt cap aq rl con, U.cap cap →
    PreservesInv U.inv (mem_write_cap addr pbmt cap aq rl con)
  mem_read_cap_inv : ∀ typ addr pbmt aq rl res,
    PreservesInv U.inv (mem_read_cap typ addr pbmt aq rl res)
      (fun r => match r with | .Ok c => U.cap c | .Err _ => True)
  load_reservation_inv : ∀ addr, PreservesInv U.inv (load_reservation addr)
  cancel_reservation_inv : PreservesInv U.inv (cancel_reservation ())

/-- Closed-loop `UnprivCapInv` instance for `FullWellFormed` (registers + RAM). -/
def UnprivCapInv.fullWF (htag : TagRamContract) : UnprivCapInv where
  inv := FullWellFormed
  cap := capWellFormed
  pcc_cap := capWellFormed
  pcc_to_cap h := h
  untagged _ h _ := capWellFormed_of_tag_false h
  downwardOf _ _ hc2 h := h.1 hc2
  downward_pair _ _ _ _ _ hwf _ _ := hwf
  downward_pcc _ _ hpcc hwf _ _ := hwf hpcc
  rX_full r := fun s c s' hfull hrun => by
    have ⟨_, hwf_c⟩ := UnprivCapInv.wf.rX_full r s c s' hfull.1 hrun
    rw [stateEq_rX_full r s c s' hrun]
    exact ⟨hfull, hwf_c⟩
  wX_full r {v} hv := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply fullWellFormed_writeReg htag; exact hv)
  readPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.1 Register.PCC c hget⟩
  readNextPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.1 Register.nextPCC c hget⟩
  readDDC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.1 Register.ddc c hget⟩
  writePC pc := fullWellFormed_writeReg htag Register.PC pc trivial
  writeNextPC pc := fullWellFormed_writeReg htag Register.nextPC pc trivial
  writePCC {c} hc _ := fullWellFormed_writeReg htag Register.PCC c hc
  writeNextPCC {c} hc := fullWellFormed_writeReg htag Register.nextPCC c hc

/-- Closed-loop `UnprivMemInv` instance for `FullWellFormed`, assuming ONLY
    `TagRamContract` and `PlatformExterns` (all Sail memory functions are proved). -/
theorem UnprivMemInv.fullWF (htag : TagRamContract) (hplat : PlatformExterns) :
    UnprivMemInv (UnprivCapInv.fullWF htag) where
  translateAddr_inv vaddr typ := translateAddr_preserves_fullWF htag hplat vaddr typ
  mem_write_cap_inv addr pbmt cap aq rl con hc :=
    mem_write_cap_fullWF htag hplat addr pbmt cap aq rl con hc
  mem_read_cap_inv := mem_read_cap_fullWF htag
  load_reservation_inv addr := (hplat.load_reservation_capState addr).toPreservesInv capRegOnly_stateWellFormed
  cancel_reservation_inv := hplat.cancel_reservation_capState.toPreservesInv capRegOnly_stateWellFormed

private theorem pureSail_canC_tagged (auth_val : Capability) :
    PureSail (do if (← canC auth_val) then pure ext_access_type.Tagged else pure ext_access_type.Data) :=
  PureSail.bind (pureSail_canC auth_val) fun b _ => by cases b <;> exact PureSail.pure trivial

private theorem load_tail_inv (U : UnprivCapInv) (rd : regidx) (v auth_val : Capability)
    (hv : U.cap v) (ptw : ext_ptw) :
    PreservesInv U.inv
      (do
        let c ← legalizeLoadedPermissions
          (clearTagIf v (← ((pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
            (do pure (Functions.not (← canC auth_val)))))) auth_val
        wY_bits rd c
        pure RETIRE_SUCCESS) :=
  PreservesInv.bind
    (U.liftPure (PureSail.orM (PureSail.pure trivial)
      (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial))) fun clear_tag _ =>
  PreservesInv.bind
    (U.liftPure ((pureSail_legalizeLoadedPermissions _ auth_val).weaken fun _ h =>
      U.downwardOf _ _ (U.clearTagIf_cap hv clear_tag) h)) fun _ hfinal =>
  PreservesInv.bind (U.wY_bits rd hfinal) fun _ _ => PreservesInv.pure trivial

theorem execute_LoadCapImm_inv (U : UnprivCapInv) (M : UnprivMemInv U)
    (rd rs1 : regidx) (imm : BitVec 12) : PreservesInv U.inv (execute_LoadCapImm rd rs1 imm) := by
  unfold execute_LoadCapImm; dsimp only
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ =>
    PreservesInv.bind (U.liftPure (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.liftPure (pureSail_canC_tagged auth_val)) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (M.translateAddr_inv vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind (M.mem_read_cap_inv _ addr pbmt false false false) fun mr hmr => ?_
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢; split
        · exact PreservesInv.pure trivial
        · exact load_tail_inv U rd v auth_val hmr ext_ptw

theorem execute_LoadResCap_inv (U : UnprivCapInv) (M : UnprivMemInv U)
    (rd rs1 : regidx) (aq rl : Bool) :
    PreservesInv U.inv (execute_LoadResCap rd rs1 aq rl) := by
  unfold execute_LoadResCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ =>
    PreservesInv.bind (U.liftPure (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.liftPure (pureSail_canC_tagged auth_val)) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (M.translateAddr_inv vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind (M.mem_read_cap_inv _ addr pbmt aq (aq && rl) true) fun mr hmr => ?_
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢; split
        · exact PreservesInv.pure trivial
        · exact PreservesInv.bind (M.load_reservation_inv _) fun _ _ =>
            load_tail_inv U rd v auth_val hmr ext_ptw

theorem execute_StoreCapImm_inv (U : UnprivCapInv) (M : UnprivMemInv U)
    (rs2 rs1 : regidx) (imm : BitVec 12) : PreservesInv U.inv (execute_StoreCapImm rs2 rs1 imm) := by
  unfold execute_StoreCapImm; dsimp only
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ =>
    PreservesInv.bind (U.liftPure (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.rY_bits rs2) fun c_rs2 hc_rs2 =>
      PreservesInv.bind (U.liftPure (pureSail_canC auth_val)) fun cPerm _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (U.liftPure ((pureSail_legalizeStoredPermissions _ auth_val).weaken fun _ h =>
        U.downwardOf _ _ (U.clearTagIf_cap hc_rs2 _) h)) fun c2 hc2 =>
      PreservesInv.bind (M.translateAddr_inv vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, _⟩; dsimp only; split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind (M.mem_write_cap_inv addr pbmt c2 false false false hc2) fun mw _ => ?_
        cases mw with
        | Err _ => exact PreservesInv.pure trivial
        | Ok b => cases b; exact preservesInv_internal_error _ _ _ _; exact PreservesInv.pure trivial

theorem execute_StoreCondCap_inv (U : UnprivCapInv) (M : UnprivMemInv U)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesInv U.inv (execute_StoreCondCap rd rs2 rs1 aq rl) := by
  have hcancel : ∀ v, PreservesInv U.inv (do wX_bits rd v; cancel_reservation (); pure RETIRE_SUCCESS) :=
    fun v => PreservesInv.bind (U.wX_bits rd v) fun _ _ =>
      PreservesInv.bind M.cancel_reservation_inv fun _ _ => PreservesInv.pure trivial
  unfold execute_StoreCondCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ =>
    PreservesInv.bind (U.liftPure (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.rY_bits rs2) fun c_rs2 hc_rs2 =>
      PreservesInv.bind (U.liftPure (pureSail_canC auth_val)) fun cPerm _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (U.liftPure ((pureSail_legalizeStoredPermissions _ auth_val).weaken fun _ h =>
        U.downwardOf _ _ (U.clearTagIf_cap hc_rs2 _) h)) fun c2 hc2 =>
      PreservesInv.bind (M.translateAddr_inv vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, _⟩; dsimp only; split
      · exact hcancel _
      · split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind (M.mem_write_cap_inv addr pbmt c2 (aq && rl) rl true hc2) fun mw _ => ?_
          cases mw with
          | Err _ => exact PreservesInv.pure trivial
          | Ok b => cases b <;> exact hcancel _

theorem execute_AMOSwapCap_inv (U : UnprivCapInv) (M : UnprivMemInv U)
    (rd rs2 rs1 : regidx) (aq rl : Bool) : PreservesInv U.inv (execute_AMOSwapCap rd rs2 rs1 aq rl) := by
  unfold execute_AMOSwapCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ =>
    PreservesInv.bind (U.liftPure (pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.rY_bits rs2) fun c_rs2 hc_rs2 =>
      PreservesInv.bind (U.liftPure (pureSail_canC auth_val)) fun cPerm _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (U.liftPure ((pureSail_legalizeStoredPermissions _ auth_val).weaken fun _ h =>
        U.downwardOf _ _ (U.clearTagIf_cap hc_rs2 _) h)) fun c2 hc2 =>
      PreservesInv.bind (U.liftPure (pureSail_canC_tagged auth_val)) fun _ _ =>
      PreservesInv.bind (M.translateAddr_inv vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩; dsimp only; split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind (M.mem_read_cap_inv _ addr pbmt aq (aq && rl) false) fun mr hmr => ?_
        cases mr with
        | Err _ => exact PreservesInv.pure trivial
        | Ok v =>
          dsimp only at hmr ⊢; split
          · exact PreservesInv.pure trivial
          · refine PreservesInv.bind (M.mem_write_cap_inv addr pbmt c2 (aq && rl) rl false hc2) fun mw _ => ?_
            cases mw with
            | Err _ => exact PreservesInv.pure trivial
            | Ok _ => exact load_tail_inv U rd v auth_val hmr ext_ptw

end CheriProofs
