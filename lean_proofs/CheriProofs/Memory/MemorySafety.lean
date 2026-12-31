/-
  CheriProofs.Memory.MemorySafety
  ========================
  Memory access authorization and unified `UnprivCapInv` proofs for the 5
  uncompressed capability memory instructions (`LoadCapImm`, `LoadResCap`,
  `StoreCapImm`, `StoreCondCap`, `AMOSwapCap`); the 4 compressed wrappers
  (`C_LYSP`/`C_LY`/`C_SYSP`/`C_SY`) live in `CheriProofs.Auto.AllInstructions`.
-/

import CheriProofs.Memory.MemorySubsystem

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType

/-! ### 1. Memory Access Authorization Specification -/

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
            ((PureSail.orM (PureSail.pure trivial) ((pureSail_capBoundsInfinite auth_val).weaken fun _ _ => trivial)).weaken fun _ _ _ => trivial)
            fun _ => pureSail_inCapBounds_spec auth_val va Functions.cap_size.toNat).weaken ?_
    intro _ hok htrue
    obtain ⟨⟨htag, hmal⟩, hseal, hp, _, hbounds⟩ := hok htrue
    exact ⟨htag, hmal, hseal, hp, hbounds⟩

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
  (pureSail_cap_mem_standard_errors auth_val vaddr acc_type).toPreservesRegs

/-! ### 2. Unified Capability Memory Instruction Proofs (`UnprivCapInv`) -/

/-- Memory-subsystem preservation obligations for an arbitrary `UnprivCapInv`,
    optionally scoped to virtual/physical address regions (`VAddrOk` / `PAddrOk`).
    Discharged directly from `MemorySubsystem.lean` for closed-loop register + RAM
    invariants (`FullWellFormed`, `FullUnprivInv`, and `FullUnprivInvOn`). -/
structure UnprivMemInv (U : UnprivCapInv)
    (VAddrOk PAddrOk : BitVec 64 → Prop := fun _ => True) : Prop where
  auth_vaddr_ok : ∀ auth_val va acc, U.cap auth_val → CapMemAuthorised auth_val va acc → VAddrOk va
  translateAddr_inv : ∀ vaddr typ, PreservesInv U.inv (translateAddr vaddr typ)
    (fun tr => match tr with
      | .Ok (pa, _, _) => VAddrOk (bits_of_virtaddr vaddr) → PAddrOk (bits_of_physaddr pa)
      | .Err _ => True)
  mem_write_cap_inv : ∀ addr pbmt cap aq rl con, U.cap cap →
    PreservesInv U.inv (mem_write_cap addr pbmt cap aq rl con)
  mem_read_cap_inv : ∀ typ addr pbmt aq rl res, PAddrOk (bits_of_physaddr addr) →
    PreservesInv U.inv (mem_read_cap typ addr pbmt aq rl res)
      (fun r => match r with | .Ok c => U.cap c | .Err _ => True)
  load_reservation_inv : ∀ addr, PreservesInv U.inv (load_reservation addr)
  cancel_reservation_inv : PreservesInv U.inv (cancel_reservation ())

/-- Closed-loop `UnprivCapInv` instance for `FullWellFormed` (registers + RAM). -/
def UnprivCapInv.fullWF (htag : TagRamContract) : UnprivCapInv where
  inv := FullWellFormed
  cap := capWellFormed
  pccCap := capWellFormed
  pccToCap h := h
  untagged _ h _ := capWellFormed_of_tag_false h
  downwardOf _ _ hc2 h := h.1 hc2
  downwardOfCanon _ _ hc2 hwf _ _ := hwf hc2
  downwardPair _ _ _ _ _ hwf _ _ := hwf
  downwardPcc _ _ hpcc hwf _ _ := hwf hpcc
  rX_full r := fun s c s' hfull hrun => by
    have ⟨_, hwf_c⟩ := UnprivCapInv.wf.rX_full r s c s' hfull.state hrun
    rw [stateEq_rX_full r s c s' hrun]
    exact ⟨hfull, hwf_c⟩
  wX_full r {v} hv := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply fullWellFormed_writeReg htag; exact hv)
  readPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.state Register.PCC c hget⟩
  readNextPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.state Register.nextPCC c hget⟩
  readDDC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.state Register.ddc c hget⟩
  writeNextPC pc := fullWellFormed_writeReg htag Register.nextPC pc trivial
  writeNextPCC {c} hc := fullWellFormed_writeReg htag Register.nextPCC c hc

/-- Closed-loop `UnprivMemInv` instance for `FullWellFormed`, assuming ONLY
    `TagRamContract` and `PlatformExterns` (all Sail memory functions are proved). -/
theorem UnprivMemInv.fullWF (htag : TagRamContract) (hplat : PlatformExterns) :
    UnprivMemInv (UnprivCapInv.fullWF htag) where
  auth_vaddr_ok _ _ _ _ _ := trivial
  translateAddr_inv vaddr typ :=
    (translateAddr_preserves_fullWF htag hplat vaddr typ).weaken fun tr _ => by
      cases tr with | Ok _ => exact fun _ => trivial | Err _ => exact trivial
  mem_write_cap_inv addr pbmt cap aq rl con hc :=
    mem_write_cap_fullWF htag hplat addr pbmt cap aq rl con hc
  mem_read_cap_inv typ addr pbmt aq rl res _ := mem_read_cap_fullWF htag hplat typ addr pbmt aq rl res
  load_reservation_inv addr :=
    PreservesInv.ofEquiv fullWellFormed_iff
      ((hplat.load_reservation_capState addr).toPreservesInv capRegOnly_stateWellFormed.toCapMode)
  cancel_reservation_inv :=
    PreservesInv.ofEquiv fullWellFormed_iff
      (hplat.cancel_reservation_capState.toPreservesInv capRegOnly_stateWellFormed.toCapMode)

theorem UnprivCapInv.fullWF_clearG (htag : TagRamContract) :
    ClosedUnderClearGlobal (UnprivCapInv.fullWF htag) :=
  fun _ _ hc2 hm => hm.1 hc2

private theorem pureSail_canC_tagged (auth_val : Capability) :
    PureSail (do if (← canC auth_val) then pure ext_access_type.Tagged else pure ext_access_type.Data) :=
  PureSail.bind (pureSail_canC auth_val) fun b _ => by cases b <;> exact PureSail.pure trivial

private theorem load_tail_inv (U : UnprivCapInv) (hclearG : ClosedUnderClearGlobal U)
    (rd : regidx) (v auth_val : Capability)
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
      hclearG _ _ (U.clearTagIf_cap hv clear_tag) h)) fun _ hfinal =>
  PreservesInv.bind (U.wY_bits rd hfinal) fun _ _ => PreservesInv.pure trivial

theorem execute_LoadCapImm_inv {VAddrOk PAddrOk : BitVec 64 → Prop}
    (U : UnprivCapInv) (M : UnprivMemInv U VAddrOk PAddrOk) (hclearG : ClosedUnderClearGlobal U)
    (rd rs1 : regidx) (imm : BitVec 12) : PreservesInv U.inv (execute_LoadCapImm rd rs1 imm) := by
  unfold execute_LoadCapImm; dsimp only
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ hauth_cap =>
    PreservesInv.bind (U.liftPure (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read)) fun err herr => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    have hva : VAddrOk (bits_of_virtaddr vaddr) := M.auth_vaddr_ok auth_val _ Cap_Read hauth_cap (herr rfl).1
    refine PreservesInv.bind (U.liftPure (pureSail_canC_tagged auth_val)) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (M.translateAddr_inv vaddr _) fun tr htr => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind (M.mem_read_cap_inv _ addr pbmt false false false (htr hva)) fun mr hmr => ?_
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢; split
        · exact PreservesInv.pure trivial
        · exact load_tail_inv U hclearG rd v auth_val hmr ext_ptw

theorem execute_LoadResCap_inv {VAddrOk PAddrOk : BitVec 64 → Prop}
    (U : UnprivCapInv) (M : UnprivMemInv U VAddrOk PAddrOk) (hclearG : ClosedUnderClearGlobal U)
    (rd rs1 : regidx) (aq rl : Bool) :
    PreservesInv U.inv (execute_LoadResCap rd rs1 aq rl) := by
  unfold execute_LoadResCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ hauth_cap =>
    PreservesInv.bind (U.liftPure (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read)) fun err herr => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    have hva : VAddrOk (bits_of_virtaddr vaddr) := M.auth_vaddr_ok auth_val _ Cap_Read hauth_cap (herr rfl).1
    refine PreservesInv.bind (U.liftPure (pureSail_canC_tagged auth_val)) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (M.translateAddr_inv vaddr _) fun tr htr => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind (M.mem_read_cap_inv _ addr pbmt aq (aq && rl) true (htr hva)) fun mr hmr => ?_
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢; split
        · exact PreservesInv.pure trivial
        · exact PreservesInv.bind (M.load_reservation_inv _) fun _ _ =>
            load_tail_inv U hclearG rd v auth_val hmr ext_ptw

theorem execute_StoreCapImm_inv {VAddrOk PAddrOk : BitVec 64 → Prop}
    (U : UnprivCapInv) (M : UnprivMemInv U VAddrOk PAddrOk)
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

theorem execute_StoreCondCap_inv {VAddrOk PAddrOk : BitVec 64 → Prop}
    (U : UnprivCapInv) (M : UnprivMemInv U VAddrOk PAddrOk)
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

theorem execute_AMOSwapCap_inv {VAddrOk PAddrOk : BitVec 64 → Prop}
    (U : UnprivCapInv) (M : UnprivMemInv U VAddrOk PAddrOk) (hclearG : ClosedUnderClearGlobal U)
    (rd rs2 rs1 : regidx) (aq rl : Bool) : PreservesInv U.inv (execute_AMOSwapCap rd rs2 rs1 aq rl) := by
  unfold execute_AMOSwapCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ hauth_cap =>
    PreservesInv.bind (U.liftPure (pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite)) fun err herr => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    have hva : VAddrOk (bits_of_virtaddr vaddr) := M.auth_vaddr_ok auth_val _ Cap_ReadWrite hauth_cap (herr rfl).1
    refine PreservesInv.bind (U.rY_bits rs2) fun c_rs2 hc_rs2 =>
      PreservesInv.bind (U.liftPure (pureSail_canC auth_val)) fun cPerm _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (U.liftPure ((pureSail_legalizeStoredPermissions _ auth_val).weaken fun _ h =>
        U.downwardOf _ _ (U.clearTagIf_cap hc_rs2 _) h)) fun c2 hc2 =>
      PreservesInv.bind (U.liftPure (pureSail_canC_tagged auth_val)) fun _ _ =>
      PreservesInv.bind (M.translateAddr_inv vaddr _) fun tr htr => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩; dsimp only; split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind (M.mem_read_cap_inv _ addr pbmt aq (aq && rl) false (htr hva)) fun mr hmr => ?_
        cases mr with
        | Err _ => exact PreservesInv.pure trivial
        | Ok v =>
          dsimp only at hmr ⊢; split
          · exact PreservesInv.pure trivial
          · refine PreservesInv.bind (M.mem_write_cap_inv addr pbmt c2 (aq && rl) rl false hc2) fun mw _ => ?_
            cases mw with
            | Err _ => exact PreservesInv.pure trivial
            | Ok _ => exact load_tail_inv U hclearG rd v auth_val hmr ext_ptw

end CheriProofs
