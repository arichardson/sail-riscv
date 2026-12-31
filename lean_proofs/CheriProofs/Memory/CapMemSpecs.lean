/-
  CheriProofs.Memory.CapMemSpecs
  =======================
  Shared operational elimination specifications for the 5 uncompressed CHERI
  capability memory instructions (`LoadCapImm`, `LoadResCap`, `StoreCapImm`,
  `StoreCondCap`, `AMOSwapCap`), exposing the exact Sail execution trace once
  so `CapLoadStorePermissions`, `LocalCapNonLeakage`, `Sandboxing`, and
  `SandboxConfidentiality` do not repeatedly unwind the same Sail definitions.
-/

import CheriProofs.Memory.MemorySafety

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType ExecutionResult

/-! ### 1. Byte-Level Write Authority & Shared Helpers -/

/-- Exact byte-level write authorization matching `ext_data_get_addr`. -/
def CapByteWriteAuthorised (auth_val : Capability) (vaddr : BitVec 64) : Prop :=
  auth_val.tag = true ∧
  capIsMalformed auth_val = false ∧
  capIsSealed auth_val = false ∧
  (∃ s', (canW auth_val).run default = EStateM.Result.ok true s') ∧
  (∃ base top,
    capBounds auth_val = some (base, top) ∧
    ((base ≤ vaddr.toNat ∧ vaddr.toNat + 1 ≤ min top (2 ^ 64)) ∨
     (base = 0 ∧ 2 ^ 64 ≤ top)))

/-- Every byte-level write authorized by a capability in `Auth` targets a virtual
    address inside `SandboxVAddr`. -/
def AuthWriteBoundedToVAddr (Auth : AuthoritySet) (SandboxVAddr : BitVec 64 → Prop) : Prop :=
  ∀ c va, Auth.holds c → CapByteWriteAuthorised c va → SandboxVAddr va

theorem capByteWriteAuthorised_of_capMemAuthorised {c : Capability} {va : BitVec 64}
    {acc : CapAccessType}
    (hw : acc = .Cap_Write ∨ acc = .Cap_ReadWrite)
    (hauth : CapMemAuthorised c va acc) :
    ∀ k < 16, CapByteWriteAuthorised c (BitVec.ofNat 64 (va.toNat + k)) := by
  obtain ⟨ht, hnm, huns, hperm, base, top, hcb, hcase⟩ := hauth
  have hcanw : ∃ s', (canW c).run default = .ok true s' := by
    rcases hw with rfl | rfl
    · exact hperm
    · exact hperm.2
  have hcs : Functions.cap_size.toNat = 16 := by decide
  rw [hcs] at hcase
  intro k hk
  refine ⟨ht, hnm, huns, hcanw, base, top, hcb, ?_⟩
  rcases hcase with ⟨hlo, hhi⟩ | hinf
  · left
    have hlt : va.toNat + k < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 (va.toNat + k)).toNat = va.toNat + k := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hto]; omega
  · right; exact hinf

theorem subpage_of_aligned_16 {va : BitVec 64}
    (halign : is_aligned_vaddr (virtaddr.Virtaddr va) Functions.cap_size.toNat = true) :
    va.toNat % 4096 + 16 ≤ 4096 := by
  have hdvd : 16 ∣ va.toNat := by
    simp only [is_aligned_vaddr, beq_iff_eq] at halign
    have hcs : Functions.cap_size.toNat = 16 := by decide
    rw [hcs] at halign
    have hmod : va.toNat % 16 = 0 := by
      have : (va.toNat : Int) % (16 : Int) = 0 := by
        simpa [BitVec.toNatInt, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] using halign
      exact_mod_cast this
    exact Nat.dvd_of_mod_eq_zero hmod
  have hdvd_mod : 16 ∣ va.toNat % 4096 := (Nat.dvd_mod_iff (by decide : 16 ∣ 4096)).mpr hdvd
  have hlt : va.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
  omega

theorem cap_mem_standard_errors_ne_retire (auth : Capability) (vaddr : virtaddr) (acc : CapAccessType)
    (s s' : State) (r : ExecutionResult)
    (h : (cap_mem_standard_errors auth vaddr acc).run s = .ok (some r) s') :
    r ≠ RETIRE_SUCCESS := by
  unfold cap_mem_standard_errors at h
  sail_step h => b, _, _
  cases b with
  | false =>
    simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at h
    cases h.1; intro hne; cases hne
  | true =>
    simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hal : is_aligned_vaddr vaddr Functions.cap_size.toNat
    · simp only [hal, Bool.not_false, ↓reduceIte, pure_ok_iff] at h
      cases h.1; intro hne; cases hne
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h
      cases h.1

theorem pureSail_canC_tagged (auth_val : Capability) :
    PureSail (do if (← canC auth_val) then pure ext_access_type.Tagged else pure ext_access_type.Data) :=
  PureSail.bind (pureSail_canC auth_val) fun b _ => by cases b <;> exact PureSail.pure trivial

theorem canC_tagged_eval (auth_val : Capability) (bC : Bool) {s : State}
    (hc : (canC auth_val).run s = .ok bC s) :
    (do if (← canC auth_val) then pure ext_access_type.Tagged else pure ext_access_type.Data).run s =
      .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s := by
  rw [esm_bind_ok hc]; cases bC <;> rfl

theorem cap_load_clear_flag_eval (auth_val : Capability) (bC : Bool) (ptw : ext_ptw)
    {s : State} (hc : (canC auth_val).run s = .ok bC s) (sq : State) :
    ((pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
      (do pure (Functions.not (← canC auth_val)))).run sq =
      .ok ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC) sq := by
  cases ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear with
  | true => rfl
  | false =>
    rw [orM_pure_false, esm_bind_ok ((pureSail_canC auth_val).transfer hc sq)]
    rfl

theorem cap_load_tail_elim (rd : regidx) (v auth_val : Capability) (bC : Bool) (ptw : ext_ptw)
    {s s' : State} {res : ExecutionResult}
    (hc : (canC auth_val).run s = .ok bC s)
    (hrun : (do
      let clear_tag ← (pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
        (do pure (Functions.not (← canC auth_val)))
      let cr := clearTagIf v clear_tag
      wY_bits rd (← legalizeLoadedPermissions cr auth_val)
      pure RETIRE_SUCCESS).run s = .ok res s') :
    ∃ res_cap : Capability,
      (legalizeLoadedPermissions
        (clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC))
        auth_val).run s = .ok res_cap s ∧
      (wY_bits rd res_cap).run s = .ok () s' ∧
      res = RETIRE_SUCCESS := by
  rw [esm_bind_ok (cap_load_clear_flag_eval auth_val bC ptw hc s)] at hrun
  dsimp only at hrun
  sail_step hrun => res_cap, s1, hleg
  have hs1 := (pureSail_legalizeLoadedPermissions _ auth_val).stateEq hleg
  rw [hs1] at hleg hrun
  sail_step hrun => _, s2, hwy
  obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
  exact ⟨res_cap, hleg, hs' ▸ hwy, hres.symm⟩

theorem cap_store_cond_tail_elim (rd : regidx) (v : BitVec 64)
    {s s' : State} {res : ExecutionResult}
    (hrun : (do wX_bits rd v; cancel_reservation (); pure RETIRE_SUCCESS).run s = .ok res s') :
    ∃ s1 : State,
      (wX_bits rd v).run s = .ok () s1 ∧
      (cancel_reservation ()).run s1 = .ok () s' ∧
      res = RETIRE_SUCCESS := by
  sail_step hrun => _, s1, hwx
  sail_step hrun => _, s2, hcr
  obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
  exact ⟨s1, hwx, hs' ▸ hcr, hres.symm⟩

/-! ### 2. Shared Elimination Theorems for All 5 Cap-Memory Executors -/

/-- Exact operational decomposition of `execute_LoadCapImm` and `execute_LoadResCap`. -/
def CapLoadOutcome (rd : regidx) (isRes aq rl : Bool) (offset : BitVec 64)
    (rs1 : regidx) (s : State) (res : ExecutionResult) (s' : State) : Prop :=
  ∃ (auth_val : Capability) (vaddr : virtaddr),
    (get_cheri_mode_cap_addr rs1 offset).run s = .ok (auth_val, vaddr) s ∧
    (((cap_mem_standard_errors auth_val vaddr Cap_Read).run s = .ok (some res) s ∧ s' = s) ∨
     ((cap_mem_standard_errors auth_val vaddr Cap_Read).run s = .ok none s ∧
      CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_Read ∧
      is_aligned_vaddr vaddr Functions.cap_size.toNat = true ∧
      ∃ (bC : Bool) (tr : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s_tr : State),
        (canC auth_val).run s = .ok bC s ∧
        (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s = .ok tr s_tr ∧
        match tr with
        | .Err (e, ext_ptw) => res = Translate_Exception (vaddr, e, ext_ptw) ∧ s' = s_tr
        | .Ok (addr, pbmt, ext_ptw) =>
          ∃ (mr : Result Capability ExceptionType) (s_mr : State),
            (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt aq (aq && rl) isRes).run s_tr = .ok mr s_mr ∧
            match mr with
            | .Err e => res = Memory_Exception (vaddr, e) ∧ s' = s_mr
            | .Ok v =>
              (cap_load_should_trap ext_ptw v.tag = true ∧
               res = Translate_Exception (vaddr, ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte CheriPageAccess.CheriPage_Ld)), ext_ptw) ∧
               s' = s_mr) ∨
              (cap_load_should_trap ext_ptw v.tag = false ∧
               ∃ (s_lr : State) (res_cap : Capability),
                 (if isRes then (load_reservation (bits_of_physaddr addr)).run s_mr = .ok () s_lr else s_lr = s_mr) ∧
                 (legalizeLoadedPermissions
                   (clearTagIf v ((ext_ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC))
                   auth_val).run s_lr = .ok res_cap s_lr ∧
                 (wY_bits rd res_cap).run s_lr = .ok () s' ∧
                 res = RETIRE_SUCCESS)))

theorem execute_LoadCapImm_elim (rd rs1 : regidx) (imm : BitVec 12)
    {s s' : State} {res : ExecutionResult}
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok res s') :
    CapLoadOutcome rd false false false (sign_extend (m := 64) imm) rs1 s res s' := by
  unfold execute_LoadCapImm at hrun; dsimp only at hrun
  sail_step hrun => ⟨auth_val, vaddr⟩, s1, hga
  have hs1 := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hga; subst s1
  sail_step hrun => err, s2, hse
  have hse_spec := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read s err s2 hse
  rw [hse_spec.1] at hse hrun
  refine ⟨auth_val, vaddr, hga, ?_⟩
  cases err with
  | some r =>
    obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
    exact Or.inl ⟨hres ▸ hse, hs'.symm⟩
  | none =>
    obtain ⟨hauth, halign⟩ := hse_spec.2.1 rfl
    sail_step hrun => tag, s3t, htag_m
    sail_step htag_m => bC, s3, hc
    have hs3 := (pureSail_canC auth_val).stateEq hc; subst s3
    have ⟨htag_eq, hs3t⟩ : tag = (if bC then ext_access_type.Tagged else ext_access_type.Data) ∧ s3t = s := by
      cases bC <;> (simp only [Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at htag_m; exact ⟨htag_m.1.symm, htag_m.2.symm⟩)
    subst tag; subst s3t
    sail_step hrun => typ, s3p, htyp; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp htyp
    sail_step hrun => tr, s_tr, htr
    refine Or.inr ⟨hse, hauth, halign, bC, tr, s_tr, hc, htr, ?_⟩
    cases tr with
    | Err p => rcases p with ⟨e, ext_ptw⟩; obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; exact ⟨hres.symm, hs'.symm⟩
    | Ok t =>
      rcases t with ⟨addr, pbmt, ext_ptw⟩
      sail_step hrun => mr, s_mr, hmr
      refine ⟨mr, s_mr, hmr, ?_⟩
      cases mr with
      | Err e => obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; exact ⟨hres.symm, hs'.symm⟩
      | Ok v =>
        dsimp only at hrun
        cases htrap : cap_load_should_trap ext_ptw v.tag with
        | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; exact Or.inl ⟨htrap, hrun.1.symm, hrun.2.symm⟩
        | false =>
          simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨res_cap, hleg, hwy, hres⟩ :=
            cap_load_tail_elim rd v auth_val bC ext_ptw ((pureSail_canC auth_val).transfer hc s_mr) hrun
          exact Or.inr ⟨htrap, s_mr, res_cap, rfl, hleg, hwy, hres⟩

theorem execute_LoadResCap_elim (rd rs1 : regidx) (aq rl : Bool)
    {s s' : State} {res : ExecutionResult}
    (hrun : (execute_LoadResCap rd rs1 aq rl).run s = .ok res s') :
    CapLoadOutcome rd true aq rl (zeros (n := 64)) rs1 s res s' := by
  unfold execute_LoadResCap at hrun
  sail_step hrun => ⟨auth_val, vaddr⟩, s1, hga
  have hs1 := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hga; subst s1
  sail_step hrun => err, s2, hse
  have hse_spec := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read s err s2 hse
  rw [hse_spec.1] at hse hrun
  refine ⟨auth_val, vaddr, hga, ?_⟩
  cases err with
  | some r =>
    obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
    exact Or.inl ⟨hres ▸ hse, hs'.symm⟩
  | none =>
    obtain ⟨hauth, halign⟩ := hse_spec.2.1 rfl
    sail_step hrun => tag, s3t, htag_m
    sail_step htag_m => bC, s3, hc
    have hs3 := (pureSail_canC auth_val).stateEq hc; subst s3
    have ⟨htag_eq, hs3t⟩ : tag = (if bC then ext_access_type.Tagged else ext_access_type.Data) ∧ s3t = s := by
      cases bC <;> (simp only [Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at htag_m; exact ⟨htag_m.1.symm, htag_m.2.symm⟩)
    subst tag; subst s3t
    sail_step hrun => typ, s3p, htyp; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp htyp
    sail_step hrun => tr, s_tr, htr
    refine Or.inr ⟨hse, hauth, halign, bC, tr, s_tr, hc, htr, ?_⟩
    cases tr with
    | Err p => rcases p with ⟨e, ext_ptw⟩; obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; exact ⟨hres.symm, hs'.symm⟩
    | Ok t =>
      rcases t with ⟨addr, pbmt, ext_ptw⟩
      sail_step hrun => mr, s_mr, hmr
      refine ⟨mr, s_mr, hmr, ?_⟩
      cases mr with
      | Err e => obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; exact ⟨hres.symm, hs'.symm⟩
      | Ok v =>
        dsimp only at hrun
        cases htrap : cap_load_should_trap ext_ptw v.tag with
        | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; exact Or.inl ⟨htrap, hrun.1.symm, hrun.2.symm⟩
        | false =>
          simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
          sail_step hrun => _, s_lr, hlr
          obtain ⟨res_cap, hleg, hwy, hres⟩ :=
            cap_load_tail_elim rd v auth_val bC ext_ptw ((pureSail_canC auth_val).transfer hc s_lr) hrun
          exact Or.inr ⟨htrap, s_lr, res_cap, hlr, hleg, hwy, hres⟩

/-- Exact operational decomposition of `execute_StoreCapImm`. -/
theorem execute_StoreCapImm_elim (rs2 rs1 : regidx) (imm : BitVec 12)
    {s s' : State} {res : ExecutionResult}
    (hrun : (execute_StoreCapImm rs2 rs1 imm).run s = .ok res s') :
    ∃ (auth_val : Capability) (vaddr : virtaddr),
      (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s ∧
      (((cap_mem_standard_errors auth_val vaddr Cap_Write).run s = .ok (some res) s ∧ s' = s) ∨
       ((cap_mem_standard_errors auth_val vaddr Cap_Write).run s = .ok none s ∧
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_Write ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true ∧
        ∃ (raw_rs2 rs2_cap : Capability) (bC : Bool)
          (tr : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s_tr : State),
          (rY_bits rs2).run s = .ok raw_rs2 s ∧
          (canC auth_val).run s = .ok bC s ∧
          (legalizeStoredPermissions (clearTagIf raw_rs2 (Functions.not bC)) auth_val).run s = .ok rs2_cap s ∧
          (translateAddr vaddr (AccessType.Write (if rs2_cap.tag then ext_access_type.Tagged else ext_access_type.Data))).run s = .ok tr s_tr ∧
          match tr with
          | .Err (e, ext_ptw) => res = Translate_Exception (vaddr, e, ext_ptw) ∧ s' = s_tr
          | .Ok (addr, pbmt, _) =>
            (∃ e, mem_write_ea_cap addr false false false = .Err e ∧ res = Memory_Exception (vaddr, e) ∧ s' = s_tr) ∨
            (mem_write_ea_cap addr false false false = .Ok () ∧
             ∃ mw : Result Bool ExceptionType,
               (mem_write_cap addr pbmt rs2_cap false false false).run s_tr = .ok mw s' ∧
               ((mw = .Ok true ∧ res = RETIRE_SUCCESS) ∨
                (∃ e, mw = .Err e ∧ res = Memory_Exception (vaddr, e)))))) := by
  unfold execute_StoreCapImm at hrun; dsimp only at hrun
  sail_step hrun => ⟨auth_val, vaddr⟩, s1, hga
  have hs1 := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hga
  subst s1
  sail_step hrun => err, s2, hse
  have hse_spec := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s err s2 hse
  rw [hse_spec.1] at hse hrun
  refine ⟨auth_val, vaddr, hga, ?_⟩
  cases err with
  | some r =>
    obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
    exact Or.inl ⟨hres ▸ hse, hs'.symm⟩
  | none =>
    obtain ⟨hauth, halign⟩ := hse_spec.2.1 rfl
    sail_step hrun => raw_rs2, s3, hr2
    have hs3 := stateEq_rY_bits rs2 s raw_rs2 s3 hr2; subst s3
    sail_step hrun => bC, s4, hc
    have hs4 := (pureSail_canC auth_val).stateEq hc; subst s4
    simp only [pure_bind] at hrun
    sail_step hrun => rs2_cap, s5, hleg
    have hs5 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq hleg; subst s5
    sail_step hrun => tr, s_tr, htr
    refine Or.inr ⟨hse, hauth, halign, raw_rs2, rs2_cap, bC, tr, s_tr, hr2, hc, hleg, htr, ?_⟩
    cases tr with
    | Err p =>
      rcases p with ⟨e, ext_ptw⟩
      obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
      exact ⟨hres.symm, hs'.symm⟩
    | Ok t =>
      rcases t with ⟨addr, pbmt, ext_ptw⟩
      dsimp only at hrun
      cases hea : mem_write_ea_cap addr (false && false) false false with
      | Err e =>
        simp only [hea, pure_ok_iff] at hrun
        exact Or.inl ⟨e, hea, hrun.1.symm, hrun.2.symm⟩
      | Ok u =>
        simp only [hea] at hrun
        sail_step hrun => mw, s_mw, hmw
        refine Or.inr ⟨hea, mw, ?_, ?_⟩
        · cases mw with
          | Err e =>
            obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; exact hs' ▸ hmw
          | Ok b =>
            cases b
            · exact False.elim (internal_error_not_ok hrun)
            · obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun; exact hs' ▸ hmw
        · cases mw with
          | Err e => exact Or.inr ⟨e, rfl, (pure_ok_iff.mp hrun).1.symm⟩
          | Ok b =>
            cases b
            · exact False.elim (internal_error_not_ok hrun)
            · exact Or.inl ⟨rfl, (pure_ok_iff.mp hrun).1.symm⟩

/-- Exact operational decomposition of `execute_StoreCondCap`. -/
theorem execute_StoreCondCap_elim (rd rs2 rs1 : regidx) (aq rl : Bool)
    {s s' : State} {res : ExecutionResult}
    (hrun : (execute_StoreCondCap rd rs2 rs1 aq rl).run s = .ok res s') :
    ∃ (auth_val : Capability) (vaddr : virtaddr),
      (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s ∧
      (((cap_mem_standard_errors auth_val vaddr Cap_Write).run s = .ok (some res) s ∧ s' = s) ∨
       ((cap_mem_standard_errors auth_val vaddr Cap_Write).run s = .ok none s ∧
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_Write ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true ∧
        ∃ (raw_rs2 rs2_cap : Capability) (bC : Bool)
          (tr : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s_tr : State),
          (rY_bits rs2).run s = .ok raw_rs2 s ∧
          (canC auth_val).run s = .ok bC s ∧
          (legalizeStoredPermissions (clearTagIf raw_rs2 (Functions.not bC)) auth_val).run s = .ok rs2_cap s ∧
          (translateAddr vaddr (AccessType.Write (if rs2_cap.tag then ext_access_type.Tagged else ext_access_type.Data))).run s = .ok tr s_tr ∧
          match tr with
          | .Err (e, ext_ptw) => res = Translate_Exception (vaddr, e, ext_ptw) ∧ s' = s_tr
          | .Ok (addr, pbmt, _) =>
            (match_reservation (bits_of_physaddr addr) = false ∧
             ∃ s1, (wX_bits rd (zero_extend (m := 64) 1#1)).run s_tr = .ok () s1 ∧
                   (cancel_reservation ()).run s1 = .ok () s' ∧ res = RETIRE_SUCCESS) ∨
            (match_reservation (bits_of_physaddr addr) = true ∧
             ((∃ e, mem_write_ea_cap addr (aq && rl) rl true = .Err e ∧ res = Memory_Exception (vaddr, e) ∧ s' = s_tr) ∨
              (mem_write_ea_cap addr (aq && rl) rl true = .Ok () ∧
               ∃ (mw : Result Bool ExceptionType) (s_mw : State),
                 (mem_write_cap addr pbmt rs2_cap (aq && rl) rl true).run s_tr = .ok mw s_mw ∧
                 match mw with
                 | .Err e => res = Memory_Exception (vaddr, e) ∧ s' = s_mw
                 | .Ok b =>
                   ∃ s1, (wX_bits rd (zero_extend (m := 64) (if b then 0#1 else 1#1))).run s_mw = .ok () s1 ∧
                         (cancel_reservation ()).run s1 = .ok () s' ∧ res = RETIRE_SUCCESS))))) := by
  unfold execute_StoreCondCap at hrun
  sail_step hrun => ⟨auth_val, vaddr⟩, s1, hga
  have hs1 := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hga
  subst s1
  sail_step hrun => err, s2, hse
  have hse_spec := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s err s2 hse
  rw [hse_spec.1] at hse hrun
  refine ⟨auth_val, vaddr, hga, ?_⟩
  cases err with
  | some r =>
    obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
    exact Or.inl ⟨hres ▸ hse, hs'.symm⟩
  | none =>
    obtain ⟨hauth, halign⟩ := hse_spec.2.1 rfl
    sail_step hrun => raw_rs2, s3, hr2
    have hs3 := stateEq_rY_bits rs2 s raw_rs2 s3 hr2; subst s3
    sail_step hrun => bC, s4, hc
    have hs4 := (pureSail_canC auth_val).stateEq hc; subst s4
    simp only [pure_bind] at hrun
    sail_step hrun => rs2_cap, s5, hleg
    have hs5 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq hleg; subst s5
    sail_step hrun => tr, s_tr, htr
    refine Or.inr ⟨hse, hauth, halign, raw_rs2, rs2_cap, bC, tr, s_tr, hr2, hc, hleg, htr, ?_⟩
    cases tr with
    | Err p =>
      rcases p with ⟨e, ext_ptw⟩
      obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
      exact ⟨hres.symm, hs'.symm⟩
    | Ok t =>
      rcases t with ⟨addr, pbmt, ext_ptw⟩
      dsimp only at hrun
      cases hmres : match_reservation (bits_of_physaddr addr) with
      | false =>
        simp only [hmres, Functions.not, Bool.not_false, ↓reduceIte] at hrun
        obtain ⟨s1, hwx, hcr, hres⟩ := cap_store_cond_tail_elim rd _ hrun
        exact Or.inl ⟨hmres, s1, hwx, hcr, hres⟩
      | true =>
        simp only [hmres, Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
        refine Or.inr ⟨hmres, ?_⟩
        cases hea : mem_write_ea_cap addr (aq && rl) rl true with
        | Err e =>
          simp only [hea, pure_ok_iff] at hrun
          exact Or.inl ⟨e, rfl, hrun.1.symm, hrun.2.symm⟩
        | Ok u =>
          cases u
          simp only [hea] at hrun
          sail_step hrun => mw, s_mw, hmw
          refine Or.inr ⟨rfl, mw, s_mw, hmw, ?_⟩
          cases mw with
          | Err e =>
            obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
            exact ⟨hres.symm, hs'.symm⟩
          | Ok b =>
            cases b <;> exact cap_store_cond_tail_elim rd _ hrun

/-- Exact operational decomposition of `execute_AMOSwapCap`. -/
theorem execute_AMOSwapCap_elim (rd rs2 rs1 : regidx) (aq rl : Bool)
    {s s' : State} {res : ExecutionResult}
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = .ok res s') :
    ∃ (auth_val : Capability) (vaddr : virtaddr),
      (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s ∧
      (((cap_mem_standard_errors auth_val vaddr Cap_ReadWrite).run s = .ok (some res) s ∧ s' = s) ∨
       ((cap_mem_standard_errors auth_val vaddr Cap_ReadWrite).run s = .ok none s ∧
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_ReadWrite ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true ∧
        ∃ (raw_rs2 rs2_cap : Capability) (bC : Bool) (typ : AccessType ext_access_type)
          (tr : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s_tr : State),
          (rY_bits rs2).run s = .ok raw_rs2 s ∧
          (canC auth_val).run s = .ok bC s ∧
          (legalizeStoredPermissions (clearTagIf raw_rs2 (Functions.not bC)) auth_val).run s = .ok rs2_cap s ∧
          typ = AccessType.ReadWrite
            ((if bC then ext_access_type.Tagged else ext_access_type.Data),
             (if rs2_cap.tag then ext_access_type.Tagged else ext_access_type.Data)) ∧
          (translateAddr vaddr typ).run s = .ok tr s_tr ∧
          match tr with
          | .Err (e, ext_ptw) => res = Translate_Exception (vaddr, e, ext_ptw) ∧ s' = s_tr
          | .Ok (addr, pbmt, ext_ptw) =>
            (∃ e, mem_write_ea_cap addr (aq && rl) rl false = .Err e ∧ res = Memory_Exception (vaddr, e) ∧ s' = s_tr) ∨
            (mem_write_ea_cap addr (aq && rl) rl false = .Ok () ∧
             ∃ (mr : Result Capability ExceptionType) (s_mr : State),
               (mem_read_cap typ addr pbmt aq (aq && rl) false).run s_tr = .ok mr s_mr ∧
               match mr with
               | .Err e => res = Memory_Exception (vaddr, e) ∧ s' = s_mr
               | .Ok v =>
                 (cap_load_should_trap ext_ptw v.tag = true ∧
                  res = Translate_Exception (vaddr, ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte CheriPageAccess.CheriPage_Ld)), ext_ptw) ∧
                  s' = s_mr) ∨
                 (cap_load_should_trap ext_ptw v.tag = false ∧
                  ∃ (mw : Result Bool ExceptionType) (s_mw : State),
                    (mem_write_cap addr pbmt rs2_cap (aq && rl) rl false).run s_mr = .ok mw s_mw ∧
                    match mw with
                    | .Err e => res = Memory_Exception (vaddr, e) ∧ s' = s_mw
                    | .Ok _ =>
                      ∃ res_cap : Capability,
                        (legalizeLoadedPermissions
                          (clearTagIf v ((ext_ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC))
                          auth_val).run s_mw = .ok res_cap s_mw ∧
                        (wY_bits rd res_cap).run s_mw = .ok () s' ∧
                        res = RETIRE_SUCCESS)))) := by
  unfold execute_AMOSwapCap at hrun
  sail_step hrun => ⟨auth_val, vaddr⟩, s1, hga
  have hs1 := stateEq_get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hga
  subst s1
  sail_step hrun => err, s2, hse
  have hse_spec := pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite s err s2 hse
  rw [hse_spec.1] at hse hrun
  refine ⟨auth_val, vaddr, hga, ?_⟩
  cases err with
  | some r =>
    obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
    exact Or.inl ⟨hres ▸ hse, hs'.symm⟩
  | none =>
    obtain ⟨hauth, halign⟩ := hse_spec.2.1 rfl
    sail_step hrun => raw_rs2, s3, hr2
    have hs3 := stateEq_rY_bits rs2 s raw_rs2 s3 hr2; subst s3
    sail_step hrun => bC, s4, hc
    have hs4 := (pureSail_canC auth_val).stateEq hc; subst s4
    simp only [pure_bind] at hrun
    sail_step hrun => rs2_cap, s5, hleg
    have hs5 := (pureSail_legalizeStoredPermissions _ auth_val).stateEq hleg; subst s5
    simp only [bind_assoc] at hrun
    sail_step hrun => bC2, s5a, hc2
    rw [hc] at hc2; cases hc2
    have htag_ev : (if bC = true then (pure ext_access_type.Tagged : SailM _) else pure ext_access_type.Data).run s =
        .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s := by cases bC <;> rfl
    rw [esm_bind_ok htag_ev] at hrun
    sail_step hrun => tr, s_tr, htr
    refine Or.inr ⟨hse, hauth, halign, raw_rs2, rs2_cap, bC, _, tr, s_tr, hr2, hc, hleg, rfl, htr, ?_⟩
    cases tr with
    | Err p =>
      rcases p with ⟨e, ext_ptw⟩
      obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
      exact ⟨hres.symm, hs'.symm⟩
    | Ok t =>
      rcases t with ⟨addr, pbmt, ext_ptw⟩
      dsimp only at hrun
      cases hea : mem_write_ea_cap addr (aq && rl) rl false with
      | Err e =>
        simp only [hea, pure_ok_iff] at hrun
        exact Or.inl ⟨e, hea, hrun.1.symm, hrun.2.symm⟩
      | Ok u =>
        simp only [hea] at hrun
        sail_step hrun => mr, s_mr, hmr
        refine Or.inr ⟨hea, mr, s_mr, hmr, ?_⟩
        cases mr with
        | Err e =>
          obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
          exact ⟨hres.symm, hs'.symm⟩
        | Ok v =>
          dsimp only at hrun
          cases htrap : cap_load_should_trap ext_ptw v.tag with
          | true =>
            simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun
            exact Or.inl ⟨htrap, hrun.1.symm, hrun.2.symm⟩
          | false =>
            simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
            sail_step hrun => mw, s_mw, hmw
            refine Or.inr ⟨htrap, mw, s_mw, hmw, ?_⟩
            cases mw with
            | Err e =>
              obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
              exact ⟨hres.symm, hs'.symm⟩
            | Ok _ =>
              obtain ⟨res_cap, hleg_l, hwy, hres⟩ :=
                cap_load_tail_elim rd v auth_val bC ext_ptw ((pureSail_canC auth_val).transfer hc s_mw) hrun
              exact ⟨res_cap, hleg_l, hwy, hres⟩

end CheriProofs
