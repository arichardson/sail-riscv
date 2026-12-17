/-
  CheriProofs.LoadStoreAndPte
  ===========================
  Explicit architectural enforcement proofs for:
  1. Capability load/store permission checks (`C`, `LG`, `LM`, `SL`) across
     `LY`, `LR.Y`, `SY`, `AMOSWAP.Y`, `C.LY`, `C.LYSP`, `C.SY`, `C.SYSP`.
  2. Complete CHERI PTE `Y` / `YW` / `YR` / `YRG` / `YD` specifications
     (`ext_pte_is_invalid`, `pte_permission_ok`, `updated_cheri_pte_bits`,
     `translationException`, `cap_load_should_trap`) + Svade fault-priority bug witness.
-/

import CheriProofs.IntegrityAndMemChecks

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Permission Queries & `setArchPerms` Enforcement -/

theorem legalizePermsAndMode_64_clears (perms : ArchPerms) (mode : PointerMode) :
    (perms.W = false → (legalizePermsAndMode_64 perms mode).1.W = false ∧
                       (legalizePermsAndMode_64 perms mode).1.SL = false) ∧
    (perms.LM = false → (legalizePermsAndMode_64 perms mode).1.LM = false) ∧
    (perms.LG = false → (legalizePermsAndMode_64 perms mode).1.LG = false) := by
  rcases perms with ⟨R, W, C, X, LM, SL, LG, ASR⟩
  cases mode <;> revert R W C X LM SL LG ASR <;> decide

theorem getArchPermsLegalized_malformed (c : Capability) (s : State) (hmal : capIsMalformed c = true) :
    (getArchPermsLegalized c).run s = EStateM.Result.ok null_perms s := by
  unfold getArchPermsLegalized getArchPerms getCapPermsAndMode; simp only [hmal, ↓reduceIte, pure_bind]; rfl

theorem setArchPerms_spec (cap : Capability) (perms : ArchPerms) (s s' : State) (cap' : Capability)
    (hrun : (setArchPerms cap perms).run s = EStateM.Result.ok cap' s') :
    s' = s ∧ cap'.tag = cap.tag ∧ cap'.g = cap.g ∧ cap'.sealed = cap.sealed ∧
    (∀ s2, perms.W = false → (canW cap').run s2 = .ok false s2 ∧ (canSL cap').run s2 = .ok false s2) ∧
    (∀ s2, perms.LM = false → (canLM cap').run s2 = .ok false s2) ∧
    (∀ s2, perms.LG = false → (canLG cap').run s2 = .ok false s2) := by
  unfold setArchPerms at hrun
  sail_step hrun => mode, s1, hmode
  rw [(pureSail_getCapMode cap).stateEq hmode] at hrun
  obtain ⟨rfl, ⟨heq, _, _, hpack⟩, _⟩ := pureSail_setCapPermsAndMode cap perms mode s cap' s' hrun
  have hget : ∀ s2, (getArchPermsLegalized cap').run s2 =
      .ok (if capIsMalformed cap' then null_perms else (legalizePermsAndMode perms mode).1) s2 := by
    intro s2
    cases hm' : capIsMalformed cap' with
    | true => exact getArchPermsLegalized_malformed cap' s2 hm'
    | false =>
      have hp := hpack hm'; simp only [Bool.false_eq_true, ↓reduceIte]
      have hg0 : (getArchPerms cap').run default = .ok (some (legalizePermsAndMode perms mode).1) default := by
        unfold capPackedPerms at hp
        cases h0 : (getArchPerms cap').run default with
        | error _ _ => rw [h0] at hp; cases hp
        | ok opt sd =>
          rw [h0] at hp
          cases opt with
          | none => cases hp
          | some p0 =>
            have hsd := (pureSail_getArchPerms cap').stateEq h0
            have hpeq : packPerms p0 cap'.g cap'.sd_perms = packPerms (legalizePermsAndMode perms mode).1 cap.g cap.sd_perms := by simpa using hp
            have hge : cap'.g = cap.g := by rw [heq]
            have hsd_e : cap'.sd_perms = cap.sd_perms := by rw [heq]
            rw [hge, hsd_e] at hpeq; rw [packPerms_inj hpeq, hsd]
      have hleg0 : (getArchPermsLegalized cap').run default = .ok (legalizePermsAndMode perms mode).1 default := by
        unfold getArchPermsLegalized; rw [esm_bind_ok hg0]; rfl
      exact (pureSail_getArchPermsLegalized cap').transfer hleg0 s2
  have hclears := legalizePermsAndMode_64_clears perms mode
  refine ⟨rfl, by rw [heq], by rw [heq], by rw [heq], ?_, ?_, ?_⟩
  · intro s2 hW; unfold canW canSL; simp only [esm_bind_ok (hget s2)]
    cases capIsMalformed cap' <;> simp [null_perms, legalizePermsAndMode, hclears.1 hW]
  · intro s2 hLM; unfold canLM; rw [esm_bind_ok (hget s2)]
    cases capIsMalformed cap' <;> simp [null_perms, legalizePermsAndMode, hclears.2.1 hLM]
  · intro s2 hLG; unfold canLG; rw [esm_bind_ok (hget s2)]
    cases capIsMalformed cap' <;> simp [null_perms, legalizePermsAndMode, hclears.2.2 hLG]

/-! ### 2. Capability Load & Store Permission Legalization (`LG`, `LM`, `SL`) -/

theorem restrictLoadedG_spec (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hrun : (restrictLoadedG loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧ res.tag = loaded.tag ∧ capIsSealed res = capIsSealed loaded ∧
    (loaded.tag = true → (canLG auth).run s = EStateM.Result.ok false s → res.g = 0#1) := by
  unfold restrictLoadedG at hrun
  cases htag : loaded.tag with
  | false =>
    simp only [htag, andM, toBool, pure_bind, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    exact ⟨hrun.2.symm, hrun.1 ▸ htag, hrun.1 ▸ rfl, fun h => by cases h⟩
  | true =>
    simp only [htag, andM, toBool, pure_bind, bind_assoc] at hrun
    sail_step hrun => bLG, s1, hlg
    have hs1 := (pureSail_canLG auth).stateEq hlg; rw [hs1] at hlg hrun
    cases bLG with
    | false =>
      simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
      rw [← hrun.1, ← hrun.2]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | true =>
      simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
      rw [← hrun.1, ← hrun.2]; exact ⟨rfl, htag, rfl, fun _ h => by rw [hlg] at h; cases h⟩

theorem legalizeLoadedArchPerms_spec (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hrun : (legalizeLoadedArchPerms loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧ res.tag = loaded.tag ∧ res.g = loaded.g ∧ capIsSealed res = capIsSealed loaded ∧
    (loaded.tag = true → capIsSealed loaded = false → (canLG auth).run s = .ok false s →
      ∀ s2, (canLG res).run s2 = .ok false s2) ∧
    (loaded.tag = true → capIsSealed loaded = false → (canLM auth).run s = .ok false s →
      ∀ s2, (canW res).run s2 = .ok false s2 ∧ (canLM res).run s2 = .ok false s2 ∧ (canSL res).run s2 = .ok false s2) := by
  unfold legalizeLoadedArchPerms at hrun
  cases htu : (loaded.tag && Functions.not (capIsSealed loaded)) with
  | false =>
    simp only [htu, andM, toBool, pure_bind, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    rw [← hrun.1, ← hrun.2]
    exact ⟨rfl, rfl, rfl, rfl, fun ht hns => by simp [ht, hns, Functions.not] at htu,
           fun ht hns => by simp [ht, hns, Functions.not] at htu⟩
  | true =>
    simp only [htu, andM, toBool, pure_bind, bind_assoc] at hrun
    sail_step hrun => bLM, s1, hlm
    have hs1 := (pureSail_canLM auth).stateEq hlm; rw [hs1] at hlm hrun
    sail_step hrun => bLG, s2, hlg
    have hs2 := (pureSail_canLG auth).stateEq hlg; rw [hs2] at hlg hrun
    cases hcond : ((Functions.not bLM) || (Functions.not bLG)) with
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
      rw [← hrun.1, ← hrun.2]
      exact ⟨rfl, rfl, rfl, rfl,
        fun _ _ h => by rw [hlg] at h; cases h; simp [Functions.not] at hcond,
        fun _ _ h => by rw [hlm] at h; cases h; simp [Functions.not] at hcond⟩
    | true =>
      simp only [hcond, ↓reduceIte] at hrun
      sail_step hrun => p0, s3, hg; rw [(pureSail_getArchPermsLegalized loaded).stateEq hg] at hrun
      have hs := setArchPerms_spec loaded _ s s' res hrun
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun _ _ h sq => ?_, fun _ _ h sq => ?_⟩
      · rw [hlg] at h; cases h; exact hs.2.2.2.2.2.2 sq (by simp [Functions.not])
      · rw [hlm] at h; cases h
        obtain ⟨hW, hSL⟩ := hs.2.2.2.2.1 sq (by simp [Functions.not])
        exact ⟨hW, hs.2.2.2.2.2.1 sq (by simp [Functions.not]), hSL⟩

/-- Unified specification of `legalizeLoadedPermissions` covering untagged preservation,
    `¬canLG` enforcement, and `¬canLM` enforcement in a single proof. -/
theorem legalizeLoadedPermissions_spec (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hrun : (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧ res.tag = loaded.tag ∧ capIsSealed res = capIsSealed loaded ∧
    ((canLG auth).run s = .ok false s →
      (loaded.tag = true → res.g = 0#1) ∧
      (loaded.tag = true → capIsSealed loaded = false → ∀ s2, (canLG res).run s2 = .ok false s2)) ∧
    ((canLM auth).run s = .ok false s →
      loaded.tag = true → capIsSealed loaded = false →
        ∀ s2, (canW res).run s2 = .ok false s2 ∧ (canLM res).run s2 = .ok false s2 ∧ (canSL res).run s2 = .ok false s2) := by
  unfold legalizeLoadedPermissions at hrun
  sail_step hrun => lg0, s1, hrg
  have ⟨hs1, htag0, hseal0, hg0⟩ := restrictLoadedG_spec loaded auth s lg0 s1 hrg; subst s1
  cases hpm : permsMalformed lg0 with
  | true =>
    simp only [hpm, Functions.not, Bool.not_true, sys_legalize_malformed_permission_on_load,
               Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hnull : ∀ s2, (getArchPermsLegalized lg0).run s2 = .ok null_perms s2 :=
      fun s2 => getArchPermsLegalized_malformed lg0 s2 (by unfold capIsMalformed; simp [hpm])
    exact ⟨rfl, htag0, hseal0,
      fun hnoLG => ⟨fun ht => hg0 ht hnoLG, fun _ _ s2 => by unfold canLG; rw [esm_bind_ok (hnull s2)]; rfl⟩,
      fun _ _ _ s2 => by unfold canW canLM canSL; simp only [esm_bind_ok (hnull s2)]; exact ⟨rfl, rfl, rfl⟩⟩
  | false =>
    simp only [hpm, Functions.not, Bool.not_false, Bool.true_or, ↓reduceIte] at hrun
    have ⟨hs', htag1, hg1, hseal1, hclg, hclm⟩ := legalizeLoadedArchPerms_spec lg0 auth s res s' hrun
    exact ⟨hs', htag1.trans htag0, hseal1.trans hseal0,
      fun hnoLG => ⟨fun ht => hg1.trans (hg0 ht hnoLG), fun ht hns => hclg (htag0.trans ht) (hseal0.trans hns) hnoLG⟩,
      fun hnoLM ht hns => hclm (htag0.trans ht) (hseal0.trans hns) hnoLM⟩

theorem legalizeLoadedPermissions_without_LG (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hnoLG : (canLG auth).run s = .ok false s) (hrun : (legalizeLoadedPermissions loaded auth).run s = .ok res s') :
    s' = s ∧ res.tag = loaded.tag ∧ capIsSealed res = capIsSealed loaded ∧
    (loaded.tag = true → res.g = 0#1) ∧
    (loaded.tag = true → capIsSealed loaded = false → ∀ s2, (canLG res).run s2 = .ok false s2) :=
  let ⟨h1, h2, h3, h4, _⟩ := legalizeLoadedPermissions_spec loaded auth s res s' hrun
  let ⟨h4a, h4b⟩ := h4 hnoLG; ⟨h1, h2, h3, h4a, h4b⟩

theorem legalizeLoadedPermissions_without_LM (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hnoLM : (canLM auth).run s = .ok false s) (hrun : (legalizeLoadedPermissions loaded auth).run s = .ok res s') :
    s' = s ∧ res.tag = loaded.tag ∧ capIsSealed res = capIsSealed loaded ∧
    (loaded.tag = true → capIsSealed loaded = false →
      ∀ s2, (canW res).run s2 = .ok false s2 ∧ (canLM res).run s2 = .ok false s2 ∧ (canSL res).run s2 = .ok false s2) :=
  let ⟨h1, h2, h3, _, h5⟩ := legalizeLoadedPermissions_spec loaded auth s res s' hrun
  ⟨h1, h2, h3, h5 hnoLM⟩

theorem legalizeStoredPermissions_spec (stored auth : Capability) (s : State) (res : Capability) (s' : State)
    (hrun : (legalizeStoredPermissions stored auth).run s = .ok res s') :
    s' = s ∧ (stored.tag = false → res.tag = false) ∧
    ((canSL auth).run s = .ok false s → stored.g = 0#1 → res.tag = false) := by
  unfold legalizeStoredPermissions legalizeSL clearTagIf at hrun
  sail_step hrun => bSL, s1, hsl
  have hs1 := (pureSail_canSL auth).stateEq hsl; rw [hs1] at hsl hrun
  simp only [pure_bind, pure_ok_iff] at hrun; obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨rfl, fun ht => by simp [ht], fun hnoSL hloc => ?_⟩
  rw [hsl] at hnoSL; cases hnoSL; simp [hloc, zeros, Functions.not]

theorem legalizeStoredPermissions_without_SL (stored auth : Capability) (s : State) (res : Capability) (s' : State)
    (hnoSL : (canSL auth).run s = .ok false s) (hlocal : stored.g = 0#1)
    (hrun : (legalizeStoredPermissions stored auth).run s = .ok res s') : res.tag = false ∧ s' = s :=
  let ⟨hs, _, h⟩ := legalizeStoredPermissions_spec stored auth s res s' hrun; ⟨h hnoSL hlocal, hs⟩

/-! ### 3. End-to-End Capability Load, Store, and AMO Enforcement -/

/-- Shared postcondition for loaded capabilities (`LY`, `LR.Y`, `AMOSWAP.Y`):
    enforces `¬canC` → untagged, `¬canLG` → local & no `LG`, and `¬canLM` → no `W`/`LM`/`SL`. -/
abbrev LoadPermsEnforced (auth_val out : Capability) (s_auth : State) : Prop :=
  ((canC auth_val).run s_auth = .ok false s_auth → out.tag = false) ∧
  ((canLG auth_val).run s_auth = .ok false s_auth →
    (out.tag = true → out.g = 0#1) ∧
    (out.tag = true → capIsSealed out = false → ∀ sq, (canLG out).run sq = .ok false sq)) ∧
  ((canLM auth_val).run s_auth = .ok false s_auth →
    out.tag = true → capIsSealed out = false →
      ∀ sq, (canW out).run sq = .ok false sq ∧ (canLM out).run sq = .ok false sq ∧ (canSL out).run sq = .ok false sq)

private theorem cap_mem_standard_errors_ne_retire (auth : Capability) (vaddr : virtaddr) (acc : CapAccessType)
    (s s' : State) (r : ExecutionResult) (h : (cap_mem_standard_errors auth vaddr acc).run s = .ok (some r) s') :
    r ≠ RETIRE_SUCCESS := by
  unfold cap_mem_standard_errors at h; sail_step h => b, _, _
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

private theorem cap_load_finalize_perms_spec (rd : regidx) (v auth_val : Capability) (ptw : ext_ptw)
    (s_auth s4 s' : State)
    (hrun : (do
      let c ← legalizeLoadedPermissions
        (clearTagIf v (← ((Pure.pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
          (do Pure.pure (Functions.not (← canC auth_val)))))) auth_val
      wY_bits rd c
      Pure.pure RETIRE_SUCCESS).run s4 = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' → LoadPermsEnforced auth_val out s_auth := by
  sail_step hrun => bClr, s4a, hclr; sail_step hrun => res_cap, s5, hleg
  sail_step hrun => _, s6, hwy; obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
  intro out s'' hr
  rcases wY_bits_read_eq rd res_cap hwy hr with rfl | h_eq
  · exact ⟨fun _ => rfl, fun _ => ⟨(fun h => by cases h), (fun h _ => by cases h)⟩, fun _ h => by cases h⟩
  · rw [h_eq]
    have hs4a : s4a = s4 := by
      cases hclb : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear)
      · rw [hclb, orM_pure_false] at hclr; sail_step hclr => _, sa, hc
        rw [(pureSail_canC auth_val).stateEq hc] at hclr; exact (pure_ok_iff.mp hclr).2.symm
      · rw [hclb, orM_pure_true] at hclr; cases hclr; rfl
    subst s4a
    have ⟨_, hteq, hseq, hlg_spec, hlm_spec⟩ := legalizeLoadedPermissions_spec _ auth_val s4 res_cap s5 hleg
    refine ⟨fun hnoC => ?_, fun hnoLG => ?_, fun hnoLM ht hns => ?_⟩
    · have hbClr : bClr = true := by
        cases hclb : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear)
        · rw [hclb, orM_pure_false, esm_bind_ok ((pureSail_canC auth_val).transfer hnoC s4)] at hclr
          exact (pure_ok_iff.mp hclr).1.symm
        · rw [hclb, orM_pure_true] at hclr; cases hclr; rfl
      subst hbClr; rw [hteq]; simp [clearTagIf, Functions.not]
    · have ⟨hgz, hclg⟩ := hlg_spec ((pureSail_canLG auth_val).transfer hnoLG s4)
      exact ⟨fun ht => hgz (hteq.symm.trans ht), fun ht hns => hclg (hteq.symm.trans ht) (hseq.symm.trans hns)⟩
    · exact hlm_spec ((pureSail_canLM auth_val).transfer hnoLM s4) (hteq.symm.trans ht) (hseq.symm.trans hns)

theorem execute_LoadCapImm_retire_spec (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok RETIRE_SUCCESS s') :
    ∃ (auth_val : Capability) (vaddr : virtaddr) (bC : Bool) (typ : AccessType ext_access_type)
      (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (v res_cap : Capability) (s1 s2 s3 s4 : State),
      (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1 ∧
      (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2 ∧
      (canC auth_val).run s2 = .ok bC s2 ∧
      typ = AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data) ∧
      (translateAddr vaddr typ).run s2 = .ok (.Ok (addr, pbmt, ptw)) s3 ∧
      (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt false false false).run s3 = .ok (.Ok v) s4 ∧
      cap_load_should_trap ptw v.tag = false ∧
      (legalizeLoadedPermissions
        (clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC))
        auth_val).run s4 = .ok res_cap s4 ∧
      (∀ out s'', (rY_bits rd).run s' = .ok out s'' → out = null_cap ∨ out = res_cap) := by
  unfold execute_LoadCapImm at hrun
  sail_step hrun => ⟨auth_val, vaddr⟩, s1, hga; sail_step hrun => err, s2, hse
  cases err with
  | some r => exact absurd (pure_ok_iff.mp hrun).1 (cap_mem_standard_errors_ne_retire _ _ _ _ _ _ hse)
  | none =>
    simp only [bind_assoc] at hrun
    sail_step hrun => bC, s2a, hc1
    have hs2a := (pureSail_canC auth_val).stateEq hc1; rw [hs2a] at hc1 hrun
    rw [esm_bind_ok (show (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM _)).run s2 =
      .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 by cases bC <;> rfl)] at hrun
    simp only [pure_bind] at hrun; sail_step hrun => tr, s3, htr
    cases tr with
    | Err _ => cases (pure_ok_iff.mp hrun).1
    | Ok res_tr =>
      rcases res_tr with ⟨addr, pbmt, ptw⟩; sail_step hrun => mr, s4, hmr
      cases mr with
      | Err _ => cases (pure_ok_iff.mp hrun).1
      | Ok v =>
        cases htrap : cap_load_should_trap ptw v.tag with
        | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; cases hrun.1
        | false =>
          simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
          have hct : ((Pure.pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
              (do Pure.pure (Functions.not (← canC auth_val)))).run s4 =
              .ok ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC) s4 := by
            cases (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear)
            · rw [orM_pure_false, esm_bind_ok ((pureSail_canC auth_val).transfer hc1 s4)]; rfl
            · rfl
          rw [esm_bind_ok hct] at hrun
          sail_step hrun => res_cap, s4a, hleg
          have hs4a := (pureSail_legalizeLoadedPermissions _ auth_val).stateEq hleg; rw [hs4a] at hleg hrun
          sail_step hrun => _, s5, hwy; obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
          exact ⟨auth_val, vaddr, bC, _, addr, pbmt, ptw, v, res_cap, s1, s2, s3, s4,
                 hga, hse, hc1, rfl, htr, hmr, htrap, hleg, fun _ _ hr => wY_bits_read_eq rd res_cap hwy hr⟩

theorem execute_LoadCapImm_no_C_no_tag (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1)
    (hnoC : (canC auth_val).run s1 = .ok false s1)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' → out.tag = false := by
  obtain ⟨_, _, _, _, _, _, _, _, res_cap, _, s2, _, s4, hga', _, hc1, _, _, _, _, hleg, hrd⟩ :=
    execute_LoadCapImm_retire_spec rd rs1 imm s s' hrun
  rw [hga] at hga'; cases hga'; rw [(pureSail_canC auth_val).transfer hnoC s2] at hc1; cases hc1
  have htag := (legalizeLoadedPermissions_spec _ _ _ _ _ hleg).2.1
  intro out s'' hr; rcases hrd out s'' hr with rfl | rfl; rfl; simpa [clearTagIf, Functions.not] using htag

theorem execute_LoadCapImm_no_LG (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1)
    (hnoLG : (canLG auth_val).run s1 = .ok false s1)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' →
      (out.tag = true → out.g = 0#1) ∧
      (out.tag = true → capIsSealed out = false → ∀ s_q, (canLG out).run s_q = .ok false s_q) := by
  obtain ⟨_, _, _, _, _, _, _, _, res_cap, _, _, _, s4, hga', _, _, _, _, _, _, hleg, hrd⟩ :=
    execute_LoadCapImm_retire_spec rd rs1 imm s s' hrun
  rw [hga] at hga'; cases hga'
  have ⟨_, hteq, hseq, hgz, hclg⟩ := legalizeLoadedPermissions_without_LG _ _ _ _ _ ((pureSail_canLG auth_val).transfer hnoLG s4) hleg
  intro out s'' hr; rcases hrd out s'' hr with rfl | rfl
  · exact ⟨(fun h => by cases h), (fun h _ => by cases h)⟩
  · exact ⟨fun ht => hgz (hteq.symm.trans ht), fun ht hns => hclg (hteq.symm.trans ht) (hseq.symm.trans hns)⟩

theorem execute_LoadCapImm_no_LM (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1)
    (hnoLM : (canLM auth_val).run s1 = .ok false s1)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' →
      out.tag = true → capIsSealed out = false →
        ∀ s_q, (canW out).run s_q = .ok false s_q ∧ (canLM out).run s_q = .ok false s_q ∧ (canSL out).run s_q = .ok false s_q := by
  obtain ⟨_, _, _, _, _, _, _, _, res_cap, _, _, _, s4, hga', _, _, _, _, _, _, hleg, hrd⟩ :=
    execute_LoadCapImm_retire_spec rd rs1 imm s s' hrun
  rw [hga] at hga'; cases hga'
  have ⟨_, hteq, hseq, hclm⟩ := legalizeLoadedPermissions_without_LM _ _ _ _ _ ((pureSail_canLM auth_val).transfer hnoLM s4) hleg
  intro out s'' hr ht hns; rcases hrd out s'' hr with rfl | rfl; cases ht
  exact hclm (hteq.symm.trans ht) (hseq.symm.trans hns)

theorem execute_LoadCapImm_CapLoadClear_no_tag (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw)
    (s1 s2 s3 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1)
    (hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2)
    (hc : (canC auth_val).run s2 = .ok bC s2)
    (htr : (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
      .ok (.Ok (addr, pbmt, ptw)) s3)
    (hclr : ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadClear)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' → out.tag = false := by
  obtain ⟨_, _, _, _, _, _, _, _, res_cap, _, _, _, _, hga', hse', hc', htyp', htr', _, _, hleg, hrd⟩ :=
    execute_LoadCapImm_retire_spec rd rs1 imm s s' hrun
  rw [hga] at hga'; cases hga'; rw [hse] at hse'; cases hse'; rw [hc] at hc'; cases hc'
  rw [htyp', htr] at htr'; cases htr'
  have hbeq : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) = true := by rw [hclr]; decide
  have htag := (legalizeLoadedPermissions_spec _ _ _ _ _ hleg).2.1
  intro out s'' hr; rcases hrd out s'' hr with rfl | rfl; rfl; simpa [clearTagIf, Functions.not, hbeq] using htag

theorem execute_C_LY_eq_LoadCapImm (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    execute_C_LY rdc rsc1 uimm = execute_LoadCapImm (creg2reg_idx rdc) (creg2reg_idx rsc1) (zero_extend (m := 12) uimm) := rfl
theorem execute_C_LYSP_eq_LoadCapImm (rd : regidx) (uimm : BitVec 10) :
    execute_C_LYSP rd uimm = execute_LoadCapImm rd sp (zero_extend (m := 12) uimm) := rfl
theorem execute_C_SY_eq_StoreCapImm (rsc2 rsc1 : cregidx) (uimm : BitVec 9) :
    execute_C_SY rsc2 rsc1 uimm = execute_StoreCapImm (creg2reg_idx rsc2) (creg2reg_idx rsc1) (zero_extend (m := 12) uimm) := rfl
theorem execute_C_SYSP_eq_StoreCapImm (rs2 : regidx) (uimm : BitVec 10) :
    execute_C_SYSP rs2 uimm = execute_StoreCapImm rs2 sp (zero_extend (m := 12) uimm) := rfl

theorem store_cap_prep_spec (rs2 : regidx) (auth_val raw_rs2 rs2_cap : Capability) (s s' : State)
    (hr2 : (rY_bits rs2).run s = .ok raw_rs2 s)
    (hprep : (do let c ← rY_bits rs2
                 let c ← Pure.pure (clearTagIf c (Functions.not (← canC auth_val)))
                 legalizeStoredPermissions c auth_val).run s = .ok rs2_cap s') :
    s' = s ∧ ((canC auth_val).run s = .ok false s → rs2_cap.tag = false) ∧
    ((canSL auth_val).run s = .ok false s → raw_rs2.g = 0#1 → rs2_cap.tag = false) := by
  rw [esm_bind_ok hr2] at hprep
  sail_step hprep => bC, s1, hc
  have hs1 := (pureSail_canC auth_val).stateEq hc; rw [hs1] at hc hprep
  simp only [pure_bind] at hprep
  have ⟨hs', htag_f, hnoSL⟩ := legalizeStoredPermissions_spec _ auth_val s rs2_cap s' hprep
  refine ⟨hs', fun hnoC => ?_, fun hSL hloc => hnoSL hSL (by simpa [clearTagIf] using hloc)⟩
  rw [hc] at hnoC; cases hnoC; exact htag_f (by simp [clearTagIf, Functions.not])

theorem execute_StoreCapImm_no_C_no_tag (rs2 rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1)
    (hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Write).run s1 = .ok none s1)
    (hnoC : (canC auth_val).run s1 = .ok false s1)
    (hrun : (execute_StoreCapImm rs2 rs1 imm).run s = .ok RETIRE_SUCCESS s') :
    ∃ (rs2_cap : Capability) (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (s2 : State),
      rs2_cap.tag = false ∧
      (translateAddr vaddr (AccessType.Write ext_access_type.Data)).run s1 = .ok (.Ok (addr, pbmt, ptw)) s2 ∧
      (mem_write_cap addr pbmt rs2_cap false false false).run s2 = .ok (.Ok true) s' := by
  unfold execute_StoreCapImm at hrun
  rw [esm_bind_ok hga, esm_bind_ok hse] at hrun; dsimp only at hrun
  sail_step hrun => raw, s1a, hr2
  have hs1a : s1a = s1 := by
    unfold rY_bits rY rX_full at hr2; cases rs2; dsimp only at hr2
    split at hr2; exact (pure_ok_iff.mp hr2).2.symm; all_goals exact (readReg_ok_elim hr2).2
  subst s1a; rw [esm_bind_ok hnoC] at hrun; simp only [pure_bind] at hrun
  sail_step hrun => rs2_cap, s1b, hls
  have ⟨hs1b, htag_f, _⟩ := legalizeStoredPermissions_spec _ auth_val s1 rs2_cap s1b hls; subst s1b
  have htag : rs2_cap.tag = false := htag_f (by simp [clearTagIf, Functions.not])
  simp only [htag, Bool.false_eq_true, ↓reduceIte] at hrun; sail_step hrun => tr, s2, htr
  cases tr with
  | Err _ => cases (pure_ok_iff.mp hrun).1
  | Ok res_tr =>
    rcases res_tr with ⟨addr, pbmt, ptw⟩
    cases hea : mem_write_ea_cap addr (false && false) false false with
    | Err _ => simp only [hea, pure_ok_iff] at hrun; cases hrun.1
    | Ok _ =>
      simp only [hea] at hrun; sail_step hrun => mw, s3, hmw
      cases mw with
      | Err _ => cases (pure_ok_iff.mp hrun).1
      | Ok b =>
        cases b; exact absurd hrun internal_error_not_ok
        obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rs2_cap, addr, pbmt, ptw, s2, htag, htr, hmw⟩

theorem execute_LoadResCap_perms_spec (rd rs1 : regidx) (aq rl : Bool) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1)
    (hrun : (execute_LoadResCap rd rs1 aq rl).run s = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' → LoadPermsEnforced auth_val out s1 := by
  unfold execute_LoadResCap at hrun; rw [esm_bind_ok hga] at hrun; sail_step hrun => err, s2, hse
  cases err with
  | some r => exact absurd (pure_ok_iff.mp hrun).1 (cap_mem_standard_errors_ne_retire _ _ _ _ _ _ hse)
  | none =>
    simp only [bind_assoc] at hrun; sail_step hrun => bC, s2a, _
    rw [esm_bind_ok (show (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM _)).run s2a =
      .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2a by cases bC <;> rfl)] at hrun
    simp only [pure_bind] at hrun; sail_step hrun => tr, s3, _
    cases tr with
    | Err _ => cases (pure_ok_iff.mp hrun).1
    | Ok res_tr =>
      rcases res_tr with ⟨_, _, ptw⟩; sail_step hrun => mr, s4, _
      cases mr with
      | Err _ => cases (pure_ok_iff.mp hrun).1
      | Ok v =>
        cases htrap : cap_load_should_trap ptw v.tag with
        | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; cases hrun.1
        | false =>
          simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
          sail_step hrun => _, s4r, _
          exact cap_load_finalize_perms_spec rd v auth_val ptw s1 s4r s' hrun

theorem execute_AMOSwapCap_perms_spec (rd rs2 rs1 : regidx) (aq rl : Bool) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' → LoadPermsEnforced auth_val out s1 := by
  unfold execute_AMOSwapCap at hrun; rw [esm_bind_ok hga] at hrun; sail_step hrun => err, s2, hse
  cases err with
  | some r => exact absurd (pure_ok_iff.mp hrun).1 (cap_mem_standard_errors_ne_retire _ _ _ _ _ _ hse)
  | none =>
    simp only [bind_assoc] at hrun
    sail_step hrun => _, _, _; sail_step hrun => _, _, _; simp only [pure_bind] at hrun
    sail_step hrun => _, _, _; sail_step hrun => _, _, _; sail_step hrun => _, _, _
    sail_step hrun => tr, s3, _
    cases tr with
    | Err _ => cases (pure_ok_iff.mp hrun).1
    | Ok res_tr =>
      rcases res_tr with ⟨addr, _, ptw⟩
      cases hea : mem_write_ea_cap addr (aq && rl) rl false with
      | Err _ => simp only [hea, pure_ok_iff] at hrun; cases hrun.1
      | Ok _ =>
        simp only [hea] at hrun; sail_step hrun => mr, s4, _
        cases mr with
        | Err _ => cases (pure_ok_iff.mp hrun).1
        | Ok v =>
          cases htrap : cap_load_should_trap ptw v.tag with
          | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; cases hrun.1
          | false =>
            simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
            sail_step hrun => mw, s5, _
            cases mw with
            | Err _ => cases (pure_ok_iff.mp hrun).1
            | Ok _ => exact cap_load_finalize_perms_spec rd v auth_val ptw s1 s5 s' hrun

/-! ### 4. Complete CHERI PTE `Y` / `YW` / `YR` / `YRG` / `YD` Proofs & Svade Bug Witness -/

theorem ext_pte_is_invalid_spec (pte_flags : BitVec 8) (s : State) :
    (ext_pte_is_invalid pte_flags none).run s = .ok false s ∧
    (∀ ext : BitVec 10, pte_is_ptr pte_flags = true → _get_PTE_Ext_rvy ext ≠ 0#4 →
      (ext_pte_is_invalid pte_flags (some ext)).run s = .ok true s) ∧
    (∀ (ext : BitVec 10) (ms : BitVec 64), s.regs.get? Register.mstatus = some ms →
      _get_Mstatus_YRGE ms = 0#1 → _get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) ≠ 0#3 →
      (ext_pte_is_invalid pte_flags (some ext)).run s = .ok true s) := by
  refine ⟨rfl, fun ext hptr hne => ?_, fun ext ms hms hyrge hres => ?_⟩
  · unfold ext_pte_is_invalid
    have hneq : (_get_PTE_Ext_rvy ext != zeros (n := 4)) = true := by simp [zeros, bne_iff_ne, hne]
    simp only [hneq, hptr, Bool.and_self]; exact orM_pure_true
  · unfold ext_pte_is_invalid
    have hneq : (_get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) != zeros (n := 3)) = true := by
      simp [zeros, bne_iff_ne, hres]
    cases h1 : ((_get_PTE_Ext_rvy ext != zeros (n := 4)) && pte_is_ptr pte_flags) with
    | true =>
      change ((Pure.pure ((_get_PTE_Ext_rvy ext != zeros (n := 4)) && pte_is_ptr pte_flags) : SailM Bool) <||> _).run s = _
      rw [h1]; exact orM_pure_true
    | false =>
      change ((Pure.pure ((_get_PTE_Ext_rvy ext != zeros (n := 4)) && pte_is_ptr pte_flags) : SailM Bool) <||> _).run s = _
      rw [h1, orM_pure_false]
      simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
                 readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
                 hms, hyrge, beq_self_eq_true, hneq, Bool.and_self]

def pteUOk (ac : AccessType ext_access_type) (priv : Privilege) (do_sum : Bool) (pte : BitVec 8) : Bool :=
  match (ac, priv) with
  | (_, Privilege.User) => _get_PTE_Flags_U pte == 1#1
  | (AccessType.InstructionFetch (), Privilege.Supervisor) => _get_PTE_Flags_U pte == 0#1
  | (_, Privilege.Supervisor) => (_get_PTE_Flags_U pte == 0#1) || do_sum
  | (_, Privilege.Machine) => false

private theorem pte_rwxu_stateEq (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) {s s' : State} {b : Bool}
    (h : (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s = .ok b s') : s' = s := by
  unfold pte_rwxu_permission_ok at h
  cases ac with
  | Cache c => cases c <;> cases priv <;> first | exact (pure_ok_iff.mp h).2.symm | exact absurd h internal_error_not_ok
  | _ => cases priv <;> first | exact (pure_ok_iff.mp h).2.symm | exact absurd h internal_error_not_ok

private theorem pte_u_ok_step (ac : AccessType ext_access_type) (priv : Privilege) (do_sum : Bool) (pte : BitVec 8)
    {s s' : State} {b : Bool}
    (h : (match (ac, priv) with
      | (_, Privilege.User) => (Pure.pure (_get_PTE_Flags_U pte == 1#1) : SailM Bool)
      | (AccessType.InstructionFetch (), Privilege.Supervisor) => Pure.pure (_get_PTE_Flags_U pte == 0#1)
      | (_, Privilege.Supervisor) => Pure.pure ((_get_PTE_Flags_U pte == 0#1) || do_sum)
      | (_, Privilege.Machine) => internal_error "cheri/cheri_vmem_pte_ext.sail" 27 "m-mode mem perm check").run s = .ok b s') :
    s' = s ∧ b = pteUOk ac priv do_sum pte := by
  cases priv with
  | Machine => exact False.elim (internal_error_not_ok h)
  | User => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h; exact ⟨rfl, rfl⟩
  | Supervisor => cases ac <;> (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h; exact ⟨rfl, rfl⟩)

private theorem some_cheri_st_beq_none : ((some CheriPageAccess.CheriPage_St : Option CheriPageAccess) == none) = false := rfl

theorem pte_permission_ok_YRGE0_spec
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : s.regs.get? Register.mstatus = some ms) (hyrge0 : _get_Mstatus_YRGE ms = 0#1)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s') :
    let y := _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext))
    let pte_u_ok := pteUOk ac priv do_sum pte
    (y = 0#1 →
      ptw'.cap_load_behaviour = (if isTaggedRead ac then .CapLoadClear else .CapLoadOk) ∧
      ptw'.cheri_page_fault = (if pte_u_ok && isTaggedWrite ac then some .CheriPage_St else none) ∧
      ((pte_u_ok && isTaggedWrite ac) = true → ok = false)) ∧
    (y = 1#1 → ptw'.cap_load_behaviour = .CapLoadOk ∧ ptw'.cheri_page_fault = none) := by
  unfold pte_permission_ok at hrun
  sail_step hrun => _, s1, hrwx; rw [pte_rwxu_stateEq ac priv mxr do_sum pte hrwx] at hrun
  simp only [pure_bind] at hrun; sail_step hrun => _, s2, hu_ok
  have ⟨hs2, hu_eq⟩ := pte_u_ok_step ac priv do_sum pte hu_ok; subst s2; subst hu_eq
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
             readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
             hms, hyrge0, beq_self_eq_true, ↓reduceIte] at hrun
  dsimp only; constructor
  · intro hy0; simp only [hy0, beq_self_eq_true, ↓reduceIte, EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
    refine ⟨by cases isTaggedRead ac <;> rfl, by cases (_ && isTaggedWrite ac) <;> rfl, fun hst => ?_⟩
    rw [← hok]; simp only [hst, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]
  · intro hy1; simp only [hy1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
      EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨⟨_, hptw⟩, _⟩; rw [← hptw]; exact ⟨rfl, rfl⟩

private theorem pte_yr1_clb_eval (pte : BitVec 8) (yrg : BitVec 1) (s s4 : State) (ms : BitVec 64)
    (clb : CapLoadBehaviour) (hms : s.regs.get? Register.mstatus = some ms)
    (h : (if (_get_PTE_Flags_U pte == 1#1) = true then do
        let m ← readReg Register.mstatus
        if (yrg != _get_Mstatus_UYRG m) = true then Pure.pure CapLoadBehaviour.CapLoadTrap else Pure.pure .CapLoadOk
      else do
        let m ← readReg Register.mstatus
        if (yrg != _get_Mstatus_SYRG m) = true then Pure.pure CapLoadBehaviour.CapLoadTrap else Pure.pure .CapLoadOk).run s =
      .ok clb s4) :
    clb = if yrg != (if _get_PTE_Flags_U pte == 1#1 then _get_Mstatus_UYRG ms else _get_Mstatus_SYRG ms)
          then .CapLoadTrap else .CapLoadOk := by
  cases hu : (_get_PTE_Flags_U pte == 1#1)
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h ⊢
    sail_step h => m', _, hm'; obtain ⟨hgm, _⟩ := readReg_ok_elim hm'; rw [hms] at hgm; cases hgm
    cases hne : (yrg != _get_Mstatus_SYRG ms) <;>
      simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h ⊢ <;> exact h.1.symm
  · simp only [hu, ↓reduceIte] at h ⊢
    sail_step h => m', _, hm'; obtain ⟨hgm, _⟩ := readReg_ok_elim hm'; rw [hms] at hgm; cases hgm
    cases hne : (yrg != _get_Mstatus_UYRG ms) <;>
      simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h ⊢ <;> exact h.1.symm

theorem pte_permission_ok_YRGE1_spec
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : s.regs.get? Register.mstatus = some ms) (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s') :
    let rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)
    let yw := _get_PTE_RVY_SVYRG_YW rvy; let yr := _get_PTE_RVY_SVYRG_YR rvy; let yrg := _get_PTE_RVY_SVYRG_YRG rvy
    let xYRG := if _get_PTE_Flags_U pte == 1#1 then _get_Mstatus_UYRG ms else _get_Mstatus_SYRG ms
    let pte_u_ok := pteUOk ac priv do_sum pte
    ptw'.cheri_page_fault = (if (pte_u_ok && isTaggedWrite ac) && (yw == 0#1) then some .CheriPage_St else none) ∧
    (((pte_u_ok && isTaggedWrite ac) && (yw == 0#1)) = true → ok = false) ∧
    (isTaggedRead ac = false → ptw'.cap_load_behaviour = .CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 0#1 → yrg = 0#1 → ptw'.cap_load_behaviour = .CapLoadClear) ∧
    (isTaggedRead ac = true → yr = 0#1 → yrg = 1#1 → ptw'.cap_load_behaviour = .CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 1#1 → yrg = xYRG → ptw'.cap_load_behaviour = .CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 1#1 → yrg ≠ xYRG → ptw'.cap_load_behaviour = .CapLoadTrap) := by
  unfold pte_permission_ok at hrun
  sail_step hrun => _, s1, hrwx; rw [pte_rwxu_stateEq ac priv mxr do_sum pte hrwx] at hrun
  simp only [pure_bind] at hrun; sail_step hrun => _, s2, hu_ok
  have ⟨hs2, hu_eq⟩ := pte_u_ok_step ac priv do_sum pte hu_ok; subst s2; subst hu_eq
  simp only [bind_assoc] at hrun; sail_step hrun => ms', s3, hms'
  obtain ⟨hget, hs3⟩ := readReg_ok_elim hms'; subst hs3; rw [hms] at hget; cases hget
  simp only [hyrge1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hrun
  sail_step hrun => clb, s4, hclb; simp only [pure_bind, pure_ok_iff] at hrun
  obtain ⟨hpair, _⟩ := hrun; cases hpair; dsimp only
  refine ⟨by cases (_ && isTaggedWrite ac) <;> cases (_ == 0#1) <;> rfl,
    fun h => by simp only [Bool.and_eq_true] at h; simp only [h.1.1, h.1.2, h.2, Bool.and_self, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false],
    fun htr => by simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hclb; exact hclb.1.symm,
    fun htr h0 g0 => by simp only [htr, ↓reduceIte, h0, g0, pure_ok_iff] at hclb; exact hclb.1.symm,
    fun htr h0 g1 => by simp only [htr, ↓reduceIte, h0, g1, pure_ok_iff] at hclb; exact hclb.1.symm,
    fun htr h1 heq => by
      simp only [htr, ↓reduceIte, h1] at hclb
      rw [pte_yr1_clb_eval pte _ s3 s4 ms clb hms hclb, heq]; simp,
    fun htr h1 hne => by
      simp only [htr, ↓reduceIte, h1] at hclb
      rw [pte_yr1_clb_eval pte _ s3 s4 ms clb hms hclb, bne_iff_ne.mpr hne]; rfl⟩

theorem updated_cheri_pte_bits_spec (pte : BitVec 64) (ac : AccessType ext_access_type) (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms) :
    let ext := Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)
    let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext))
    (isTaggedWrite ac = true → _get_Mstatus_YRGE ms = 1#1 → yd = 0#1 →
      ∃ pte', (updated_cheri_pte_bits pte ac).run s = .ok (some pte') s ∧
        _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte' 63 54)))) = 1#1) ∧
    ((isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1) →
      (updated_cheri_pte_bits pte ac).run s = .ok none s) := by
  dsimp only; constructor
  · intro htw hyrge hyd0; unfold updated_cheri_pte_bits ext_bits_of_PTE
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
               sail_assert, PreSail.sail_assert, Sail.BitVec.length, andM, toBool,
               beq_self_eq_true, ↓reduceIte, htw, hms, hyrge, hyd0, Bool.and_self]
    refine ⟨_, rfl, ?_⟩
    unfold _get_PTE_RVY_SVYRG_YD Mk_PTE_RVY_SVYRG _get_PTE_Ext_rvy Mk_PTE_Ext _update_PTE_Ext_rvy
      _update_PTE_RVY_SVYRG_YD Sail.BitVec.extractLsb Sail.BitVec.updateSubrange BitVec.updateSubrange'
    bv_decide
  · intro hnone; unfold updated_cheri_pte_bits ext_bits_of_PTE
    cases htw : isTaggedWrite ac with
    | false =>
      simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                 Sail.BitVec.length, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    | true =>
      rcases hnone with h | hyrge0 | hyd1
      · rw [htw] at h; cases h
      · simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                   readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
                   Sail.BitVec.length, beq_self_eq_true, hms, hyrge0,
                   show (0#1 == 1#1) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                   readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
                   Sail.BitVec.length, beq_self_eq_true, hms, hyd1,
                   show (1#1 == 0#1) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem translationException_spec (s : State) (ptw : ext_ptw) :
    (∀ t1 t2, (translationException (.Write t1) (.PTW_Access ()) ptw).run s = .ok (.E_SAMO_Access_Fault ()) s ∧
      (translationException (.ReadWrite (t1, t2)) (.PTW_Access ()) ptw).run s = .ok (.E_SAMO_Access_Fault ()) s ∧
      (translationException (.Read t1) (.PTW_Access ()) ptw).run s = .ok (.E_Load_Access_Fault ()) s) ∧
    (∀ e, ptw.cheri_page_fault = some e → ∀ t1 t2,
      (translationException (.Write t1) (.PTW_No_Permission ()) ptw).run s = .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte e))) s ∧
      (translationException (.Write t1) (.PTW_PTE_Update ()) ptw).run s = .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte e))) s ∧
      (translationException (.ReadWrite (t1, t2)) (.PTW_No_Permission ()) ptw).run s = .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte e))) s) ∧
    (ptw.cheri_page_fault = none → ∀ t1 t2,
      (translationException (.Write t1) (.PTW_No_Permission ()) ptw).run s = .ok (.E_SAMO_Page_Fault ()) s ∧
      (translationException (.ReadWrite (t1, t2)) (.PTW_No_Permission ()) ptw).run s = .ok (.E_SAMO_Page_Fault ()) s ∧
      (translationException (.Read t1) (.PTW_No_Permission ()) ptw).run s = .ok (.E_Load_Page_Fault ()) s) :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl⟩,
   fun _ h _ _ => by unfold translationException; simp [h],
   fun h _ _ => by unfold translationException; simp [h]⟩

theorem cap_load_should_trap_spec (ptw : ext_ptw) :
    (ptw.cap_load_behaviour ≠ .CapLoadTrap → ∀ tag, cap_load_should_trap ptw tag = false) ∧
    (cap_load_should_trap ptw true = true ↔ ptw.cap_load_behaviour = .CapLoadTrap) := by
  unfold cap_load_should_trap; cases ptw.cap_load_behaviour <;>
    exact ⟨(fun h tag => by first | exact absurd rfl h | rfl),
      ⟨(fun h => by first | rfl | cases h), (fun h => by first | rfl | cases h)⟩⟩

theorem bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms) (hyrge1 : _get_Mstatus_YRGE ms = 1#1) :
    ∃ (ptw' : ext_ptw),
      (pte_permission_ok (AccessType.Write ext_access_type.Tagged) Privilege.User false false
        0x57#8 (some 0x008#10) init_ext_ptw).run s = .ok (false, ptw') s ∧
      ptw'.cheri_page_fault = none ∧
      (translationException (AccessType.Write ext_access_type.Tagged) (.PTW_No_Permission ()) ptw').run s =
        .ok (.E_SAMO_Page_Fault ()) s := by
  refine ⟨init_ext_ptw, ?_, rfl, rfl⟩
  unfold pte_permission_ok pte_rwxu_permission_ok Functions.plat_enable_dirty_update
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
             readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
             hms, hyrge1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
             isWriteAc, isTaggedWrite, isTaggedRead]; rfl

end CheriProofs
