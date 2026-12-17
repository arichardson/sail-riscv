/-
  CheriProofs.LoadStoreAndPte
  ===========================
  Explicit architectural enforcement proofs for:
  1. **Capability load/store permission checks (`C`, `LG`, `LM`, `SL`)**:
     - `¬canC auth` forces `tag = false` on both loads (`LY`, `LR.Y`, `AMOSWAP.Y`,
       `C.LY`, `C.LYSP`) and stores (`SY`, `AMOSWAP.Y`, `C.SY`, `C.SYSP`);
     - `¬canLG auth` clears `g = 0#1` on tagged loads and strips `LG` on unsealed loads;
     - `¬canLM auth` strips `W`, `LM`, and `SL` on unsealed tagged loads;
     - `¬canSL auth` clears the tag when storing any local (`g = 0#1`) capability.
  2. **Complete CHERI PTE `Y` / `YW` / `YR` / `YRG` / `YD` specifications**:
     - `ext_pte_is_invalid_spec`, `pte_permission_ok_YRGE0_spec`, `pte_permission_ok_YRGE1_spec`,
       `updated_cheri_pte_bits_spec`, `translationException_spec`, `cap_load_should_trap_spec`.
     - `bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st`: formal witness of a
       Svade fault-priority bug in `model/cheri/cheri_vmem_pte_ext.sail`.
-/

import CheriProofs.IntegrityAndMemChecks

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Permission Queries & `setArchPerms` Enforcement -/

/-- `legalizePermsAndMode_64` never sets `W`, `LM`, `SL`, or `LG` when cleared in input,
    and clearing `W` also forces `SL = false`. -/
theorem legalizePermsAndMode_64_clears (perms : ArchPerms) (mode : PointerMode) :
    (perms.W = false → (legalizePermsAndMode_64 perms mode).1.W = false ∧
                       (legalizePermsAndMode_64 perms mode).1.SL = false) ∧
    (perms.LM = false → (legalizePermsAndMode_64 perms mode).1.LM = false) ∧
    (perms.LG = false → (legalizePermsAndMode_64 perms mode).1.LG = false) := by
  rcases perms with ⟨R, W, C, X, LM, SL, LG, ASR⟩
  cases mode <;> revert R W C X LM SL LG ASR <;> decide

private theorem ap_p_decode_state_indep (bits : BitVec 9) {s1 s2 : State}
    {pm : ArchPerms × PointerMode} {s1' : State}
    (h : (ap_p_decode bits).run s1 = EStateM.Result.ok pm s1') :
    s1' = s1 ∧ (ap_p_decode bits).run s2 = EStateM.Result.ok pm s2 := by
  unfold ap_p_decode ap_p_encdec_64_forwards at h ⊢
  dsimp only at h ⊢
  split at h
  · simp only [pure_ok_iff, and_true] at h ⊢
    exact ⟨h.2.symm, h.1⟩
  · simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
          throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h

private theorem getArchPermsLegalized_state_indep (c : Capability) {s1 s2 : State}
    {p : ArchPerms} {s1' : State}
    (h : (getArchPermsLegalized c).run s1 = EStateM.Result.ok p s1') :
    s1' = s1 ∧ (getArchPermsLegalized c).run s2 = EStateM.Result.ok p s2 := by
  unfold getArchPermsLegalized getArchPerms getCapPermsAndMode at h ⊢
  cases hmal : capIsMalformed c with
  | true =>
    simp only [hmal, ↓reduceIte, pure_bind, pure_ok_iff] at h ⊢
    exact ⟨h.2.symm, h.1, trivial⟩
  | false =>
    simp only [hmal, Bool.false_eq_true, ↓reduceIte, bind_assoc] at h ⊢
    sail_step h => pm, s1a, hdec
    have ⟨hs1a, hdec2⟩ := ap_p_decode_state_indep c.ap_p (s2 := s2) hdec
    subst s1a
    simp only [pure_bind, pure_ok_iff] at h
    rw [esm_bind_ok hdec2]
    exact ⟨h.2.symm, by simp [pure_bind, h.1]⟩

/-- Any malformed capability evaluates `getArchPermsLegalized` to `null_perms`. -/
theorem getArchPermsLegalized_malformed (c : Capability) (s : State)
    (hmal : capIsMalformed c = true) :
    (getArchPermsLegalized c).run s = EStateM.Result.ok null_perms s := by
  unfold getArchPermsLegalized getArchPerms getCapPermsAndMode
  simp only [hmal, ↓reduceIte, pure_bind]; rfl

private theorem archPermQuery_state_indep (f : ArchPerms → Bool) (c : Capability)
    {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (do pure (f (← getArchPermsLegalized c))).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (do pure (f (← getArchPermsLegalized c))).run s2 = EStateM.Result.ok b s2 := by
  sail_step h => p, s1a, hg
  have ⟨hs1a, hg2⟩ := getArchPermsLegalized_state_indep c (s2 := s2) hg
  subst s1a
  obtain ⟨hb, hs⟩ := pure_ok_iff.mp h
  rw [esm_bind_ok hg2]
  exact ⟨hs.symm, pure_ok_iff.mpr ⟨hb, rfl⟩⟩

theorem canC_state_indep (c : Capability) {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (canC c).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (canC c).run s2 = EStateM.Result.ok b s2 :=
  archPermQuery_state_indep ArchPerms.C c h

theorem canLG_state_indep (c : Capability) {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (canLG c).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (canLG c).run s2 = EStateM.Result.ok b s2 :=
  archPermQuery_state_indep ArchPerms.LG c h

theorem canLM_state_indep (c : Capability) {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (canLM c).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (canLM c).run s2 = EStateM.Result.ok b s2 :=
  archPermQuery_state_indep ArchPerms.LM c h

theorem canSL_state_indep (c : Capability) {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (canSL c).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (canSL c).run s2 = EStateM.Result.ok b s2 :=
  archPermQuery_state_indep ArchPerms.SL c h

/-- Exact behavior of `setArchPerms cap perms`: preserves state, `tag`, `g`, and `sealed`,
    and unconditionally clears `W`/`SL`, `LM`, and `LG` whenever cleared in `perms`. -/
theorem setArchPerms_spec (cap : Capability) (perms : ArchPerms) (s s' : State) (cap' : Capability)
    (hrun : (setArchPerms cap perms).run s = EStateM.Result.ok cap' s') :
    s' = s ∧
    cap'.tag = cap.tag ∧
    cap'.g = cap.g ∧
    cap'.sealed = cap.sealed ∧
    (∀ s2, perms.W = false →
      (canW cap').run s2 = EStateM.Result.ok false s2 ∧
      (canSL cap').run s2 = EStateM.Result.ok false s2) ∧
    (∀ s2, perms.LM = false → (canLM cap').run s2 = EStateM.Result.ok false s2) ∧
    (∀ s2, perms.LG = false → (canLG cap').run s2 = EStateM.Result.ok false s2) := by
  unfold setArchPerms at hrun
  sail_step hrun => mode, s1, hmode
  have hs1 : s1 = s := by
    unfold getCapMode getCapPermsAndMode at hmode
    cases hm : capIsMalformed cap with
    | true => simp only [hm, ↓reduceIte, pure_bind, pure_ok_iff] at hmode; exact hmode.2.symm
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hmode
      sail_step hmode => pm, s1a, hdec
      have hs1a := (ap_p_decode_state_indep cap.ap_p (s2 := s) hdec).1; subst s1a
      simp only [pure_bind, pure_ok_iff] at hmode; exact hmode.2.symm
  subst s1
  have ⟨_, heq, _, _, hpack⟩ := preservesRegs_setCapPermsAndMode cap perms mode s cap' s' hrun
  have hs' : s' = s := by
    unfold setCapPermsAndMode ap_p_encode ap_p_encdec_64_backwards at hrun
    dsimp only at hrun; split at hrun
    · simp only [pure_bind, pure_ok_iff] at hrun; exact hrun.2.symm
    · exact absurd hrun (by
        simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
              throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw])
  subst s'
  have hget : ∀ s2, (getArchPermsLegalized cap').run s2 =
      EStateM.Result.ok (if capIsMalformed cap' then null_perms else (legalizePermsAndMode perms mode).1) s2 := by
    intro s2
    cases hm' : capIsMalformed cap' with
    | true => exact getArchPermsLegalized_malformed cap' s2 hm'
    | false =>
      have hp := hpack hm'
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hg0 : (getArchPerms cap').run default = EStateM.Result.ok (some (legalizePermsAndMode perms mode).1) default := by
        unfold capPackedPerms at hp
        cases h0 : (getArchPerms cap').run default with
        | error _ _ => rw [h0] at hp; cases hp
        | ok opt sd =>
          rw [h0] at hp
          cases opt with
          | none => cases hp
          | some p0 =>
            have hp0 : p0 = (legalizePermsAndMode perms mode).1 := by
              have hpeq : packPerms p0 cap'.g cap'.sd_perms = packPerms (legalizePermsAndMode perms mode).1 cap.g cap.sd_perms := by
                simpa using hp
              rw [heq] at hpeq; exact packPerms_inj hpeq
            have hsd : sd = default := by
              have h0' := h0
              unfold getArchPerms getCapPermsAndMode at h0'
              simp only [hm', Bool.false_eq_true, ↓reduceIte, bind_assoc] at h0'
              sail_step h0' => pm, s1a, hdec
              have hs1a := (ap_p_decode_state_indep cap'.ap_p (s2 := default) hdec).1; subst s1a
              simp only [pure_bind, pure_ok_iff] at h0'; exact h0'.2.symm
            subst hp0; subst hsd; rfl
      have hleg0 : (getArchPermsLegalized cap').run default =
          EStateM.Result.ok (legalizePermsAndMode perms mode).1 default := by
        unfold getArchPermsLegalized; rw [esm_bind_ok hg0]; rfl
      exact (getArchPermsLegalized_state_indep cap' (s2 := s2) hleg0).2
  have hclears := legalizePermsAndMode_64_clears perms mode
  refine ⟨rfl, by rw [heq], by rw [heq], by rw [heq], ?_, ?_, ?_⟩
  · intro s2 hW
    unfold canW canSL
    simp only [esm_bind_ok (hget s2)]
    cases capIsMalformed cap' <;> simp [null_perms, legalizePermsAndMode, hclears.1 hW]
  · intro s2 hLM
    unfold canLM; rw [esm_bind_ok (hget s2)]
    cases capIsMalformed cap' <;> simp [null_perms, legalizePermsAndMode, hclears.2.1 hLM]
  · intro s2 hLG
    unfold canLG; rw [esm_bind_ok (hget s2)]
    cases capIsMalformed cap' <;> simp [null_perms, legalizePermsAndMode, hclears.2.2 hLG]

/-! ### 2. Capability Load & Store Permission Legalization (`LG`, `LM`, `SL`) -/

/-- Loading an untagged capability (`loaded.tag = false`) stays untagged and unmodified. -/
theorem legalizeLoadedPermissions_preserves_tag_false
    (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (htag : loaded.tag = false)
    (hrun : (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s') :
    res = loaded ∧ res.tag = false ∧ s' = s := by
  unfold legalizeLoadedPermissions restrictLoadedG legalizeLoadedArchPerms at hrun
  simp only [htag, andM, toBool, pure_bind, Bool.false_eq_true, Bool.false_and,
             Bool.or_self, ↓reduceIte] at hrun
  split at hrun <;> (
    simp only [pure_ok_iff] at hrun
    exact ⟨hrun.1.symm, hrun.1 ▸ htag, hrun.2.symm⟩)

/-- Specification of `restrictLoadedG`: preserves state, `tag`, and `sealed`, and clears
    `g := 0#1` whenever `loaded.tag = true ∧ ¬canLG auth`. -/
theorem restrictLoadedG_spec (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hrun : (restrictLoadedG loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧
    res.tag = loaded.tag ∧
    capIsSealed res = capIsSealed loaded ∧
    (loaded.tag = true → (canLG auth).run s = EStateM.Result.ok false s → res.g = 0#1) := by
  unfold restrictLoadedG at hrun
  cases htag : loaded.tag with
  | false =>
    simp only [htag, andM, toBool, pure_bind, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    exact ⟨hrun.2.symm, hrun.1 ▸ htag, hrun.1 ▸ rfl, fun h => by cases h⟩
  | true =>
    simp only [htag, andM, toBool, pure_bind, bind_assoc] at hrun
    sail_step hrun => bLG, s1, hlg
    have hs1 := (canLG_state_indep auth (s2 := s) hlg).1; subst s1
    cases bLG with
    | false =>
      simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
      rw [← hrun.1, ← hrun.2]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | true =>
      simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
      rw [← hrun.1, ← hrun.2]
      refine ⟨rfl, htag, rfl, fun _ hnoLG => ?_⟩
      rw [hlg] at hnoLG; cases hnoLG

/-- Specification of `legalizeLoadedArchPerms`: preserves state, `tag`, `g`, `sealed`,
    clears `LG` when `¬canLG auth`, and clears `W`/`LM`/`SL` when `¬canLM auth`. -/
theorem legalizeLoadedArchPerms_spec (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hrun : (legalizeLoadedArchPerms loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧
    res.tag = loaded.tag ∧
    res.g = loaded.g ∧
    capIsSealed res = capIsSealed loaded ∧
    (loaded.tag = true → capIsSealed loaded = false → (canLG auth).run s = EStateM.Result.ok false s →
      ∀ s2, (canLG res).run s2 = EStateM.Result.ok false s2) ∧
    (loaded.tag = true → capIsSealed loaded = false → (canLM auth).run s = EStateM.Result.ok false s →
      ∀ s2,
        (canW res).run s2 = EStateM.Result.ok false s2 ∧
        (canLM res).run s2 = EStateM.Result.ok false s2 ∧
        (canSL res).run s2 = EStateM.Result.ok false s2) := by
  unfold legalizeLoadedArchPerms at hrun
  cases htu : (loaded.tag && Functions.not (capIsSealed loaded)) with
  | false =>
    simp only [htu, andM, toBool, pure_bind, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    rw [← hrun.1, ← hrun.2]
    exact ⟨rfl, rfl, rfl, rfl,
           fun ht hns => by simp [ht, hns, Functions.not] at htu,
           fun ht hns => by simp [ht, hns, Functions.not] at htu⟩
  | true =>
    simp only [htu, andM, toBool, pure_bind, bind_assoc] at hrun
    sail_step hrun => bLM, s1, hlm
    have hs1 := (canLM_state_indep auth (s2 := s) hlm).1; subst s1
    sail_step hrun => bLG, s2, hlg
    have hs2 := (canLG_state_indep auth (s2 := s) hlg).1; subst s2
    cases hcond : ((Functions.not bLM) || (Functions.not bLG)) with
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
      rw [← hrun.1, ← hrun.2]
      refine ⟨rfl, rfl, rfl, rfl, fun _ _ hnoLG => ?_, fun _ _ hnoLM => ?_⟩
      · rw [hlg] at hnoLG; cases hnoLG; simp [Functions.not] at hcond
      · rw [hlm] at hnoLM; cases hnoLM; simp [Functions.not] at hcond
    | true =>
      simp only [hcond, ↓reduceIte] at hrun
      sail_step hrun => p0, s3, hg
      have hs3 := (getArchPermsLegalized_state_indep loaded (s2 := s) hg).1; subst s3
      have hset := setArchPerms_spec loaded _ s s' res hrun
      refine ⟨hset.1, hset.2.1, hset.2.2.1, hset.2.2.2.1, fun _ _ hnoLG sq => ?_, fun _ _ hnoLM sq => ?_⟩
      · rw [hlg] at hnoLG; cases hnoLG
        exact hset.2.2.2.2.2.2 sq (by simp [Functions.not])
      · rw [hlm] at hnoLM; cases hnoLM
        obtain ⟨hW, hSL⟩ := hset.2.2.2.2.1 sq (by simp [Functions.not])
        exact ⟨hW, hset.2.2.2.2.2.1 sq (by simp [Functions.not]), hSL⟩

/-- `legalizeLoadedPermissions` never mutates machine state and preserves `tag` and `sealed`. -/
theorem legalizeLoadedPermissions_preserves_meta
    (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hrun : (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧ res.tag = loaded.tag ∧ capIsSealed res = capIsSealed loaded := by
  unfold legalizeLoadedPermissions at hrun
  sail_step hrun => lg0, s1, hrg
  have ⟨hs1, htag0, hseal0, _⟩ := restrictLoadedG_spec loaded auth s lg0 s1 hrg; subst s1
  dsimp only at hrun; split at hrun
  · have ⟨hs', htag1, _, hseal1, _, _⟩ := legalizeLoadedArchPerms_spec lg0 auth s res s' hrun
    exact ⟨hs', htag1.trans htag0, hseal1.trans hseal0⟩
  · obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
    exact ⟨rfl, htag0, hseal0⟩

/-- **Load-Global (`LG`) Permission Enforcement (Unconditional)**:
    If `¬canLG auth`, any tagged loaded capability gets `g = 0#1`, and any tagged unsealed
    loaded capability also gets `canLG = false` (in every state `s2`, even if malformed). -/
theorem legalizeLoadedPermissions_without_LG
    (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hnoLG : (canLG auth).run s = EStateM.Result.ok false s)
    (hrun : (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧
    res.tag = loaded.tag ∧
    capIsSealed res = capIsSealed loaded ∧
    (loaded.tag = true → res.g = 0#1) ∧
    (loaded.tag = true → capIsSealed loaded = false →
      ∀ s2, (canLG res).run s2 = EStateM.Result.ok false s2) := by
  unfold legalizeLoadedPermissions at hrun
  sail_step hrun => lg0, s1, hrg
  have ⟨hs1, htag0, hseal0, hg0⟩ := restrictLoadedG_spec loaded auth s lg0 s1 hrg; subst s1
  cases hpm : permsMalformed lg0 with
  | true =>
    simp only [hpm, Functions.not, Bool.not_true, sys_legalize_malformed_permission_on_load,
               Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨rfl, htag0, hseal0, fun ht => hg0 ht hnoLG, fun _ _ s2 => ?_⟩
    have hnull := getArchPermsLegalized_malformed lg0 s2 (by unfold capIsMalformed; simp [hpm])
    unfold canLG; rw [esm_bind_ok hnull]; rfl
  | false =>
    simp only [hpm, Functions.not, Bool.not_false, Bool.true_or, ↓reduceIte] at hrun
    have ⟨hs', htag1, hg1, hseal1, hclg, _⟩ := legalizeLoadedArchPerms_spec lg0 auth s res s' hrun
    exact ⟨hs', htag1.trans htag0, hseal1.trans hseal0,
           fun ht => hg1.trans (hg0 ht hnoLG),
           fun ht hns => hclg (htag0.trans ht) (hseal0.trans hns) hnoLG⟩

/-- **Load-Mutable (`LM`) Permission Enforcement (Unconditional)**:
    If `¬canLM auth`, any tagged unsealed loaded capability gets `canW = false ∧ canLM = false ∧ canSL = false`. -/
theorem legalizeLoadedPermissions_without_LM
    (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hnoLM : (canLM auth).run s = EStateM.Result.ok false s)
    (hrun : (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧
    res.tag = loaded.tag ∧
    capIsSealed res = capIsSealed loaded ∧
    (loaded.tag = true → capIsSealed loaded = false →
      ∀ s2,
        (canW res).run s2 = EStateM.Result.ok false s2 ∧
        (canLM res).run s2 = EStateM.Result.ok false s2 ∧
        (canSL res).run s2 = EStateM.Result.ok false s2) := by
  unfold legalizeLoadedPermissions at hrun
  sail_step hrun => lg0, s1, hrg
  have ⟨hs1, htag0, hseal0, _⟩ := restrictLoadedG_spec loaded auth s lg0 s1 hrg; subst s1
  cases hpm : permsMalformed lg0 with
  | true =>
    simp only [hpm, Functions.not, Bool.not_true, sys_legalize_malformed_permission_on_load,
               Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨rfl, htag0, hseal0, fun _ _ s2 => ?_⟩
    have hnull := getArchPermsLegalized_malformed lg0 s2 (by unfold capIsMalformed; simp [hpm])
    unfold canW canLM canSL; simp only [esm_bind_ok hnull]; exact ⟨rfl, rfl, rfl⟩
  | false =>
    simp only [hpm, Functions.not, Bool.not_false, Bool.true_or, ↓reduceIte] at hrun
    have ⟨hs', htag1, _, hseal1, _, hclm⟩ := legalizeLoadedArchPerms_spec lg0 auth s res s' hrun
    exact ⟨hs', htag1.trans htag0, hseal1.trans hseal0,
           fun ht hns => hclm (htag0.trans ht) (hseal0.trans hns) hnoLM⟩

/-- Storing an untagged capability stays untagged through `legalizeStoredPermissions`. -/
theorem legalizeStoredPermissions_preserves_tag_false
    (stored auth : Capability) (s : State) (res : Capability) (s' : State)
    (htag : stored.tag = false)
    (hrun : (legalizeStoredPermissions stored auth).run s = EStateM.Result.ok res s') :
    res.tag = false ∧ s' = s := by
  unfold legalizeStoredPermissions legalizeSL clearTagIf at hrun
  sail_step hrun => bSL, s1, hsl
  have hs1 := (canSL_state_indep auth (s2 := s) hsl).1; subst s1
  simp only [pure_bind, pure_ok_iff] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨by simp [htag], rfl⟩

/-- **Store-Local (`SL`) Permission Enforcement**:
    If `¬canSL auth`, storing any local capability (`stored.g = 0#1`) clears its tag. -/
theorem legalizeStoredPermissions_without_SL
    (stored auth : Capability) (s : State) (res : Capability) (s' : State)
    (hnoSL : (canSL auth).run s = EStateM.Result.ok false s)
    (hlocal : stored.g = 0#1)
    (hrun : (legalizeStoredPermissions stored auth).run s = EStateM.Result.ok res s') :
    res.tag = false ∧ s' = s := by
  unfold legalizeStoredPermissions legalizeSL clearTagIf at hrun
  rw [esm_bind_ok hnoSL] at hrun
  simp only [hlocal, zeros, BitVec.zero_eq, beq_self_eq_true, Functions.not,
             Bool.not_false, Bool.and_self, Bool.not_true, Bool.and_false,
             pure_bind, pure_ok_iff] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨rfl, rfl⟩

/-! ### 3. End-to-End Capability Load, Store, and AMO Enforcement -/

private theorem writeReg_readReg_eq' {r : Register} {c : RegisterType r} {s s' s'' : State}
    {v : RegisterType r}
    (hw : (writeReg r c).run s = EStateM.Result.ok () s')
    (hr : (readReg r).run s' = EStateM.Result.ok v s'') : v = c := by
  simp only [writeReg, PreSail.writeReg, EStateM.run] at hw
  cases hw
  obtain ⟨hget, _⟩ := readReg_ok_elim hr
  simp only [Std.ExtDHashMap.get?_insert, beq_self_eq_true, ↓reduceDIte] at hget
  cases hget; rfl

/-- Reading `rd` immediately after `wY_bits rd c` returns either `null_cap` (`x0`) or `c`. -/
theorem wY_bits_read_eq (rd : regidx) (c : Capability) {s s' s'' : State} {v : Capability}
    (hw : (wY_bits rd c).run s = EStateM.Result.ok () s')
    (hr : (rY_bits rd).run s' = EStateM.Result.ok v s'') :
    v = null_cap ∨ v = c := by
  cases rd with
  | Regidx idx =>
    unfold wY_bits wY wX_full at hw
    unfold rY_bits rY rX_full at hr
    dsimp only at hw hr
    have hlt : idx.toNat < 32 := idx.isLt
    generalize h : idx.toNat = n at hlt
    have h1 : (BitVec.toNatInt idx).toNat = n := by simpa [BitVec.toNatInt] using h
    rw [h1] at hw hr
    match n, hlt with
    | 0, _ => exact Or.inl (pure_ok_iff.mp hr).1.symm
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
    | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _
    | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ =>
      exact Or.inr (writeReg_readReg_eq' hw hr)
    | _ + 32, hlt => omega

private theorem cap_mem_standard_errors_ne_retire
    (auth : Capability) (vaddr : virtaddr) (acc : CapAccessType) (s s' : State) (r : ExecutionResult)
    (h : (cap_mem_standard_errors auth vaddr acc).run s = EStateM.Result.ok (some r) s') :
    r ≠ RETIRE_SUCCESS := by
  unfold cap_mem_standard_errors at h
  sail_step h => b, s1, _
  cases b with
  | false =>
    simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at h
    intro heq; cases h.1; unfold RETIRE_SUCCESS at heq; cases heq
  | true =>
    simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hal : is_aligned_vaddr vaddr Functions.cap_size.toNat with
    | false =>
      simp only [hal, Bool.not_false, ↓reduceIte, pure_ok_iff] at h
      intro heq; cases h.1; unfold RETIRE_SUCCESS at heq; cases heq
    | true =>
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h; cases h.1

/-- Shared tail for `LY`, `LR.Y`, and `AMOSWAP.Y`: clearing tag on `CapLoadClear ∨ ¬canC`,
    running `legalizeLoadedPermissions`, and writing `rd` guarantees all three permission
    enforcement properties (`¬canC`, `¬canLG`, `¬canLM`) on the capability observed in `rd`. -/
private theorem cap_load_finalize_perms_spec
    (rd : regidx) (v auth_val : Capability) (ptw : ext_ptw) (s_auth s4 s' : State)
    (hrun : (do
      let c ← legalizeLoadedPermissions
        (clearTagIf v (← ((Pure.pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
          (do Pure.pure (Functions.not (← canC auth_val)))))) auth_val
      wY_bits rd c
      Pure.pure RETIRE_SUCCESS).run s4 = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = EStateM.Result.ok out s'' →
      ((canC auth_val).run s_auth = EStateM.Result.ok false s_auth → out.tag = false) ∧
      ((canLG auth_val).run s_auth = EStateM.Result.ok false s_auth →
        (out.tag = true → out.g = 0#1) ∧
        (out.tag = true → capIsSealed out = false →
          ∀ sq, (canLG out).run sq = EStateM.Result.ok false sq)) ∧
      ((canLM auth_val).run s_auth = EStateM.Result.ok false s_auth →
        out.tag = true → capIsSealed out = false →
          ∀ sq,
            (canW out).run sq = EStateM.Result.ok false sq ∧
            (canLM out).run sq = EStateM.Result.ok false sq ∧
            (canSL out).run sq = EStateM.Result.ok false sq) := by
  sail_step hrun => bClr, s4a, hclr
  sail_step hrun => res_cap, s5, hleg
  sail_step hrun => _, s6, hwy
  obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
  intro out s'' hr
  rcases wY_bits_read_eq rd res_cap hwy hr with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => ⟨(fun h => by cases h), (fun h _ => by cases h)⟩, (fun _ h => by cases h)⟩
  · have hs4a : s4a = s4 := by
      cases hclb : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) with
      | true => rw [hclb, orM_pure_true] at hclr; cases hclr; rfl
      | false =>
        rw [hclb, orM_pure_false] at hclr
        sail_step hclr => bC, sa, hc
        have hsa := (canC_state_indep auth_val (s2 := s4) hc).1; subst sa
        exact (pure_ok_iff.mp hclr).2.symm
    subst s4a
    refine ⟨fun hnoC => ?_, fun hnoLG => ?_, fun hnoLM ht hns => ?_⟩
    · have hbClr : bClr = true := by
        cases hclb : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) with
        | true => rw [hclb, orM_pure_true] at hclr; cases hclr; rfl
        | false =>
          rw [hclb, orM_pure_false] at hclr
          rw [esm_bind_ok (canC_state_indep auth_val (s2 := s4) hnoC).2] at hclr
          exact (pure_ok_iff.mp hclr).1.symm
      subst hbClr
      exact (legalizeLoadedPermissions_preserves_tag_false _ _ _ _ _ (by simp [clearTagIf, Functions.not]) hleg).2.1
    · have ⟨_, hteq, hseq, hgz, hclg⟩ :=
        legalizeLoadedPermissions_without_LG _ _ _ _ _ (canLG_state_indep auth_val (s2 := s4) hnoLG).2 hleg
      exact ⟨fun ht => hgz (hteq.symm.trans ht), fun ht hns => hclg (hteq.symm.trans ht) (hseq.symm.trans hns)⟩
    · have ⟨_, hteq, hseq, hclm⟩ :=
        legalizeLoadedPermissions_without_LM _ _ _ _ _ (canLM_state_indep auth_val (s2 := s4) hnoLM).2 hleg
      exact hclm (hteq.symm.trans ht) (hseq.symm.trans hns)

/-- Reusable retirement decomposition for `LoadCapImm` (`LY`). -/
theorem execute_LoadCapImm_retire_spec
    (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∃ (auth_val : Capability) (vaddr : virtaddr) (bC : Bool) (typ : AccessType ext_access_type)
      (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (v res_cap : Capability)
      (s1 s2 s3 s4 : State),
      (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = EStateM.Result.ok (auth_val, vaddr) s1 ∧
      (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = EStateM.Result.ok none s2 ∧
      (canC auth_val).run s2 = EStateM.Result.ok bC s2 ∧
      typ = AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data) ∧
      (translateAddr vaddr typ).run s2 = EStateM.Result.ok (.Ok (addr, pbmt, ptw)) s3 ∧
      (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt false false false).run s3 =
        EStateM.Result.ok (.Ok v) s4 ∧
      cap_load_should_trap ptw v.tag = false ∧
      (legalizeLoadedPermissions
        (clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC))
        auth_val).run s4 = EStateM.Result.ok res_cap s4 ∧
      (∀ out s'', (rY_bits rd).run s' = EStateM.Result.ok out s'' → out = null_cap ∨ out = res_cap) := by
  unfold execute_LoadCapImm at hrun
  sail_step hrun => av, s1, hga; rcases av with ⟨auth_val, vaddr⟩
  sail_step hrun => err, s2, hse
  cases err with
  | some r => exact absurd (pure_ok_iff.mp hrun).1 (cap_mem_standard_errors_ne_retire _ _ _ _ _ _ hse)
  | none =>
    simp only [bind_assoc] at hrun
    sail_step hrun => bC, s2a, hc1; have := (canC_state_indep auth_val (s2 := s2) hc1).1; subst s2a
    have htyp_if : (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM ext_access_type)).run s2 =
        EStateM.Result.ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 := by cases bC <;> rfl
    rw [esm_bind_ok htyp_if] at hrun; simp only [pure_bind] at hrun
    sail_step hrun => tr, s3, htr
    cases tr with
    | Err _ => cases (pure_ok_iff.mp hrun).1
    | Ok res_tr =>
      rcases res_tr with ⟨addr, pbmt, ptw⟩
      sail_step hrun => mr, s4, hmr
      cases mr with
      | Err _ => cases (pure_ok_iff.mp hrun).1
      | Ok v =>
        cases htrap : cap_load_should_trap ptw v.tag with
        | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; cases hrun.1
        | false =>
          simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
          have hct : ((Pure.pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
              (do Pure.pure (Functions.not (← canC auth_val)))).run s4 =
              EStateM.Result.ok ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC) s4 := by
            cases hclb : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear)
            · rw [orM_pure_false, esm_bind_ok (canC_state_indep auth_val (s2 := s4) hc1).2]; rfl
            · rfl
          rw [esm_bind_ok hct] at hrun
          sail_step hrun => res_cap, s4a, hleg
          have := (legalizeLoadedPermissions_preserves_meta _ _ _ _ _ hleg).1; subst s4a
          sail_step hrun => _, s5, hwy
          obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
          exact ⟨auth_val, vaddr, bC, _, addr, pbmt, ptw, v, res_cap, s1, s2, s3, s4,
                 hga, hse, hc1, rfl, htr, hmr, htrap, hleg, fun _ _ hr => wY_bits_read_eq rd res_cap hwy hr⟩

/-- **End-to-End `¬canC` → No Tag (`LY` / `LoadCapImm`)**. -/
theorem execute_LoadCapImm_no_C_no_tag
    (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (hnoC : (canC auth_val).run s1 = EStateM.Result.ok false s1)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = EStateM.Result.ok out s'' → out.tag = false := by
  obtain ⟨auth', vaddr', bC, _, _, _, ptw, v, res_cap, s1', s2, _, s4,
          hga', _, hc1, _, _, _, _, hleg, hrd⟩ := execute_LoadCapImm_retire_spec rd rs1 imm s s' hrun
  rw [hga] at hga'; cases hga'
  rw [(canC_state_indep auth_val (s2 := s2) hnoC).2] at hc1; cases hc1
  have ⟨_, hrestag, _⟩ := legalizeLoadedPermissions_preserves_tag_false _ _ _ _ _
    (by simp [clearTagIf, Functions.not]) hleg
  intro out s'' hr; rcases hrd out s'' hr with rfl | rfl
  · rfl
  · exact hrestag

/-- **End-to-End `¬canLG` (`LY` / `LoadCapImm`)**. -/
theorem execute_LoadCapImm_no_LG
    (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (hnoLG : (canLG auth_val).run s1 = EStateM.Result.ok false s1)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = EStateM.Result.ok out s'' →
      (out.tag = true → out.g = 0#1) ∧
      (out.tag = true → capIsSealed out = false →
        ∀ s_q, (canLG out).run s_q = EStateM.Result.ok false s_q) := by
  obtain ⟨auth', vaddr', _, _, _, _, _, _, res_cap, s1', _, _, s4,
          hga', _, _, _, _, _, _, hleg, hrd⟩ := execute_LoadCapImm_retire_spec rd rs1 imm s s' hrun
  rw [hga] at hga'; cases hga'
  have ⟨_, hteq, hseq, hgz, hclg⟩ :=
    legalizeLoadedPermissions_without_LG _ _ _ _ _ (canLG_state_indep auth_val (s2 := s4) hnoLG).2 hleg
  intro out s'' hr
  rcases hrd out s'' hr with rfl | rfl
  · exact ⟨(fun h => by cases h), (fun h _ => by cases h)⟩
  · exact ⟨fun ht => hgz (hteq.symm.trans ht), fun ht hns => hclg (hteq.symm.trans ht) (hseq.symm.trans hns)⟩

/-- **End-to-End `¬canLM` (`LY` / `LoadCapImm`)**. -/
theorem execute_LoadCapImm_no_LM
    (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (hnoLM : (canLM auth_val).run s1 = EStateM.Result.ok false s1)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = EStateM.Result.ok out s'' →
      out.tag = true → capIsSealed out = false →
        ∀ s_q,
          (canW out).run s_q = EStateM.Result.ok false s_q ∧
          (canLM out).run s_q = EStateM.Result.ok false s_q ∧
          (canSL out).run s_q = EStateM.Result.ok false s_q := by
  obtain ⟨auth', vaddr', _, _, _, _, _, _, res_cap, s1', _, _, s4,
          hga', _, _, _, _, _, _, hleg, hrd⟩ := execute_LoadCapImm_retire_spec rd rs1 imm s s' hrun
  rw [hga] at hga'; cases hga'
  have ⟨_, hteq, hseq, hclm⟩ :=
    legalizeLoadedPermissions_without_LM _ _ _ _ _ (canLM_state_indep auth_val (s2 := s4) hnoLM).2 hleg
  intro out s'' hr ht hns
  rcases hrd out s'' hr with rfl | rfl
  · cases ht
  · exact hclm (hteq.symm.trans ht) (hseq.symm.trans hns)

/-- **End-to-End `CapLoadClear` (`LY` / `LoadCapImm`)**: `ptw.cap_load_behaviour = CapLoadClear`
    always produces an untagged capability (`tag = false`) in `rd`. -/
theorem execute_LoadCapImm_CapLoadClear_no_tag
    (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (bC : Bool)
    (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (s1 s2 s3 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = EStateM.Result.ok none s2)
    (hc : (canC auth_val).run s2 = EStateM.Result.ok bC s2)
    (htr : (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
      EStateM.Result.ok (.Ok (addr, pbmt, ptw)) s3)
    (hclr : ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadClear)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = EStateM.Result.ok out s'' → out.tag = false := by
  obtain ⟨auth', vaddr', bC', _, addr', pbmt', ptw', v, res_cap, s1', s2', s3', s4,
          hga', hse', hc', htyp', htr', _, _, hleg, hrd⟩ := execute_LoadCapImm_retire_spec rd rs1 imm s s' hrun
  rw [hga] at hga'; cases hga'
  rw [hse] at hse'; cases hse'
  rw [hc] at hc'; cases hc'
  rw [htyp', htr] at htr'; cases htr'
  have hbeq : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) = true := by rw [hclr]; decide
  have ⟨_, hrestag, _⟩ := legalizeLoadedPermissions_preserves_tag_false _ _ _ _ _
    (by simp [clearTagIf, Functions.not, hbeq]) hleg
  intro out s'' hr; rcases hrd out s'' hr with rfl | rfl
  · rfl
  · exact hrestag

/-- Compressed capability loads/stores delegate directly to `LoadCapImm` / `StoreCapImm`. -/
theorem execute_C_LY_eq_LoadCapImm (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    execute_C_LY rdc rsc1 uimm =
      execute_LoadCapImm (creg2reg_idx rdc) (creg2reg_idx rsc1) (zero_extend (m := 12) uimm) := rfl

theorem execute_C_LYSP_eq_LoadCapImm (rd : regidx) (uimm : BitVec 10) :
    execute_C_LYSP rd uimm = execute_LoadCapImm rd sp (zero_extend (m := 12) uimm) := rfl

theorem execute_C_SY_eq_StoreCapImm (rsc2 rsc1 : cregidx) (uimm : BitVec 9) :
    execute_C_SY rsc2 rsc1 uimm =
      execute_StoreCapImm (creg2reg_idx rsc2) (creg2reg_idx rsc1) (zero_extend (m := 12) uimm) := rfl

theorem execute_C_SYSP_eq_StoreCapImm (rs2 : regidx) (uimm : BitVec 10) :
    execute_C_SYSP rs2 uimm = execute_StoreCapImm rs2 sp (zero_extend (m := 12) uimm) := rfl

/-- **Shared Capability Store Preparation (`SY`, `SC.Y`, `AMOSWAP.Y`)**:
    produces `rs2_cap.tag = false` whenever `¬canC auth_val` OR (`¬canSL auth_val ∧ raw_rs2.g = 0#1`). -/
theorem store_cap_prep_spec (rs2 : regidx) (auth_val raw_rs2 rs2_cap : Capability) (s s' : State)
    (hr2 : (rY_bits rs2).run s = EStateM.Result.ok raw_rs2 s)
    (hprep : (do let c ← rY_bits rs2
                 let c ← Pure.pure (clearTagIf c (Functions.not (← canC auth_val)))
                 legalizeStoredPermissions c auth_val).run s = EStateM.Result.ok rs2_cap s') :
    s' = s ∧
    ((canC auth_val).run s = EStateM.Result.ok false s → rs2_cap.tag = false) ∧
    ((canSL auth_val).run s = EStateM.Result.ok false s → raw_rs2.g = 0#1 → rs2_cap.tag = false) := by
  rw [esm_bind_ok hr2] at hprep
  sail_step hprep => bC, s1, hc
  have := (canC_state_indep auth_val (s2 := s) hc).1; subst s1
  simp only [pure_bind] at hprep
  have hs' : s' = s := by
    have hprep' := hprep
    unfold legalizeStoredPermissions legalizeSL at hprep'
    sail_step hprep' => bSL, s2, hsl
    have := (canSL_state_indep auth_val (s2 := s) hsl).1; subst s2
    simp only [pure_bind, pure_ok_iff] at hprep'; exact hprep'.2.symm
  subst s'
  refine ⟨rfl, fun hnoC => ?_, fun hnoSL hloc => ?_⟩
  · rw [hc] at hnoC; cases hnoC
    exact (legalizeStoredPermissions_preserves_tag_false _ _ _ _ _ (by simp [clearTagIf, Functions.not]) hprep).1
  · exact (legalizeStoredPermissions_without_SL _ _ _ _ _ hnoSL (by simpa [clearTagIf] using hloc) hprep).1

/-- **End-to-End `StoreCapImm` (`SY`)**: when `¬canC auth_val`, `SY` translates with
    `Write Data` and passes an untagged capability (`rs2_cap.tag = false`) to `mem_write_cap`. -/
theorem execute_StoreCapImm_no_C_no_tag
    (rs2 rs1 : regidx) (imm : BitVec 12) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Write).run s1 = EStateM.Result.ok none s1)
    (hnoC : (canC auth_val).run s1 = EStateM.Result.ok false s1)
    (hrun : (execute_StoreCapImm rs2 rs1 imm).run s = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∃ (rs2_cap : Capability) (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (s2 : State),
      rs2_cap.tag = false ∧
      (translateAddr vaddr (AccessType.Write ext_access_type.Data)).run s1 =
        EStateM.Result.ok (.Ok (addr, pbmt, ptw)) s2 ∧
      (mem_write_cap addr pbmt rs2_cap false false false).run s2 = EStateM.Result.ok (.Ok true) s' := by
  unfold execute_StoreCapImm at hrun
  rw [esm_bind_ok hga, esm_bind_ok hse] at hrun; dsimp only at hrun
  sail_step hrun => raw, s1a, hr2
  have hs1a : s1a = s1 := by
    unfold rY_bits rY rX_full at hr2
    cases rs2 with | Regidx idx =>
      dsimp only at hr2; split at hr2
      · exact (pure_ok_iff.mp hr2).2.symm
      all_goals exact (readReg_ok_elim hr2).2
  subst s1a
  rw [esm_bind_ok hnoC] at hrun; simp only [pure_bind] at hrun
  sail_step hrun => rs2_cap, s1b, hls
  have ⟨htag, hs1b⟩ := legalizeStoredPermissions_preserves_tag_false _ _ _ _ _
    (by simp [clearTagIf, Functions.not]) hls; subst s1b
  simp only [htag, Bool.false_eq_true, ↓reduceIte] at hrun
  sail_step hrun => tr, s2, htr
  cases tr with
  | Err _ => cases (pure_ok_iff.mp hrun).1
  | Ok res_tr =>
    rcases res_tr with ⟨addr, pbmt, ptw⟩
    cases hea : mem_write_ea_cap addr (false && false) false false with
    | Err _ => simp only [hea, pure_ok_iff] at hrun; cases hrun.1
    | Ok _ =>
      simp only [hea] at hrun
      sail_step hrun => mw, s3, hmw
      cases mw with
      | Err _ => cases (pure_ok_iff.mp hrun).1
      | Ok b =>
        cases b with
        | false => exact absurd hrun internal_error_not_ok
        | true =>
          obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
          exact ⟨rs2_cap, addr, pbmt, ptw, s2, htag, htr, hmw⟩

/-- **End-to-End `LoadResCap` (`LR.Y`)**: enforces `¬canC`, `¬canLG`, and `¬canLM` on `rd`. -/
theorem execute_LoadResCap_perms_spec
    (rd rs1 : regidx) (aq rl : Bool) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (hrun : (execute_LoadResCap rd rs1 aq rl).run s = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = EStateM.Result.ok out s'' →
      ((canC auth_val).run s1 = EStateM.Result.ok false s1 → out.tag = false) ∧
      ((canLG auth_val).run s1 = EStateM.Result.ok false s1 →
        (out.tag = true → out.g = 0#1) ∧
        (out.tag = true → capIsSealed out = false →
          ∀ s_q, (canLG out).run s_q = EStateM.Result.ok false s_q)) ∧
      ((canLM auth_val).run s1 = EStateM.Result.ok false s1 →
        out.tag = true → capIsSealed out = false →
          ∀ s_q,
            (canW out).run s_q = EStateM.Result.ok false s_q ∧
            (canLM out).run s_q = EStateM.Result.ok false s_q ∧
            (canSL out).run s_q = EStateM.Result.ok false s_q) := by
  unfold execute_LoadResCap at hrun
  rw [esm_bind_ok hga] at hrun
  sail_step hrun => err, s2, hse
  cases err with
  | some r => exact absurd (pure_ok_iff.mp hrun).1 (cap_mem_standard_errors_ne_retire _ _ _ _ _ _ hse)
  | none =>
    simp only [bind_assoc] at hrun
    sail_step hrun => bC, s2a, _
    have htyp_if : (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM ext_access_type)).run s2a =
        EStateM.Result.ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2a := by cases bC <;> rfl
    rw [esm_bind_ok htyp_if] at hrun; simp only [pure_bind] at hrun
    sail_step hrun => tr, s3, _
    cases tr with
    | Err _ => cases (pure_ok_iff.mp hrun).1
    | Ok res_tr =>
      rcases res_tr with ⟨addr, pbmt, ptw⟩
      sail_step hrun => mr, s4, _
      cases mr with
      | Err _ => cases (pure_ok_iff.mp hrun).1
      | Ok v =>
        cases htrap : cap_load_should_trap ptw v.tag with
        | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; cases hrun.1
        | false =>
          simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
          sail_step hrun => _, s4r, _
          exact cap_load_finalize_perms_spec rd v auth_val ptw s1 s4r s' hrun

/-- **End-to-End `AMOSwapCap` (`AMOSWAP.Y`)**: enforces `¬canC`, `¬canLG`, and `¬canLM` on `rd`. -/
theorem execute_AMOSwapCap_perms_spec
    (rd rs2 rs1 : regidx) (aq rl : Bool) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (s1 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = EStateM.Result.ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = EStateM.Result.ok out s'' →
      ((canC auth_val).run s1 = EStateM.Result.ok false s1 → out.tag = false) ∧
      ((canLG auth_val).run s1 = EStateM.Result.ok false s1 →
        (out.tag = true → out.g = 0#1) ∧
        (out.tag = true → capIsSealed out = false →
          ∀ s_q, (canLG out).run s_q = EStateM.Result.ok false s_q)) ∧
      ((canLM auth_val).run s1 = EStateM.Result.ok false s1 →
        out.tag = true → capIsSealed out = false →
          ∀ s_q,
            (canW out).run s_q = EStateM.Result.ok false s_q ∧
            (canLM out).run s_q = EStateM.Result.ok false s_q ∧
            (canSL out).run s_q = EStateM.Result.ok false s_q) := by
  unfold execute_AMOSwapCap at hrun
  rw [esm_bind_ok hga] at hrun
  sail_step hrun => err, s2, hse
  cases err with
  | some r => exact absurd (pure_ok_iff.mp hrun).1 (cap_mem_standard_errors_ne_retire _ _ _ _ _ _ hse)
  | none =>
    simp only [bind_assoc] at hrun
    sail_step hrun => _, s2a, _; sail_step hrun => _, s2b, _; simp only [pure_bind] at hrun
    sail_step hrun => _, s2c, _; sail_step hrun => _, s2d, _; sail_step hrun => _, s2e, _
    sail_step hrun => tr, s3, _
    cases tr with
    | Err _ => cases (pure_ok_iff.mp hrun).1
    | Ok res_tr =>
      rcases res_tr with ⟨addr, pbmt, ptw⟩
      cases hea : mem_write_ea_cap addr (aq && rl) rl false with
      | Err _ => simp only [hea, pure_ok_iff] at hrun; cases hrun.1
      | Ok _ =>
        simp only [hea] at hrun
        sail_step hrun => mr, s4, _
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

/-- **PTE Validity (`ext_pte_is_invalid`)**:
    1. Sv32 (`none`) adds no invalid conditions;
    2. Non-leaf PTEs with nonzero `rvy` are invalid;
    3. When `mstatus.YRGE = 0`, nonzero reserved bits `rvy[2..0]` are invalid. -/
theorem ext_pte_is_invalid_spec (pte_flags : BitVec 8) (s : State) :
    (ext_pte_is_invalid pte_flags none).run s = EStateM.Result.ok false s ∧
    (∀ ext : BitVec 10, pte_is_ptr pte_flags = true → _get_PTE_Ext_rvy ext ≠ 0#4 →
      (ext_pte_is_invalid pte_flags (some ext)).run s = EStateM.Result.ok true s) ∧
    (∀ (ext : BitVec 10) (ms : BitVec 64),
      s.regs.get? Register.mstatus = some ms →
      _get_Mstatus_YRGE ms = 0#1 →
      _get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) ≠ 0#3 →
      (ext_pte_is_invalid pte_flags (some ext)).run s = EStateM.Result.ok true s) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro ext hptr hne
    unfold ext_pte_is_invalid
    have hneq : (_get_PTE_Ext_rvy ext != zeros (n := 4)) = true := by simp [zeros, bne_iff_ne, hne]
    simp only [hneq, hptr, Bool.and_self]; exact orM_pure_true
  · intro ext ms hms hyrge hres
    unfold ext_pte_is_invalid
    have hneq : (_get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) != zeros (n := 3)) = true := by
      simp [zeros, bne_iff_ne, hres]
    cases h1 : ((_get_PTE_Ext_rvy ext != zeros (n := 4)) && pte_is_ptr pte_flags) with
    | true =>
      change ((Pure.pure ((_get_PTE_Ext_rvy ext != zeros (n := 4)) && pte_is_ptr pte_flags) : SailM Bool) <||> _).run s = _
      rw [h1]; exact orM_pure_true
    | false =>
      change ((Pure.pure ((_get_PTE_Ext_rvy ext != zeros (n := 4)) && pte_is_ptr pte_flags) : SailM Bool) <||> _).run s = _
      rw [h1, orM_pure_false]
      simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                 EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                 hms, hyrge, beq_self_eq_true, hneq, Bool.and_self]

private theorem pte_rwxu_permission_ok_preservesState
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8)
    {s s' : State} {b : Bool}
    (h : (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s = EStateM.Result.ok b s') :
    s' = s := by
  unfold pte_rwxu_permission_ok at h
  cases ac with
  | Cache c => cases c <;> cases priv <;> first | exact (pure_ok_iff.mp h).2.symm | exact absurd h internal_error_not_ok
  | _ => cases priv <;> first | exact (pure_ok_iff.mp h).2.symm | exact absurd h internal_error_not_ok

private theorem some_cheri_st_beq_none :
    ((some CheriPageAccess.CheriPage_St : Option CheriPageAccess) == none) = false := rfl

private theorem pte_u_ok_step
    (ac : AccessType ext_access_type) (priv : Privilege) (do_sum : Bool) (pte : BitVec 8)
    {s s' : State} {b : Bool}
    (h : (match (ac, priv) with
      | (_, Privilege.User) => (Pure.pure (_get_PTE_Flags_U pte == 1#1) : SailM Bool)
      | (AccessType.InstructionFetch (), Privilege.Supervisor) => Pure.pure (_get_PTE_Flags_U pte == 0#1)
      | (_, Privilege.Supervisor) => Pure.pure ((_get_PTE_Flags_U pte == 0#1) || do_sum)
      | (_, Privilege.Machine) => internal_error "cheri/cheri_vmem_pte_ext.sail" 27 "m-mode mem perm check").run s =
      EStateM.Result.ok b s') :
    s' = s ∧ b = (match (ac, priv) with
      | (_, Privilege.User) => _get_PTE_Flags_U pte == 1#1
      | (AccessType.InstructionFetch (), Privilege.Supervisor) => _get_PTE_Flags_U pte == 0#1
      | (_, Privilege.Supervisor) => (_get_PTE_Flags_U pte == 0#1) || do_sum
      | (_, Privilege.Machine) => false) := by
  cases priv with
  | Machine => exact False.elim (internal_error_not_ok h)
  | User => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h; exact ⟨rfl, rfl⟩
  | Supervisor =>
    cases ac with
    | InstructionFetch _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h; exact ⟨rfl, rfl⟩
    | _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h; exact ⟨rfl, rfl⟩

/-- **Non-Svyrg (`mstatus.YRGE = 0`) Complete PTE `Y`-Bit Specification**. -/
theorem pte_permission_ok_YRGE0_spec
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge0 : _get_Mstatus_YRGE ms = 0#1)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s =
      EStateM.Result.ok (ok, ptw') s') :
    let y := _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext))
    let pte_u_ok := match (ac, priv) with
      | (_, Privilege.User) => _get_PTE_Flags_U pte == 1#1
      | (AccessType.InstructionFetch (), Privilege.Supervisor) => _get_PTE_Flags_U pte == 0#1
      | (_, Privilege.Supervisor) => (_get_PTE_Flags_U pte == 0#1) || do_sum
      | (_, Privilege.Machine) => false
    (y = 0#1 →
      ptw'.cap_load_behaviour = (if isTaggedRead ac then CapLoadBehaviour.CapLoadClear else CapLoadBehaviour.CapLoadOk) ∧
      ptw'.cheri_page_fault = (if pte_u_ok && isTaggedWrite ac then some CheriPageAccess.CheriPage_St else none) ∧
      ((pte_u_ok && isTaggedWrite ac) = true → ok = false)) ∧
    (y = 1#1 →
      ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadOk ∧
      ptw'.cheri_page_fault = none) := by
  unfold pte_permission_ok at hrun
  sail_step hrun => rwx, s1, hrwx
  have := pte_rwxu_permission_ok_preservesState ac priv mxr do_sum pte hrwx; subst s1
  simp only [pure_bind] at hrun
  sail_step hrun => u_ok, s2, hu_ok
  have ⟨hs2, hu_eq⟩ := pte_u_ok_step ac priv do_sum pte hu_ok; subst s2; subst hu_eq
  simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
             EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
             hms, hyrge0, beq_self_eq_true, ↓reduceIte] at hrun
  dsimp only; constructor
  · intro hy0
    simp only [hy0, beq_self_eq_true, ↓reduceIte, EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
    refine ⟨(by cases isTaggedRead ac <;> rfl), (by cases (_ && isTaggedWrite ac) <;> rfl), fun hst => ?_⟩
    rw [← hok]; simp only [hst, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]
  · intro hy1
    simp only [hy1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
               EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨⟨_, hptw⟩, _⟩; rw [← hptw]; exact ⟨rfl, rfl⟩

/-- **Svyrg (`mstatus.YRGE = 1`) Complete PTE `YW` / `YR` / `YRG` Specification**. -/
theorem pte_permission_ok_YRGE1_spec
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s =
      EStateM.Result.ok (ok, ptw') s') :
    let rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)
    let yw := _get_PTE_RVY_SVYRG_YW rvy
    let yr := _get_PTE_RVY_SVYRG_YR rvy
    let yrg := _get_PTE_RVY_SVYRG_YRG rvy
    let xYRG := if _get_PTE_Flags_U pte == 1#1 then _get_Mstatus_UYRG ms else _get_Mstatus_SYRG ms
    let pte_u_ok := match (ac, priv) with
      | (_, Privilege.User) => _get_PTE_Flags_U pte == 1#1
      | (AccessType.InstructionFetch (), Privilege.Supervisor) => _get_PTE_Flags_U pte == 0#1
      | (_, Privilege.Supervisor) => (_get_PTE_Flags_U pte == 0#1) || do_sum
      | (_, Privilege.Machine) => false
    ptw'.cheri_page_fault = (if (pte_u_ok && isTaggedWrite ac) && (yw == 0#1)
                             then some CheriPageAccess.CheriPage_St else none) ∧
    (((pte_u_ok && isTaggedWrite ac) && (yw == 0#1)) = true → ok = false) ∧
    (isTaggedRead ac = false → ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 0#1 → yrg = 0#1 → ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadClear) ∧
    (isTaggedRead ac = true → yr = 0#1 → yrg = 1#1 → ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 1#1 → yrg = xYRG → ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 1#1 → yrg ≠ xYRG → ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadTrap) := by
  unfold pte_permission_ok at hrun
  sail_step hrun => rwx, s1, hrwx
  have := pte_rwxu_permission_ok_preservesState ac priv mxr do_sum pte hrwx; subst s1
  simp only [pure_bind] at hrun
  sail_step hrun => u_ok, s2, hu_ok
  have ⟨hs2, hu_eq⟩ := pte_u_ok_step ac priv do_sum pte hu_ok; subst s2; subst hu_eq
  simp only [bind_assoc] at hrun
  sail_step hrun => ms', s3, hms'
  obtain ⟨hget, hs3⟩ := readReg_ok_elim hms'; subst hs3
  rw [hms] at hget; cases hget
  simp only [hyrge1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hrun
  sail_step hrun => clb, s4, hclb
  simp only [pure_bind, pure_ok_iff] at hrun
  obtain ⟨hpair, hs4⟩ := hrun; cases hpair
  dsimp only
  refine ⟨(by cases (_ && isTaggedWrite ac) <;> cases (_ == 0#1) <;> rfl),
          (fun h => by
            simp only [Bool.and_eq_true] at h
            simp only [h.1.1, h.1.2, h.2, Bool.and_self, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]),
          ?_, ?_, ?_, ?_, ?_⟩
  · intro htr; simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hclb; exact hclb.1.symm
  · intro htr hyr0 hyrg0
    simp only [htr, ↓reduceIte, hyr0, hyrg0, pure_ok_iff] at hclb; exact hclb.1.symm
  · intro htr hyr0 hyrg1
    simp only [htr, ↓reduceIte, hyr0, hyrg1, pure_ok_iff] at hclb; exact hclb.1.symm
  · intro htr hyr1 heq
    simp only [htr, ↓reduceIte, hyr1] at hclb
    change (if (_get_PTE_Flags_U pte == 1#1) = true then do
        let m ← readReg Register.mstatus
        if (_get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) != _get_Mstatus_UYRG m) = true
        then Pure.pure CapLoadBehaviour.CapLoadTrap else Pure.pure CapLoadBehaviour.CapLoadOk
      else do
        let m ← readReg Register.mstatus
        if (_get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) != _get_Mstatus_SYRG m) = true
        then Pure.pure CapLoadBehaviour.CapLoadTrap else Pure.pure CapLoadBehaviour.CapLoadOk).run s3 =
      EStateM.Result.ok clb s4 at hclb
    cases hu : (_get_PTE_Flags_U pte == 1#1) <;> (
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hclb heq
      sail_step hclb => m', sm', hm'
      obtain ⟨hgm, _⟩ := readReg_ok_elim hm'; rw [hms] at hgm; cases hgm
      simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hclb
      exact hclb.1.symm)
  · intro htr hyr1 hne
    simp only [htr, ↓reduceIte, hyr1] at hclb
    change (if (_get_PTE_Flags_U pte == 1#1) = true then do
        let m ← readReg Register.mstatus
        if (_get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) != _get_Mstatus_UYRG m) = true
        then Pure.pure CapLoadBehaviour.CapLoadTrap else Pure.pure CapLoadBehaviour.CapLoadOk
      else do
        let m ← readReg Register.mstatus
        if (_get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) != _get_Mstatus_SYRG m) = true
        then Pure.pure CapLoadBehaviour.CapLoadTrap else Pure.pure CapLoadBehaviour.CapLoadOk).run s3 =
      EStateM.Result.ok clb s4 at hclb
    cases hu : (_get_PTE_Flags_U pte == 1#1) <;> (
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hclb hne
      sail_step hclb => m', sm', hm'
      obtain ⟨hgm, _⟩ := readReg_ok_elim hm'; rw [hms] at hgm; cases hgm
      have hbne : (_get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) != _) = true :=
        bne_iff_ne.mpr hne
      simp only [hbne, ↓reduceIte, pure_ok_iff] at hclb
      exact hclb.1.symm)

/-- **Capability Dirty Tracking (`updated_cheri_pte_bits`)**:
    returns `some pte'` (with `YD = 1#1`) iff `isTaggedWrite ac ∧ mstatus.YRGE = 1#1 ∧ YD = 0#1`. -/
theorem updated_cheri_pte_bits_spec
    (pte : BitVec 64) (ac : AccessType ext_access_type) (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms) :
    let ext := Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)
    let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext))
    (isTaggedWrite ac = true → _get_Mstatus_YRGE ms = 1#1 → yd = 0#1 →
      ∃ pte',
        (updated_cheri_pte_bits pte ac).run s = EStateM.Result.ok (some pte') s ∧
        _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte' 63 54)))) = 1#1) ∧
    ((isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1) →
      (updated_cheri_pte_bits pte ac).run s = EStateM.Result.ok none s) := by
  dsimp only; constructor
  · intro htw hyrge hyd0
    unfold updated_cheri_pte_bits ext_bits_of_PTE
    simp only [beq_self_eq_true, ↓reduceIte, htw, andM, toBool,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
               EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
               hms, hyrge, hyd0, Bool.and_self, sail_assert, PreSail.sail_assert]
    refine ⟨_, rfl, ?_⟩
    unfold _get_PTE_RVY_SVYRG_YD Mk_PTE_RVY_SVYRG _get_PTE_Ext_rvy Mk_PTE_Ext
      _update_PTE_Ext_rvy _update_PTE_RVY_SVYRG_YD
      Sail.BitVec.extractLsb Sail.BitVec.updateSubrange BitVec.updateSubrange'
    bv_decide
  · intro hnone
    unfold updated_cheri_pte_bits ext_bits_of_PTE
    simp only [beq_self_eq_true, ↓reduceIte]
    cases htw : isTaggedWrite ac with
    | false =>
      simp only [andM, toBool, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
                 Bool.false_eq_true, ↓reduceIte]
    | true =>
      rcases hnone with h | hyrge0 | hyd1
      · rw [htw] at h; cases h
      · simp only [andM, toBool, readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                   EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                   hms, hyrge0, show (0#1 == 1#1) = false by decide, Bool.false_and,
                   Bool.false_eq_true, ↓reduceIte]
      · simp only [andM, toBool, readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                   EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                   hms, hyd1, show (1#1 == 0#1) = false by decide, Bool.and_false,
                   Bool.false_eq_true, ↓reduceIte]

/-- **`translationException` Fault Mapping Specification**. -/
theorem translationException_spec (s : State) (ptw : ext_ptw) :
    (∀ t1 t2, (translationException (AccessType.Write t1) (PTW_Error.PTW_Access ()) ptw).run s =
        EStateM.Result.ok (ExceptionType.E_SAMO_Access_Fault ()) s ∧
      (translationException (AccessType.ReadWrite (t1, t2)) (PTW_Error.PTW_Access ()) ptw).run s =
        EStateM.Result.ok (ExceptionType.E_SAMO_Access_Fault ()) s ∧
      (translationException (AccessType.Read t1) (PTW_Error.PTW_Access ()) ptw).run s =
        EStateM.Result.ok (ExceptionType.E_Load_Access_Fault ()) s) ∧
    (∀ e, ptw.cheri_page_fault = some e →
      ∀ t1 t2,
        (translationException (AccessType.Write t1) (PTW_Error.PTW_No_Permission ()) ptw).run s =
          EStateM.Result.ok (ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte e))) s ∧
        (translationException (AccessType.Write t1) (PTW_Error.PTW_PTE_Update ()) ptw).run s =
          EStateM.Result.ok (ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte e))) s ∧
        (translationException (AccessType.ReadWrite (t1, t2)) (PTW_Error.PTW_No_Permission ()) ptw).run s =
          EStateM.Result.ok (ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte e))) s) ∧
    (ptw.cheri_page_fault = none →
      ∀ t1 t2,
        (translationException (AccessType.Write t1) (PTW_Error.PTW_No_Permission ()) ptw).run s =
          EStateM.Result.ok (ExceptionType.E_SAMO_Page_Fault ()) s ∧
        (translationException (AccessType.ReadWrite (t1, t2)) (PTW_Error.PTW_No_Permission ()) ptw).run s =
          EStateM.Result.ok (ExceptionType.E_SAMO_Page_Fault ()) s ∧
        (translationException (AccessType.Read t1) (PTW_Error.PTW_No_Permission ()) ptw).run s =
          EStateM.Result.ok (ExceptionType.E_Load_Page_Fault ()) s) := by
  refine ⟨fun _ _ => ⟨rfl, rfl, rfl⟩,
          fun _ h _ _ => by unfold translationException; simp [h],
          fun h _ _ => by unfold translationException; simp [h]⟩

/-- **`cap_load_should_trap` Specification**. -/
theorem cap_load_should_trap_spec (ptw : ext_ptw) :
    (ptw.cap_load_behaviour ≠ CapLoadBehaviour.CapLoadTrap →
      ∀ tag, cap_load_should_trap ptw tag = false) ∧
    (cap_load_should_trap ptw true = true ↔ ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadTrap) := by
  unfold cap_load_should_trap
  cases ptw.cap_load_behaviour with
  | CapLoadOk => exact ⟨fun _ _ => rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩
  | CapLoadClear => exact ⟨fun _ _ => rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩
  | CapLoadTrap => exact ⟨fun h _ => absurd rfl h, ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- **GENUINE SPEC BUG WITNESS IN `model/cheri/cheri_vmem_pte_ext.sail`**:
    Under Svade (`plat_enable_dirty_update = false`), a tagged capability store to a
    writable user page with `YRGE = 1, YW = 1, YD = 0, D = 0` fails in `pte_permission_ok`
    with `cheri_page_fault = none` (never reaching `update_pte`) and raises
    `E_SAMO_Page_Fault` (cause 15) instead of `CheriPage_St` (cause 36). -/
theorem bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st
    (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1) :
    let pte_flags : BitVec 8 := 0x57#8
    let pte_ext : BitVec 10 := 0x008#10
    ∃ (ptw' : ext_ptw),
      (pte_permission_ok (AccessType.Write ext_access_type.Tagged) Privilege.User false false
        pte_flags (some pte_ext) init_ext_ptw).run s = EStateM.Result.ok (false, ptw') s ∧
      ptw'.cheri_page_fault = none ∧
      (translationException (AccessType.Write ext_access_type.Tagged) (PTW_Error.PTW_No_Permission ()) ptw').run s =
        EStateM.Result.ok (ExceptionType.E_SAMO_Page_Fault ()) s := by
  refine ⟨init_ext_ptw, ?_, rfl, rfl⟩
  unfold pte_permission_ok pte_rwxu_permission_ok Functions.plat_enable_dirty_update
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
             readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
             hms, hyrge1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
             isWriteAc, isTaggedWrite, isTaggedRead]
  rfl

end CheriProofs
