/-
  CheriProofs.LoadStoreAndPte
  ===========================
  Formal security proofs on the Sail-generated RV64D CHERI-Alliance model (`Lean_RV64D`)
  covering capability load/store/AMO permission enforcement and CHERI PTE `Y`-bit rules:

  1. **Encoding & Permission Legalization Round-Trip**:
     - `ap_p_encode_decode_legalized`: `ap_p_encode` / `ap_p_decode` round-trip cleanly on
       every legalized `(ArchPerms, PointerMode)` pair (and produce valid `ap_p` bits).
     - `setArchPerms_spec`: clearing `W`, `LM`, or `LG` before `setArchPerms` guarantees
       `canW = false ∧ canSL = false`, `canLM = false`, or `canLG = false` on the resulting
       capability (even without a well-formedness assumption on input).
  2. **Capability Load & Store Permission Helpers (`C`, `LG`, `LM`, `SL`)**:
     - `legalizeLoadedPermissions_preserves_tag_false`: untagged loads stay untagged.
     - `legalizeLoadedPermissions_without_LG`: `¬canLG auth` clears BOTH `g = 0#1`
       (on all tagged capabilities, sealed or unsealed) AND `LG` permission (on all
       unsealed tagged capabilities).
     - `legalizeLoadedPermissions_without_LM`: `¬canLM auth` clears `W`, `LM`, AND `SL`
       on all unsealed tagged capabilities.
     - `legalizeStoredPermissions_without_SL`: `¬canSL auth` clears the tag of every
       local (`g = 0#1`) stored capability.
  3. **End-to-End Load, Store, and AMO Permission Enforcement**:
     - `¬canC auth` → **no tag (`tag = false`)** AND `Data` (non-`Tagged`) translation
       access type on ALL capability loads (`LY`, `LR.Y`, `AMOSWAP.Y`, `C.LY`, `C.LYSP`)
       and ALL capability stores (`SY`, `SC.Y`, `AMOSWAP.Y`, `C.SY`, `C.SYSP`).
     - `¬canLG auth` → `rd` receives `g = 0#1` (if tagged) and `canLG = false` (if tagged
       and unsealed) on `LY`, `LR.Y`, `AMOSWAP.Y`.
     - `¬canLM auth` → `rd` receives `canW = false ∧ canLM = false ∧ canSL = false`
       (if tagged and unsealed) on `LY`, `LR.Y`, `AMOSWAP.Y`.
     - `¬canSL auth` → storing a local capability (`g = 0#1`) strips its tag (`tag = false`)
       and downgrades translation to `Data` on `SY`, `SC.Y`, `AMOSWAP.Y`.
     - `CapLoadClear` → `rd` receives `tag = false` on `LY`, `LR.Y`, `AMOSWAP.Y`.
  4. **Complete CHERI PTE `Y` / `YW` / `YR` / `YRG` / `YD` Proofs & Svade Bug Witness**:
     - `ext_pte_is_invalid_spec`: non-leaf `rvy ≠ 0` and `YRGE = 0` reserved bits `rvy[2..0] ≠ 0`.
     - Complete `pte_permission_ok` characterization for `YRGE = 0` (`Y = 0` vs `Y = 1`)
       and `YRGE = 1` (`YW`, all 4 `(YR, YRG)` cases vs `mstatus.UYRG`/`SYRG`, and `pte.U` priority).
     - `updated_cheri_pte_bits_spec` and `update_pte_svade_yd0` (`YD` dirty tracking).
     - `translationException_spec` and `cap_load_should_trap_spec`.
     - `bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st`: **machine-checked
       witness of a genuine RISC-V CHERI Svyrg specification bug** in
       `model/cheri/cheri_vmem_pte_ext.sail` where `pte.YD = 0` + `pte.D = 0` (or `pte.A = 0`)
       under Svade (`plat_enable_dirty_update = false`) raises `E_SAMO_Page_Fault` (cause 15)
       instead of `CheriPage_St` (cause 36), making `update_pte` unreachable!
-/

import CheriProofs.IntegrityAndMemChecks

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Pure Helpers, `ap_p` Round-Trip, and `wY_bits` Read-Back -/

private theorem esm_bind_ok' {α β : Type} {m : SailM α} {f : α → SailM β}
    {s s1 : State} {a : α}
    (hm : m.run s = EStateM.Result.ok a s1) :
    (m >>= f).run s = (f a).run s1 := by
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hm ⊢
  rw [hm]

private theorem pure_ok_iff' {α : Type} {a b : α} {s s' : State} :
    (Pure.pure a : SailM α).run s = EStateM.Result.ok b s' ↔ a = b ∧ s = s' := by
  simp only [Pure.pure, EStateM.run, EStateM.pure, EStateM.Result.ok.injEq]

private theorem bool_bits_roundtrip (b : Bool) :
    bool_bits_backwards (bool_bits_forwards b) = b := by
  cases b <;> rfl

private theorem bool_bits_matches_forwards (b : Bool) :
    bool_bits_backwards_matches (bool_bits_forwards b) = true := by
  cases b <;> rfl

private theorem pointer_mode_roundtrip (p : PointerMode) :
    pointer_mode_encdec_backwards (pointer_mode_encdec_forwards p) = p := by
  cases p <;> rfl

private theorem pointer_mode_matches_forwards (p : PointerMode) :
    pointer_mode_encdec_backwards_matches (pointer_mode_encdec_forwards p) = true := by
  cases p <;> rfl

/-- Algebraic bit-extraction for the 9-bit `ap_p` field on RV64. -/
private theorem extract_ap_p_9 (b8 b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 1) :
    let v : BitVec 9 := b8 +++ (b7 +++ (b6 +++ (b5 +++ (b4 +++ (b3 +++ (b2 +++ (b1 +++ b0)))))))
    Sail.BitVec.extractLsb v 8 8 = b8 ∧
    Sail.BitVec.extractLsb v 7 7 = b7 ∧
    Sail.BitVec.extractLsb v 6 6 = b6 ∧
    Sail.BitVec.extractLsb v 5 5 = b5 ∧
    Sail.BitVec.extractLsb v 4 4 = b4 ∧
    Sail.BitVec.extractLsb v 3 3 = b3 ∧
    Sail.BitVec.extractLsb v 2 2 = b2 ∧
    Sail.BitVec.extractLsb v 1 1 = b1 ∧
    Sail.BitVec.extractLsb v 0 0 = b0 := by
  dsimp only [Sail.BitVec.extractLsb, BitVec.extractLsb', Sail.BitVec.length, HAppend.hAppend]
  bv_decide

private theorem legalizePermsAndMode_64_valid_cond (perms : ArchPerms) (mode : PointerMode) :
    let (p, m) := legalizePermsAndMode_64 perms mode
    (((Functions.not p.ASR) || p.X) &&
     (((Functions.not p.C) || (p.R || p.W)) &&
      (((m == (pointer_mode_encdec_backwards 0#1)) || p.X) &&
       (((Functions.not p.SL) || (p.C && p.W)) &&
        ((Functions.not (p.LG || p.LM)) || (p.C && p.R)))))) = true := by
  have h := legalizePermsAndMode_64_rules perms mode
  rcases h with ⟨hC, hLG, hLM, hSL, hASR, hM⟩
  generalize hres : legalizePermsAndMode_64 perms mode = res at hC hLG hLM hSL hASR hM ⊢
  rcases res with ⟨p, m⟩
  dsimp only at hC hLG hLM hSL hASR hM ⊢
  simp only [Functions.not, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases h1 : p.ASR <;> simp
    exact hASR h1
  · cases h1 : p.C <;> simp
    exact hC h1
  · cases hm : m with
    | CapPtrMode => exact Or.inl (by decide)
    | IntPtrMode => exact Or.inr (hM hm)
  · cases h1 : p.SL <;> simp
    exact hSL h1
  · cases h1 : p.LG <;> cases h2 : p.LM <;> simp
    · exact hLM h2
    · exact hLG h1
    · exact hLG h1

/-- Encoding any legalized `(ArchPerms, PointerMode)` pair ALWAYS succeeds without touching
    state, produces valid `ap_p` bits (`ap_p_valid_bits = true`), and decodes back to the
    exact same `(ArchPerms, PointerMode)` pair. -/
theorem ap_p_encode_decode_legalized (perms : ArchPerms) (mode : PointerMode) (s : State) :
    ∃ bits : BitVec 9,
      (ap_p_encode (legalizePermsAndMode perms mode)).run s = EStateM.Result.ok bits s ∧
      ap_p_valid_bits bits = true ∧
      (ap_p_decode bits).run s = EStateM.Result.ok (legalizePermsAndMode perms mode) s := by
  have hcond := legalizePermsAndMode_64_valid_cond perms mode
  unfold legalizePermsAndMode
  generalize hleg : legalizePermsAndMode_64 perms mode = pm at hcond ⊢
  rcases pm with ⟨p, m⟩
  rcases p with ⟨R, W, C, X, LM, SL, LG, ASR⟩
  dsimp only at hcond ⊢
  refine ⟨(bool_bits_forwards SL) +++ ((bool_bits_forwards LG) +++ ((bool_bits_forwards LM) +++
          ((bool_bits_forwards ASR) +++ ((bool_bits_forwards X) +++ ((bool_bits_forwards R) +++
          ((bool_bits_forwards W) +++ ((bool_bits_forwards C) +++ (pointer_mode_encdec_forwards m)))))))), ?_, ?_, ?_⟩
  · unfold ap_p_encode ap_p_encdec_64_backwards
    simp only [hcond, ↓reduceIte, pure_ok_iff', and_self]
  · unfold ap_p_valid_bits ap_p_encdec_64_forwards_matches
    have hext := extract_ap_p_9 (bool_bits_forwards SL) (bool_bits_forwards LG)
      (bool_bits_forwards LM) (bool_bits_forwards ASR) (bool_bits_forwards X)
      (bool_bits_forwards R) (bool_bits_forwards W) (bool_bits_forwards C)
      (pointer_mode_encdec_forwards m)
    dsimp only at hext ⊢
    rcases hext with ⟨h8, h7, h6, h5, h4, h3, h2, h1, h0⟩
    simp only [h8, h7, h6, h5, h4, h3, h2, h1, h0,
               bool_bits_matches_forwards, pointer_mode_matches_forwards, Bool.and_self,
               ↓reduceIte, bool_bits_roundtrip, pointer_mode_roundtrip, hcond]
  · unfold ap_p_decode ap_p_encdec_64_forwards
    have hext := extract_ap_p_9 (bool_bits_forwards SL) (bool_bits_forwards LG)
      (bool_bits_forwards LM) (bool_bits_forwards ASR) (bool_bits_forwards X)
      (bool_bits_forwards R) (bool_bits_forwards W) (bool_bits_forwards C)
      (pointer_mode_encdec_forwards m)
    dsimp only at hext ⊢
    rcases hext with ⟨h8, h7, h6, h5, h4, h3, h2, h1, h0⟩
    simp only [h8, h7, h6, h5, h4, h3, h2, h1, h0,
               bool_bits_matches_forwards, pointer_mode_matches_forwards, Bool.and_self,
               ↓reduceIte, bool_bits_roundtrip, pointer_mode_roundtrip, hcond,
               pure_ok_iff', and_self]

/-- `legalizePermsAndMode_64` never sets `W`, `LM`, `SL`, or `LG` when cleared in input,
    and clearing `W` also forces `SL = false`. -/
theorem legalizePermsAndMode_64_clears (perms : ArchPerms) (mode : PointerMode) :
    (perms.W = false → (legalizePermsAndMode_64 perms mode).1.W = false ∧
                       (legalizePermsAndMode_64 perms mode).1.SL = false) ∧
    (perms.LM = false → (legalizePermsAndMode_64 perms mode).1.LM = false) ∧
    (perms.LG = false → (legalizePermsAndMode_64 perms mode).1.LG = false) := by
  rcases perms with ⟨R, W, C, X, LM, SL, LG, ASR⟩
  cases mode <;> revert R W C X LM SL LG ASR <;> decide

/-- `ap_p_decode` never depends on or modifies machine state. -/
private theorem ap_p_decode_state_indep (bits : BitVec 9) {s1 s2 : State} {pm : ArchPerms × PointerMode} {s1' : State}
    (h : (ap_p_decode bits).run s1 = EStateM.Result.ok pm s1') :
    s1' = s1 ∧ (ap_p_decode bits).run s2 = EStateM.Result.ok pm s2 := by
  unfold ap_p_decode ap_p_encdec_64_forwards at h ⊢
  dsimp only at h ⊢
  split at h
  · simp only [pure_ok_iff', and_true] at h ⊢
    exact ⟨h.2.symm, h.1⟩
  · simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
          throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h

/-- `getCapPermsAndMode` never depends on or modifies machine state. -/
private theorem getCapPermsAndMode_state_indep (c : Capability) {s1 s2 : State}
    {r : Option (ArchPerms × PointerMode)} {s1' : State}
    (h : (getCapPermsAndMode c).run s1 = EStateM.Result.ok r s1') :
    s1' = s1 ∧ (getCapPermsAndMode c).run s2 = EStateM.Result.ok r s2 := by
  unfold getCapPermsAndMode at h ⊢
  cases hmal : capIsMalformed c with
  | true =>
    simp only [hmal, ↓reduceIte, pure_ok_iff', and_true] at h ⊢
    exact ⟨h.2.symm, h.1⟩
  | false =>
    simp only [hmal, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hd : (ap_p_decode c.ap_p).run s1 with
    | error _ _ =>
      simp only [Bind.bind, EStateM.run, EStateM.bind] at hd h; rw [hd] at h; cases h
    | ok pm s1a =>
      rw [esm_bind_ok' hd] at h
      simp only [pure_ok_iff'] at h
      obtain ⟨hs1a, hd2⟩ := ap_p_decode_state_indep c.ap_p (s2 := s2) hd
      subst s1a
      rw [esm_bind_ok' hd2]
      simp only [pure_ok_iff', and_true]
      exact ⟨h.2.symm, h.1⟩

/-- `getArchPermsLegalized` never depends on or modifies machine state. -/
theorem getArchPermsLegalized_state_indep (c : Capability) {s1 s2 : State} {p : ArchPerms} {s1' : State}
    (h : (getArchPermsLegalized c).run s1 = EStateM.Result.ok p s1') :
    s1' = s1 ∧ (getArchPermsLegalized c).run s2 = EStateM.Result.ok p s2 := by
  unfold getArchPermsLegalized getArchPerms at h ⊢
  simp only [bind_assoc] at h ⊢
  cases hm : (getCapPermsAndMode c).run s1 with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hm h
    rw [hm] at h; cases h
  | ok opt s1a =>
    rw [esm_bind_ok' hm] at h
    obtain ⟨hs1a, hm2⟩ := getCapPermsAndMode_state_indep c (s2 := s2) hm
    subst s1a
    rw [esm_bind_ok' hm2]
    cases opt <;> simp only [pure_bind, pure_ok_iff', and_true] at h ⊢ <;> exact ⟨h.2.symm, h.1⟩

/-- `getArchPermsLegalized` returns `null_perms` whenever `capIsMalformed c = true`. -/
theorem getArchPermsLegalized_malformed (c : Capability) (s : State)
    (hm : capIsMalformed c = true) :
    (getArchPermsLegalized c).run s = EStateM.Result.ok null_perms s := by
  unfold getArchPermsLegalized getArchPerms getCapPermsAndMode
  simp only [hm, ↓reduceIte, pure_bind, pure_ok_iff', and_self]

/-- All `can*` permission queries are pure, state-independent, and state-preserving. -/
theorem canC_state_indep (c : Capability) {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (canC c).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (canC c).run s2 = EStateM.Result.ok b s2 := by
  unfold canC at h ⊢
  cases hg : (getArchPermsLegalized c).run s1 with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hg h; rw [hg] at h; cases h
  | ok p s1a =>
    rw [esm_bind_ok' hg] at h; simp only [pure_ok_iff'] at h
    obtain ⟨hs1a, hg2⟩ := getArchPermsLegalized_state_indep c (s2 := s2) hg
    subst s1a; rw [esm_bind_ok' hg2]; simp only [pure_ok_iff', and_true]; exact ⟨h.2.symm, h.1⟩

theorem canLG_state_indep (c : Capability) {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (canLG c).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (canLG c).run s2 = EStateM.Result.ok b s2 := by
  unfold canLG at h ⊢
  cases hg : (getArchPermsLegalized c).run s1 with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hg h; rw [hg] at h; cases h
  | ok p s1a =>
    rw [esm_bind_ok' hg] at h; simp only [pure_ok_iff'] at h
    obtain ⟨hs1a, hg2⟩ := getArchPermsLegalized_state_indep c (s2 := s2) hg
    subst s1a; rw [esm_bind_ok' hg2]; simp only [pure_ok_iff', and_true]; exact ⟨h.2.symm, h.1⟩

theorem canLM_state_indep (c : Capability) {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (canLM c).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (canLM c).run s2 = EStateM.Result.ok b s2 := by
  unfold canLM at h ⊢
  cases hg : (getArchPermsLegalized c).run s1 with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hg h; rw [hg] at h; cases h
  | ok p s1a =>
    rw [esm_bind_ok' hg] at h; simp only [pure_ok_iff'] at h
    obtain ⟨hs1a, hg2⟩ := getArchPermsLegalized_state_indep c (s2 := s2) hg
    subst s1a; rw [esm_bind_ok' hg2]; simp only [pure_ok_iff', and_true]; exact ⟨h.2.symm, h.1⟩

theorem canSL_state_indep (c : Capability) {s1 s2 : State} {b : Bool} {s1' : State}
    (h : (canSL c).run s1 = EStateM.Result.ok b s1') :
    s1' = s1 ∧ (canSL c).run s2 = EStateM.Result.ok b s2 := by
  unfold canSL at h ⊢
  cases hg : (getArchPermsLegalized c).run s1 with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hg h; rw [hg] at h; cases h
  | ok p s1a =>
    rw [esm_bind_ok' hg] at h; simp only [pure_ok_iff'] at h
    obtain ⟨hs1a, hg2⟩ := getArchPermsLegalized_state_indep c (s2 := s2) hg
    subst s1a; rw [esm_bind_ok' hg2]; simp only [pure_ok_iff', and_true]; exact ⟨h.2.symm, h.1⟩

/-- After `setArchPerms cap perms = ok cap' s'`, `s' = s`, all non-`ap_p` fields are
    preserved, and any permission cleared in `perms` (`W` → also `SL`, `LM`, `LG`) is
    guaranteed `false` when querying `cap'` in ANY state `s2` (even if `cap'` is malformed). -/
theorem setArchPerms_spec (cap : Capability) (perms : ArchPerms) (s s' : State) (cap' : Capability)
    (hrun : (setArchPerms cap perms).run s = EStateM.Result.ok cap' s') :
    s' = s ∧
    cap'.tag = cap.tag ∧ cap'.g = cap.g ∧ cap'.sealed = cap.sealed ∧
    (∀ s2, perms.W = false →
      (canW cap').run s2 = EStateM.Result.ok false s2 ∧
      (canSL cap').run s2 = EStateM.Result.ok false s2) ∧
    (∀ s2, perms.LM = false → (canLM cap').run s2 = EStateM.Result.ok false s2) ∧
    (∀ s2, perms.LG = false → (canLG cap').run s2 = EStateM.Result.ok false s2) := by
  unfold setArchPerms setCapPermsAndMode getCapMode at hrun
  simp only [bind_assoc] at hrun
  cases hgm : (getCapPermsAndMode cap).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hgm hrun; rw [hgm] at hrun; cases hrun
  | ok opt s1 =>
    rw [esm_bind_ok' hgm] at hrun
    have hs1 : s1 = s := (getCapPermsAndMode_state_indep cap (s2 := s) hgm).1
    subst s1
    have hrun_mode : ∀ (mode : PointerMode),
        ((ap_p_encode (legalizePermsAndMode perms mode)) >>= fun __do_lift =>
          Pure.pure { cap with ap_p := __do_lift }).run s = EStateM.Result.ok cap' s' →
        s' = s ∧
        cap'.tag = cap.tag ∧ cap'.g = cap.g ∧ cap'.sealed = cap.sealed ∧
        (∀ s2, perms.W = false →
          (canW cap').run s2 = EStateM.Result.ok false s2 ∧
          (canSL cap').run s2 = EStateM.Result.ok false s2) ∧
        (∀ s2, perms.LM = false → (canLM cap').run s2 = EStateM.Result.ok false s2) ∧
        (∀ s2, perms.LG = false → (canLG cap').run s2 = EStateM.Result.ok false s2) := by
      intro mode hrun'
      obtain ⟨bits, henc, _hval, hdec⟩ := ap_p_encode_decode_legalized perms mode s
      rw [esm_bind_ok' henc] at hrun'
      simp only [pure_ok_iff'] at hrun'
      rcases hrun' with ⟨hcap', hs'⟩
      rw [← hcap', ← hs']
      have hcl := legalizePermsAndMode_64_clears perms mode
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro s2 hW
        obtain ⟨hW', hSL'⟩ := hcl.1 hW
        cases hmal : capIsMalformed { cap with ap_p := bits } with
        | true =>
          have hnull := getArchPermsLegalized_malformed { cap with ap_p := bits } s2 hmal
          unfold canW canSL; simp only [esm_bind_ok' hnull]; exact ⟨rfl, rfl⟩
        | false =>
          have hdec2 := (ap_p_decode_state_indep bits (s2 := s2) hdec).2
          have hget : (getArchPermsLegalized { cap with ap_p := bits }).run s2 =
              EStateM.Result.ok (legalizePermsAndMode_64 perms mode).1 s2 := by
            unfold getArchPermsLegalized getArchPerms getCapPermsAndMode
            simp only [hmal, Bool.false_eq_true, ↓reduceIte, bind_assoc]
            rw [esm_bind_ok' hdec2]
            simp only [legalizePermsAndMode, pure_bind, pure_ok_iff', and_self]
          unfold canW canSL; simp only [esm_bind_ok' hget, hW', hSL', pure_ok_iff', and_self]
      · intro s2 hLM
        have hLM' := hcl.2.1 hLM
        cases hmal : capIsMalformed { cap with ap_p := bits } with
        | true =>
          have hnull := getArchPermsLegalized_malformed { cap with ap_p := bits } s2 hmal
          unfold canLM; rw [esm_bind_ok' hnull]; rfl
        | false =>
          have hdec2 := (ap_p_decode_state_indep bits (s2 := s2) hdec).2
          have hget : (getArchPermsLegalized { cap with ap_p := bits }).run s2 =
              EStateM.Result.ok (legalizePermsAndMode_64 perms mode).1 s2 := by
            unfold getArchPermsLegalized getArchPerms getCapPermsAndMode
            simp only [hmal, Bool.false_eq_true, ↓reduceIte, bind_assoc]
            rw [esm_bind_ok' hdec2]
            simp only [legalizePermsAndMode, pure_bind, pure_ok_iff', and_self]
          unfold canLM; rw [esm_bind_ok' hget]
          simp only [hLM', pure_ok_iff', and_self]
      · intro s2 hLG
        have hLG' := hcl.2.2 hLG
        cases hmal : capIsMalformed { cap with ap_p := bits } with
        | true =>
          have hnull := getArchPermsLegalized_malformed { cap with ap_p := bits } s2 hmal
          unfold canLG; rw [esm_bind_ok' hnull]; rfl
        | false =>
          have hdec2 := (ap_p_decode_state_indep bits (s2 := s2) hdec).2
          have hget : (getArchPermsLegalized { cap with ap_p := bits }).run s2 =
              EStateM.Result.ok (legalizePermsAndMode_64 perms mode).1 s2 := by
            unfold getArchPermsLegalized getArchPerms getCapPermsAndMode
            simp only [hmal, Bool.false_eq_true, ↓reduceIte, bind_assoc]
            rw [esm_bind_ok' hdec2]
            simp only [legalizePermsAndMode, pure_bind, pure_ok_iff', and_self]
          unfold canLG; rw [esm_bind_ok' hget]
          simp only [hLG', pure_ok_iff', and_self]
    cases opt with
    | none => exact hrun_mode (pointer_mode_encdec_backwards 0#1) (by simpa only [pure_bind] using hrun)
    | some pm => exact hrun_mode pm.2 (by simpa only [pure_bind] using hrun)

/-! ### 2. `C`, `LG`, `LM`, and `SL` Permission Enforcement on Helpers -/

/-- Loading an untagged capability (`loaded.tag = false`) NEVER sets its tag, and leaves
    the capability and machine state untouched. -/
private theorem andM_pure_false {m : SailM Bool} {s : State} :
    ((Pure.pure false : SailM Bool) <&&> m).run s = EStateM.Result.ok false s := rfl

private theorem andM_pure_true {m : SailM Bool} {s : State} :
    ((Pure.pure true : SailM Bool) <&&> m).run s = m.run s := rfl

private theorem orM_pure_true {m : SailM Bool} {s : State} :
    ((Pure.pure true : SailM Bool) <||> m).run s = EStateM.Result.ok true s := rfl

private theorem orM_pure_false {m : SailM Bool} {s : State} :
    ((Pure.pure false : SailM Bool) <||> m).run s = m.run s := rfl

/-- Loading an untagged capability (`loaded.tag = false`) NEVER sets its tag, and leaves
    the capability and machine state untouched. -/
theorem legalizeLoadedPermissions_preserves_tag_false
    (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (htag : loaded.tag = false)
    (hrun : (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s') :
    res = loaded ∧ res.tag = false ∧ s' = s := by
  unfold legalizeLoadedPermissions restrictLoadedG at hrun
  simp only [htag] at hrun
  have hrg : ((Pure.pure false : SailM Bool) <&&> (do Pure.pure (Functions.not (← canLG auth)))).run s =
      EStateM.Result.ok false s := rfl
  simp only [bind_assoc] at hrun
  rw [esm_bind_ok' hrg] at hrun
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hrun
  cases hpm : ((Functions.not (permsMalformed loaded)) || sys_legalize_malformed_permission_on_load) with
  | false =>
    simp only [hpm, Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at hrun
    exact ⟨hrun.1.symm, hrun.1 ▸ htag, hrun.2.symm⟩
  | true =>
    simp only [hpm, ↓reduceIte] at hrun
    unfold legalizeLoadedArchPerms at hrun
    simp only [htag, Bool.false_and] at hrun
    have h1 : ((Pure.pure false : SailM Bool) <&&> (do Pure.pure (Functions.not (← canLM auth)))).run s =
        EStateM.Result.ok false s := rfl
    have h2 : ((Pure.pure false : SailM Bool) <&&> (do Pure.pure (Functions.not (← canLG auth)))).run s =
        EStateM.Result.ok false s := rfl
    rw [esm_bind_ok' h1] at hrun
    rw [esm_bind_ok' h2] at hrun
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at hrun
    exact ⟨hrun.1.symm, hrun.1 ▸ htag, hrun.2.symm⟩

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
    simp only [htag] at hrun
    rw [esm_bind_ok' (andM_pure_false (s := s))] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at hrun
    exact ⟨hrun.2.symm, hrun.1 ▸ htag, hrun.1 ▸ rfl, fun h => by cases h⟩
  | true =>
    simp only [htag] at hrun
    cases hlg : (canLG auth).run s with
    | error _ _ =>
      have h1 : ((Pure.pure true : SailM Bool) <&&> (do Pure.pure (Functions.not (← canLG auth)))).run s =
          (do Pure.pure (Functions.not (← canLG auth))).run s := rfl
      simp only [Bind.bind, EStateM.run, EStateM.bind] at hlg hrun h1
      rw [h1, hlg] at hrun; cases hrun
    | ok bLG s1 =>
      have hs1 := (canLG_state_indep auth (s2 := s) hlg).1; subst s1
      have hrg : ((Pure.pure true : SailM Bool) <&&>
          (do Pure.pure (Functions.not (← canLG auth)))).run s =
          EStateM.Result.ok (Functions.not bLG) s := by
        rw [andM_pure_true, esm_bind_ok' hlg]; rfl
      rw [esm_bind_ok' hrg] at hrun
      cases bLG with
      | false =>
        simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff'] at hrun
        rw [← hrun.1, ← hrun.2]
        exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
      | true =>
        simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at hrun
        rw [← hrun.1, ← hrun.2]
        refine ⟨rfl, htag, rfl, fun _ hnoLG => ?_⟩
        cases hnoLG

/-- Complete specification of `legalizeLoadedArchPerms`:
    - Preserves state, `tag`, `g`, and `sealed`;
    - When `loaded.tag = true ∧ ¬capIsSealed loaded ∧ ¬canLG auth`, clears `LG`;
    - When `loaded.tag = true ∧ ¬capIsSealed loaded ∧ ¬canLM auth`, clears `W`, `LM`, and `SL`. -/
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
    have h1 : ((Pure.pure (loaded.tag && Functions.not (capIsSealed loaded)) : SailM Bool) <&&>
        (do Pure.pure (Functions.not (← canLM auth)))).run s = EStateM.Result.ok false s := by rw [htu]; rfl
    have h2 : ((Pure.pure (loaded.tag && Functions.not (capIsSealed loaded)) : SailM Bool) <&&>
        (do Pure.pure (Functions.not (← canLG auth)))).run s = EStateM.Result.ok false s := by rw [htu]; rfl
    rw [esm_bind_ok' h1] at hrun
    rw [esm_bind_ok' h2] at hrun
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at hrun
    rw [← hrun.1, ← hrun.2]
    refine ⟨rfl, rfl, rfl, rfl, fun ht hns => ?_, fun ht hns => ?_⟩
    · simp [ht, hns, Functions.not] at htu
    · simp [ht, hns, Functions.not] at htu
  | true =>
    cases hlm : (canLM auth).run s with
    | error _ _ =>
      have h1 : ((Pure.pure (loaded.tag && Functions.not (capIsSealed loaded)) : SailM Bool) <&&>
          (do Pure.pure (Functions.not (← canLM auth)))).run s =
          (do Pure.pure (Functions.not (← canLM auth))).run s := by rw [htu]; rfl
      simp only [Bind.bind, EStateM.run, EStateM.bind] at hlm hrun h1
      rw [h1, hlm] at hrun; cases hrun
    | ok bLM s1 =>
      have hs1 := (canLM_state_indep auth (s2 := s) hlm).1; subst s1
      have hcWLM : ((Pure.pure (loaded.tag && Functions.not (capIsSealed loaded)) : SailM Bool) <&&>
          (do Pure.pure (Functions.not (← canLM auth)))).run s =
          EStateM.Result.ok (Functions.not bLM) s := by
        rw [htu, andM_pure_true, esm_bind_ok' hlm]; rfl
      rw [esm_bind_ok' hcWLM] at hrun
      cases hlg : (canLG auth).run s with
      | error _ _ =>
        have h2 : ((Pure.pure (loaded.tag && Functions.not (capIsSealed loaded)) : SailM Bool) <&&>
            (do Pure.pure (Functions.not (← canLG auth)))).run s =
            (do Pure.pure (Functions.not (← canLG auth))).run s := by rw [htu]; rfl
        simp only [Bind.bind, EStateM.run, EStateM.bind] at hlg hrun h2
        rw [h2, hlg] at hrun; cases hrun
      | ok bLG s2 =>
        have hs2 := (canLG_state_indep auth (s2 := s) hlg).1; subst s2
        have hcLG : ((Pure.pure (loaded.tag && Functions.not (capIsSealed loaded)) : SailM Bool) <&&>
            (do Pure.pure (Functions.not (← canLG auth)))).run s =
            EStateM.Result.ok (Functions.not bLG) s := by
          rw [htu, andM_pure_true, esm_bind_ok' hlg]; rfl
        rw [esm_bind_ok' hcLG] at hrun
        cases hcond : ((Functions.not bLM) || (Functions.not bLG)) with
        | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at hrun
          rw [← hrun.1, ← hrun.2]
          refine ⟨rfl, rfl, rfl, rfl, fun _ _ hnoLG => ?_, fun _ _ hnoLM => ?_⟩
          · cases hnoLG; simp [Functions.not] at hcond
          · cases hnoLM; simp [Functions.not] at hcond
        | true =>
          simp only [hcond, ↓reduceIte] at hrun
          cases hg : (getArchPermsLegalized loaded).run s with
          | error _ _ =>
            simp only [Bind.bind, EStateM.run, EStateM.bind] at hg hrun; rw [hg] at hrun; cases hrun
          | ok p0 s3 =>
            rw [esm_bind_ok' hg] at hrun
            have hs3 := (getArchPermsLegalized_state_indep loaded (s2 := s) hg).1; subst s3
            have hset := setArchPerms_spec loaded _ s s' res hrun
            refine ⟨hset.1, hset.2.1, hset.2.2.1, hset.2.2.2.1, fun _ _ hnoLG s_q => ?_, fun _ _ hnoLM s_q => ?_⟩
            · cases hnoLG
              exact hset.2.2.2.2.2.2 s_q (by simp [Functions.not])
            · cases hnoLM
              obtain ⟨hW, hSL⟩ := hset.2.2.2.2.1 s_q (by simp [Functions.not])
              exact ⟨hW, hset.2.2.2.2.2.1 s_q (by simp [Functions.not]), hSL⟩

/-- `legalizeLoadedPermissions` never mutates machine state and preserves `tag` and `sealed`. -/
theorem legalizeLoadedPermissions_preserves_meta
    (loaded auth : Capability) (s : State) (res : Capability) (s' : State)
    (hrun : (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s') :
    s' = s ∧ res.tag = loaded.tag ∧ capIsSealed res = capIsSealed loaded := by
  unfold legalizeLoadedPermissions at hrun
  cases hrg : (restrictLoadedG loaded auth).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hrg hrun; rw [hrg] at hrun; cases hrun
  | ok lg0 s1 =>
    rw [esm_bind_ok' hrg] at hrun
    have ⟨hs1, htag0, hseal0, _⟩ := restrictLoadedG_spec loaded auth s lg0 s1 hrg
    subst s1
    dsimp only at hrun
    split at hrun
    · have ⟨hs', htag1, _, hseal1, _, _⟩ := legalizeLoadedArchPerms_spec lg0 auth s res s' hrun
      exact ⟨hs', htag1.trans htag0, hseal1.trans hseal0⟩
    · simp only [pure_ok_iff'] at hrun
      exact ⟨hrun.2.symm, hrun.1 ▸ htag0, hrun.1 ▸ hseal0⟩

/-- **Load-Global (`LG`) Permission Enforcement (Complete)**:
    If the authorizing capability lacks `LG` (`canLG auth = false`), then
    `legalizeLoadedPermissions loaded auth`:
    1. Preserves machine state (`s' = s`), `res.tag = loaded.tag`, and `capIsSealed`;
    2. Whenever `loaded.tag = true`, ALWAYS clears the capability level `res.g = 0#1`
       (for BOTH sealed and unsealed capabilities, and even if `loaded` is malformed);
    3. Whenever `loaded.tag = true` and `loaded` is unsealed (`capIsSealed loaded = false`),
       ALWAYS clears `LG` permission (`canLG res = false`, in every state `s2`, even if
       `loaded` had malformed permissions or bounds!). -/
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
  cases hrg : (restrictLoadedG loaded auth).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hrg hrun; rw [hrg] at hrun; cases hrun
  | ok lg0 s1 =>
    rw [esm_bind_ok' hrg] at hrun
    have ⟨hs1, htag0, hseal0, hg0⟩ := restrictLoadedG_spec loaded auth s lg0 s1 hrg
    subst s1
    cases hpm : permsMalformed lg0 with
    | true =>
      simp only [hpm, Functions.not, Bool.not_true, sys_legalize_malformed_permission_on_load,
                 Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at hrun
      rw [← hrun.1, ← hrun.2]
      refine ⟨rfl, htag0, hseal0, fun ht => hg0 ht hnoLG, fun _ _ s2 => ?_⟩
      have hmal : capIsMalformed lg0 = true := by unfold capIsMalformed; simp [hpm]
      have hnull := getArchPermsLegalized_malformed lg0 s2 hmal
      unfold canLG; rw [esm_bind_ok' hnull]; rfl
    | false =>
      simp only [hpm, Functions.not, Bool.not_false, Bool.true_or, ↓reduceIte] at hrun
      have ⟨hs', htag1, hg1, hseal1, hclg, _⟩ := legalizeLoadedArchPerms_spec lg0 auth s res s' hrun
      exact ⟨hs', htag1.trans htag0, hseal1.trans hseal0,
             fun ht => hg1.trans (hg0 ht hnoLG),
             fun ht hns => hclg (htag0.trans ht) (hseal0.trans hns) hnoLG⟩

/-- **Load-Mutable (`LM`) Permission Enforcement**:
    If the authorizing capability lacks `LM` (`canLM auth = false`), then for ANY tagged
    unsealed loaded capability (`loaded.tag = true ∧ capIsSealed loaded = false`),
    `legalizeLoadedPermissions loaded auth` ALWAYS clears `W`, `LM`, AND `SL`
    (`canW res = false ∧ canLM res = false ∧ canSL res = false`, in every state `s2`,
    even if `loaded` had malformed permissions or bounds!). -/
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
  cases hrg : (restrictLoadedG loaded auth).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hrg hrun; rw [hrg] at hrun; cases hrun
  | ok lg0 s1 =>
    rw [esm_bind_ok' hrg] at hrun
    have ⟨hs1, htag0, hseal0, _⟩ := restrictLoadedG_spec loaded auth s lg0 s1 hrg
    subst s1
    cases hpm : permsMalformed lg0 with
    | true =>
      simp only [hpm, Functions.not, Bool.not_true, sys_legalize_malformed_permission_on_load,
                 Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at hrun
      rw [← hrun.1, ← hrun.2]
      refine ⟨rfl, htag0, hseal0, fun _ _ s2 => ?_⟩
      have hmal : capIsMalformed lg0 = true := by unfold capIsMalformed; simp [hpm]
      have hnull := getArchPermsLegalized_malformed lg0 s2 hmal
      unfold canW canLM canSL; simp only [esm_bind_ok' hnull]; exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [hpm, Functions.not, Bool.not_false, Bool.true_or, ↓reduceIte] at hrun
      have ⟨hs', htag1, _, hseal1, _, hclm⟩ := legalizeLoadedArchPerms_spec lg0 auth s res s' hrun
      exact ⟨hs', htag1.trans htag0, hseal1.trans hseal0,
             fun ht hns => hclm (htag0.trans ht) (hseal0.trans hns) hnoLM⟩

/-- Storing an untagged capability (`stored.tag = false`) stays untagged through
    `legalizeStoredPermissions`. -/
theorem legalizeStoredPermissions_preserves_tag_false
    (stored auth : Capability) (s : State) (res : Capability) (s' : State)
    (htag : stored.tag = false)
    (hrun : (legalizeStoredPermissions stored auth).run s = EStateM.Result.ok res s') :
    res.tag = false ∧ s' = s := by
  unfold legalizeStoredPermissions legalizeSL clearTagIf at hrun
  cases hsl : (canSL auth).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hsl hrun; rw [hsl] at hrun; cases hrun
  | ok bSL s1 =>
    rw [esm_bind_ok' hsl] at hrun
    have hs1 := (canSL_state_indep auth (s2 := s) hsl).1; subst s1
    simp only [pure_bind, pure_ok_iff'] at hrun
    rcases hrun with ⟨hres, hs'⟩
    rw [← hres, ← hs']
    simp [htag]

/-- **Store-Local (`SL`) Permission Enforcement**:
    If the authorizing capability lacks `SL` (`canSL auth = false`), then storing ANY
    local capability (`stored.g = 0#1`) ALWAYS clears its tag (`res.tag = false`). -/
theorem legalizeStoredPermissions_without_SL
    (stored auth : Capability) (s : State) (res : Capability) (s' : State)
    (hnoSL : (canSL auth).run s = EStateM.Result.ok false s)
    (hlocal : stored.g = 0#1)
    (hrun : (legalizeStoredPermissions stored auth).run s = EStateM.Result.ok res s') :
    res.tag = false ∧ s' = s := by
  unfold legalizeStoredPermissions legalizeSL clearTagIf at hrun
  rw [esm_bind_ok' hnoSL] at hrun
  simp only [hlocal, zeros, BitVec.zero_eq, beq_self_eq_true, Functions.not,
             Bool.not_false, Bool.and_self, Bool.not_true, Bool.and_false,
             pure_bind, pure_ok_iff'] at hrun
  rcases hrun with ⟨hres, hs'⟩
  rw [← hres, ← hs']
  exact ⟨rfl, rfl⟩

/-! ### 3. End-to-End Capability Load, Store, and AMO Enforcement -/

private theorem writeReg_readReg_eq' {r : Register} {c : RegisterType r} {s s' s'' : State}
    {v : RegisterType r}
    (hw : (writeReg r c).run s = EStateM.Result.ok () s')
    (hr : (readReg r).run s' = EStateM.Result.ok v s'') : v = c := by
  simp only [writeReg, PreSail.writeReg, EStateM.run,
             readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
             EStateM.get, Bind.bind, EStateM.bind, Pure.pure] at hw hr
  cases hw
  simp only [Std.ExtDHashMap.get?_insert, beq_self_eq_true, ↓reduceDIte] at hr
  cases hr; rfl

private theorem rY_bits_regs_only' (rd : regidx) {s1 s2 : State} {v : Capability} {s1' : State}
    (hregs : s2.regs = s1.regs)
    (hr : (rY_bits rd).run s1 = EStateM.Result.ok v s1') :
    ∃ s2', (rY_bits rd).run s2 = EStateM.Result.ok v s2' := by
  unfold rY_bits rY rX_full at hr ⊢
  cases rd with
  | Regidx idx =>
    dsimp only at hr ⊢
    split at hr
    · simp only [Pure.pure, EStateM.run, EStateM.pure] at hr ⊢
      cases hr; exact ⟨s2, rfl⟩
    all_goals
      simp only [readReg, PreSail.readReg, get, MonadState.get, getThe,
                 MonadStateOf.get, EStateM.run, EStateM.get, Bind.bind,
                 EStateM.bind, Pure.pure] at hr ⊢
      rw [hregs]
      cases hget : s1.regs.get? _ with
      | none => rw [hget] at hr; cases hr
      | some val => rw [hget] at hr; cases hr; exact ⟨s2, rfl⟩

/-- Reading back `rd` immediately after `wY_bits rd c` ALWAYS returns either `null_cap`
    (when `rd = x0`) or `c` (for `x1..x31`), with NO state assumptions. -/
theorem wY_bits_read_eq (rd : regidx) (c : Capability) {s s' s'' : State} {v : Capability}
    (hw : (wY_bits rd c).run s = EStateM.Result.ok () s')
    (hr : (rY_bits rd).run s' = EStateM.Result.ok v s'') :
    v = null_cap ∨ v = c := by
  cases rd with
  | Regidx idx =>
    unfold wY_bits wY at hw
    dsimp only at hw
    cases hwx : (wX_full (regno.Regno (BitVec.toNatInt idx)) c).run s with
    | error _ _ =>
      simp only [Bind.bind, EStateM.run, EStateM.bind] at hwx hw; rw [hwx] at hw; cases hw
    | ok _ s1 =>
      rw [esm_bind_ok' hwx] at hw
      have hregs : s'.regs = s1.regs := by
        split at hw
        · exact (preservesRegs_xreg_write_callback _ _ s1 () s' hw).1
        · simp only [pure_ok_iff'] at hw; rw [hw.2]
      obtain ⟨s1'', hr1⟩ := rY_bits_regs_only' (regidx.Regidx idx) hregs.symm hr
      unfold wX_full at hwx
      unfold rY_bits rY rX_full at hr1
      dsimp only at hwx hr1
      have hcases : idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 ∨ idx.toNat = 3 ∨
          idx.toNat = 4 ∨ idx.toNat = 5 ∨ idx.toNat = 6 ∨ idx.toNat = 7 ∨
          idx.toNat = 8 ∨ idx.toNat = 9 ∨ idx.toNat = 10 ∨ idx.toNat = 11 ∨
          idx.toNat = 12 ∨ idx.toNat = 13 ∨ idx.toNat = 14 ∨ idx.toNat = 15 ∨
          idx.toNat = 16 ∨ idx.toNat = 17 ∨ idx.toNat = 18 ∨ idx.toNat = 19 ∨
          idx.toNat = 20 ∨ idx.toNat = 21 ∨ idx.toNat = 22 ∨ idx.toNat = 23 ∨
          idx.toNat = 24 ∨ idx.toNat = 25 ∨ idx.toNat = 26 ∨ idx.toNat = 27 ∨
          idx.toNat = 28 ∨ idx.toNat = 29 ∨ idx.toNat = 30 ∨ idx.toNat = 31 := by
        omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
                         h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · simp only [BitVec.toNatInt, h, Pure.pure, EStateM.run] at hr1
        cases hr1; exact Or.inl rfl
      all_goals
        simp only [BitVec.toNatInt, h] at hwx hr1
        exact Or.inr (writeReg_readReg_eq' hwx hr1)

private theorem cap_mem_standard_errors_ne_retire
    (auth : Capability) (vaddr : virtaddr) (acc : CapAccessType) (s s' : State) (r : ExecutionResult)
    (h : (cap_mem_standard_errors auth vaddr acc).run s = EStateM.Result.ok (some r) s') :
    r ≠ RETIRE_SUCCESS := by
  unfold cap_mem_standard_errors at h
  cases ha : (cap_mem_access_authorised auth vaddr acc).run s with
  | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at ha h; rw [ha] at h; cases h
  | ok b s1 =>
    rw [esm_bind_ok' ha] at h
    cases b with
    | false =>
      simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff'] at h
      intro heq; cases h.1; unfold RETIRE_SUCCESS at heq; cases heq
    | true =>
      simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hal : is_aligned_vaddr vaddr Functions.cap_size.toNat with
      | false =>
        simp only [hal, Bool.not_false, ↓reduceIte, pure_ok_iff'] at h
        intro heq; cases h.1; unfold RETIRE_SUCCESS at heq; cases heq
      | true =>
        simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff'] at h; cases h.1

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
  cases hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s with
  | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hga hrun; rw [hga] at hrun; cases hrun
  | ok av s1 =>
    rcases av with ⟨auth_val, vaddr⟩
    rw [esm_bind_ok' hga] at hrun
    cases hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 with
    | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hse hrun; rw [hse] at hrun; cases hrun
    | ok err s2 =>
      rw [esm_bind_ok' hse] at hrun
      cases err with
      | some r =>
        simp only [pure_ok_iff'] at hrun
        exact False.elim (cap_mem_standard_errors_ne_retire auth_val vaddr CapAccessType.Cap_Read s1 s2 r hse hrun.1)
      | none =>
        dsimp only at hrun
        simp only [bind_assoc] at hrun
        cases hc1 : (canC auth_val).run s2 with
        | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hc1 hrun; rw [hc1] at hrun; cases hrun
        | ok bC s2a =>
          have hs2a := (canC_state_indep auth_val (s2 := s2) hc1).1; subst s2a
          rw [esm_bind_ok' hc1] at hrun
          have htyp_if : (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM ext_access_type)).run s2 =
              EStateM.Result.ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 := by
            cases bC <;> rfl
          rw [esm_bind_ok' htyp_if] at hrun
          simp only [pure_bind] at hrun
          cases htr : (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 with
          | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at htr hrun; rw [htr] at hrun; cases hrun
          | ok tr s3 =>
            rw [esm_bind_ok' htr] at hrun
            cases tr with
            | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
            | Ok res_tr =>
              rcases res_tr with ⟨addr, pbmt, ptw⟩
              dsimp only at hrun
              cases hmr : (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt false (false && false) false).run s3 with
              | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hmr hrun; rw [hmr] at hrun; cases hrun
              | ok mr s4 =>
                rw [esm_bind_ok' hmr] at hrun
                cases mr with
                | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
                | Ok v =>
                  dsimp only at hrun
                  cases htrap : cap_load_should_trap ptw v.tag with
                  | true => simp only [htrap, ↓reduceIte, pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
                  | false =>
                    simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
                    have hc2 := (canC_state_indep auth_val (s2 := s4) hc1).2
                    have hct : ((Pure.pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
                        (do Pure.pure (Functions.not (← canC auth_val)))).run s4 =
                        EStateM.Result.ok ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC) s4 := by
                      cases hclb : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) with
                      | true => rfl
                      | false => rw [orM_pure_false, esm_bind_ok' hc2]; rfl
                    rw [esm_bind_ok' hct] at hrun
                    cases hleg : (legalizeLoadedPermissions
                        (clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC))
                        auth_val).run s4 with
                    | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hleg hrun; rw [hleg] at hrun; cases hrun
                    | ok res_cap s4a =>
                      rw [esm_bind_ok' hleg] at hrun
                      have hs4a := (legalizeLoadedPermissions_preserves_meta _ _ _ _ _ hleg).1
                      subst s4a
                      cases hwy : (wY_bits rd res_cap).run s4 with
                      | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hwy hrun; rw [hwy] at hrun; cases hrun
                      | ok _ s5 =>
                        rw [esm_bind_ok' hwy] at hrun
                        simp only [pure_ok_iff'] at hrun
                        have hs5 : s5 = s' := hrun.2
                        subst s5
                        refine ⟨auth_val, vaddr, bC, _, addr, pbmt, ptw, v, res_cap, s1, s2, s3, s4,
                                rfl, hse, hc1, rfl, htr, hmr, htrap, hleg, ?_⟩
                        intro out s'' hr
                        exact wY_bits_read_eq rd res_cap hwy hr

/-- **End-to-End `¬canC` → No Tag (`LY` / `LoadCapImm`)**:
    When `LY` retires using an authorizing capability without `C` permission,
    `translateAddr` is invoked with `Read Data` (NOT `Read Tagged`) AND the capability
    observed in `rd` ALWAYS has `tag = false`! -/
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
  have hc2 := (canC_state_indep auth_val (s2 := s2) hnoC).2
  rw [hc2] at hc1; cases hc1
  have hctag : (clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not false)).tag = false := by
    simp [clearTagIf, Functions.not]
  have ⟨_, hrestag, _⟩ := legalizeLoadedPermissions_preserves_tag_false _ _ _ _ _ hctag hleg
  intro out s'' hr
  rcases hrd out s'' hr with rfl | rfl
  · rfl
  · exact hrestag

/-- **End-to-End `¬canLG` (`LY` / `LoadCapImm`)**:
    When `LY` retires using an authorizing capability without `LG` permission, any tagged
    capability written to `rd` has `g = 0#1`, AND if unsealed also has `canLG = false`! -/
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
  have hnoLG4 := (canLG_state_indep auth_val (s2 := s4) hnoLG).2
  have ⟨_, htag_eq, hseal_eq, hg_zero, hcanLG_false⟩ := legalizeLoadedPermissions_without_LG _ _ _ _ _ hnoLG4 hleg
  intro out s'' hr
  rcases hrd out s'' hr with rfl | rfl
  · exact ⟨(fun h => by cases h), (fun h _ => by cases h)⟩
  · exact ⟨fun ht => hg_zero (htag_eq.symm.trans ht),
           fun ht hns => hcanLG_false (htag_eq.symm.trans ht) (hseal_eq.symm.trans hns)⟩

/-- **End-to-End `¬canLM` (`LY` / `LoadCapImm`)**:
    When `LY` retires using an authorizing capability without `LM` permission, any tagged
    unsealed capability written to `rd` ALWAYS has `canW = false ∧ canLM = false ∧ canSL = false`! -/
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
  have hnoLM4 := (canLM_state_indep auth_val (s2 := s4) hnoLM).2
  have ⟨_, htag_eq, hseal_eq, hnoWLM⟩ := legalizeLoadedPermissions_without_LM _ _ _ _ _ hnoLM4 hleg
  intro out s'' hr ht hns
  rcases hrd out s'' hr with rfl | rfl
  · cases ht
  · exact hnoWLM (htag_eq.symm.trans ht) (hseal_eq.symm.trans hns)

/-- **End-to-End `CapLoadClear` (`LY` / `LoadCapImm`)**:
    Whenever address translation returns `ext_ptw.cap_load_behaviour = CapLoadClear`
    (e.g., `pte.Y = 0` when `YRGE = 0`, or `pte.YR = 0 ∧ pte.YRG = 0` when `YRGE = 1`),
    `LY` ALWAYS writes an untagged capability (`tag = false`) to `rd`! -/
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
  have hctag : (clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC)).tag = false := by
    have hbeq : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) = true := by rw [hclr]; decide
    simp [clearTagIf, hbeq, Functions.not]
  have ⟨_, hrestag, _⟩ := legalizeLoadedPermissions_preserves_tag_false _ _ _ _ _ hctag hleg
  intro out s'' hr
  rcases hrd out s'' hr with rfl | rfl
  · rfl
  · exact hrestag

/-- **Compressed capability loads/stores (`C.LY`, `C.LYSP`, `C.SY`, `C.SYSP`)** delegate
    directly to `LoadCapImm` / `StoreCapImm`, inheriting all permission and PTE proofs. -/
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

/-- **End-to-End Capability Store Preparation (`SY`, `SC.Y`, `AMOSWAP.Y`)**:
    The shared store-preparation pipeline (`rY_bits rs2` → `clearTagIf (not (canC auth_val))`
    → `legalizeStoredPermissions`) ALWAYS produces `rs2_cap.tag = false` whenever EITHER:
    1. `canC auth_val = false` (`¬canC` → no tag!), OR
    2. `canSL auth_val = false` and `raw_rs2.g = 0#1` (`¬canSL` on local cap → no tag!). -/
theorem store_cap_prep_spec (rs2 : regidx) (auth_val raw_rs2 rs2_cap : Capability) (s s' : State)
    (hr2 : (rY_bits rs2).run s = EStateM.Result.ok raw_rs2 s)
    (hprep : (do let c ← rY_bits rs2
                 let c ← Pure.pure (clearTagIf c (Functions.not (← canC auth_val)))
                 legalizeStoredPermissions c auth_val).run s = EStateM.Result.ok rs2_cap s') :
    s' = s ∧
    ((canC auth_val).run s = EStateM.Result.ok false s → rs2_cap.tag = false) ∧
    ((canSL auth_val).run s = EStateM.Result.ok false s → raw_rs2.g = 0#1 → rs2_cap.tag = false) := by
  rw [esm_bind_ok' hr2] at hprep
  cases hc : (canC auth_val).run s with
  | error _ _ =>
    simp only [Bind.bind, EStateM.run, EStateM.bind] at hc hprep; rw [hc] at hprep; cases hprep
  | ok bC s1 =>
    have hs1 := (canC_state_indep auth_val (s2 := s) hc).1; subst s1
    rw [esm_bind_ok' hc] at hprep
    simp only [pure_bind] at hprep
    have hs' : s' = s := by
      unfold legalizeStoredPermissions legalizeSL at hprep
      cases hsl : (canSL auth_val).run s with
      | error _ _ =>
        simp only [Bind.bind, EStateM.run, EStateM.bind] at hsl hprep; rw [hsl] at hprep; cases hprep
      | ok bSL s2 =>
        have hs2 := (canSL_state_indep auth_val (s2 := s) hsl).1; subst s2
        rw [esm_bind_ok' hsl] at hprep
        simp only [pure_bind, pure_ok_iff'] at hprep; exact hprep.2.symm
    subst s'
    refine ⟨rfl, fun hnoC => ?_, fun hnoSL hloc => ?_⟩
    · cases hnoC
      have ht : (clearTagIf raw_rs2 (Functions.not false)).tag = false := by simp [clearTagIf, Functions.not]
      exact (legalizeStoredPermissions_preserves_tag_false _ _ _ _ _ ht hprep).1
    · have hloc' : (clearTagIf raw_rs2 (Functions.not bC)).g = 0#1 := hloc
      exact (legalizeStoredPermissions_without_SL _ _ _ _ _ hnoSL hloc' hprep).1

/-- **End-to-End `StoreCapImm` (`SY`)**: when `¬canC auth_val`, `SY` translates with
    `Write Data` (NOT `Write Tagged`) and passes an untagged capability (`rs2_cap.tag = false`)
    to `mem_write_cap`! -/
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
  rw [esm_bind_ok' hga] at hrun
  rw [esm_bind_ok' hse] at hrun
  dsimp only at hrun
  cases hr2 : (rY_bits rs2).run s1 with
  | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hr2 hrun; rw [hr2] at hrun; cases hrun
  | ok raw s1a =>
    have hs1a : s1a = s1 := by
      unfold rY_bits rY rX_full at hr2
      cases rs2 with
      | Regidx idx =>
        dsimp only at hr2
        split at hr2
        · simp only [pure_ok_iff'] at hr2; exact hr2.2.symm
        all_goals
          simp only [readReg, PreSail.readReg, get, MonadState.get, getThe,
                     MonadStateOf.get, EStateM.run, EStateM.get, Bind.bind,
                     EStateM.bind, Pure.pure] at hr2
          cases hget : s1.regs.get? _ with
          | none => rw [hget] at hr2; cases hr2
          | some _ => rw [hget] at hr2; cases hr2; rfl
    subst s1a
    rw [esm_bind_ok' hr2] at hrun
    rw [esm_bind_ok' hnoC] at hrun
    simp only [pure_bind] at hrun
    cases hls : (legalizeStoredPermissions (clearTagIf raw (Functions.not false)) auth_val).run s1 with
    | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hls hrun; rw [hls] at hrun; cases hrun
    | ok rs2_cap s1b =>
      have ht0 : (clearTagIf raw (Functions.not false)).tag = false := by simp [clearTagIf, Functions.not]
      have ⟨htag, hs1b⟩ := legalizeStoredPermissions_preserves_tag_false _ _ _ _ _ ht0 hls
      subst s1b
      rw [esm_bind_ok' hls] at hrun
      simp only [htag, Bool.false_eq_true, ↓reduceIte] at hrun
      cases htr : (translateAddr vaddr (AccessType.Write ext_access_type.Data)).run s1 with
      | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at htr hrun; rw [htr] at hrun; cases hrun
      | ok tr s2 =>
        rw [esm_bind_ok' htr] at hrun
        cases tr with
        | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
        | Ok res_tr =>
          rcases res_tr with ⟨addr, pbmt, ptw⟩
          dsimp only at hrun
          cases hea : mem_write_ea_cap addr (false && false) false false with
          | Err _ => simp only [hea, pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
          | Ok _ =>
            simp only [hea] at hrun
            cases hmw : (mem_write_cap addr pbmt rs2_cap (false && false) false false).run s2 with
            | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hmw hrun; rw [hmw] at hrun; cases hrun
            | ok mw s3 =>
              rw [esm_bind_ok' hmw] at hrun
              cases mw with
              | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
              | Ok b =>
                cases b with
                | false =>
                  unfold internal_error at hrun
                  simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
                        throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
                | true =>
                  simp only [pure_ok_iff'] at hrun
                  have hs3 : s3 = s' := hrun.2
                  rw [hs3] at hmw
                  exact ⟨rs2_cap, addr, pbmt, ptw, s2, htag, rfl, hmw⟩

/-- **End-to-End `LoadResCap` (`LR.Y`)**: when `LR.Y` retires with `¬canC auth_val`, `¬canLG auth_val`,
    or `¬canLM auth_val`, `rd` satisfies the exact same `tag = false`, `g = 0#1 ∧ ¬canLG`, and
    `¬canW ∧ ¬canLM ∧ ¬canSL` guarantees as `LY`! -/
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
  rw [esm_bind_ok' hga] at hrun
  cases hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 with
  | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hse hrun; rw [hse] at hrun; cases hrun
  | ok err s2 =>
    rw [esm_bind_ok' hse] at hrun
    cases err with
    | some r =>
      simp only [pure_ok_iff'] at hrun
      exact False.elim (cap_mem_standard_errors_ne_retire auth_val vaddr CapAccessType.Cap_Read s1 s2 r hse hrun.1)
    | none =>
      dsimp only at hrun
      simp only [bind_assoc] at hrun
      cases hc1 : (canC auth_val).run s2 with
      | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hc1 hrun; rw [hc1] at hrun; cases hrun
      | ok bC s2a =>
        have hs2a := (canC_state_indep auth_val (s2 := s2) hc1).1; subst s2a
        rw [esm_bind_ok' hc1] at hrun
        have htyp_if : (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM ext_access_type)).run s2 =
            EStateM.Result.ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 := by
          cases bC <;> rfl
        rw [esm_bind_ok' htyp_if] at hrun
        simp only [pure_bind] at hrun
        cases htr : (translateAddr vaddr _).run s2 with
        | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at htr hrun; rw [htr] at hrun; cases hrun
        | ok tr s3 =>
          rw [esm_bind_ok' htr] at hrun
          cases tr with
          | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
          | Ok res_tr =>
            rcases res_tr with ⟨addr, pbmt, ptw⟩
            dsimp only at hrun
            cases hmr : (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt aq (aq && rl) true).run s3 with
            | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hmr hrun; rw [hmr] at hrun; cases hrun
            | ok mr s4 =>
              rw [esm_bind_ok' hmr] at hrun
              cases mr with
              | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
              | Ok v =>
                dsimp only at hrun
                cases htrap : cap_load_should_trap ptw v.tag with
                | true => simp only [htrap, ↓reduceIte, pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
                | false =>
                  simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
                  cases hlr : (load_reservation (bits_of_physaddr addr)).run s4 with
                  | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hlr hrun; rw [hlr] at hrun; cases hrun
                  | ok _ s4r =>
                    rw [esm_bind_ok' hlr] at hrun
                    have hc2 := (canC_state_indep auth_val (s2 := s4r) hc1).2
                    have hct : ((Pure.pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
                        (do Pure.pure (Functions.not (← canC auth_val)))).run s4r =
                        EStateM.Result.ok ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC) s4r := by
                      cases hclb : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) with
                      | true => rfl
                      | false => rw [orM_pure_false, esm_bind_ok' hc2]; rfl
                    rw [esm_bind_ok' hct] at hrun
                    let cr := clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC)
                    cases hleg : (legalizeLoadedPermissions cr auth_val).run s4r with
                    | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hleg hrun; rw [hleg] at hrun; cases hrun
                    | ok res_cap s5 =>
                      rw [esm_bind_ok' hleg] at hrun
                      cases hwy : (wY_bits rd res_cap).run s5 with
                      | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hwy hrun; rw [hwy] at hrun; cases hrun
                      | ok _ s6 =>
                        rw [esm_bind_ok' hwy] at hrun
                        simp only [pure_ok_iff'] at hrun
                        have hs6 : s6 = s' := hrun.2
                        subst s6
                        intro out s'' hr
                        rcases wY_bits_read_eq rd res_cap hwy hr with rfl | rfl
                        · exact ⟨(fun _ => rfl), (fun _ => ⟨(fun h => by cases h), (fun h _ => by cases h)⟩), (fun _ h => by cases h)⟩
                        · refine ⟨fun hnoC => ?_, fun hnoLG => ?_, fun hnoLM ht hns => ?_⟩
                          · have hc' := (canC_state_indep auth_val (s2 := s2) hnoC).2
                            rw [hc1] at hc'; cases hc'
                            have hcr : cr.tag = false := by simp [cr, clearTagIf, Functions.not]
                            exact (legalizeLoadedPermissions_preserves_tag_false cr auth_val s4r out s5 hcr hleg).2.1
                          · have hnoLG' := (canLG_state_indep auth_val (s2 := s4r) hnoLG).2
                            have ⟨_, hteq, hseq, hgz, hclg⟩ :=
                              legalizeLoadedPermissions_without_LG cr auth_val s4r out s5 hnoLG' hleg
                            exact ⟨fun ht => hgz (hteq.symm.trans ht),
                                   fun ht hns => hclg (hteq.symm.trans ht) (hseq.symm.trans hns)⟩
                          · have hnoLM' := (canLM_state_indep auth_val (s2 := s4r) hnoLM).2
                            have ⟨_, hteq, hseq, hclm⟩ :=
                              legalizeLoadedPermissions_without_LM cr auth_val s4r out s5 hnoLM' hleg
                            exact hclm (hteq.symm.trans ht) (hseq.symm.trans hns)

/-- **End-to-End `AMOSwapCap` (`AMOSWAP.Y`)**:
    When `AMOSWAP.Y` retires:
    - `¬canC auth_val` → loaded capability in `rd` has `tag = false` (and `store_cap_prep_spec`
      guarantees the stored capability ALSO has `tag = false`);
    - `¬canLG auth_val` → loaded capability in `rd` has `g = 0#1` (if tagged) and `canLG = false` (if unsealed);
    - `¬canLM auth_val` → loaded capability in `rd` has `canW = false ∧ canLM = false ∧ canSL = false` (if unsealed). -/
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
  rw [esm_bind_ok' hga] at hrun
  cases hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_ReadWrite).run s1 with
  | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hse hrun; rw [hse] at hrun; cases hrun
  | ok err s2 =>
    rw [esm_bind_ok' hse] at hrun
    cases err with
    | some r =>
      simp only [pure_ok_iff'] at hrun
      exact False.elim (cap_mem_standard_errors_ne_retire auth_val vaddr CapAccessType.Cap_ReadWrite s1 s2 r hse hrun.1)
    | none =>
      dsimp only at hrun
      cases hr2 : (rY_bits rs2).run s2 with
      | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hr2 hrun; rw [hr2] at hrun; cases hrun
      | ok raw2 s2a =>
        rw [esm_bind_ok' hr2] at hrun
        cases hc1 : (canC auth_val).run s2a with
        | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hc1 hrun; rw [hc1] at hrun; cases hrun
        | ok bC s2b =>
          rw [esm_bind_ok' hc1] at hrun
          simp only [pure_bind] at hrun
          cases hls : (legalizeStoredPermissions (clearTagIf raw2 (Functions.not bC)) auth_val).run s2b with
          | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hls hrun; rw [hls] at hrun; cases hrun
          | ok rs2_cap s2c =>
            rw [esm_bind_ok' hls] at hrun
            simp only [bind_assoc] at hrun
            cases hc2 : (canC auth_val).run s2c with
            | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hc2 hrun; rw [hc2] at hrun; cases hrun
            | ok bC2 s2d =>
              rw [esm_bind_ok' hc2] at hrun
              have htyp_if : (if bC2 = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM ext_access_type)).run s2d =
                  EStateM.Result.ok (if bC2 then ext_access_type.Tagged else ext_access_type.Data) s2d := by
                cases bC2 <;> rfl
              rw [esm_bind_ok' htyp_if] at hrun
              cases htr : (translateAddr vaddr _).run s2d with
              | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at htr hrun; rw [htr] at hrun; cases hrun
              | ok tr s3 =>
                rw [esm_bind_ok' htr] at hrun
                cases tr with
                | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
                | Ok res_tr =>
                  rcases res_tr with ⟨addr, pbmt, ptw⟩
                  dsimp only at hrun
                  cases hea : mem_write_ea_cap addr (aq && rl) rl false with
                  | Err _ => simp only [hea, pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
                  | Ok _ =>
                    simp only [hea] at hrun
                    cases hmr : (mem_read_cap _ addr pbmt aq (aq && rl) false).run s3 with
                    | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hmr hrun; rw [hmr] at hrun; cases hrun
                    | ok mr s4 =>
                      rw [esm_bind_ok' hmr] at hrun
                      cases mr with
                      | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
                      | Ok v =>
                        dsimp only at hrun
                        cases htrap : cap_load_should_trap ptw v.tag with
                        | true => simp only [htrap, ↓reduceIte, pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
                        | false =>
                          simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
                          cases hmw : (mem_write_cap addr pbmt rs2_cap (aq && rl) rl false).run s4 with
                          | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hmw hrun; rw [hmw] at hrun; cases hrun
                          | ok mw s5 =>
                            rw [esm_bind_ok' hmw] at hrun
                            cases mw with
                            | Err _ => simp only [pure_ok_iff'] at hrun; unfold RETIRE_SUCCESS at hrun; cases hrun.1
                            | Ok _ =>
                              dsimp only at hrun
                              have hc3 := (canC_state_indep auth_val (s2 := s5) hc1).2
                              have hct : ((Pure.pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
                                  (do Pure.pure (Functions.not (← canC auth_val)))).run s5 =
                                  EStateM.Result.ok ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC) s5 := by
                                cases hclb : (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) with
                                | true => rfl
                                | false => rw [orM_pure_false, esm_bind_ok' hc3]; rfl
                              rw [esm_bind_ok' hct] at hrun
                              let cr := clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC)
                              cases hleg : (legalizeLoadedPermissions cr auth_val).run s5 with
                              | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hleg hrun; rw [hleg] at hrun; cases hrun
                              | ok res_cap s6 =>
                                rw [esm_bind_ok' hleg] at hrun
                                cases hwy : (wY_bits rd res_cap).run s6 with
                                | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hwy hrun; rw [hwy] at hrun; cases hrun
                                | ok _ s7 =>
                                  rw [esm_bind_ok' hwy] at hrun
                                  simp only [pure_ok_iff'] at hrun
                                  have hs7 : s7 = s' := hrun.2
                                  subst s7
                                  intro out s'' hr
                                  rcases wY_bits_read_eq rd res_cap hwy hr with rfl | rfl
                                  · exact ⟨(fun _ => rfl), (fun _ => ⟨(fun h => by cases h), (fun h _ => by cases h)⟩), (fun _ h => by cases h)⟩
                                  · refine ⟨fun hnoC => ?_, fun hnoLG => ?_, fun hnoLM ht hns => ?_⟩
                                    · have hc' := (canC_state_indep auth_val (s2 := s2a) hnoC).2
                                      rw [hc1] at hc'; cases hc'
                                      have hcr : cr.tag = false := by simp [cr, clearTagIf, Functions.not]
                                      exact (legalizeLoadedPermissions_preserves_tag_false cr auth_val s5 out s6 hcr hleg).2.1
                                    · have hnoLG' := (canLG_state_indep auth_val (s2 := s5) hnoLG).2
                                      have ⟨_, hteq, hseq, hgz, hclg⟩ :=
                                        legalizeLoadedPermissions_without_LG cr auth_val s5 out s6 hnoLG' hleg
                                      exact ⟨fun ht => hgz (hteq.symm.trans ht),
                                             fun ht hns => hclg (hteq.symm.trans ht) (hseq.symm.trans hns)⟩
                                    · have hnoLM' := (canLM_state_indep auth_val (s2 := s5) hnoLM).2
                                      have ⟨_, hteq, hseq, hclm⟩ :=
                                        legalizeLoadedPermissions_without_LM cr auth_val s5 out s6 hnoLM' hleg
                                      exact hclm (hteq.symm.trans ht) (hseq.symm.trans hns)

/-! ### 4. Complete CHERI PTE `Y` / `YW` / `YR` / `YRG` / `YD` Proofs & Svade Bug Witness -/

/-- **PTE Validity (`ext_pte_is_invalid`)**:
    1. On Sv32 (`pte_ext = none`), CHERI adds no invalid PTE conditions;
    2. On RV64 non-leaf PTEs (`pte_is_ptr pte_flags = true`), any nonzero `rvy` field is invalid;
    3. When `mstatus.YRGE = 0`, any nonzero reserved bit in `rvy[2..0]` is invalid. -/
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
    have hneq : (_get_PTE_Ext_rvy ext != zeros (n := 4)) = true := by
      simp [zeros, bne_iff_ne, hne]
    simp only [hneq, hptr, Bool.and_self]
    exact orM_pure_true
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

/-- Helper: `pte_rwxu_permission_ok` never mutates machine state. -/
private theorem pte_rwxu_permission_ok_preservesState
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8)
    {s s' : State} {b : Bool}
    (h : (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s = EStateM.Result.ok b s') :
    s' = s := by
  unfold pte_rwxu_permission_ok at h
  cases ac with
  | Cache c =>
    cases c <;> cases priv <;>
      first
      | (simp only [pure_ok_iff'] at h; exact h.2.symm)
      | (unfold internal_error at h; simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert,
          PreSail.sail_assert, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h)
  | _ =>
    cases priv <;>
      first
      | (simp only [pure_ok_iff'] at h; exact h.2.symm)
      | (unfold internal_error at h; simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert,
          PreSail.sail_assert, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h)

/-- Helper: `some CheriPage_St == none` is `false`. -/
private theorem some_cheri_st_beq_none :
    ((some CheriPageAccess.CheriPage_St : Option CheriPageAccess) == none) = false := rfl

/-- **Non-Svyrg (`mstatus.YRGE = 0`) Complete PTE `Y`-Bit Specification**:
    For ANY non-Machine privilege (`User` or `Supervisor`), ANY access type `ac`, and ANY PTE:
    1. When `pte.Y = 0`:
       - `isTaggedRead ac = true` → `cap_load_behaviour = CapLoadClear`
       - `isTaggedRead ac = false` → `cap_load_behaviour = CapLoadOk`
       - `pte_u_ok ∧ isTaggedWrite ac` → `ok = false ∧ cheri_page_fault = some CheriPage_St`
       - `¬(pte_u_ok ∧ isTaggedWrite ac)` → `cheri_page_fault = none`
    2. When `pte.Y = 1`:
       - `cap_load_behaviour = CapLoadOk ∧ cheri_page_fault = none`. -/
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
  cases hrwx : (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s with
  | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hrwx hrun; rw [hrwx] at hrun; cases hrun
  | ok rwx s1 =>
    have hs1 := pte_rwxu_permission_ok_preservesState ac priv mxr do_sum pte hrwx; subst s1
    rw [esm_bind_ok' hrwx] at hrun
    simp only [pure_bind] at hrun
    cases priv with
    | Machine =>
      unfold internal_error at hrun
      simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
            throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
    | User =>
      simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                 EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                 hms, hyrge0, beq_self_eq_true, ↓reduceIte] at hrun
      dsimp only
      constructor
      · intro hy0
        simp only [hy0, beq_self_eq_true, ↓reduceIte, EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨⟨hok, hptw⟩, _⟩
        rw [← hptw]
        refine ⟨by cases isTaggedRead ac <;> rfl, by cases ((_get_PTE_Flags_U pte == 1#1) && isTaggedWrite ac) <;> rfl, ?_⟩
        intro hst
        rw [← hok]; simp only [hst, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]
      · intro hy1
        simp only [hy1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
                   EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨⟨_, hptw⟩, _⟩; rw [← hptw]; exact ⟨rfl, rfl⟩
    | Supervisor =>
      cases ac <;> (
        simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                   EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                   hms, hyrge0, beq_self_eq_true, ↓reduceIte] at hrun
        dsimp only
        constructor
        · intro hy0
          simp only [hy0, beq_self_eq_true, ↓reduceIte, EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨⟨hok, hptw⟩, _⟩
          rw [← hptw]
          refine ⟨by cases isTaggedRead _ <;> rfl, by cases (_ && isTaggedWrite _) <;> rfl, ?_⟩
          intro hst
          rw [← hok]; simp only [hst, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]
        · intro hy1
          simp only [hy1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
                     EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨⟨_, hptw⟩, _⟩; rw [← hptw]; exact ⟨rfl, rfl⟩)

/-- **Svyrg (`mstatus.YRGE = 1`) Complete PTE `YW`/`YR`/`YRG` Specification**:
    For ANY non-Machine privilege (`User` or `Supervisor`), ANY access type `ac`, and ANY PTE:
    1. **Write side (`YW`)**:
       - `pte_u_ok ∧ isTaggedWrite ac ∧ YW = 0` → `ok = false ∧ cheri_page_fault = some CheriPage_St`
         (including when `pte.W = 0` — Step 7 takes priority over Step 9!)
       - Otherwise (`¬pte_u_ok ∨ ¬isTaggedWrite ac ∨ YW = 1`) → `cheri_page_fault = none`
         (so Step 6 `pte.U` takes priority over Step 7 for BOTH User and Supervisor!)
    2. **Read side (`YR`, `YRG` vs `xYRG = if pte.U = 1 then mstatus.UYRG else mstatus.SYRG`)**:
       - `isTaggedRead ac = false` → `cap_load_behaviour = CapLoadOk`
       - `isTaggedRead ac = true ∧ (YR, YRG) = (0, 0)` → `CapLoadClear`
       - `isTaggedRead ac = true ∧ (YR, YRG) = (0, 1)` → `CapLoadOk`
       - `isTaggedRead ac = true ∧ YR = 1 ∧ YRG = xYRG` → `CapLoadOk`
       - `isTaggedRead ac = true ∧ YR = 1 ∧ YRG ≠ xYRG` → `CapLoadTrap`. -/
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
  cases hrwx : (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s with
  | error _ _ => simp only [Bind.bind, EStateM.run, EStateM.bind] at hrwx hrun; rw [hrwx] at hrun; cases hrun
  | ok rwx s1 =>
    have hs1 := pte_rwxu_permission_ok_preservesState ac priv mxr do_sum pte hrwx; subst s1
    rw [esm_bind_ok' hrwx] at hrun
    simp only [pure_bind] at hrun
    have hpriv : priv = Privilege.User ∨ priv = Privilege.Supervisor := by
      cases priv with
      | Machine =>
        unfold internal_error at hrun
        simp [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
              throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
      | User => exact Or.inl rfl
      | Supervisor => exact Or.inr rfl
    cases htr : isTaggedRead ac with
    | false =>
      simp only [htr] at hrun ⊢
      rcases hpriv with rfl | rfl
      rotate_left
      rcases ac with _ | _ | _ | ⟨⟩ | _
      all_goals
        simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                   EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                   hms, hyrge1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
                   EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun ⊢
        rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
        refine ⟨by cases (_ && isTaggedWrite _) <;> cases (_get_PTE_RVY_SVYRG_YW _ == 0#1) <;> rfl,
                (fun h => by
                  simp only [Bool.and_eq_true] at h
                  rw [← hok]; simp only [h.1, h.2, Bool.and_self, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]),
                (fun _ => rfl), (fun h => by cases h), (fun h => by cases h),
                (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [htr] at hrun ⊢
      rcases hpriv with rfl | rfl
      rotate_left
      rcases ac with _ | _ | _ | ⟨⟩ | _
      all_goals
        simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                   EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                   hms, hyrge1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        generalize hyr_eq : _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = yr_v at hrun ⊢
        generalize hyrg_eq : _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = yrg_v at hrun ⊢
        have hyr_bits : yr_v = 0#1 ∨ yr_v = 1#1 := by bv_decide
        have hyrg_bits : yrg_v = 0#1 ∨ yrg_v = 1#1 := by bv_decide
        rcases hyr_bits with rfl | rfl <;> rcases hyrg_bits with rfl | rfl
        · simp only [EStateM.pure, EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
          exact ⟨by cases (_ && isTaggedWrite _) <;> cases (_get_PTE_RVY_SVYRG_YW _ == 0#1) <;> rfl,
                 (fun h => by
                   simp only [Bool.and_eq_true] at h
                   rw [← hok]; simp only [h.1, h.2, Bool.and_self, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]),
                 (fun h => by cases h), (fun _ _ _ => rfl), (fun _ _ h => by cases h),
                 (fun _ h => by cases h), (fun _ h => by cases h)⟩
        · simp only [EStateM.pure, EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
          exact ⟨by cases (_ && isTaggedWrite _) <;> cases (_get_PTE_RVY_SVYRG_YW _ == 0#1) <;> rfl,
                 (fun h => by
                   simp only [Bool.and_eq_true] at h
                   rw [← hok]; simp only [h.1, h.2, Bool.and_self, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]),
                 (fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ => rfl),
                 (fun _ h => by cases h), (fun _ h => by cases h)⟩
        · cases hu : (_get_PTE_Flags_U pte == 1#1) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsy : _get_Mstatus_SYRG ms = 0#1 ∨ _get_Mstatus_SYRG ms = 1#1 := by bv_decide
            rcases hsy with hsy | hsy <;> (
              simp [hu, hsy, EStateM.bind, EStateM.get, EStateM.pure, hms] at hrun
              rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
              refine ⟨by split <;> simp_all,
                      (fun h => by rw [← hok]; simp_all),
                      (fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
                      (fun _ _ heq => by first | rfl | (rw [hsy] at heq; exact absurd heq (by decide))),
                      (fun _ _ hneq => by first | rfl | (rw [hsy] at hneq; exact absurd rfl hneq))⟩)
          | true =>
            simp only [↓reduceIte]
            have huy : _get_Mstatus_UYRG ms = 0#1 ∨ _get_Mstatus_UYRG ms = 1#1 := by bv_decide
            rcases huy with huy | huy <;> (
              simp [hu, huy, EStateM.bind, EStateM.get, EStateM.pure, hms] at hrun
              rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
              refine ⟨by split <;> simp_all,
                      (fun h => by rw [← hok]; simp_all),
                      (fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
                      (fun _ _ heq => by first | rfl | (rw [huy] at heq; exact absurd heq (by decide))),
                      (fun _ _ hneq => by first | rfl | (rw [huy] at hneq; exact absurd rfl hneq))⟩)
        · cases hu : (_get_PTE_Flags_U pte == 1#1) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsy : _get_Mstatus_SYRG ms = 0#1 ∨ _get_Mstatus_SYRG ms = 1#1 := by bv_decide
            rcases hsy with hsy | hsy <;> (
              simp [hu, hsy, EStateM.bind, EStateM.get, EStateM.pure, hms] at hrun
              rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
              refine ⟨by split <;> simp_all,
                      (fun h => by rw [← hok]; simp_all),
                      (fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
                      (fun _ _ heq => by first | rfl | (rw [hsy] at heq; exact absurd heq (by decide))),
                      (fun _ _ hneq => by first | rfl | (rw [hsy] at hneq; exact absurd rfl hneq))⟩)
          | true =>
            simp only [↓reduceIte]
            have huy : _get_Mstatus_UYRG ms = 0#1 ∨ _get_Mstatus_UYRG ms = 1#1 := by bv_decide
            rcases huy with huy | huy <;> (
              simp [hu, huy, EStateM.bind, EStateM.get, EStateM.pure, hms] at hrun
              rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
              refine ⟨by split <;> simp_all,
                      (fun h => by rw [← hok]; simp_all),
                      (fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
                      (fun _ _ heq => by first | rfl | (rw [huy] at heq; exact absurd heq (by decide))),
                      (fun _ _ hneq => by first | rfl | (rw [huy] at hneq; exact absurd rfl hneq))⟩)

/-- **Capability Dirty Tracking (`updated_cheri_pte_bits`)**:
    On a 64-bit PTE, `updated_cheri_pte_bits` returns `some pte'` (setting `YD = 1#1`)
    iff `isTaggedWrite ac ∧ mstatus.YRGE = 1#1 ∧ YD = 0#1`. Otherwise it returns `none`. -/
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
  dsimp only
  constructor
  · intro htw hyrge hyd0
    unfold updated_cheri_pte_bits ext_bits_of_PTE
    simp only [beq_self_eq_true, ↓reduceIte, htw]
    have hcond : ((Pure.pure true : SailM Bool) <&&>
        (do Pure.pure (((_get_Mstatus_YRGE (← readReg Register.mstatus)) == 1#1) &&
          ((_get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))) == 0#1)))).run s =
        EStateM.Result.ok true s := by
      rw [andM_pure_true]
      simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                 EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                 hms, hyrge, hyd0, beq_self_eq_true, Bool.and_self]
    rw [esm_bind_ok' hcond]
    simp only [↓reduceIte, sail_assert, PreSail.sail_assert, pure_bind, pure_ok_iff', and_true]
    refine ⟨_, rfl, ?_⟩
    unfold _get_PTE_RVY_SVYRG_YD Mk_PTE_RVY_SVYRG _get_PTE_Ext_rvy Mk_PTE_Ext
      _update_PTE_Ext_rvy _update_PTE_RVY_SVYRG_YD
      Sail.BitVec.extractLsb Sail.BitVec.updateSubrange BitVec.updateSubrange'
    bv_decide
  · intro hnone
    unfold updated_cheri_pte_bits ext_bits_of_PTE
    simp only [beq_self_eq_true, ↓reduceIte]
    rcases hnone with hntw | hyrge0 | hyd1
    · simp only [hntw]
      rw [esm_bind_ok' (andM_pure_false (s := s))]
      rfl
    · cases htw : isTaggedWrite ac with
      | false =>
        rw [esm_bind_ok' (andM_pure_false (s := s))]
        rfl
      | true =>
        have hcond : ((Pure.pure true : SailM Bool) <&&>
            (do Pure.pure (((_get_Mstatus_YRGE (← readReg Register.mstatus)) == 1#1) &&
              ((_get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))) == 0#1)))).run s =
            EStateM.Result.ok false s := by
          rw [andM_pure_true]
          simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                     EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                     hms, hyrge0, show (0#1 == 1#1) = false by decide, Bool.false_and]
        rw [esm_bind_ok' hcond]; rfl
    · cases htw : isTaggedWrite ac with
      | false =>
        rw [esm_bind_ok' (andM_pure_false (s := s))]
        rfl
      | true =>
        have hcond : ((Pure.pure true : SailM Bool) <&&>
            (do Pure.pure (((_get_Mstatus_YRGE (← readReg Register.mstatus)) == 1#1) &&
              ((_get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))) == 0#1)))).run s =
            EStateM.Result.ok false s := by
          rw [andM_pure_true]
          simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
                     EStateM.run, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
                     hms, hyd1, show (1#1 == 0#1) = false by decide, Bool.and_false]
        rw [esm_bind_ok' hcond]; rfl

/-- **`translationException` Priority & Mapping**:
    1. `PTW_Access` ALWAYS produces a standard Access Fault (never a CHERI page fault);
    2. `PTW_No_Permission` / `PTW_PTE_Update` with `cheri_page_fault = some e` produces
       `E_Extension (EXC_CHERI (CapCheckType_Pte e))`;
    3. `PTW_No_Permission` / `PTW_PTE_Update` with `cheri_page_fault = none` produces
       the standard RISC-V page fault (`E_SAMO_Page_Fault` for writes/AMOs, `E_Load_Page_Fault` for reads). -/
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
  refine ⟨fun t1 t2 => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro e hsome t1 t2
    unfold translationException; simp [hsome]
  · intro hnone t1 t2
    unfold translationException; simp [hnone]

/-- **`cap_load_should_trap` Specification**:
    - Never traps when `cap_load_behaviour ≠ CapLoadTrap` (`CapLoadOk` or `CapLoadClear`);
    - Always traps when `cap_load_behaviour = CapLoadTrap` and the loaded capability is tagged. -/
theorem cap_load_should_trap_spec (ptw : ext_ptw) :
    (ptw.cap_load_behaviour ≠ CapLoadBehaviour.CapLoadTrap →
      ∀ tag, cap_load_should_trap ptw tag = false) ∧
    (cap_load_should_trap ptw true = true ↔ ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadTrap) := by
  unfold cap_load_should_trap
  cases h : ptw.cap_load_behaviour with
  | CapLoadOk => exact ⟨(fun _ tag => by cases tag <;> decide), ⟨(fun h1 => by cases h1), (fun h1 => by cases h1)⟩⟩
  | CapLoadTrap => exact ⟨(fun hne => absurd rfl hne), ⟨(fun _ => rfl), (fun _ => by decide)⟩⟩
  | CapLoadClear => exact ⟨(fun _ tag => by cases tag <;> decide), ⟨(fun h1 => by cases h1), (fun h1 => by cases h1)⟩⟩

/-- **GENUINE SPEC BUG WITNESS IN `model/cheri/cheri_vmem_pte_ext.sail`!**
    In Svade mode (`Functions.plat_enable_dirty_update = false`, default in `LeanRV64D`),
    consider a writable user page with `YRGE = 1`, `pte.U = 1, R = 1, W = 1, A = 1, D = 0`,
    `pte.YW = 1`, and **`pte.YD = 0`**, accessed by a tagged capability store (`Write Tagged`).

    **What the RISC-V CHERI `Svyrg` spec requires** (`cheri-pte-ext.adoc`, Virtual Address
    Translation Process Step 10 + Note):
      Under Svade, if the access is a tagged capability store and `pte.yd = 0`, translation
      MUST raise **`CheriPage_St` (cause 36)**, taking priority over `pte.a = 0` / `pte.d = 0`
      so the OS handles dirty + capability-dirty tracking in a single trap!

    **What `cheri_vmem_pte_ext.sail` actually does**:
      `pte_permission_ok` rejects `pte.D = 0` inside `non_cheri_page_ok` while leaving
      `cheri_page_fault = none` (deferring `YD` to `update_pte`), so `pt_walk` /
      `translate_TLB_hit` immediately returns `Err (PTW_No_Permission (), ext_ptw)`
      WITHOUT calling `update_pte` — making `cheri_vmem_pte_ext.sail:108` dead code under
      Svade — and `translationException` raises **`E_SAMO_Page_Fault` (cause 15)** instead of
      `CheriPage_St` (cause 36)! -/
theorem bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st
    (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1) :
    -- V=1, R=1, W=1, X=0, U=1, G=0, A=1, D=0  (0b0101_0111 = 0x57)
    let pte_flags : BitVec 8 := 0x57#8
    -- rvy = { YD=0, YW=1, YRG=0, YR=0 } = 0b0100 -> PTE_Ext = rvy << 1 = 0b00_0000_1000 = 0x008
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
