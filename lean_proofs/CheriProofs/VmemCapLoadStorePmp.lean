/-
  CheriProofs.VmemCapLoadStorePmp
  ===============================
  End-to-end virtual memory translation, capability load/LR/AMO `CapLoadClear` /
  `CapLoadTrap`, PMP, and PMA / `ext_pma_check` enforcement proofs:

  1. **End-to-end `translateAddr` (Sv39/Sv48/Sv57, TLB hit & miss) → `ext_ptw`**:
     - `update_pte_preserves_cap_load_behaviour` (works for both Svade & Svadu).
     - `pt_walk_ok_from_pte_permission_ok` (induction on page-table walk `level`).
     - `translateAddr_ok_ptw_spec`: for non-Bare modes (`Sv39`, `Sv48`, `Sv57`),
       any successful `translateAddr` originates from a leaf 64-bit PTE whose
       `pte_permission_ok` returned `(true, ptw)`.
     - `translateAddr_ok_YRGE0_cor` & `translateAddr_ok_YRGE1_cor`: direct
       corollaries connecting `Y`/`YW`/`YR`/`YRG` to `CapLoadClear`,
       `CapLoadTrap`, and tagged-write rejection.

  2. **Capability load / LR / AMO `CapLoadClear` and `CapLoadTrap` enforcement**:
     - `execute_LoadResCap_CapLoadClear_no_tag` &
       `execute_AMOSwapCap_CapLoadClear_no_tag` (complementing
       `CapLoadStorePermissions.execute_LoadCapImm_CapLoadClear_no_tag`).
     - `execute_LoadCapImm_CapLoadTrap_rejects_tagged` &
       `execute_LoadResCap_CapLoadTrap_rejects_tagged` (complementing
       `CapLoadStorePermissions.execute_AMOSwapCap_trap_before_write`).

  3. **PMP & PMA / `ext_pma_check` enforcement**:
     - `ext_pma_check_spec`: exact iff characterization (tagged write to
       non-taggable PMA with `taggableAccessFaults = true`).
     - `pmpCheck_no_match_denies_non_machine`: if no PMP entry matches and
       `priv ≠ .Machine`, `pmpCheck` returns `some (accessToFault acc)`.
     - `pmpCheck_first_match_sound`: complete first-match characterization
       of the 64-entry `pmpCheck` loop (partial match always denies; full
       match permits iff `pmpCheckRWX || (priv == Machine && !pmpLocked)`).
     - `pmaCheck_rejects_untaggable_or_unmapped` &
       `phys_access_check_propagates_fault` (through `checked_mem_read`,
       `checked_mem_write`, `mem_read_cap`, and `mem_write_cap`).
-/

import CheriProofs.VmemAndPte

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege AccessType CapLoadBehaviour CapCheckType CheriPageAccess
open ExceptionType ExecutionResult pmpAddrMatch

/-! ### 0. Generic `SailME` Decomposition Helpers -/

private theorem sailME_lift_ok_elim {ε α : Type} {m : SailM α} {s s' : State}
    {r : Except (Sail.Error exception ⊕ ε) α}
    (h : (ExceptT.run (liftM m : SailME ε α)).run s = .ok r s') :
    ∃ a, r = .ok a ∧ m.run s = .ok a s' := by
  sail_step h => a, s1, h1
  obtain ⟨hr, hs'⟩ := pure_ok_iff.mp h
  subst s1
  exact ⟨a, hr.symm, h1⟩

private theorem sailME_throw_ok_elim {ε α : Type} {e : ε} {s s' : State}
    {r : Except (Sail.Error exception ⊕ ε) α}
    (h : (ExceptT.run (SailME.throw e : SailME ε α)).run s = .ok r s') :
    r = .error (.inr e) ∧ s' = s := by
  simp only [SailME.throw, PreSail.PreSailME.throw, ExceptT.run, EStateM.run] at h
  injection h with hr hs
  exact ⟨hr.symm, hs.symm⟩

private theorem sailME_bind_ok_elim {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    {s s' : State} {r : Except (Sail.Error exception ⊕ ε) β}
    (h : (ExceptT.run (m >>= f)).run s = .ok r s') :
    (∃ e, r = .error e ∧ (ExceptT.run m).run s = .ok (.error e) s') ∨
    (∃ a s1, (ExceptT.run m).run s = .ok (.ok a) s1 ∧ (ExceptT.run (f a)).run s1 = .ok r s') := by
  sail_step h => res, s1, h1
  cases res with
  | error e =>
    obtain ⟨hr, hs'⟩ := pure_ok_iff.mp h
    subst s1
    exact Or.inl ⟨e, hr.symm, h1⟩
  | ok a =>
    exact Or.inr ⟨a, s1, h1, h⟩

private theorem sailME_run_ok_elim {α : Type} {body : SailME α α} {s s' : State} {a : α}
    (h : (SailME.run body).run s = .ok a s') :
    (ExceptT.run body).run s = .ok (.ok a) s' ∨
    (ExceptT.run body).run s = .ok (.error (.inr a)) s' := by
  unfold SailME.run PreSail.PreSailME.run at h
  sail_step h => ex, s1, hex
  cases ex with
  | ok v =>
    obtain ⟨hv, hs1⟩ := pure_ok_iff.mp h; cases hv; subst s1
    exact Or.inl hex
  | error err =>
    cases err with
    | inl _ => simp only [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at h; cases h
    | inr v =>
      obtain ⟨hv, hs1⟩ := pure_ok_iff.mp h; cases hv; subst s1
      exact Or.inr hex

private theorem sailME_pure_ok_elim {ε α : Type} {a : α} {s s' : State}
    {r : Except (Sail.Error exception ⊕ ε) α}
    (h : (ExceptT.run (pure a : SailME ε α)).run s = .ok r s') :
    r = .ok a ∧ s' = s := by
  change EStateM.Result.ok (Except.ok a) s = EStateM.Result.ok r s' at h
  injection h with hr hs
  exact ⟨hr.symm, hs.symm⟩

private theorem sailME_run_ok_elim' {α : Type} {body : SailME α α} {s s' : State} {a : α}
    (h : (SailME.run body).run s = .ok a s') :
    ∃ r, (r = .ok a ∨ r = .error (.inr a)) ∧ (ExceptT.run body).run s = .ok r s' := by
  rcases sailME_run_ok_elim h with h1 | h2
  · exact ⟨.ok a, Or.inl rfl, h1⟩
  · exact ⟨.error (.inr a), Or.inr rfl, h2⟩

private theorem sailME_if_throw_pure_elim {ε : Type} {c : Bool} {e : ε} {s s' : State}
    {r : Except (Sail.Error exception ⊕ ε) Unit}
    (h : (ExceptT.run (if c = true then SailME.throw e else pure () : SailME ε Unit)).run s = .ok r s') :
    (r = .error (.inr e) ∨ r = .ok ()) ∧ s' = s := by
  cases c with
  | true =>
    simp only [↓reduceIte] at h
    exact ⟨Or.inl (sailME_throw_ok_elim h).1, (sailME_throw_ok_elim h).2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨Or.inr (sailME_pure_ok_elim h).1, (sailME_pure_ok_elim h).2⟩

private theorem ext_bits_of_PTE_64 (pte : BitVec 64) :
    ext_bits_of_PTE pte = some (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)) := by
  unfold ext_bits_of_PTE; simp [Sail.BitVec.length]

/-! ### 1. End-to-End `translateAddr` (Sv39/Sv48/Sv57, TLB Hit & Miss) → `ext_ptw` -/

/-- For both Svade and Svadu, `update_pte` always preserves `cap_load_behaviour`,
    and whenever it returns `Ok _`, it preserves the entire `ext_ptw` unchanged. -/
theorem update_pte_preserves_cap_load_behaviour (pte_width : Nat) (pteAddr : physaddr)
    (pte : BitVec (pte_width * 8)) (ac : AccessType ext_access_type)
    (ptw : ext_ptw) (res : Result (Option (BitVec (pte_width * 8))) PTW_Error) (ptw' : ext_ptw)
    (s s' : State)
    (h : (update_pte pte_width pteAddr pte ac ptw).run s = .ok (res, ptw') s') :
    ptw'.cap_load_behaviour = ptw.cap_load_behaviour ∧
    (∀ u, res = .Ok u → ptw' = ptw) := by
  unfold update_pte at h
  rcases sailME_run_ok_elim h with hbody | hbody <;>
  · rcases sailME_bind_ok_elim hbody with ⟨err, he, hpre⟩ | ⟨⟨p_upd, fc⟩, s2, _, htail⟩
    · rcases sailME_bind_ok_elim hpre with ⟨e1, he1, hup⟩ | ⟨opt, _, _, hch⟩
      · obtain ⟨_, ha, _⟩ := sailME_lift_ok_elim hup; cases ha
      · cases opt with
        | some _ =>
          rcases sailME_bind_ok_elim hch with ⟨e2, he2, hcu⟩ | ⟨opt2, _, _, hpur⟩
          · obtain ⟨_, ha, _⟩ := sailME_lift_ok_elim hcu; cases ha
          · cases opt2 <;> cases (sailME_pure_ok_elim hpur).1
        | none =>
          rcases sailME_bind_ok_elim hch with ⟨e2, he2, hcu⟩ | ⟨opt2, _, _, hpur⟩
          · obtain ⟨_, ha, _⟩ := sailME_lift_ok_elim hcu; cases ha
          · cases opt2 with
            | some _ => cases (sailME_pure_ok_elim hpur).1
            | none =>
              obtain ⟨heq, _⟩ := sailME_throw_ok_elim hpur
              first | (cases he; done) | (cases he; cases heq; exact ⟨rfl, fun _ _ => rfl⟩)
    · cases hdu : Functions.not Functions.plat_enable_dirty_update with
      | true =>
        simp only [hdu, ↓reduceIte] at htail
        obtain ⟨heq, _⟩ := sailME_pure_ok_elim htail
        first
        | (cases heq; exact ⟨rfl, fun _ hu => by cases hu⟩)
        | cases heq
      | false =>
        simp only [hdu, Bool.false_eq_true, ↓reduceIte] at htail
        rcases sailME_bind_ok_elim htail with ⟨e3, he3, hw⟩ | ⟨wres, _, _, hpur⟩
        · obtain ⟨_, ha, _⟩ := sailME_lift_ok_elim hw; cases ha
        · cases wres with
          | Ok _ =>
            obtain ⟨heq, _⟩ := sailME_pure_ok_elim hpur
            first
            | (cases heq; exact ⟨rfl, fun _ _ => rfl⟩)
            | cases heq
          | Err _ =>
            obtain ⟨heq, _⟩ := sailME_pure_ok_elim hpur
            first
            | (cases heq; exact ⟨rfl, fun _ hu => by cases hu⟩)
            | cases heq

/-- Every successful `pt_walk` terminates at a leaf PTE whose `pte_permission_ok`
    accepted (`ok = true`), returning `ptw'` without modifying state (`s' = s`). -/
theorem pt_walk_ok_from_pte_permission_ok (sv_width : Nat)
    (vpn : BitVec (sv_width - 12)) (ac : AccessType ext_access_type) (priv : Privilege)
    (mxr do_sum : Bool)
    (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44))
    (level : Nat) (global : Bool) (ext_ptw_in : ext_ptw)
    (out : PTW_Output sv_width) (ptw' : ext_ptw) (s s' : State)
    (h : (pt_walk sv_width vpn ac priv mxr do_sum pt_base level global ext_ptw_in).run s =
      .ok (.Ok (out, ptw')) s') :
    s' = s ∧
    ∃ (pte : BitVec (8 * (2 ^ (if (sv_width == 32) = true then 2 else 3)))),
      (pte_permission_ok ac priv mxr do_sum (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0))
        (ext_bits_of_PTE pte) ext_ptw_in).run s = .ok (true, ptw') s := by
  induction level generalizing pt_base global s with
  | zero =>
    rw [pt_walk.eq_def] at h
    rcases sailME_run_ok_elim h with hbody | hbody <;>
    · rcases sailME_bind_ok_elim hbody with ⟨_, he, ha⟩ | ⟨_, s_a, h_a, h1⟩
      · obtain ⟨_, hbad, _⟩ := sailME_lift_ok_elim ha; cases hbad
      · obtain ⟨_, _, ha_ok⟩ := sailME_lift_ok_elim h_a
        have hs_a : s_a = s := (sail_assert_ok_elim ha_ok).2; rw [hs_a] at h1
        rcases sailME_bind_ok_elim h1 with ⟨_, he, hrp⟩ | ⟨rres, s_r, h_r, h2⟩
        · obtain ⟨_, hbad, _⟩ := sailME_lift_ok_elim hrp; cases hbad
        · obtain ⟨_, hr_eq, hrp_ok⟩ := sailME_lift_ok_elim h_r; cases hr_eq
          have hs_r : s_r = s := stateEq_read_pte _ _ s rres s_r hrp_ok; rw [hs_r] at h2
          cases rres with
          | Err _ => cases (sailME_pure_ok_elim h2).1
          | Ok pte =>
            rcases sailME_bind_ok_elim h2 with ⟨_, he, hinv⟩ | ⟨inv, s_i, h_i, h3⟩
            · obtain ⟨_, hbad, _⟩ := sailME_lift_ok_elim hinv; cases hbad
            · obtain ⟨_, hi_eq, hinv_ok⟩ := sailME_lift_ok_elim h_i; cases hi_eq
              have hs_i : s_i = s := stateEq_pte_is_invalid _ _ s inv s_i hinv_ok; rw [hs_i] at h3
              cases inv with
              | true => cases (sailME_pure_ok_elim h3).1
              | false =>
                cases hp : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) with
                | true =>
                  simp only [hp, ↓reduceIte] at h3
                  cases (sailME_pure_ok_elim h3).1
                | false =>
                  simp only [hp, Bool.false_eq_true, ↓reduceIte] at h3
                  rcases sailME_bind_ok_elim h3 with ⟨_, _, hmis⟩ | ⟨_, s_m, h_m, h4⟩
                  · simp only [show ((0 : Nat) >b 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hmis
                    cases (sailME_pure_ok_elim hmis).1
                  · simp only [show ((0 : Nat) >b 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at h_m
                    have hs_m : s_m = s := (sailME_pure_ok_elim h_m).2; rw [hs_m] at h4
                    rcases sailME_bind_ok_elim h4 with ⟨_, he, hpo⟩ | ⟨⟨okb, ptw_res⟩, s_p, h_p, h5⟩
                    · obtain ⟨_, hbad, _⟩ := sailME_lift_ok_elim hpo; cases hbad
                    · obtain ⟨_, hp_eq, hpo_ok⟩ := sailME_lift_ok_elim h_p; cases hp_eq
                      have hs_p : s_p = s := stateEq_pte_permission_ok _ _ _ _ _ _ _ s (okb, ptw_res) s_p hpo_ok
                      rw [hs_p] at h5 hpo_ok
                      cases okb with
                      | false => cases (sailME_pure_ok_elim h5).1
                      | true =>
                        obtain ⟨heq, hs'⟩ := sailME_pure_ok_elim h5
                        first | (cases heq; done) | (cases heq; exact ⟨hs', pte, hpo_ok⟩)
  | succ k ih =>
    rw [pt_walk.eq_def] at h
    rcases sailME_run_ok_elim h with hbody | hbody <;>
    · rcases sailME_bind_ok_elim hbody with ⟨_, he, ha⟩ | ⟨_, s_a, h_a, h1⟩
      · obtain ⟨_, hbad, _⟩ := sailME_lift_ok_elim ha; cases hbad
      · obtain ⟨_, _, ha_ok⟩ := sailME_lift_ok_elim h_a
        have hs_a : s_a = s := (sail_assert_ok_elim ha_ok).2; rw [hs_a] at h1
        rcases sailME_bind_ok_elim h1 with ⟨_, he, hrp⟩ | ⟨rres, s_r, h_r, h2⟩
        · obtain ⟨_, hbad, _⟩ := sailME_lift_ok_elim hrp; cases hbad
        · obtain ⟨_, hr_eq, hrp_ok⟩ := sailME_lift_ok_elim h_r; cases hr_eq
          have hs_r : s_r = s := stateEq_read_pte _ _ s rres s_r hrp_ok; rw [hs_r] at h2
          cases rres with
          | Err _ => cases (sailME_pure_ok_elim h2).1
          | Ok pte =>
            rcases sailME_bind_ok_elim h2 with ⟨_, he, hinv⟩ | ⟨inv, s_i, h_i, h3⟩
            · obtain ⟨_, hbad, _⟩ := sailME_lift_ok_elim hinv; cases hbad
            · obtain ⟨_, hi_eq, hinv_ok⟩ := sailME_lift_ok_elim h_i; cases hi_eq
              have hs_i : s_i = s := stateEq_pte_is_invalid _ _ s inv s_i hinv_ok; rw [hs_i] at h3
              cases inv with
              | true => cases (sailME_pure_ok_elim h3).1
              | false =>
                cases hp : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) with
                | true =>
                  simp only [hp, ↓reduceIte, show ((k + 1 : Nat) >b 0) = true from by simp] at h3
                  obtain ⟨rec_res, hrec_eq, hrec_ok⟩ := sailME_lift_ok_elim h3
                  first
                  | (cases hrec_eq; done)
                  | (cases hrec_eq
                     have hsub : (↑(k + 1) - (1 : Int)).toNat = k := by omega
                     rw [hsub] at hrec_ok
                     exact ih _ _ s hrec_ok)
                | false =>
                  simp only [hp, Bool.false_eq_true, ↓reduceIte] at h3
                  rcases sailME_bind_ok_elim h3 with ⟨e_m, he_m, hmis⟩ | ⟨_, s_m, h_m, h4⟩
                  · simp only [show ((k + 1 : Nat) >b 0) = true from by simp, ↓reduceIte] at hmis
                    rcases (sailME_if_throw_pure_elim hmis).1 with hbad | hbad
                    · injection hbad with hsum; subst e_m; cases he_m
                    · cases hbad
                  · simp only [show ((k + 1 : Nat) >b 0) = true from by simp, ↓reduceIte] at h_m
                    have hs_m : s_m = s := (sailME_if_throw_pure_elim h_m).2
                    rw [hs_m] at h4
                    rcases sailME_bind_ok_elim h4 with ⟨_, he, hpo⟩ | ⟨⟨okb, ptw_res⟩, s_p, h_p, h5⟩
                    · obtain ⟨_, hbad, _⟩ := sailME_lift_ok_elim hpo; cases hbad
                    · obtain ⟨_, hp_eq, hpo_ok⟩ := sailME_lift_ok_elim h_p; cases hp_eq
                      have hs_p : s_p = s := stateEq_pte_permission_ok _ _ _ _ _ _ _ s (okb, ptw_res) s_p hpo_ok
                      rw [hs_p] at h5 hpo_ok
                      cases okb with
                      | false => cases (sailME_pure_ok_elim h5).1
                      | true =>
                        obtain ⟨heq, hs'⟩ := sailME_pure_ok_elim h5
                        first | (cases heq; done) | (cases heq; exact ⟨hs', pte, hpo_ok⟩)

/-- End-to-end `translateAddr` → `pte_permission_ok` theorem for all non-Bare
    64-bit translation modes (`Sv39`, `Sv48`, `Sv57`), covering both TLB hits and
    TLB misses under both Svade and Svadu. -/
theorem translateAddr_ok_ptw_spec (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (s s' : State) (cp effPriv : Privilege) (mode : SATPMode) (ms : BitVec 64)
    (paddr : physaddr) (pbmt : PBMT) (ptw : ext_ptw)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hcp : (cur_privilege ()).run s = .ok cp s)
    (heff : (effectivePrivilege ac ms cp).run s = .ok effPriv s)
    (hmode : (translationMode effPriv).run s = .ok mode s)
    (hnb : mode = .Sv39 ∨ mode = .Sv48 ∨ mode = .Sv57)
    (hrun : (translateAddr vAddr ac).run s = .ok (.Ok (paddr, pbmt, ptw)) s') :
    ∃ (pte : BitVec 64),
      let mxr := (_get_Mstatus_MXR ms == 1#1)
      let do_sum := (_get_Mstatus_SUM ms == 1#1)
      (pte_permission_ok ac effPriv mxr do_sum (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0))
        (some (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))) init_ext_ptw).run s =
        .ok (true, ptw) s := by
  unfold translateAddr at hrun
  rw [esm_bind_ok (readReg_eval hms), esm_bind_ok hcp, esm_bind_ok heff, esm_bind_ok hmode] at hrun
  have hnb_beq : (mode == SATPMode.Bare) = false := by rcases hnb with rfl | rfl | rfl <;> rfl
  simp only [hnb_beq, Bool.false_eq_true, ↓reduceIte] at hrun
  have ⟨sv_width, hsw_run, hsw_val⟩ : ∃ sv_width, (satp_mode_width_forwards mode).run s = .ok sv_width s ∧
      (sv_width = 39 ∨ sv_width = 48 ∨ sv_width = 57) := by
    rcases hnb with rfl | rfl | rfl
    · exact ⟨39, rfl, Or.inl rfl⟩
    · exact ⟨48, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨57, rfl, Or.inr (Or.inr rfl)⟩
  rw [esm_bind_ok hsw_run] at hrun
  sail_step hrun => satp_v, s2, hsatp
  have hs2 : s2 = s := stateEq_get_satp _ s satp_v s2 hsatp; subst s2
  sail_step hrun => _, sa, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  split at hrun
  · sail_step hrun => _, _, _; cases (pure_ok_iff.mp hrun).1
  · rw [esm_bind_ok (readReg_eval hms)] at hrun
    simp only [pure_bind] at hrun
    rw [esm_bind_ok (readReg_eval hms)] at hrun
    sail_step hrun => tr_res, s5, htr
    cases tr_res with
    | Err _ =>
      sail_step hrun => _, _, _; cases (pure_ok_iff.mp hrun).1
    | Ok pair =>
      rcases pair with ⟨ppn, pbmt', ptw'⟩
      obtain ⟨hret, _⟩ := pure_ok_iff.mp hrun
      cases hret
      unfold translate at htr
      sail_step htr => tlbr, s_tlb, htlb
      have hs_tlb := stateEq_lookup_TLB _ _ _ s tlbr s_tlb htlb; subst s_tlb
      cases tlbr with
      | some idx_ent =>
        rcases idx_ent with ⟨idx, ent⟩
        unfold translate_TLB_hit at htr
        sail_step htr => pb_t, s_pb, hpb
        have hs_pb := stateEq_get_pte_pbmt _ s pb_t s_pb hpb; subst s_pb
        sail_step htr => ⟨okb, ptw_pre⟩, s_po, hpo
        have hs_po := stateEq_pte_permission_ok _ _ _ _ _ _ _ s (okb, ptw_pre) s_po hpo; subst s_po
        cases okb with
        | false => cases (pure_ok_iff.mp htr).1
        | true =>
          sail_step htr => ⟨upd, ptw_u⟩, s_u, hu
          have ⟨_, hptw_eq⟩ := update_pte_preserves_cap_load_behaviour _ _ _ _ _ upd ptw_u s s_u hu
          cases upd with
          | Err _ => cases (pure_ok_iff.mp htr).1
          | Ok opt =>
            have hptw_id := hptw_eq opt rfl; subst hptw_id
            cases opt <;> (
              try sail_step htr => _, _, _
              obtain ⟨hres_t, _⟩ := pure_ok_iff.mp htr
              cases hres_t
              rcases hsw_val with rfl | rfl | rfl <;>
                exact ⟨tlb_get_pte 8 ent, by simpa [ext_bits_of_PTE_64] using hpo⟩)
      | none =>
        unfold translate_TLB_miss at htr
        sail_step htr => ptw_r, s_w, hw
        cases ptw_r with
        | Err _ => cases (pure_ok_iff.mp htr).1
        | Ok out_pair =>
          rcases out_pair with ⟨out, ptw_pre⟩
          have ⟨hs_w, pte_leaf, hleaf⟩ := pt_walk_ok_from_pte_permission_ok sv_width _ ac effPriv _ _ _ _ false init_ext_ptw out ptw_pre s s_w hw
          subst s_w
          sail_step htr => pb_t, s_pb, hpb
          have hs_pb := stateEq_get_pte_pbmt _ s pb_t s_pb hpb; subst s_pb
          sail_step htr => ⟨upd, ptw_u⟩, s_u, hu
          have ⟨_, hptw_eq⟩ := update_pte_preserves_cap_load_behaviour _ _ _ _ _ upd ptw_u s s_u hu
          cases upd with
          | Err _ => cases (pure_ok_iff.mp htr).1
          | Ok opt =>
            have hptw_id := hptw_eq opt rfl; subst hptw_id
            cases opt <;> (
              try sail_step htr => _, _, _
              obtain ⟨hres_t, _⟩ := pure_ok_iff.mp htr
              cases hres_t
              rcases hsw_val with rfl | rfl | rfl <;>
                exact ⟨pte_leaf, by simpa [ext_bits_of_PTE_64] using hleaf⟩)

/-- Corollary for `YRGE = 0`: every successful non-Bare `translateAddr` yields a
    leaf PTE where tagged writes require `Y = 1` (when `pteUOk`) and tagged reads
    from `Y = 0` pages yield `ptw.cap_load_behaviour = .CapLoadClear`. -/
theorem translateAddr_ok_YRGE0_cor (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (s s' : State) (cp effPriv : Privilege) (mode : SATPMode) (ms : BitVec 64)
    (paddr : physaddr) (pbmt : PBMT) (ptw : ext_ptw)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge0 : _get_Mstatus_YRGE ms = 0#1)
    (hcp : (cur_privilege ()).run s = .ok cp s)
    (heff : (effectivePrivilege ac ms cp).run s = .ok effPriv s)
    (hmode : (translationMode effPriv).run s = .ok mode s)
    (hnb : mode = .Sv39 ∨ mode = .Sv48 ∨ mode = .Sv57)
    (hrun : (translateAddr vAddr ac).run s = .ok (.Ok (paddr, pbmt, ptw)) s') :
    ∃ pte : BitVec 64,
      let flags := Sail.BitVec.extractLsb pte 7 0
      let y := _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))
      (y = 0#1 →
        ptw.cap_load_behaviour = (if isTaggedRead ac then CapLoadClear else CapLoadOk) ∧
        (pteUOk ac effPriv (_get_Mstatus_SUM ms == 1#1) flags && isTaggedWrite ac) = false) ∧
      (y = 1#1 → ptw.cap_load_behaviour = CapLoadOk) := by
  obtain ⟨pte, hpo⟩ :=
    translateAddr_ok_ptw_spec vAddr ac s s' cp effPriv mode ms paddr pbmt ptw hms hcp heff hmode hnb hrun
  have ⟨hy0, hy1⟩ := pte_permission_ok_YRGE0_spec ac effPriv _ _ _ _ init_ext_ptw s ms true ptw s hms hyrge0 hpo
  refine ⟨pte, ?_, fun h1 => (hy1 h1).1⟩
  intro h0
  obtain ⟨hclb, _, hno_st⟩ := hy0 h0
  refine ⟨hclb, ?_⟩
  cases h : (pteUOk ac effPriv (_get_Mstatus_SUM ms == 1#1) (Sail.BitVec.extractLsb pte 7 0) && isTaggedWrite ac)
  · rfl
  · cases hno_st h

/-- Corollary for `YRGE = 1`: every successful non-Bare `translateAddr` yields a
    leaf PTE where tagged writes require `YW = 1` (when `pteUOk`), tagged reads
    with `YR = 0, YRG = 0` yield `CapLoadClear`, and tagged reads with `YR = 1,
    YRG ≠ xYRG` yield `CapLoadTrap`. -/
theorem translateAddr_ok_YRGE1_cor (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (s s' : State) (cp effPriv : Privilege) (mode : SATPMode) (ms : BitVec 64)
    (paddr : physaddr) (pbmt : PBMT) (ptw : ext_ptw)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (hcp : (cur_privilege ()).run s = .ok cp s)
    (heff : (effectivePrivilege ac ms cp).run s = .ok effPriv s)
    (hmode : (translationMode effPriv).run s = .ok mode s)
    (hnb : mode = .Sv39 ∨ mode = .Sv48 ∨ mode = .Sv57)
    (hrun : (translateAddr vAddr ac).run s = .ok (.Ok (paddr, pbmt, ptw)) s') :
    ∃ pte : BitVec 64,
      let flags := Sail.BitVec.extractLsb pte 7 0
      let rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)))
      let yw := _get_PTE_RVY_SVYRG_YW rvy
      let yr := _get_PTE_RVY_SVYRG_YR rvy
      let yrg := _get_PTE_RVY_SVYRG_YRG rvy
      let xYRG := if _get_PTE_Flags_U flags == 1#1 then _get_Mstatus_UYRG ms else _get_Mstatus_SYRG ms
      ((pteUOk ac effPriv (_get_Mstatus_SUM ms == 1#1) flags && isTaggedWrite ac) && (yw == 0#1)) = false ∧
      (isTaggedRead ac = true → yr = 0#1 → yrg = 0#1 → ptw.cap_load_behaviour = CapLoadClear) ∧
      (isTaggedRead ac = true → yr = 1#1 → yrg ≠ xYRG → ptw.cap_load_behaviour = CapLoadTrap) := by
  obtain ⟨pte, hpo⟩ :=
    translateAddr_ok_ptw_spec vAddr ac s s' cp effPriv mode ms paddr pbmt ptw hms hcp heff hmode hnb hrun
  have ⟨_, hno_st, _, hclr, _, _, htrap⟩ :=
    pte_permission_ok_YRGE1_spec ac effPriv _ _ _ _ init_ext_ptw s ms true ptw s hms hyrge1 hpo
  refine ⟨pte, ?_, hclr, htrap⟩
  cases h : ((pteUOk ac effPriv (_get_Mstatus_SUM ms == 1#1) (Sail.BitVec.extractLsb pte 7 0) && isTaggedWrite ac) &&
    (_get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)))) == 0#1))
  · rfl
  · cases hno_st h

/-! ### 2. Capability Load / LR / AMO `CapLoadClear` & `CapLoadTrap` -/

/-- `LR.Y` (`execute_LoadResCap`) clears the tag when `ptw.cap_load_behaviour = .CapLoadClear`. -/
theorem execute_LoadResCap_CapLoadClear_no_tag (rd rs1 : regidx) (aq rl : Bool) (s s' : State)
    (auth_val : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT)
    (ptw : ext_ptw) (s1 s2 s3 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1)
    (hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2)
    (hc : (canC auth_val).run s2 = .ok bC s2)
    (htr : (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
      .ok (.Ok (addr, pbmt, ptw)) s3)
    (hclr : ptw.cap_load_behaviour = CapLoadClear)
    (hrun : (execute_LoadResCap rd rs1 aq rl).run s = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' → out.tag = false := by
  unfold execute_LoadResCap at hrun
  rw [esm_bind_ok hga, esm_bind_ok hse] at hrun; dsimp only at hrun
  simp only [bind_assoc] at hrun
  rw [esm_bind_ok hc] at hrun
  rw [esm_bind_ok (show (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM _)).run s2 =
    .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 by cases bC <;> rfl)] at hrun
  simp only [pure_bind] at hrun
  rw [esm_bind_ok htr] at hrun; dsimp only at hrun
  sail_step hrun => mr, s4, hmr
  cases mr with
  | Err _ => cases (pure_ok_iff.mp hrun).1
  | Ok v =>
    cases htrap : cap_load_should_trap ptw v.tag with
    | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; cases hrun.1
    | false =>
      simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
      sail_step hrun => _, s4r, _
      have hbeq : (ptw.cap_load_behaviour == CapLoadClear) = true := by rw [hclr]; decide
      rw [esm_bind_ok (by rw [hbeq]; exact orM_pure_true)] at hrun
      sail_step hrun => res_cap, s5, hleg
      sail_step hrun => _, s6, hwy
      obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
      have htag := (legalizeLoadedPermissions_spec _ _ _ _ _ hleg).2.1
      intro out s'' hr
      rcases wY_bits_read_eq rd res_cap hwy hr with rfl | rfl
      · rfl
      · simpa [clearTagIf, Functions.not] using htag

/-- `AMOSWAP.Y` (`execute_AMOSwapCap`) clears the tag when `ptw.cap_load_behaviour = .CapLoadClear`. -/
theorem execute_AMOSwapCap_CapLoadClear_no_tag (rd rs2 rs1 : regidx) (aq rl : Bool) (s s' : State)
    (auth_val rs2_cap : Capability) (vaddr : virtaddr) (typ : AccessType ext_access_type)
    (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (s1 s2 s3 s4 : State)
    (h1 : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1)
    (h2 : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_ReadWrite).run s1 = .ok none s2)
    (h3 : (do let c ← rY_bits rs2
              let c ← pure (clearTagIf c (Functions.not (← canC auth_val)))
              let c ← legalizeStoredPermissions c auth_val
              let t ← pure (AccessType.ReadWrite (← if ← canC auth_val then pure ext_access_type.Tagged else pure ext_access_type.Data,
                                                  if c.tag then ext_access_type.Tagged else ext_access_type.Data))
              pure (c, t)).run s2 = .ok (rs2_cap, typ) s3)
    (h4 : (translateAddr vaddr typ).run s3 = .ok (.Ok (addr, pbmt, ptw)) s4)
    (hclr : ptw.cap_load_behaviour = CapLoadClear)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = .ok RETIRE_SUCCESS s') :
    ∀ out s'', (rY_bits rd).run s' = .ok out s'' → out.tag = false := by
  unfold execute_AMOSwapCap at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun; dsimp only at hrun
  sail_step h3 => c0, s2a, hr2; rw [esm_bind_ok hr2] at hrun
  sail_step h3 => b1, s2b, hc1; rw [esm_bind_ok hc1] at hrun
  simp only [pure_bind] at h3 hrun
  sail_step h3 => c1, s2c, hls; rw [esm_bind_ok hls] at hrun
  simp only [bind_assoc] at h3 hrun
  sail_step h3 => b2, s2d, hc2; rw [esm_bind_ok hc2] at hrun
  cases b2 <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, pure_ok_iff] at h3 hrun
    obtain ⟨hpair, rfl⟩ := h3; cases hpair
    rw [esm_bind_ok h4] at hrun; dsimp only at hrun
    cases hea : mem_write_ea_cap addr (aq && rl) rl false with
    | Err _ => simp only [hea, pure_ok_iff] at hrun; cases hrun.1
    | Ok _ =>
      simp only [hea] at hrun; sail_step hrun => mr, s5, _
      cases mr with
      | Err _ => cases (pure_ok_iff.mp hrun).1
      | Ok v =>
        cases htrap : cap_load_should_trap ptw v.tag with
        | true => simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun; cases hrun.1
        | false =>
          simp only [htrap, Bool.false_eq_true, ↓reduceIte] at hrun
          sail_step hrun => mw, s6, _
          cases mw with
          | Err _ => cases (pure_ok_iff.mp hrun).1
          | Ok _ =>
            have hbeq : (ptw.cap_load_behaviour == CapLoadClear) = true := by rw [hclr]; decide
            rw [esm_bind_ok (by rw [hbeq]; exact orM_pure_true)] at hrun
            sail_step hrun => res_cap, s7, hleg
            sail_step hrun => _, s8, hwy
            obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
            have htag := (legalizeLoadedPermissions_spec _ _ _ _ _ hleg).2.1
            intro out s'' hr
            rcases wY_bits_read_eq rd res_cap hwy hr with rfl | rfl
            · rfl
            · simpa [clearTagIf, Functions.not] using htag)

/-- `LY` (`execute_LoadCapImm`) raises `CapCheckType_Pte CheriPage_Ld` whenever
    `ptw.cap_load_behaviour = .CapLoadTrap` and memory holds a tagged capability. -/
theorem execute_LoadCapImm_CapLoadTrap_rejects_tagged (rd rs1 : regidx) (imm : BitVec 12)
    (s : State) (res : ExecutionResult) (s' : State)
    (auth_val v : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT)
    (ptw : ext_ptw) (s1 s2 s3 s4 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1)
    (hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2)
    (hc : (canC auth_val).run s2 = .ok bC s2)
    (htr : (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
      .ok (.Ok (addr, pbmt, ptw)) s3)
    (hmr : (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt false false false).run s3 =
      .ok (.Ok v) s4)
    (hct : ptw.cap_load_behaviour = CapLoadTrap)
    (htag : v.tag = true)
    (hrun : (execute_LoadCapImm rd rs1 imm).run s = .ok res s') :
    res = Translate_Exception (vaddr, E_Extension (ext_exc_type.EXC_CHERI (CapCheckType_Pte CheriPage_Ld)), ptw) ∧
    s' = s4 := by
  unfold execute_LoadCapImm at hrun
  rw [esm_bind_ok hga, esm_bind_ok hse] at hrun; dsimp only at hrun
  simp only [bind_assoc] at hrun
  rw [esm_bind_ok hc] at hrun
  rw [esm_bind_ok (show (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM _)).run s2 =
    .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 by cases bC <;> rfl)] at hrun
  simp only [pure_bind] at hrun
  rw [esm_bind_ok htr] at hrun
  simp only [Bool.false_and] at hrun
  rw [esm_bind_ok hmr] at hrun; dsimp only at hrun
  have htrap : cap_load_should_trap ptw v.tag = true := by
    rw [htag]; exact (cap_load_should_trap_spec ptw).2.mpr hct
  simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

/-- `LR.Y` (`execute_LoadResCap`) raises `CapCheckType_Pte CheriPage_Ld` (without
    calling `load_reservation`) whenever `ptw.cap_load_behaviour = .CapLoadTrap`
    and memory holds a tagged capability. -/
theorem execute_LoadResCap_CapLoadTrap_rejects_tagged (rd rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (auth_val v : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT)
    (ptw : ext_ptw) (s1 s2 s3 s4 : State)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1)
    (hse : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2)
    (hc : (canC auth_val).run s2 = .ok bC s2)
    (htr : (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
      .ok (.Ok (addr, pbmt, ptw)) s3)
    (hmr : (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt aq (aq && rl) true).run s3 =
      .ok (.Ok v) s4)
    (hct : ptw.cap_load_behaviour = CapLoadTrap)
    (htag : v.tag = true)
    (hrun : (execute_LoadResCap rd rs1 aq rl).run s = .ok res s') :
    res = Translate_Exception (vaddr, E_Extension (ext_exc_type.EXC_CHERI (CapCheckType_Pte CheriPage_Ld)), ptw) ∧
    s' = s4 := by
  unfold execute_LoadResCap at hrun
  rw [esm_bind_ok hga, esm_bind_ok hse] at hrun; dsimp only at hrun
  simp only [bind_assoc] at hrun
  rw [esm_bind_ok hc] at hrun
  rw [esm_bind_ok (show (if bC = true then Pure.pure ext_access_type.Tagged else (Pure.pure ext_access_type.Data : SailM _)).run s2 =
    .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 by cases bC <;> rfl)] at hrun
  simp only [pure_bind] at hrun
  rw [esm_bind_ok htr] at hrun; dsimp only at hrun
  rw [esm_bind_ok hmr] at hrun; dsimp only at hrun
  have htrap : cap_load_should_trap ptw v.tag = true := by
    rw [htag]; exact (cap_load_should_trap_spec ptw).2.mpr hct
  simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

/-! ### 3. PMP & PMA / `ext_pma_check` Enforcement -/

private theorem local_stateEq_pmpMatchAddr (paddr : physaddr) (width : BitVec 64)
    (ent : BitVec 8) (pmpaddr prev_pmpaddr : BitVec 64) :
    StateEq (pmpMatchAddr paddr width ent pmpaddr prev_pmpaddr) := by
  intro s a s' h
  unfold pmpMatchAddr at h
  dsimp only at h
  cases hmt : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A ent) with
  | OFF => simp only [hmt] at h; exact (pure_ok_iff.mp h).2.symm
  | TOR => simp only [hmt] at h; split at h <;> exact (pure_ok_iff.mp h).2.symm
  | NA4 =>
    simp only [hmt] at h
    sail_step h => _, sa, ha
    have hsa : sa = s := (sail_assert_ok_elim ha).2; subst sa
    exact (pure_ok_iff.mp h).2.symm
  | NAPOT => simp only [hmt] at h; exact (pure_ok_iff.mp h).2.symm

private theorem local_stateEq_accessToFault (acc : AccessType ext_access_type) :
    StateEq (accessToFault acc) := by
  unfold accessToFault
  cases acc with
  | Cache c => cases c <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  | _ => exact StateEq.pure _

private theorem local_stateEq_pmpCheckRWX (ent : BitVec 8) (acc : AccessType ext_access_type) :
    StateEq (pmpCheckRWX ent acc) := by
  unfold pmpCheckRWX
  cases acc with
  | Cache c => cases c <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  | _ => exact StateEq.pure _

/-- Exact iff characterization of `ext_pma_check`: it rejects an access iff it is
    a tagged write to a non-taggable PMA region with `taggableAccessFaults = true`. -/
theorem ext_pma_check_spec (acc : AccessType ext_access_type) (attrs : LeanRV64D.PMA) :
    ext_pma_check acc attrs = false ↔
      attrs.taggable = false ∧ attrs.taggableAccessFaults = true ∧ isTaggedWrite acc = true := by
  unfold ext_pma_check
  cases attrs.taggable <;> cases attrs.taggableAccessFaults <;> cases isTaggedWrite acc <;>
    simp [Functions.not]

/-- Single PMP entry check semantics: `PMP_NoMatch` yields `none`,
    `PMP_PartialMatch` yields `some (some f)`, and `PMP_Match` yields `some none`
    iff `rwx || (priv == Machine && !pmpLocked cfg)` (otherwise `some (some f)`). -/
def pmpEntryMatches (addr : physaddr) (width : Nat) (acc : AccessType ext_access_type)
    (priv : Privilege) (i : Nat) (s : State) (res : Option (Option ExceptionType)) : Prop :=
  ∃ (prev_pa pa : BitVec 64) (arr : Vector (BitVec 8) 64) (mt : pmpAddrMatch),
    (if (i >b 0) = true then pmpReadAddrReg (i - 1) else pure (zeros (n := 64))).run s = .ok prev_pa s ∧
    s.regs.get? Register.pmpcfg_n = some arr ∧
    (pmpReadAddrReg i).run s = .ok pa s ∧
    (pmpMatchAddr addr (to_bits (l := 64) width) arr[i]! pa prev_pa).run s = .ok mt s ∧
    match mt with
    | .PMP_NoMatch => res = none
    | .PMP_PartialMatch => ∃ f, (accessToFault acc).run s = .ok f s ∧ res = some (some f)
    | .PMP_Match =>
      ∃ rwx, (pmpCheckRWX arr[i]! acc).run s = .ok rwx s ∧
        if (rwx || (priv == Machine && Functions.not (pmpLocked arr[i]!))) = true
        then res = some none
        else ∃ f, (accessToFault acc).run s = .ok f s ∧ res = some (some f)

private theorem intRange_forIn'_first_throw {ε : Type} (r : _root_.IntRange) (s : State)
    (P_none : Int → Prop) (P_some : Int → ε → Prop)
    (f : (i : Int) → i ∈ r → Unit → SailME ε (ForInStep Unit))
    (hr_start : r.start = 0) (hr_stop : r.stop = 63) (hr_step : r.step = 1)
    (hf : ∀ (i : Int) (hi : i ∈ r) (st : Except (Sail.Error exception ⊕ ε) (ForInStep Unit)) (s' : State),
      (ExceptT.run (f i hi ())).run s = .ok st s' →
      s' = s ∧
      match st with
      | .ok (.yield ()) => P_none i
      | .ok (.done ()) => False
      | .error (.inr e) => P_some i e
      | .error (.inl _) => False)
    {out : Except (Sail.Error exception ⊕ ε) Unit} {s' : State}
    (hrun : (ExceptT.run (ForIn'.forIn' r () f)).run s = .ok out s') :
    s' = s ∧
    ((∃ i, 0 ≤ i ∧ i < 64 ∧ (∀ j, 0 ≤ j → j < i → P_none j) ∧
        ∃ e, out = .error (.inr e) ∧ P_some i e) ∨
     (out = .ok () ∧ ∀ j, 0 ≤ j → j < 64 → P_none j)) := by
  have go : ∀ (k : Nat) (i : Int) (hs : (i - r.start) % r.step = 0),
      0 ≤ i → i ≤ 64 → (64 - i).toNat = k →
      ∀ (rl : Except (Sail.Error exception ⊕ ε) Unit) (sl : State),
        (ExceptT.run (_root_.IntRange.forIn'.loop r f () i hs)).run s = .ok rl sl →
        sl = s ∧
        ((∃ idx, i ≤ idx ∧ idx < 64 ∧ (∀ j, i ≤ j → j < idx → P_none j) ∧
            ∃ e, rl = .error (.inr e) ∧ P_some idx e) ∨
         (rl = .ok () ∧ ∀ j, i ≤ j → j < 64 → P_none j)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hs hi0 hi64 hk rl sl hl
      unfold _root_.IntRange.forIn'.loop at hl
      by_cases hlt : i < 64
      · have hmem : i ∈ r := by
          refine ⟨?_, ?_⟩
          · have hpos : r.step > 0 := by omega
            simp only [hpos, ↓reduceIte, hr_start, hr_stop]; omega
          · simp [hr_start, hr_step]
        simp only [hmem, ↓reduceDIte] at hl
        sail_step hl => st, sm, hsm
        have ⟨hsm_eq, hst⟩ := hf i hmem st sm hsm
        subst sm
        cases st with
        | error err =>
          cases err with
          | inl _ => cases hst
          | inr e =>
            obtain ⟨hrl, hsl⟩ := pure_ok_iff.mp hl; subst hsl; subst hrl
            exact ⟨rfl, Or.inl ⟨i, by omega, hlt, fun j h1 h2 => by omega, e, rfl, hst⟩⟩
        | ok stp =>
          cases stp with
          | done _ => cases hst
          | yield u =>
            cases u
            have hs_next : (i + r.step - r.start) % r.step = 0 := by simp [hr_start, hr_step]
            have hstep := ih (64 - (i + r.step)).toNat (by omega) (i + r.step) hs_next (by omega) (by omega) rfl rl sl hl
            refine ⟨hstep.1, ?_⟩
            rcases hstep.2 with ⟨idx, hle, hlt64, hprev, e, hrl, hmat⟩ | ⟨hrl, hall⟩
            · left
              refine ⟨idx, by omega, hlt64, fun j h1 h2 => ?_, e, hrl, hmat⟩
              by_cases hj : j = i
              · subst hj; exact hst
              · exact hprev j (by omega) h2
            · right
              refine ⟨hrl, fun j h1 h2 => ?_⟩
              by_cases hj : j = i
              · subst hj; exact hst
              · exact hall j (by omega) h2
      · have hnmem : i ∉ r := by
          intro hm
          have hpos : r.step > 0 := by omega
          have := hm.1; simp only [hpos, ↓reduceIte, hr_start, hr_stop] at this; omega
        simp only [hnmem, ↓reduceDIte] at hl
        obtain ⟨hrl, hsl⟩ := sailME_pure_ok_elim hl; subst hsl; subst hrl
        exact ⟨rfl, Or.inr ⟨rfl, fun j h1 h2 => by omega⟩⟩
  simpa [hr_start] using go 64 r.start (by simp) (by omega) (by omega) (by omega) out s' hrun

/-- First-match soundness of the 64-entry `pmpCheck` loop:
    1. Either there is a unique first index `i < 64` that matched (all `j < i`
       returned `PMP_NoMatch`) and determined `res` (partial match always denies;
       full match permits iff `rwx || (priv == Machine && !pmpLocked cfg)`),
    2. Or all 64 entries returned `PMP_NoMatch`, in which case `Machine` mode is
       permitted (`res = none`) and non-`Machine` modes are denied
       (`res = some (accessToFault acc)`). -/
theorem pmpCheck_first_match_sound (addr : physaddr) (width : Nat)
    (acc : AccessType ext_access_type) (priv : Privilege)
    (s : State) (res : Option ExceptionType) (s' : State)
    (hrun : (pmpCheck addr width acc priv).run s = .ok res s') :
    s' = s ∧
    ((∃ i, i < 64 ∧ (∀ j, j < i → pmpEntryMatches addr width acc priv j s none) ∧
        pmpEntryMatches addr width acc priv i s (some res)) ∨
     ((∀ j, j < 64 → pmpEntryMatches addr width acc priv j s none) ∧
        ((priv = Machine ∧ res = none) ∨
         (priv ≠ Machine ∧ ∃ f, (accessToFault acc).run s = .ok f s ∧ res = some f)))) := by
  have hs' : s' = s := stateEq_pmpCheck addr width acc priv s res s' hrun
  subst s'
  refine ⟨rfl, ?_⟩
  unfold pmpCheck at hrun
  obtain ⟨r_out, hr_cases, hbody⟩ := sailME_run_ok_elim' hrun
  have htail_entry : ∀ (i : Nat) (prev_pa pa : BitVec 64) (arr : Vector (BitVec 8) 64) (mt : pmpAddrMatch)
      (st : Except (Sail.Error exception ⊕ Option ExceptionType) (ForInStep Unit)) (sb : State),
      (if (i >b 0) = true then pmpReadAddrReg (i - 1) else pure (zeros (n := 64))).run s = .ok prev_pa s →
      s.regs.get? Register.pmpcfg_n = some arr →
      (pmpReadAddrReg i).run s = .ok pa s →
      (pmpMatchAddr addr (to_bits (l := 64) width) arr[i]! pa prev_pa).run s = .ok mt s →
      EStateM.run (ExceptT.run (match mt with
        | .PMP_NoMatch => pure (ForInStep.yield ())
        | .PMP_PartialMatch =>
          ((liftM (accessToFault acc) : SailME (Option ExceptionType) ExceptionType) >>= fun f =>
            pure (some f)) >>= fun e =>
          SailME.throw e >>= fun y => pure (ForInStep.yield y)
        | .PMP_Match =>
          ((liftM (pmpCheckRWX arr[i]! acc) : SailME (Option ExceptionType) Bool) >>= fun rwx =>
            if (rwx || priv == Privilege.Machine && Functions.not (pmpLocked arr[i]!)) = true then pure none
            else (liftM (accessToFault acc) : SailME (Option ExceptionType) ExceptionType) >>= fun f =>
              pure (some f)) >>= fun e =>
          SailME.throw e >>= fun y => pure (ForInStep.yield y) : SailME (Option ExceptionType) (ForInStep Unit))) s = .ok st sb →
      sb = s ∧
      (st = .ok (.yield ()) → pmpEntryMatches addr width acc priv i s none) ∧
      (∀ u, st = .ok (.done u) → False) ∧
      (∀ e, st = .error (.inr e) → pmpEntryMatches addr width acc priv i s (some e)) ∧
      (∀ e, st = .error (.inl e) → False) := by
    intro i prev_pa pa arr mt st sb hpr_ok hget hpa_ok hmt_ok hr
    cases mt with
    | PMP_NoMatch =>
      rcases sailME_pure_ok_elim hr with ⟨rfl, rfl⟩
      exact ⟨rfl, (fun _ => ⟨prev_pa, pa, arr, .PMP_NoMatch, hpr_ok, hget, hpa_ok, hmt_ok, rfl⟩),
        (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | PMP_PartialMatch =>
      simp only [bind_assoc] at hr
      sail_step hr => ef, sf, hf
      rcases sailME_lift_ok_elim hf with ⟨f, rfl, hf_ok⟩
      have hsf : sf = s := local_stateEq_accessToFault acc s f sf hf_ok; subst sf
      simp only [ExceptT.bindCont, pure_bind] at hr
      rcases pure_ok_iff.mp hr with ⟨rfl, rfl⟩
      refine ⟨rfl, (fun h => by cases h), (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩
      intro e he
      injection he with he1; injection he1 with he2; subst he2
      exact ⟨prev_pa, pa, arr, .PMP_PartialMatch, hpr_ok, hget, hpa_ok, hmt_ok, f, hf_ok, rfl⟩
    | PMP_Match =>
      simp only [bind_assoc] at hr
      sail_step hr => erwx, srwx, hrwx
      rcases sailME_lift_ok_elim hrwx with ⟨rwx, rfl, hrwx_ok⟩
      have hsrwx : srwx = s := local_stateEq_pmpCheckRWX _ acc s rwx srwx hrwx_ok; subst srwx
      dsimp only [ExceptT.bindCont] at hr
      by_cases hc : (rwx || priv == Privilege.Machine && Functions.not (pmpLocked arr[i]!)) = true
      · simp only [hc, ↓reduceIte, pure_bind] at hr
        rcases pure_ok_iff.mp hr with ⟨rfl, rfl⟩
        refine ⟨rfl, (fun h => by cases h), (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩
        intro e he
        injection he with he1; injection he1 with he2; subst he2
        exact ⟨prev_pa, pa, arr, .PMP_Match, hpr_ok, hget, hpa_ok, hmt_ok, rwx, hrwx_ok, by simp only [hc, ↓reduceIte]⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hr
        sail_step hr => ef, sf, hf
        rcases sailME_lift_ok_elim hf with ⟨f, rfl, hf_ok⟩
        have hsf : sf = s := local_stateEq_accessToFault acc s f sf hf_ok; subst sf
        simp only [ExceptT.bindCont, pure_bind] at hr
        rcases pure_ok_iff.mp hr with ⟨rfl, rfl⟩
        refine ⟨rfl, (fun h => by cases h), (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩
        intro e he
        injection he with he1; injection he1 with he2; subst he2
        refine ⟨prev_pa, pa, arr, .PMP_Match, hpr_ok, hget, hpa_ok, hmt_ok, rwx, hrwx_ok, ?_⟩
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨f, hf_ok, rfl⟩
  sail_step hbody => e_loop, s_loop, h_loop
  have ⟨hs_loop, hres_l⟩ := intRange_forIn'_first_throw _ s
    (fun i => pmpEntryMatches addr width acc priv i.toNat s none)
    (fun i e => pmpEntryMatches addr width acc priv i.toNat s (some e))
    _ rfl rfl rfl (fun i hi st sb hr => by
      have hi0 : 0 ≤ i := by have := hi.1; simp at this; omega
      dsimp only at hr
      by_cases hgt : (i >b 0) = true
      · simp only [hgt, ↓reduceIte] at hr
        sail_step hr => e1, s1, h1
        rcases sailME_lift_ok_elim h1 with ⟨prev_pa, rfl, h1_ok⟩
        have hs1 : s1 = s := stateEq_pmpReadAddrReg _ s prev_pa s1 h1_ok; subst s1
        dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e2, s2, h2
        rcases sailME_lift_ok_elim h2 with ⟨arr, rfl, h2_ok⟩
        obtain ⟨hget, hs2⟩ := readReg_ok_elim h2_ok; subst s2
        simp only [ExceptT.bindCont, pure_bind] at hr
        sail_step hr => e3, s3, h3
        rcases sailME_lift_ok_elim h3 with ⟨pa, rfl, h3_ok⟩
        have hs3 : s3 = s := stateEq_pmpReadAddrReg _ s pa s3 h3_ok; subst s3
        dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e4, s4, h4
        rcases sailME_lift_ok_elim h4 with ⟨mt, rfl, h4_ok⟩
        have hs4 : s4 = s := local_stateEq_pmpMatchAddr _ _ _ _ _ s mt s4 h4_ok; subst s4
        dsimp only [ExceptT.bindCont] at hr
        have hgt' : (i.toNat >b 0) = true := by simp at hgt ⊢; omega
        have hsub : ((fun x y => x - y) i 1).toNat = i.toNat - 1 := by dsimp only; omega
        obtain ⟨hsb, h1', h2', h3', h4'⟩ := htail_entry i.toNat prev_pa pa arr mt st sb
          (by simp only [hgt', ↓reduceIte]; simpa [hsub] using h1_ok) hget h3_ok h4_ok hr
        refine ⟨hsb, ?_⟩
        cases st with
        | ok stp => cases stp with | yield u => cases u; exact h1' rfl | done u => exact h2' u rfl
        | error e => cases e with | inl e => exact h4' e rfl | inr e => exact h3' e rfl
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
        sail_step hr => e2, s2, h2
        rcases sailME_lift_ok_elim h2 with ⟨arr, rfl, h2_ok⟩
        obtain ⟨hget, hs2⟩ := readReg_ok_elim h2_ok; subst s2
        dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e3, s3, h3
        rcases sailME_lift_ok_elim h3 with ⟨pa, rfl, h3_ok⟩
        have hs3 : s3 = s := stateEq_pmpReadAddrReg _ s pa s3 h3_ok; subst s3
        dsimp only [ExceptT.bindCont] at hr
        sail_step hr => e4, s4, h4
        rcases sailME_lift_ok_elim h4 with ⟨mt, rfl, h4_ok⟩
        have hs4 : s4 = s := local_stateEq_pmpMatchAddr _ _ _ _ _ s mt s4 h4_ok; subst s4
        dsimp only [ExceptT.bindCont] at hr
        have hgt' : (i.toNat >b 0) = false := by
          cases hh : (i.toNat >b 0) <;> first | rfl | (exfalso; apply hgt; simp at hh ⊢; omega)
        obtain ⟨hsb, h1', h2', h3', h4'⟩ := htail_entry i.toNat (zeros (n := 64)) pa arr mt st sb
          (by simp only [hgt', Bool.false_eq_true, ↓reduceIte]; rfl) hget h3_ok h4_ok hr
        refine ⟨hsb, ?_⟩
        cases st with
        | ok stp => cases stp with | yield u => cases u; exact h1' rfl | done u => exact h2' u rfl
        | error e => cases e with | inl e => exact h4' e rfl | inr e => exact h3' e rfl) h_loop
  subst s_loop
  cases e_loop with
  | error e_out =>
    obtain ⟨hreq, _⟩ := pure_ok_iff.mp hbody
    rcases hres_l with ⟨idx, hi0, hi64, hprev, e, he_eq, hmat⟩ | ⟨hbad, _⟩
    · injection he_eq with hsum
      subst e_out
      rw [← hreq] at hr_cases
      rcases hr_cases with hbad | hres_eq
      · cases hbad
      · injection hres_eq with hsum2
        injection hsum2 with he_r
        subst he_r
        exact Or.inl ⟨idx.toNat, by omega,
          fun j hj => by simpa [show (j : Int).toNat = j from rfl] using hprev (j : Int) (by omega) (by omega),
          hmat⟩
    · cases hbad
  | ok u =>
    rcases hres_l with ⟨_, _, _, _, _, hbad, _⟩ | ⟨_, hall⟩
    · cases hbad
    · have hall' : ∀ j, j < 64 → pmpEntryMatches addr width acc priv j s none :=
        fun j hj => by simpa [show (j : Int).toNat = j from rfl] using hall (j : Int) (by omega) (by omega)
      dsimp only [ExceptT.bindCont] at hbody
      by_cases hm : (priv == Privilege.Machine) = true
      · simp only [hm, ↓reduceIte] at hbody
        obtain ⟨hr_eq, _⟩ := pure_ok_iff.mp hbody
        rw [← hr_eq] at hr_cases
        rcases hr_cases with hres_eq | hbad
        · cases hres_eq
          exact Or.inr ⟨hall', Or.inl ⟨(by cases priv <;> first | rfl | cases hm), rfl⟩⟩
        · cases hbad
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hbody
        sail_step hbody => ef, sf, hf
        rcases sailME_lift_ok_elim hf with ⟨f, rfl, hf_ok⟩
        have hs_f : sf = s := local_stateEq_accessToFault acc s f sf hf_ok; subst sf
        dsimp only [ExceptT.bindCont] at hbody
        obtain ⟨hr_eq, _⟩ := pure_ok_iff.mp hbody
        rw [← hr_eq] at hr_cases
        rcases hr_cases with hres_eq | hbad
        · cases hres_eq
          exact Or.inr ⟨hall', Or.inr ⟨by rintro rfl; exact hm rfl, f, hf_ok, rfl⟩⟩
        · cases hbad

/-- If no PMP entry matches (`PMP_NoMatch` for all `i < 64`), any non-Machine
    access is denied with `some (accessToFault acc)`. -/
theorem pmpCheck_no_match_denies_non_machine (addr : physaddr) (width : Nat)
    (acc : AccessType ext_access_type) (priv : Privilege)
    (s : State) (res : Option ExceptionType) (s' : State)
    (hnm : priv ≠ Machine)
    (hall : ∀ j, j < 64 → pmpEntryMatches addr width acc priv j s none)
    (hrun : (pmpCheck addr width acc priv).run s = .ok res s') :
    s' = s ∧ ∃ f, (accessToFault acc).run s = .ok f s ∧ res = some f := by
  have ⟨hs', hcases⟩ := pmpCheck_first_match_sound addr width acc priv s res s' hrun
  refine ⟨hs', ?_⟩
  rcases hcases with ⟨i, hi, _, hmatch⟩ | ⟨_, hdef⟩
  · have hnone := hall i hi
    rcases hnone with ⟨prev1, pa1, arr1, mt1, hpr1, harr1, hpa1, hmt1, hm1⟩
    rcases hmatch with ⟨prev2, pa2, arr2, mt2, hpr2, harr2, hpa2, hmt2, hm2⟩
    rw [hpr1] at hpr2; cases hpr2
    rw [harr1] at harr2; cases harr2
    rw [hpa1] at hpa2; cases hpa2
    rw [hmt1] at hmt2; cases hmt2
    cases mt1 <;> simp at hm1 hm2
  · rcases hdef with ⟨hm, _⟩ | ⟨_, hf⟩
    · exact absurd hm hnm
    · exact hf

/-- `pmaCheck` rejects unmapped regions and (when not superseded by an earlier
    misalignment fault) rejects any access where `ext_pma_check` returns `false`. -/
theorem pmaCheck_rejects_untaggable_or_unmapped (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (accTy : AccessType ext_access_type) (res_or_con : Bool)
    (pmas : List PMA_Region) (s : State) (res : Option ExceptionType) (s' : State)
    (hpmas : s.regs.get? Register.pma_regions = some pmas)
    (hrun : (pmaCheck pbmt paddr width accTy res_or_con).run s = .ok res s') :
    s' = s ∧
    (matching_pma pmas paddr width = none → res = some (accessFaultFromAccessType accTy)) ∧
    (∀ reg, matching_pma pmas paddr width = some reg →
      ext_pma_check accTy (resolve_pma_pbmt reg.attributes pbmt) = false →
      res = some (accessFaultFromAccessType accTy) ∨
      res = some (alignmentFaultFromAccessType accTy)) := by
  have hs' := stateEq_pmaCheck pbmt paddr width accTy res_or_con s res s' hrun
  subst s'
  refine ⟨rfl, ?_, ?_⟩
  · intro hnone
    unfold pmaCheck at hrun
    rw [esm_bind_ok (readReg_eval hpmas), hnone] at hrun
    exact (pure_ok_iff.mp hrun).1.symm
  · intro reg hsome hext
    unfold pmaCheck at hrun
    rw [esm_bind_ok (readReg_eval hpmas), hsome] at hrun
    dsimp only at hrun
    split at hrun
    · left; exact (pure_ok_iff.mp hrun).1.symm
    · split at hrun
      · right; exact (pure_ok_iff.mp hrun).1.symm
      · sail_step hrun => can, s1, _
        rw [hext] at hrun
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun
        left; exact hrun.1.symm

/-- Any fault returned by `pmpCheck` (when `sys_pmp_count ≠ 0`) or `pmaCheck`
    always propagates out of `phys_access_check` (never silently dropped). -/
theorem phys_access_check_propagates_fault (typ : AccessType ext_access_type) (priv : Privilege)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (res_or_con : Bool)
    (s : State) (res : Option ExceptionType) (s' : State)
    (hrun : (phys_access_check typ priv pbmt paddr width res_or_con).run s = .ok res s') :
    s' = s ∧
    ((Functions.sys_pmp_count ≠ 0 ∧ ∃ e, (pmpCheck paddr width typ priv).run s = .ok (some e) s) ∨
     (∃ e, (pmaCheck pbmt paddr width typ res_or_con).run s = .ok (some e) s) →
     ∃ e, res = some e) := by
  have hs' := stateEq_phys_access_check typ priv pbmt paddr width res_or_con s res s' hrun
  subst s'
  refine ⟨rfl, ?_⟩
  unfold phys_access_check at hrun
  sail_step hrun => pe, s1, hpe
  have hs1 : s1 = s := by
    by_cases h0 : (Functions.sys_pmp_count == 0) = true
    · simp only [h0, ↓reduceIte] at hpe; exact (pure_ok_iff.mp hpe).2.symm
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hpe
      exact stateEq_pmpCheck _ _ _ _ _ _ _ hpe
  subst s1
  sail_step hrun => ae, s2, hae
  have hs2 := stateEq_pmaCheck _ _ _ _ _ _ _ _ hae; subst s2
  intro hfault
  cases pe with
  | none =>
    cases ae with
    | none =>
      rcases hfault with ⟨hcnt, e, hp⟩ | ⟨e, ha⟩
      · have hbeq : (Functions.sys_pmp_count == 0) = false := beq_eq_false_iff_ne.mpr hcnt
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hpe
        rw [hpe] at hp; cases hp
      · rw [hae] at ha; cases ha
    | some e =>
      obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
      exact ⟨e, hres.symm⟩
  | some e0 =>
    cases ae with
    | none =>
      obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
      exact ⟨e0, hres.symm⟩
    | some e1 =>
      sail_step hrun => e, _, _
      obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
      exact ⟨e, hres.symm⟩

/-- If `phys_access_check` returns `some e`, `checked_mem_read` cannot return `.Ok`. -/
theorem checked_mem_read_err_of_phys_access_fault (typ : AccessType ext_access_type) (priv : Privilege)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (aq rl res meta' : Bool)
    (s s' : State) (e : ExceptionType) (r : Result (BitVec (8 * width) × Bool) ExceptionType)
    (hpac : (phys_access_check typ priv pbmt paddr width res).run s = .ok (some e) s)
    (hrun : (checked_mem_read typ priv pbmt paddr width aq rl res meta').run s = .ok r s') :
    ∃ e', r = .Err e' := by
  unfold checked_mem_read at hrun
  split at hrun
  · obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun; exact ⟨_, hr.symm⟩
  · cases aq <;> cases rl <;> cases res <;>
      first | (simp only [sailThrow] at hrun; cases hrun)
            | (rw [esm_bind_ok hpac] at hrun; obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun; exact ⟨e, hr.symm⟩)

/-- If `phys_access_check` returns `some e`, `checked_mem_write` cannot return `.Ok`. -/
theorem checked_mem_write_err_of_phys_access_fault (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (data : BitVec (8 * width)) (typ : AccessType ext_access_type) (priv : Privilege)
    (aq rl con meta' : Bool) (s s' : State) (e : ExceptionType) (r : Result Bool ExceptionType)
    (hpac : (phys_access_check typ priv pbmt paddr width con).run s = .ok (some e) s)
    (hrun : (checked_mem_write pbmt paddr width data typ priv aq rl con meta').run s = .ok r s') :
    ∃ e', r = .Err e' := by
  unfold checked_mem_write at hrun
  split at hrun
  · obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun; exact ⟨_, hr.symm⟩
  · rw [esm_bind_ok hpac] at hrun
    obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun
    exact ⟨e, hr.symm⟩

/-- If `phys_access_check` rejects the effective privilege for a capability read,
    `mem_read_cap` cannot return `.Ok`. -/
theorem mem_read_cap_err_of_phys_access_fault (typ : AccessType ext_access_type) (addr : physaddr)
    (pbmt : PBMT) (aq rl res : Bool) (ms : BitVec 64) (cp priv : Privilege)
    (s s' : State) (e : ExceptionType) (r : Result Capability ExceptionType)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hcp : (cur_privilege ()).run s = .ok cp s)
    (heff : (effectivePrivilege typ ms cp).run s = .ok priv s)
    (hpac : (phys_access_check typ priv pbmt addr Functions.cap_size.toNat res).run s = .ok (some e) s)
    (hrun : (mem_read_cap typ addr pbmt aq rl res).run s = .ok r s') :
    ∃ e', r = .Err e' := by
  unfold mem_read_cap mem_read_meta mem_read_priv_meta at hrun
  sail_step hrun => rm, s1, hrm
  have hrm_inner : ∃ e', rm = .Err e' := by
    sail_step hrm => m0, s0, hm0; obtain ⟨hm0_eq, hs0⟩ := readReg_ok_elim hm0; subst s0; rw [hms] at hm0_eq; cases hm0_eq
    rw [esm_bind_ok hcp, esm_bind_ok heff] at hrm
    sail_step hrm => inner, si, hinner
    have hinner_err : ∃ e', inner = .Err e' := by
      split at hinner
      · obtain ⟨hr, _⟩ := pure_ok_iff.mp hinner; exact ⟨_, hr.symm⟩
      · cases aq <;> cases rl <;> cases res <;>
          first | (simp only [sailThrow] at hinner; cases hinner)
                | exact checked_mem_read_err_of_phys_access_fault _ _ _ _ _ _ _ _ _ _ _ _ _ hpac hinner
    obtain ⟨e', he'⟩ := hinner_err; subst he'
    obtain ⟨hrm_eq, _⟩ := pure_ok_iff.mp hrm; exact ⟨e', hrm_eq.symm⟩
  obtain ⟨e', he'⟩ := hrm_inner; subst he'
  obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun; exact ⟨e', hr.symm⟩

/-- If `phys_access_check` rejects the effective privilege for a capability write,
    `mem_write_cap` cannot return `.Ok`. -/
theorem mem_write_cap_err_of_phys_access_fault (addr : physaddr) (pbmt : PBMT) (cap : Capability)
    (aq rl con : Bool) (ms : BitVec 64) (cp priv : Privilege)
    (s s' : State) (e : ExceptionType) (r : Result Bool ExceptionType)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hcp : (cur_privilege ()).run s = .ok cp s)
    (heff : (effectivePrivilege (Write (if cap.tag then ext_access_type.Tagged else ext_access_type.Data)) ms cp).run s = .ok priv s)
    (hpac : (phys_access_check (Write (if cap.tag then ext_access_type.Tagged else ext_access_type.Data))
      priv pbmt addr Functions.cap_size.toNat con).run s = .ok (some e) s)
    (hrun : (mem_write_cap addr pbmt cap aq rl con).run s = .ok r s') :
    ∃ e', r = .Err e' := by
  unfold mem_write_cap mem_write_value_meta mem_write_value_priv_meta at hrun
  sail_step hrun => _, sa, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => m0, s0, hm0; obtain ⟨hm0_eq, hs0⟩ := readReg_ok_elim hm0; subst s0; rw [hms] at hm0_eq; cases hm0_eq
  rw [esm_bind_ok hcp, esm_bind_ok heff] at hrun
  split at hrun
  · obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun; exact ⟨_, hr.symm⟩
  · sail_step hrun => inner, si, hinner
    obtain ⟨e', he'⟩ := checked_mem_write_err_of_phys_access_fault _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpac hinner
    subst he'; obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun; exact ⟨e', hr.symm⟩

end CheriProofs
