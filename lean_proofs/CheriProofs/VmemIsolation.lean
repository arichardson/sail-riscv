/-
  CheriProofs.VmemIsolation
  =========================
  Main `translateAddr` congruence and sub-page soundness theorems under Svade
  (`plat_enable_dirty_update = false`), building on `CheriProofs.VmemCongruence`.
-/

import CheriProofs.VmemCongruence

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open virtaddr physaddr

/-! ### 5. Main `translateAddr` Congruence & Sub-Page Soundness Theorems -/

private theorem pureSail_translationException (ac : AccessType ext_access_type)
    (f : PTW_Error) (ep : ext_ptw) :
    PureSail (translationException ac f ep) := by
  intro s a s' hr
  rcases ep with ⟨_, cpf⟩
  unfold translationException at hr ⊢
  cases ac with
  | InstructionFetch u =>
    cases u
    cases f with
    | PTW_Invalid_Addr u | PTW_Access u | PTW_Invalid_PTE u | PTW_No_Permission u
    | PTW_Misaligned u | PTW_PTE_Update u =>
      cases u; cases cpf <;> dsimp only at hr ⊢ <;>
        (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
  | Read _ =>
    cases f with
    | PTW_Invalid_Addr u | PTW_Access u | PTW_Invalid_PTE u | PTW_No_Permission u
    | PTW_Misaligned u | PTW_PTE_Update u =>
      cases u; cases cpf <;> dsimp only at hr ⊢ <;>
        (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
  | Write _ =>
    cases f with
    | PTW_Invalid_Addr u | PTW_Access u | PTW_Invalid_PTE u | PTW_No_Permission u
    | PTW_Misaligned u | PTW_PTE_Update u =>
      cases u; cases cpf <;> dsimp only at hr ⊢ <;>
        (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
  | ReadWrite p =>
    rcases p with ⟨_, _⟩
    cases f with
    | PTW_Invalid_Addr u | PTW_Access u | PTW_Invalid_PTE u | PTW_No_Permission u
    | PTW_Misaligned u | PTW_PTE_Update u =>
      cases u; cases cpf <;> dsimp only at hr ⊢ <;>
        (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
  | Cache c =>
    cases c <;>
      cases f with
      | PTW_Invalid_Addr u | PTW_Access u | PTW_Invalid_PTE u | PTW_No_Permission u
      | PTW_Misaligned u | PTW_PTE_Update u =>
        cases u; cases cpf <;> dsimp only at hr ⊢ <;>
          first | (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩)
                | exact False.elim (internal_error_not_ok hr)

private theorem pbmt_enc_backwards_transfer (b : BitVec 2) {s s0 : State} {pb : PBMT}
    (h : (pbmt_enc_backwards b).run s = .ok pb s) :
    (pbmt_enc_backwards b).run s0 = .ok pb s0 := by
  have hb : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
    have := b.isLt
    by_cases h0 : b.toNat = 0; · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    by_cases h1 : b.toNat = 1; · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by change b.toNat = 1; omega)))
    by_cases h2 : b.toNat = 2; · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by change b.toNat = 2; omega))))
    exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by change b.toNat = 3; omega))))
  rcases hb with rfl | rfl | rfl | rfl
  · exact (pure_ok_iff.mp h).1 ▸ rfl
  · exact (pure_ok_iff.mp h).1 ▸ rfl
  · exact (pure_ok_iff.mp h).1 ▸ rfl
  · simp [pbmt_enc_backwards, sail_assert, PreSail.sail_assert, Bind.bind, EStateM.run, EStateM.bind,
          EStateM.throw, throw, throwThe, MonadExceptOf.throw] at h

private theorem get_pte_pbmt_transfer (ext : Option (BitVec 10)) {s s0 : State} {pb : PBMT}
    (h : (get_pte_pbmt ext).run s = .ok pb s) :
    (get_pte_pbmt ext).run s0 = .ok pb s0 := by
  unfold get_pte_pbmt at h ⊢
  cases ext with
  | none => exact (pure_ok_iff.mp h).1 ▸ rfl
  | some ext_pte =>
    sail_step h => _, _, ha_p
    obtain ⟨hc_p, hsa_p⟩ := sail_assert_ok_elim ha_p
    rw [hsa_p] at h
    have ha0 : (sail_assert ((_get_PTE_Ext_PBMT ext_pte) != 3#2) "riscv_vmem.sail:200.34-200.35").run s0 = .ok () s0 := by
      simp [sail_assert, PreSail.sail_assert, hc_p]
    rw [esm_bind_ok ha0]
    exact pbmt_enc_backwards_transfer (_get_PTE_Ext_PBMT ext_pte) h

/-- Under Svade (`hSvade`), matching `debug_mode_active`/`true_cur_privilege`, `CtrlRegsEq s0 s`,
    `TlbSubset s0 s`, and `MemTagsEqOutside SandboxPAddr s0 s`, every `translateAddr` result
    in `s` equals the result either in `s0` (TLB hit) or in `emptyTlbState s0` (TLB miss /
    post-flush walk). -/
theorem translateAddr_matches_s0_or_emptyTlb
    {SandboxPAddr : BitVec 64 → Prop} {s0 s : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (hdbg : s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl : CtrlRegsEq s0 s)
    (htlb : TlbSubset s0 s) (hmem : MemTagsEqOutside SandboxPAddr s0 s)
    (hprot : PtTreeProtected SandboxPAddr s0)
    (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (res : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s' : State)
    (hrun : (translateAddr vAddr ac).run s = .ok res s') :
    s' = s ∧
    ((translateAddr vAddr ac).run s0 = .ok res s0 ∨
     (translateAddr vAddr ac).run (emptyTlbState s0) = .ok res (emptyTlbState s0)) := by
  have hs' : s' = s := stateEq_translateAddr_of_svade hSvade vAddr ac s res s' hrun
  subst s'
  refine ⟨rfl, ?_⟩
  have hctrl_e : CtrlRegsEq s0 (emptyTlbState s0) := by
    refine ⟨fun r hr => ?_, ?_⟩
    · have hne : (Register.tlb == r) = false :=
        beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isCtrlReg] at hr
      simp [emptyTlbState, Std.ExtDHashMap.get?_insert, hne]
    · unfold MstatusCtrlEq; simp [emptyTlbState, Std.ExtDHashMap.get?_insert]
  have hctrl_se : CtrlRegsEq (emptyTlbState s0) s := hctrl_e.symm.trans hctrl
  unfold translateAddr at hrun
  simp only [pure_bind] at hrun
  sail_step hrun => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; subst sm
  obtain ⟨m0, hgm0⟩ := mstatus_some_of_ctrl hctrl hgm
  have hm0 : (readReg Register.mstatus).run s0 = .ok m0 s0 := readReg_eval hgm0
  have hm_e : (readReg Register.mstatus).run (emptyTlbState s0) = .ok m0 (emptyTlbState s0) :=
    readReg_eval (by simp [emptyTlbState, Std.ExtDHashMap.get?_insert, hgm0])
  sail_step hrun => p, sp, hp; have hsp := stateEq_cur_privilege s p sp hp; subst sp
  have hp0 := cur_privilege_ctrl_congr hdbg hpriv hp
  have hp_e := cur_privilege_ctrl_congr (s0 := emptyTlbState s0)
    (by simp [emptyTlbState, Std.ExtDHashMap.get?_insert])
    (by simp [emptyTlbState, Std.ExtDHashMap.get?_insert]) hp0
  sail_step hrun => ep, sep, hep; have hsep := stateEq_effectivePrivilege ac m p s ep sep hep; subst sep
  have hep0 := effectivePrivilege_congr hctrl ac (m0 := m0) (m := m) p hgm0 hgm hep
  have hgm_e : (emptyTlbState s0).regs.get? Register.mstatus = some m0 := by
    simp [emptyTlbState, Std.ExtDHashMap.get?_insert, hgm0]
  have hep_e := effectivePrivilege_congr hctrl_e.symm ac (m0 := m0) (m := m0) p hgm_e hgm0 hep0
  sail_step hrun => mode, smode, hmode_r; have hsmode := stateEq_translationMode ep s mode smode hmode_r; subst smode
  have hmode0 := translationMode_congr hctrl ep hmode_r
  have hmode_e_r := translationMode_congr hctrl_e.symm ep hmode0
  by_cases hbare : mode = .Bare
  · subst hbare
    left
    unfold translateAddr
    simp only [pure_bind, esm_bind_ok hm0, esm_bind_ok hp0, esm_bind_ok hep0, esm_bind_ok hmode0,
               show (SATPMode.Bare == SATPMode.Bare) = true by decide, ↓reduceIte] at hrun ⊢
    exact (pure_ok_iff.mp hrun).1 ▸ rfl
  · have hbare_b : (mode == SATPMode.Bare) = false := by
      cases mode <;> first | exact absurd rfl hbare | rfl
    simp only [hbare_b, Bool.false_eq_true, ↓reduceIte] at hrun
    sail_step hrun => sv_w, ssv, hsv
    have hsv_spec := pureSail_satp_mode_width_forwards mode s sv_w ssv hsv
    have hsv0 := (pureSail_satp_mode_width_forwards mode).transfer hsv s0
    have hsv_e := (pureSail_satp_mode_width_forwards mode).transfer hsv (emptyTlbState s0)
    have hssv := hsv_spec.1; subst ssv
    have hsw : sv_w.toNat = 32 ∨ sv_w.toNat = 39 ∨ sv_w.toNat = 48 ∨ sv_w.toNat = 57 := by
      rcases hsv_spec.2.1 with rfl | rfl | rfl | rfl <;> simp
    sail_step hrun => satp_v, ssatp, hsatp
    have hssatp := stateEq_get_satp sv_w.toNat s satp_v ssatp hsatp; subst ssatp
    have hsatp0 := get_satp_congr hctrl sv_w.toNat hsatp
    have hsatp_e := get_satp_congr hctrl_se sv_w.toNat hsatp
    sail_step hrun => _, sa, ha
    obtain ⟨hca, hsa⟩ := sail_assert_ok_elim ha
    rw [hsa] at hrun
    have ha0 : (sail_assert (sv_w == 32 || Functions.xlen == 64) "riscv_vmem.sail:355.36-355.37").run s0 = .ok () s0 := by
      cases h : (sv_w == 32 || Functions.xlen == 64)
      · rw [h] at hca; cases hca
      · simp only [sail_assert, PreSail.sail_assert, ↓reduceIte]; rfl
    have ha_e : (sail_assert (sv_w == 32 || Functions.xlen == 64) "riscv_vmem.sail:355.36-355.37").run (emptyTlbState s0) =
        .ok () (emptyTlbState s0) := by
      cases h : (sv_w == 32 || Functions.xlen == 64)
      · rw [h] at hca; cases hca
      · simp only [sail_assert, PreSail.sail_assert, ↓reduceIte]; rfl
    by_cases hcan : (bits_of_virtaddr vAddr != sign_extend (m := 64) (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) ((fun x y => x - y) sv_w 1).toNat 0)) = true
    · simp only [hcan, ↓reduceIte] at hrun
      sail_step hrun => exc, sexc, hexc
      have ⟨hsexc, _, hexct⟩ := pureSail_translationException ac _ _ s exc sexc hexc
      rw [hsexc] at hrun
      left
      unfold translateAddr
      simp only [pure_bind, esm_bind_ok hm0, esm_bind_ok hp0, esm_bind_ok hep0, esm_bind_ok hmode0,
                 hbare_b, Bool.false_eq_true, ↓reduceIte, esm_bind_ok hsv0, esm_bind_ok hsatp0,
                 esm_bind_ok ha0, hcan, esm_bind_ok (hexct s0)]
      exact (pure_ok_iff.mp hrun).1 ▸ rfl
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte] at hrun
      sail_step hrun => m2, sm2, hm2; obtain ⟨hgm2, hsm2⟩ := readReg_ok_elim hm2; rw [hsm2] at hrun
      rw [hgm] at hgm2; cases hgm2
      sail_step hrun => m3, sm3, hm3; obtain ⟨hgm3, hsm3⟩ := readReg_ok_elim hm3; rw [hsm3] at hrun
      rw [hgm] at hgm3; cases hgm3
      have hmxr := (mstatus_get_fields_eq hctrl.mstatus hgm0 hgm).mxr
      have hsum := (mstatus_get_fields_eq hctrl.mstatus hgm0 hgm).sum
      sail_step hrun => tres, str, htres
      have hstr : str = s := by
        unfold translate at htres
        sail_step htres => lkup, slk, hlk
        rw [stateEq_lookup_TLB _ _ _ s lkup slk hlk] at htres
        cases lkup with
        | some pair => exact stateEq_translate_TLB_hit_svade hSvade _ _ _ _ _ _ _ _ pair.1 pair.2 s tres str htres
        | none => exact stateEq_translate_TLB_miss_svade hSvade _ _ _ _ _ _ _ _ _ s tres str htres
      rw [hstr] at hrun
      unfold translate at htres
      sail_step htres => lkup, slk, hlk
      have hslk : slk = s := stateEq_lookup_TLB _ _ _ s lkup slk hlk
      rw [hslk] at htres
      let vpn : BitVec (sv_w.toNat - 12) :=
        BitVec.setWidth (sv_w.toNat - 12)
          (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr)
            ((fun x y => x - y) sv_w 1).toNat 0) ((fun x y => x - y) sv_w 1).toNat Functions.pagesize_bits)
      cases lkup with
      | some pair =>
        rcases pair with ⟨idx, ent⟩
        have hlk0 : (lookup_TLB sv_w.toNat (zero_extend (m := 16) (satp_to_asid satp_v))
            (BitVec.setWidth (sv_w.toNat - 12) (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) ((fun x y => x - y) sv_w 1).toNat 0) ((fun x y => x - y) sv_w 1).toNat Functions.pagesize_bits))).run s0 =
            .ok (some (idx, ent)) s0 := by
          unfold lookup_TLB at hlk ⊢
          sail_step hlk => t, st, ht; obtain ⟨hgt, hst⟩ := readReg_ok_elim ht; rw [hst] at hlk
          have hhash_lt := tlb_hash_lt sv_w.toNat vpn
          dsimp only [vpn] at hhash_lt hlk ⊢
          let h_idx := tlb_hash sv_w.toNat
            (BitVec.setWidth (sv_w.toNat - 12)
              (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) (sv_w - 1).toNat 0)
                (sv_w - 1).toNat Functions.pagesize_bits))
          have h_idx_lt : h_idx < 64 := hhash_lt
          have hpair_spec : idx = h_idx ∧ t[h_idx]'h_idx_lt = some ent ∧
              match_TLB_Entry ent (zero_extend (satp_to_asid satp_v))
                (sign_extend (BitVec.setWidth (sv_w.toNat - 12)
                  (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) (sv_w - 1).toNat 0)
                    (sv_w - 1).toNat Functions.pagesize_bits))) = true := by
            have hlk_c : (match GetElem?.getElem! t h_idx with
              | none => (pure none : SailM (Option (Nat × TLB_Entry)))
              | some entry =>
                if match_TLB_Entry entry (zero_extend (satp_to_asid satp_v))
                    (sign_extend (BitVec.setWidth (sv_w.toNat - 12)
                      (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) (sv_w - 1).toNat 0)
                        (sv_w - 1).toNat Functions.pagesize_bits))) = true then
                  pure (some (h_idx, entry))
                else pure none).run s = .ok (some (idx, ent)) slk := hlk
            cases hopt : GetElem?.getElem! t h_idx with
            | none => rw [hopt] at hlk_c; simp at hlk_c
            | some e =>
              rw [hopt] at hlk_c
              by_cases hmc : match_TLB_Entry e (zero_extend (satp_to_asid satp_v))
                  (sign_extend (BitVec.setWidth (sv_w.toNat - 12)
                    (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) (sv_w - 1).toNat 0)
                      (sv_w - 1).toNat Functions.pagesize_bits))) = true
              · simp only [hmc, ↓reduceIte, pure_ok_iff, Option.some.injEq, Prod.mk.injEq] at hlk_c
                obtain ⟨⟨hi, he⟩, _⟩ := hlk_c
                subst he
                exact ⟨hi.symm, by simpa [h_idx_lt] using hopt, hmc⟩
              · simp only [hmc, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hlk_c
                cases hlk_c.1
          obtain ⟨hidx_eq, hget_ent, hmc_true⟩ := hpair_spec
          obtain ⟨t0, hgt0, hget0⟩ := htlb h_idx h_idx_lt ent ⟨t, hgt, hget_ent⟩
          simp only [esm_bind_ok (readReg_eval hgt0)]
          have hget0_bang : GetElem?.getElem! t0 h_idx = some ent := by simpa [h_idx_lt] using hget0
          change (match GetElem?.getElem! t0 h_idx with
            | none => (pure none : SailM (Option (Nat × TLB_Entry)))
            | some entry =>
              if match_TLB_Entry entry (zero_extend (satp_to_asid satp_v))
                  (sign_extend (BitVec.setWidth (sv_w.toNat - 12)
                    (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) (sv_w - 1).toNat 0)
                      (sv_w - 1).toNat Functions.pagesize_bits))) = true then
                pure (some (h_idx, entry))
              else pure none).run s0 = .ok (some (idx, ent)) s0
          rw [hget0_bang]
          simp only [hmc_true, ↓reduceIte, hidx_eq]; rfl
        left
        have hhit0 : (translate_TLB_hit sv_w.toNat (zero_extend (m := 16) (satp_to_asid satp_v)) vpn
            ac ep (_get_Mstatus_MXR m0 == 1#1) (_get_Mstatus_SUM m0 == 1#1) init_ext_ptw idx ent).run s0 = .ok tres s0 := by
          rw [hmxr, hsum] at htres
          unfold translate_TLB_hit at htres ⊢
          sail_step htres => pb, spb, hpb
          have hspb := stateEq_get_pte_pbmt _ s pb spb hpb; subst spb
          have hpb0 := get_pte_pbmt_transfer (s0 := s0) _ hpb
          sail_step htres => okp, sop, hop
          have hsop := stateEq_pte_permission_ok _ _ _ _ _ _ _ s okp sop hop; subst sop
          rw [esm_bind_ok hpb0, esm_bind_ok (pte_permission_ok_congr hctrl _ _ _ _ _ _ _ hop)]
          rcases okp with ⟨ok, ep_hit⟩
          dsimp only at htres ⊢
          cases ok with
          | false => exact (pure_ok_iff.mp htres).1 ▸ rfl
          | true =>
            simp only [↓reduceIte] at htres ⊢
            sail_step htres => up, sup, hup
            obtain ⟨hsup, hne_some⟩ := update_pte_svade_stateEq hSvade _ _ _ _ _ s up.1 up.2 sup hup
            subst sup
            rw [esm_bind_ok (update_pte_svade_congr hSvade hctrl _ _ _ _ _ hup)]
            rcases up with ⟨u_res, ep_u⟩
            dsimp only at htres ⊢
            cases u_res with
            | Err _ => exact (pure_ok_iff.mp htres).1 ▸ rfl
            | Ok opt =>
              cases opt with
              | none => exact (pure_ok_iff.mp htres).1 ▸ rfl
              | some p => exact absurd rfl (hne_some p)
        have htr0 : (translate sv_w.toNat (zero_extend (m := 16) (satp_to_asid satp_v))
            (BitVec.setWidth (if decide (sv_w.toNat = 32) = true then 22 else 44) (satp_to_ppn satp_v)) vpn
            ac ep (_get_Mstatus_MXR m0 == 1#1) (_get_Mstatus_SUM m0 == 1#1) init_ext_ptw).run s0 = .ok tres s0 := by
          unfold translate
          dsimp only at hlk0
          dsimp only [vpn] at hhit0 ⊢
          rw [esm_bind_ok hlk0]
          exact hhit0
        unfold translateAddr
        dsimp only [vpn] at htr0
        simp only [pure_bind, esm_bind_ok hm0, esm_bind_ok hp0, esm_bind_ok hep0, esm_bind_ok hmode0,
                   hbare_b, Bool.false_eq_true, ↓reduceIte, esm_bind_ok hsv0, esm_bind_ok hsatp0, esm_bind_ok ha0,
                   hcan, esm_bind_ok htr0]
        cases tres with
        | Ok _ => exact (pure_ok_iff.mp hrun).1 ▸ rfl
        | Err p =>
          sail_step hrun => exc, sexc, hexc
          have ⟨hsexc, _, hexct⟩ := pureSail_translationException ac p.1 p.2 s exc sexc hexc
          rw [hsexc] at hrun
          simp only [esm_bind_ok (hexct s0)]
          exact (pure_ok_iff.mp hrun).1 ▸ rfl
      | none =>
        right
        have hlk_e : (lookup_TLB sv_w.toNat (zero_extend (m := 16) (satp_to_asid satp_v)) vpn).run (emptyTlbState s0) =
            .ok none (emptyTlbState s0) := by
          unfold lookup_TLB
          have hget_e : (readReg Register.tlb).run (emptyTlbState s0) = .ok (Vector.replicate 64 none) (emptyTlbState s0) :=
            readReg_eval (by simp [emptyTlbState])
          rw [esm_bind_ok hget_e]
          have hlt := tlb_hash_lt sv_w.toNat vpn
          have hnone : GetElem?.getElem! (Vector.replicate 64 (none : Option TLB_Entry)) (tlb_hash sv_w.toNat vpn) = none := by
            simp [hlt]
          rw [hnone]; rfl
        have hsv_cast : (sv_w.toNat : Int) = sv_w := by
          rcases hsv_spec.2.1 with rfl | rfl | rfl | rfl <;> decide
        have hprot_root := hprot ac m0 p ep mode sv_w.toNat satp_v hgm0 hp0 hep0 hmode0 hbare (hsv_cast.symm ▸ hsv0) hsatp0
        have hprot_e := ptTreeProtectedAt_emptyTlb sv_w.toNat _ _ hprot_root
        have hppn_satp : (BitVec.setWidth (if decide (sv_w.toNat = 32) = true then 22 else 44) (satp_to_ppn satp_v)).toNat =
            (satp_to_ppn satp_v).toNat := by
          rw [BitVec.toNat_setWidth]
          apply Nat.mod_eq_of_lt
          have hlt := (satp_to_ppn satp_v).isLt
          exact Nat.lt_of_lt_of_eq hlt (by by_cases h32 : sv_w.toNat = 32 <;> simp [h32])
        have hmiss_e : (translate_TLB_miss sv_w.toNat (zero_extend (m := 16) (satp_to_asid satp_v))
            (BitVec.setWidth (if decide (sv_w.toNat = 32) = true then 22 else 44) (satp_to_ppn satp_v)) vpn
            ac ep (_get_Mstatus_MXR m0 == 1#1) (_get_Mstatus_SUM m0 == 1#1) init_ext_ptw).run (emptyTlbState s0) =
            .ok tres (emptyTlbState s0) := by
          rw [hmxr, hsum] at htres
          unfold translate_TLB_miss at htres ⊢
          sail_step htres => ptw, sptw, hptw
          have hsptw := stateEq_pt_walk _ _ _ _ _ _ _ _ _ _ s ptw sptw hptw; subst sptw
          have hptw_e := pt_walk_congr hctrl_se hmem.1 sv_w.toNat hsw _ ac ep _ _ _ _ _ _ (hppn_satp ▸ hprot_e) hptw
          rw [esm_bind_ok hptw_e]
          cases ptw with
          | Err _ => exact (pure_ok_iff.mp htres).1 ▸ rfl
          | Ok out =>
            rcases out with ⟨po, ep2⟩
            sail_step htres => pb, spb, hpb
            have hspb := stateEq_get_pte_pbmt _ s pb spb hpb; subst spb
            have hpb_e := get_pte_pbmt_transfer (s0 := emptyTlbState s0) _ hpb
            sail_step htres => up, sup, hup
            obtain ⟨hsup, hne_some⟩ := update_pte_svade_stateEq hSvade _ _ _ _ _ s up.1 up.2 sup hup
            subst sup
            rw [esm_bind_ok hpb_e, esm_bind_ok (update_pte_svade_congr hSvade hctrl_se _ _ _ _ _ hup)]
            rcases up with ⟨u_res, ep_u⟩
            dsimp only at htres ⊢
            cases u_res with
            | Err _ => exact (pure_ok_iff.mp htres).1 ▸ rfl
            | Ok opt =>
              cases opt with
              | none => exact (pure_ok_iff.mp htres).1 ▸ rfl
              | some p => exact absurd rfl (hne_some p)
        have htr_e : (translate sv_w.toNat (zero_extend (m := 16) (satp_to_asid satp_v))
            (BitVec.setWidth (if decide (sv_w.toNat = 32) = true then 22 else 44) (satp_to_ppn satp_v)) vpn
            ac ep (_get_Mstatus_MXR m0 == 1#1) (_get_Mstatus_SUM m0 == 1#1) init_ext_ptw).run (emptyTlbState s0) =
            .ok tres (emptyTlbState s0) := by
          unfold translate
          dsimp only [vpn] at hlk_e hmiss_e ⊢
          rw [esm_bind_ok hlk_e]
          exact hmiss_e
        unfold translateAddr
        dsimp only [vpn] at htr_e
        simp only [pure_bind, esm_bind_ok hm_e, esm_bind_ok hp_e, esm_bind_ok hep_e, esm_bind_ok hmode_e_r,
                   hbare_b, Bool.false_eq_true, ↓reduceIte, esm_bind_ok hsv_e, esm_bind_ok hsatp_e, esm_bind_ok ha_e,
                   hcan, esm_bind_ok htr_e]
        cases tres with
        | Ok _ => exact (pure_ok_iff.mp hrun).1 ▸ rfl
        | Err p =>
          sail_step hrun => exc, sexc, hexc
          have ⟨hsexc, _, hexct⟩ := pureSail_translationException ac p.1 p.2 s exc sexc hexc
          rw [hsexc] at hrun
          simp only [esm_bind_ok (hexct (emptyTlbState s0))]
          exact (pure_ok_iff.mp hrun).1 ▸ rfl

/-- `translateAddr` preserves the low 12 page-offset bits and yields a non-wrapping physical range
    for any sub-page access. -/
theorem translateAddr_same_page_offset
    (hSvade : Functions.plat_enable_dirty_update = false)
    (va : BitVec 64) (bytes : Nat) (ac : AccessType ext_access_type)
    (pa : BitVec 64) (pbmt : PBMT) (ep : ext_ptw) (s s' : State)
    (hsub : va.toNat % 4096 + bytes ≤ 4096)
    (hrun : (translateAddr (Virtaddr va) ac).run s = .ok (.Ok (Physaddr pa, pbmt, ep)) s') :
    pa.toNat + bytes ≤ 2 ^ 64 ∧
    ∀ k < bytes,
      (translateAddr (Virtaddr (BitVec.ofNat 64 (va.toNat + k))) ac).run s =
        .ok (.Ok (Physaddr (BitVec.ofNat 64 (pa.toNat + k)), pbmt, ep)) s := by
  have hs' : s' = s := stateEq_translateAddr_of_svade hSvade _ _ s _ s' hrun
  subst s'
  have hnowrap_va : va.toNat + bytes ≤ 2 ^ 64 := by have := va.isLt; omega
  unfold translateAddr at hrun
  simp only [pure_bind] at hrun
  sail_step hrun => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; subst sm
  sail_step hrun => p, sp, hp; have hsp := stateEq_cur_privilege s p sp hp; subst sp
  sail_step hrun => ep0, sep0, hep0; have hsep0 := stateEq_effectivePrivilege ac m p s ep0 sep0 hep0; subst sep0
  sail_step hrun => mode, smode, hmode_r; have hsmode := stateEq_translationMode ep0 s mode smode hmode_r; subst smode
  by_cases hbare : mode = .Bare
  · subst hbare
    simp only [show (SATPMode.Bare == SATPMode.Bare) = true by decide, ↓reduceIte,
               pure_ok_iff, Result.Ok.injEq, Prod.mk.injEq, Physaddr.injEq] at hrun
    obtain ⟨⟨hpa_raw, hpb_eq, hep_eq⟩, _⟩ := hrun
    subst hpb_eq; subst hep_eq
    have hpa_eq : pa = va := by simpa [bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend] using hpa_raw.symm
    subst hpa_eq
    refine ⟨hnowrap_va, fun k _ => ?_⟩
    unfold translateAddr
    simp [pure_bind, esm_bind_ok hm, esm_bind_ok hp, esm_bind_ok hep0, esm_bind_ok hmode_r,
          show (SATPMode.Bare == SATPMode.Bare) = true by decide,
          bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend]
  · have hbare_b : (mode == SATPMode.Bare) = false := by
      cases mode <;> first | exact absurd rfl hbare | rfl
    simp only [hbare_b, Bool.false_eq_true, ↓reduceIte] at hrun
    sail_step hrun => sv_w, ssv, hsv
    have hsv_spec := pureSail_satp_mode_width_forwards mode s sv_w ssv hsv
    have hssv := hsv_spec.1; subst ssv
    have hsw : sv_w.toNat = 32 ∨ sv_w.toNat = 39 ∨ sv_w.toNat = 48 ∨ sv_w.toNat = 57 := by
      rcases hsv_spec.2.1 with rfl | rfl | rfl | rfl <;> simp
    sail_step hrun => satp_v, ssatp, hsatp
    have hssatp := stateEq_get_satp sv_w.toNat s satp_v ssatp hsatp; subst ssatp
    sail_step hrun => _, sa, ha; have hsa := (sail_assert_ok_elim ha).2; subst sa
    by_cases hcan_b : (bits_of_virtaddr (Virtaddr va) != sign_extend (m := 64) (Sail.BitVec.extractLsb (bits_of_virtaddr (Virtaddr va)) ((fun x y => x - y) sv_w 1).toNat 0)) = true
    · simp only [hcan_b, ↓reduceIte] at hrun
      sail_step hrun => exc, sexc, hexc
      rw [(pureSail_translationException ac _ _).stateEq hexc] at hrun
      cases (pure_ok_iff.mp hrun).1
    · simp only [hcan_b, Bool.false_eq_true, ↓reduceIte] at hrun
      have hcan : va = sign_extend (m := 64) (Sail.BitVec.extractLsb va ((fun x y => x - y) sv_w 1).toNat 0) := by
        simpa [bits_of_virtaddr] using hcan_b
      sail_step hrun => m2, sm2, hm2; obtain ⟨hgm2, hsm2⟩ := readReg_ok_elim hm2; rw [hsm2] at hrun
      rw [hgm] at hgm2; cases hgm2
      sail_step hrun => m3, sm3, hm3; obtain ⟨hgm3, hsm3⟩ := readReg_ok_elim hm3; rw [hsm3] at hrun
      rw [hgm] at hgm3; cases hgm3
      sail_step hrun => tres, str, htres
      have hstr : str = s := by
        unfold translate at htres
        sail_step htres => lkup, slk, hlk
        rw [stateEq_lookup_TLB _ _ _ s lkup slk hlk] at htres
        cases lkup with
        | some pair => exact stateEq_translate_TLB_hit_svade hSvade _ _ _ _ _ _ _ _ pair.1 pair.2 s tres str htres
        | none => exact stateEq_translate_TLB_miss_svade hSvade _ _ _ _ _ _ _ _ _ s tres str htres
      subst str
      cases tres with
      | Err p =>
        sail_step hrun => exc, sexc, hexc
        rw [(pureSail_translationException ac p.1 p.2).stateEq hexc] at hrun
        cases (pure_ok_iff.mp hrun).1
      | Ok tup =>
        rcases tup with ⟨ppn, pbmt', ep'⟩
        simp only [pure_ok_iff, Result.Ok.injEq, Prod.mk.injEq, Physaddr.injEq] at hrun
        obtain ⟨⟨hpa_eq, hpb_eq, hep_eq⟩, _⟩ := hrun
        subst hpb_eq; subst hep_eq
        have hppn_lt : ppn.toNat < 2 ^ 44 := by
          have := ppn.isLt; rcases hsw with h | h | h | h <;> simp [h] at this <;> omega
        have hpow12 : (2 : Nat) ^ (((Functions.pagesize_bits : Int) - 1).toNat - 0 + 1) = 4096 := by decide
        have hpa_val : pa.toNat = ppn.toNat * 4096 + va.toNat % 4096 := by
          rw [← hpa_eq]
          simp only [bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
          rw [bv_happend_toNat]
          simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Nat.shiftRight_zero, hpow12]
          omega
        refine ⟨by omega, fun k hk => ?_⟩
        let vak := BitVec.ofNat 64 (va.toNat + k)
        have hvak_nat : vak.toNat = va.toNat + k := by
          simp [vak, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : va.toNat + k < 2 ^ 64)]
        have hhi_eq : vak.toNat / 4096 = va.toNat / 4096 := by omega
        have hbit_hi : ∀ i, 12 ≤ i → vak.getLsbD i = va.getLsbD i := by
          intro i hi
          simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
          have : 2 ^ i = 4096 * 2 ^ (i - 12) := calc
            2 ^ i = 2 ^ (12 + (i - 12)) := by congr 1; omega
            _ = 2 ^ 12 * 2 ^ (i - 12) := Nat.pow_add _ _ _
            _ = 4096 * 2 ^ (i - 12) := rfl
          rw [this, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhi_eq]
        have hsv_sub : (sv_w - 1).toNat = sv_w.toNat - 1 := by
          rcases hsv_spec.2.1 with rfl | rfl | rfl | rfl <;> decide
        have hvpn_eq :
            Sail.BitVec.extractLsb (Sail.BitVec.extractLsb vak (sv_w - 1).toNat 0) (sv_w - 1).toNat Functions.pagesize_bits =
            Sail.BitVec.extractLsb (Sail.BitVec.extractLsb va (sv_w - 1).toNat 0) (sv_w - 1).toNat Functions.pagesize_bits := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, Functions.pagesize_bits]
          by_cases hlt : i < (sv_w - 1).toNat - 12 + 1
          · simp only [hlt, decide_true, Bool.true_and]
            have hlt2 : 12 + i < (sv_w - 1).toNat - 0 + 1 := by omega
            simp only [hlt2, decide_true, Bool.true_and, Nat.zero_add]
            exact hbit_hi (12 + i) (by omega)
          · simp only [hlt, decide_false, Bool.false_and]
        have hcan_eq : (vak != sign_extend (m := 64) (Sail.BitVec.extractLsb vak (sv_w - 1).toNat 0)) = false := by
          have hse_vak : vak = sign_extend (m := 64) (Sail.BitVec.extractLsb vak (sv_w - 1).toNat 0) := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            by_cases h12 : i < 12
            · have hlt_w : i < (sv_w - 1).toNat - 0 + 1 := by
                rw [hsv_sub]; rcases hsw with h | h | h | h <;> omega
              simp only [sign_extend, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, hi,
                         decide_true, Bool.true_and, hlt_w, ↓reduceIte,
                         Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, Nat.zero_add]
            · have htop : (Sail.BitVec.extractLsb vak (sv_w - 1).toNat 0).msb =
                          (Sail.BitVec.extractLsb va (sv_w - 1).toNat 0).msb := by
                simp only [BitVec.msb_eq_getLsbD_last, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb]
                have hlast : 12 ≤ ((sv_w - 1).toNat - 0 + 1) - 1 := by
                  rw [hsv_sub]; rcases hsw with h | h | h | h <;> omega
                have hlt_l : ((sv_w - 1).toNat - 0 + 1) - 1 < (sv_w - 1).toNat - 0 + 1 := by omega
                simp only [hlt_l, decide_true, Bool.true_and, Nat.zero_add]
                exact hbit_hi _ hlast
              have hv_eq := congrArg (fun x => x.getLsbD i) hcan
              rw [hbit_hi i (by omega), hv_eq]
              simp only [sign_extend, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, hi,
                         decide_true, Bool.true_and, htop]
              by_cases hlt_w : i < (sv_w - 1).toNat - 0 + 1
              · simp only [hlt_w, ↓reduceIte, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb,
                           decide_true, Bool.true_and, Nat.zero_add]
                exact (hbit_hi i (by omega)).symm
              · simp only [hlt_w, ↓reduceIte]
          rw [← hse_vak]; simp
        have hpa_k : Physaddr (zero_extend (m := 64) (ppn +++ Sail.BitVec.extractLsb vak ((Functions.pagesize_bits : Int) - 1).toNat 0)) =
            Physaddr (BitVec.ofNat 64 (pa.toNat + k)) := by
          apply congrArg Physaddr; apply BitVec.eq_of_toNat_eq
          simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [bv_happend_toNat]
          simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Nat.shiftRight_zero, hpow12, hvak_nat, hpa_val]
          omega
        change (translateAddr (Virtaddr vak) ac).run s =
          .ok (.Ok (Physaddr (BitVec.ofNat 64 (pa.toNat + k)), pbmt', ep')) s
        simp only [bits_of_virtaddr] at htres
        unfold translateAddr
        simp only [pure_bind, esm_bind_ok hm, esm_bind_ok hp, esm_bind_ok hep0, esm_bind_ok hmode_r,
                   hbare_b, Bool.false_eq_true, ↓reduceIte, esm_bind_ok hsv, esm_bind_ok hsatp, esm_bind_ok ha,
                   bits_of_virtaddr, hcan_eq, Bool.false_eq_true, ↓reduceIte, hvpn_eq, esm_bind_ok htres, hpa_k]
        rfl

/-- Any `PointwiseTranslateOk` property lifts to `SubpageTranslateOk` under Svade (`hSvade`). -/
theorem translateAddr_subpage_bytes_sound
    {V P : BitVec 64 → Prop} {s : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (hpt : PointwiseTranslateOk V P s) :
    SubpageTranslateOk V P s := by
  intro va bytes ac pa pbmt ep s' _ hsub hvin hrun
  obtain ⟨hnowrap, hk⟩ := translateAddr_same_page_offset hSvade va bytes ac pa pbmt ep s s' hsub hrun
  exact ⟨hnowrap, fun k hkb => hpt _ ac _ pbmt ep s (hvin k hkb) (hk k hkb)⟩

/-- End-to-end translation soundness from `InitialVmemSafe` at any reachable state `s`. -/
theorem translateAddr_sound_of_vmemInv
    {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {s0 s : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (hinit : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
    (hdbg : s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl : CtrlRegsEq s0 s)
    (htlb : TlbSubset s0 s) (hmem : MemTagsEqOutside SandboxPAddr s0 s) :
    PointwiseTranslateOk SandboxVAddr SandboxPAddr s := by
  intro va ac pa pbmt ep s' hva hrun
  rcases (translateAddr_matches_s0_or_emptyTlb hSvade hdbg hpriv hctrl htlb hmem hinit.ptTreeProtected (Virtaddr va) ac _ s' hrun).2 with h0 | he
  · exact hinit.translateOk va ac pa pbmt ep s0 hva h0
  · exact hinit.emptyTlbTranslateOk va ac pa pbmt ep (emptyTlbState s0) hva he

/-- End-to-end reverse translation soundness for shared non-leakage regions. -/
theorem translateAddr_shared_of_vmemInv
    {SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop} {s0 s : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (hprot : PtTreeProtected SandboxPAddr s0)
    (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
    (hdbg : s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl : CtrlRegsEq s0 s)
    (htlb : TlbSubset s0 s) (hmem : MemTagsEqOutside SandboxPAddr s0 s) :
    ReverseTranslateOk SharedVAddr SharedPAddr s := by
  intro va ac pa pbmt ep s' hrun hpa
  rcases (translateAddr_matches_s0_or_emptyTlb hSvade hdbg hpriv hctrl htlb hmem hprot (Virtaddr va) ac _ s' hrun).2 with h0 | he
  · exact hshared.reverseTranslateOk va ac pa pbmt ep s0 h0 hpa
  · exact hshared.emptyTlbReverseTranslateOk va ac pa pbmt ep (emptyTlbState s0) he hpa

/-- Adapt `ReverseTranslateOk` directly to `LocalCapNonLeakage.SharedAddrTranslation`. -/
theorem reverseTranslateOk_to_sharedAddrTranslation
    {SharedVAddr SharedPAddr : BitVec 64 → Prop} :
    SharedAddrTranslation (ReverseTranslateOk SharedVAddr SharedPAddr) SharedVAddr SharedPAddr := by
  intro vaddr typ s s' pa pbmt ep hrev hrun hpa
  cases vaddr with | Virtaddr va =>
  cases pa with | Physaddr p =>
  exact hrev va typ p pbmt ep s' hrun hpa

private theorem translateAddr_bare_eq {vAddr : virtaddr} {ac : AccessType ext_access_type}
    {s : State} {pa : physaddr} {pbmt : PBMT} {ep : ext_ptw} {s' : State}
    (hb : ∀ p, (translationMode p).run s = .ok .Bare s)
    (hrun : (translateAddr vAddr ac).run s = .ok (.Ok (pa, pbmt, ep)) s') :
    bits_of_physaddr pa = bits_of_virtaddr vAddr := by
  unfold translateAddr at hrun
  simp only [pure_bind] at hrun
  sail_step hrun => m, sm, hm; rw [(readReg_ok_elim hm).2] at hrun
  sail_step hrun => p, sp, hp; rw [stateEq_cur_privilege s p sp hp] at hrun
  sail_step hrun => eff, seff, heff; rw [stateEq_effectivePrivilege ac m p s eff seff heff] at hrun
  rw [esm_bind_ok (hb eff)] at hrun
  simp only [show (SATPMode.Bare == SATPMode.Bare) = true by decide, ↓reduceIte,
             pure_ok_iff, Result.Ok.injEq, Prod.mk.injEq] at hrun
  simpa [bits_of_physaddr, zero_extend, Sail.BitVec.zeroExtend] using congrArg bits_of_physaddr hrun.1.1.symm

/-- In Bare translation mode (`satp.MODE = 0`), `InitialVmemSafe R R s0` holds automatically
    with no page-table-tree obligations. -/
theorem initialVmemSafe_of_bare (R : BitVec 64 → Prop) (s0 : State)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0) :
    InitialVmemSafe R R s0 := by
  have hbare_e : ∀ p, (translationMode p).run (emptyTlbState s0) = .ok .Bare (emptyTlbState s0) := by
    intro p
    have hctrl_e : CtrlRegsEq s0 (emptyTlbState s0) :=
      ⟨fun r hr => by
        have hne : (Register.tlb == r) = false :=
          beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isCtrlReg] at hr
        simp [emptyTlbState, Std.ExtDHashMap.get?_insert, hne],
       by unfold MstatusCtrlEq; simp [emptyTlbState, Std.ExtDHashMap.get?_insert]⟩
    exact translationMode_congr hctrl_e.symm p (hbare p)
  refine ⟨?_, ?_, ?_⟩
  · intro ac m p effPriv mode _ _ _ _ _ hm hne _ _
    rw [hbare effPriv] at hm; cases hm; exact absurd rfl hne
  · intro va ac pa pbmt ep s' hva hrun
    have heq : pa = va := by simpa [bits_of_virtaddr, bits_of_physaddr] using translateAddr_bare_eq hbare hrun
    exact heq ▸ hva
  · intro va ac pa pbmt ep s' hva hrun
    have heq : pa = va := by simpa [bits_of_virtaddr, bits_of_physaddr] using translateAddr_bare_eq hbare_e hrun
    exact heq ▸ hva

/-- In Bare translation mode, `InitialSharedVmemSafe R R s0` holds automatically. -/
theorem initialSharedVmemSafe_of_bare (R : BitVec 64 → Prop) (s0 : State)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0) :
    InitialSharedVmemSafe R R s0 := by
  have hbare_e : ∀ p, (translationMode p).run (emptyTlbState s0) = .ok .Bare (emptyTlbState s0) := by
    intro p
    have hctrl_e : CtrlRegsEq s0 (emptyTlbState s0) :=
      ⟨fun r hr => by
        have hne : (Register.tlb == r) = false :=
          beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isCtrlReg] at hr
        simp [emptyTlbState, Std.ExtDHashMap.get?_insert, hne],
       by unfold MstatusCtrlEq; simp [emptyTlbState, Std.ExtDHashMap.get?_insert]⟩
    exact translationMode_congr hctrl_e.symm p (hbare p)
  refine ⟨?_, ?_⟩
  · intro va ac pa pbmt ep s' hrun hpa
    have heq : pa = va := by simpa [bits_of_virtaddr, bits_of_physaddr] using translateAddr_bare_eq hbare hrun
    exact heq.symm ▸ hpa
  · intro va ac pa pbmt ep s' hrun hpa
    have heq : pa = va := by simpa [bits_of_virtaddr, bits_of_physaddr] using translateAddr_bare_eq hbare_e hrun
    exact heq.symm ▸ hpa

end CheriProofs
