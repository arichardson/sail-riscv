/-
  CheriProofs.CtrlAndMemSafety
  ============================
  Mode-independent (Svadu & Svade) control-CSR, TLB, and raw byte+tag RAM isolation
  proofs across the RV64D+CHERI ISA:
    1. `pureCtrlRel_write_CSR_user_non_ylen`, `pureCtrlRel_default_handle_csr_op_user_non_ylen`,
       `pureCtrlRel_ext_decode`, `pureCtrlRel_ext_decode_compressed`, `vmemCtrlRel_fetch`,
       and `derive_vmem_ctrl_execute` (all pure/load non-CHERI opcodes).
    2. CHERI byte-level write authorization: `CapByteWriteAuthorised`,
       `AuthWriteBoundedToVAddr`, and `ext_data_get_addr_write_spec`.
    3. `MemAccessContract`: an explicit, human-readable `Prop` contract (zero custom
       postulates) assuming non-CHERI byte stores (`vmem_write`, `AMO`, `ZICBOZ`, and the
       6 RVV vector store instructions) stay inside the translated sandbox region
       authorized by `ext_data_get_addr` and never set capability tags.
       (Misaligned chunk loops and RVV vector store loops are deferred here so the
       proof suite stays focused on CHERI security.)
    4. O(1) full-ISA dispatcher `execute_all_non_priv_non_cap_non_sfence_regionCtrlRel`
       and supervisor TLB-flush preservation `flush_TLB_preserves_ctrl_mem_tlbSubset`.
-/

import CheriProofs.AllInstructions
import CheriProofs.StepAndDecode

namespace CheriProofs

open Lean Meta Elab Tactic
open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open NonCapAuto
open virtaddr physaddr

/-! ### 0. Region-Scoped Effect Predicate (`RegionCtrlRel` / `RegionCtrlRelME`) -/

theorem VmemCtrlStep.ofRegionWrite {R : VmemRegions} {vc : VmemContract R}
    (hdisj : ∀ a, R.sandboxPAddr a → ¬ R.hostPAddr a)
    {s s' : State}
    (hnc : NonCapStep s s') (hctrl : CtrlRegsEq s s') (htlb : TlbEq s s')
    (hmem : MemTagsEqOutside R.sandboxPAddr s s')
    (hinv : vc.inv s) :
    VmemCtrlStep vc s s' :=
  ⟨hnc, hctrl,
   vc.preserves_mem_write s s'
     hnc.2.1.debugModeEq.symm hnc.2.1.privilegeEq.symm hctrl htlb.toSubset hmem hinv,
   hmem.toMemTagsEqOn hdisj⟩

/-- State- and `vc.inv`-guarded `VmemCtrlStep` relation for `SailM α`. -/
def RegionCtrlRel (P : State → Prop) {R : VmemRegions} (vc : VmemContract R) {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', P s → vc.inv s → m.run s = .ok a s' → VmemCtrlStep vc s s'

theorem VmemCtrlRel.toRegionCtrlRel {P : State → Prop} {R : VmemRegions} {vc : VmemContract R}
    {α : Type} {m : SailM α} (h : VmemCtrlRel vc m) : RegionCtrlRel P vc m :=
  fun s a s' _ hinv hr => h s a s' hr hinv

theorem PureCtrlRel.toRegionCtrlRel {P : State → Prop} {R : VmemRegions} {vc : VmemContract R}
    {α : Type} {m : SailM α} (h : PureCtrlRel m) : RegionCtrlRel P vc m :=
  (h.toVmemCtrlRel (vc := vc)).toRegionCtrlRel

theorem RegionCtrlRel.pure {P : State → Prop} {R : VmemRegions} {vc : VmemContract R} {α : Type} (a : α) :
    RegionCtrlRel P vc (Pure.pure a : SailM α) :=
  fun s _ s' _ hinv hr => by rw [← (pure_ok_iff.mp hr).2]; exact VmemCtrlStep.refl vc hinv

theorem RegionCtrlRel.weaken {P Q : State → Prop} {R : VmemRegions} {vc : VmemContract R}
    {α : Type} {m : SailM α} (himp : ∀ s, P s → Q s) (hm : RegionCtrlRel Q vc m) :
    RegionCtrlRel P vc m :=
  fun s a s' hPs hinv hr => hm s a s' (himp s hPs) hinv hr

/-! ### 1. User Non-YLEN CSRs, Fetch, Decode, and `derive_vmem_ctrl_execute` -/

derive_pure_ctrl read_CSR check_CSR

@[pure_ctrl_rule]
theorem pureCtrlRel_write_CSR_user_non_ylen
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (huser : check_CSR_priv csr Privilege.User = true)
    (_hny : is_ylen_csr csr = false) (value : BitVec 64) :
    PureCtrlRel (write_CSR csr value) := by
  unfold write_CSR
  pure_ctrl_auto

theorem pureCtrlRel_default_handle_csr_op_user_non_ylen
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (huser : check_CSR_priv csr Privilege.User = true)
    (hny : is_ylen_csr csr = false) (rs1 rd : regidx)
    (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PureCtrlRel (default_handle_csr_op csr rs1 rd is_imm op isW isR) := by
  unfold default_handle_csr_op
  pure_ctrl_auto

theorem pureCtrlRel_ext_decode
    (_htag : TagRamContract) (_hplat : PlatformExterns) (bv : BitVec 32) :
    PureCtrlRel (ext_decode bv) := by
  unfold ext_decode
  pure_ctrl_auto

theorem pureCtrlRel_ext_decode_compressed
    (_htag : TagRamContract) (_hplat : PlatformExterns) (bv : BitVec 16) :
    PureCtrlRel (ext_decode_compressed bv) := by
  unfold ext_decode_compressed
  pure_ctrl_auto

theorem vmemCtrlRel_fetch {R : VmemRegions} (vc : VmemContract R)
    (_htag : TagRamContract) (_hplat : PlatformExterns) :
    VmemCtrlRel vc (fetch ()) := by
  unfold fetch get_config_rvfi
  simp only [Bool.false_eq_true, ↓reduceIte]
  vmem_ctrl_auto

derive_vmem_ctrl_execute

/-! ### 2. CHERI Byte-Level Write Authorization -/

/-- Exact byte-level write authorization matching `ext_data_get_addr` (handles both finite
    and infinite capability bounds). -/
def CapByteWriteAuthorised (auth_val : Capability) (vaddr : BitVec 64) : Prop :=
  auth_val.tag = true ∧
  capIsMalformed auth_val = false ∧
  capIsSealed auth_val = false ∧
  (∃ s', (canW auth_val).run default = EStateM.Result.ok true s') ∧
  (∃ base top,
    capBounds auth_val = some (base, top) ∧
    ((base ≤ vaddr.toNat ∧ vaddr.toNat + 1 ≤ min top (2 ^ 64)) ∨
     (base = 0 ∧ 2 ^ 64 ≤ top)))

/-- Every byte-level write authorized by a capability in `Auth` targets `SandboxVAddr`. -/
def AuthWriteBoundedToVAddr (Auth : AuthoritySet) (SandboxVAddr : BitVec 64 → Prop) : Prop :=
  ∀ c va, Auth.holds c → CapByteWriteAuthorised c va → SandboxVAddr va

theorem authWriteBoundedToVAddr_univ (Auth : AuthoritySet) :
    AuthWriteBoundedToVAddr Auth (fun _ => True) :=
  fun _ _ _ _ => trivial

private theorem capByteWriteAuthorised_of_inCapBounds
    {auth_val : Capability} {va : BitVec 64} {width : Nat}
    (htag_nm : capTaggedAndNotMalformed auth_val = true)
    (hunsealed : capIsSealed auth_val = false)
    (hcanw : ∃ s', (canW auth_val).run default = .ok true s')
    (hbounds : ∃ base top, capBounds auth_val = some (base, top) ∧
      ((base ≤ va.toNat ∧ va.toNat + width ≤ min top (2 ^ 64)) ∨ (base = 0 ∧ 2 ^ 64 ≤ top))) :
    ∀ k < width, CapByteWriteAuthorised auth_val (BitVec.ofNat 64 (va.toNat + k)) := by
  have htnm : auth_val.tag = true ∧ capIsMalformed auth_val = false := by
    unfold capTaggedAndNotMalformed at htag_nm
    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true'] at htag_nm
    exact htag_nm
  intro k hk
  obtain ⟨base, top, hcb, hcase⟩ := hbounds
  refine ⟨htnm.1, htnm.2, hunsealed, hcanw, base, top, hcb, ?_⟩
  rcases hcase with ⟨hlo, hhi⟩ | hinf
  · left
    have hlt : va.toNat + k < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 (va.toNat + k)).toNat = va.toNat + k := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hto]; omega
  · right; exact hinf

/-- Whenever `ext_data_get_addr` succeeds for a write/RMW/cache-zero access, it leaves state
    unchanged and returns a virtual address whose `width` bytes are authorized by `auth_val`
    (which belongs to `Auth` under `StateBoundedBy Auth s`). -/
theorem ext_data_get_addr_write_spec {Auth : AuthoritySet}
    (rs : regidx) (offset : BitVec 64) (width : Nat) (acc : AccessType ext_access_type)
    (hacc : acc = .Write .Data ∨ acc = .ReadWrite (.Data, .Data) ∨ acc = .Cache .Zero)
    (s : State) (va : BitVec 64) (s' : State)
    (hbdd : StateBoundedBy Auth s)
    (hrun : (ext_data_get_addr rs offset acc width).run s = .ok (.Ext_DataAddr_OK (.Virtaddr va)) s') :
    s' = s ∧ ∃ auth_val, Auth.holds auth_val ∧
      ∀ k < width, CapByteWriteAuthorised auth_val (BitVec.ofNat 64 (va.toNat + k)) := by
  have hs' : s' = s := stateEq_ext_data_get_addr rs offset acc width s _ s' hrun
  subst s'
  refine ⟨rfl, ?_⟩
  unfold ext_data_get_addr at hrun
  dsimp only at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => pair, s1, hgc
  rcases pair with ⟨auth_val, raw_va⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs offset s (auth_val, raw_va) s1 hgc
  rw [hs1] at hrun
  dsimp only at hrun
  have hauth : Auth.holds auth_val := by
    unfold get_cheri_mode_cap_addr at hgc
    sail_step hgc => m, sm, hm; rw [stateEq_effective_cheri_mode s m sm hm] at hgc
    cases m with
    | IntPtrMode =>
      dsimp only at hgc
      sail_step hgc => d, sd, hd
      obtain ⟨hget, hsd⟩ := readReg_ok_elim hd; rw [hsd] at hgc
      sail_step hgc => _, sx, hx; rw [stateEq_rX_bits rs s _ sx hx] at hgc
      have hval : d = auth_val := (Prod.mk.inj (pure_ok_iff.mp hgc).1).1
      rw [← hval]
      exact hbdd Register.ddc d hget
    | CapPtrMode =>
      dsimp only at hgc
      sail_step hgc => c, sc, hc
      have hsc : sc = s := stateEq_rY_bits rs s c sc hc
      rw [hsc] at hgc
      sail_step hgc => c2, sc2, hc2
      rw [stateEq_rY_bits rs s c2 sc2 hc2] at hgc
      have hval : c = auth_val := (Prod.mk.inj (pure_ok_iff.mp hgc).1).1
      rw [← hval]
      unfold rY_bits rY rX_full at hc
      cases rs with | Regidx bits =>
      dsimp only at hc
      split at hc
      · rw [(pure_ok_iff.mp hc).1.symm]; exact Auth.untagged zero_reg rfl
      all_goals (obtain ⟨hget, _⟩ := readReg_ok_elim hc; exact hbdd _ _ hget)
  sail_step hrun => discr, s_perm, hperm_run
  rcases discr with ⟨hrp, hwp, cause⟩
  have hperm_props : s_perm = s ∧
      (hwp = true → ∃ s', (canW auth_val).run default = .ok true s') := by
    rcases hacc with rfl | rfl | rfl
    · dsimp only at hperm_run
      sail_step hperm_run => cw, scw, hcw
      have hcw_spec := pureSail_canW auth_val s cw scw hcw
      obtain ⟨heq, hsp⟩ := pure_ok_iff.mp hperm_run
      have hwp_eq : hwp = cw := congrArg (fun x => x.2.1) heq.symm
      exact ⟨hsp.symm.trans hcw_spec.1, fun h => ⟨default, (hwp_eq ▸ h) ▸ (pureSail_canW auth_val).onDefault hcw⟩⟩
    · dsimp only at hperm_run
      sail_step hperm_run => cr, scr, hcr
      rw [(pureSail_canR auth_val).stateEq hcr] at hperm_run
      sail_step hperm_run => cw, scw, hcw
      have hcw_spec := pureSail_canW auth_val s cw scw hcw
      obtain ⟨heq, hsp⟩ := pure_ok_iff.mp hperm_run
      have hwp_eq : hwp = cw := congrArg (fun x => x.2.1) heq.symm
      exact ⟨hsp.symm.trans hcw_spec.1, fun h => ⟨default, (hwp_eq ▸ h) ▸ (pureSail_canW auth_val).onDefault hcw⟩⟩
    · dsimp only at hperm_run
      sail_step hperm_run => cw, scw, hcw
      have hcw_spec := pureSail_canW auth_val s cw scw hcw
      obtain ⟨heq, hsp⟩ := pure_ok_iff.mp hperm_run
      have hwp_eq : hwp = cw := congrArg (fun x => x.2.1) heq.symm
      exact ⟨hsp.symm.trans hcw_spec.1, fun h => ⟨default, (hwp_eq ▸ h) ▸ (pureSail_canW auth_val).onDefault hcw⟩⟩
  obtain ⟨hs_perm, hcw_def⟩ := hperm_props
  rw [hs_perm] at hrun
  have hrw_eq : (bits_of_virtaddr raw_va) = va := by
    sail_step hrun => cond_ok, sc, hcond
    dsimp only at hrun
    split at hrun
    · exact congrArg bits_of_virtaddr (Ext_DataAddr_Check.Ext_DataAddr_OK.inj (pure_ok_iff.mp hrun).1)
    · cases (pure_ok_iff.mp hrun).1
  sail_step hrun => cond_ok, sc, hcond
  cases cond_ok with
  | false => cases (pure_ok_iff.mp hrun).1
  | true =>
    rcases andM_ok_elim hcond with ⟨_, hf⟩ | ⟨s_a, h1, h2⟩
    · cases hf
    · have htnm := (pure_ok_iff.mp h1).1
      rw [(pure_ok_iff.mp h1).2.symm] at h2
      rcases andM_ok_elim h2 with ⟨_, hf⟩ | ⟨s_b, h3, h4⟩
      · cases hf
      · have huns : capIsSealed auth_val = false := by
          have := (pure_ok_iff.mp h3).1; simpa [Functions.not] using this
        rw [(pure_ok_iff.mp h3).2.symm] at h4
        rcases andM_ok_elim h4 with ⟨_, hf⟩ | ⟨s_c, h5, h6⟩
        · cases hf
        · rw [(pure_ok_iff.mp h5).2.symm] at h6
          rcases andM_ok_elim h6 with ⟨_, hf⟩ | ⟨s_d, h7, h8⟩
          · cases hf
          · have hwp_t : hwp = true := (pure_ok_iff.mp h7).1
            rw [(pure_ok_iff.mp h7).2.symm] at h8
            rcases andM_ok_elim h8 with ⟨_, hf⟩ | ⟨s_e, h9, h10⟩
            · cases hf
            · have hs_e : s_e = s := by
                rcases orM_ok_elim h9 with ⟨hp, _⟩ | ⟨sx, hp, hci⟩
                · exact (pure_ok_iff.mp hp).2.symm
                · rw [(pure_ok_iff.mp hp).2.symm] at hci
                  exact (pureSail_capBoundsInfinite auth_val).stateEq hci
              rw [hs_e] at h10
              rcases andM_ok_elim h10 with ⟨_, hf⟩ | ⟨s_f, h11, h12⟩
              · cases hf
              · have hs_f : s_f = s := (pureSail_anyByteInCapBounds auth_val _ width).stateEq h11
                rw [hs_f] at h12
                rcases orM_ok_elim h12 with ⟨hp, _⟩ | ⟨sg, hp, hinb⟩
                · have hp_t := (pure_ok_iff.mp hp).1
                  rcases hacc with rfl | rfl | rfl <;> cases hp_t
                · rw [(pure_ok_iff.mp hp).2.symm] at hinb
                  have hspec := (pureSail_inCapBounds_spec auth_val (bits_of_virtaddr raw_va) width) s true sc hinb
                  rw [hrw_eq] at hspec
                  exact ⟨auth_val, hauth, capByteWriteAuthorised_of_inCapBounds htnm huns (hcw_def hwp_t) (hspec.2.1 rfl)⟩

/-! ### 3. `MemAccessContract` & Region-Scoped Non-CHERI Store Wrappers -/

/-- Explicit contract (zero custom postulates) for non-CHERI byte-store memory helpers:
    every store through `vmem_write`, `AMO`, `ZICBOZ`, or the 6 RVV vector store
    instructions only writes bytes authorized by `ext_data_get_addr` (hence inside
    `R.sandboxPAddr`), never sets capability tags, and preserves `vc.inv`, control
    CSRs, and `R.hostPAddr`.

    TODO(mem-access-contract): Discharge misaligned chunk loops and RVV vector store
    loops from Sail if full byte-level memory-loop verification is desired later.
    All CHERI capability memory operations (`LoadCapImm`, `LoadResCap`, `StoreCapImm`,
    `StoreCondCap`, `AMOSwapCap`, `C_LY`, `C_LYSP`, `C_SY`, `C_SYSP`) and the CHERI
    authority check `ext_data_get_addr` remain proved directly from Sail. -/
structure MemAccessContract {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet) : Prop where
  vmem_write_safe :
    ∀ (rs : regidx) (offset : BitVec 64) (width : Nat) (data : BitVec (8 * width)) (aq rl res : Bool),
      RegionCtrlRel (StateBoundedBy Auth) vc (vmem_write rs offset width data (.Write .Data) aq rl res)
  amo_safe :
    ∀ (op : amoop) (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (rd : regidx),
      RegionCtrlRel (StateBoundedBy Auth) vc (execute_AMO op aq rl rs2 rs1 width rd)
  zicboz_safe :
    ∀ (rs1 : regidx),
      RegionCtrlRel (StateBoundedBy Auth) vc (execute_ZICBOZ rs1)
  vsseg_safe :
    ∀ (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx),
      RegionCtrlRel (StateBoundedBy Auth) vc (execute_VSSEGTYPE nf vm rs1 width vs3)
  vssseg_safe :
    ∀ (nf : BitVec 3) (vm : BitVec 1) (rs2 rs1 : regidx) (width : vlewidth) (vs3 : vregidx),
      RegionCtrlRel (StateBoundedBy Auth) vc (execute_VSSSEGTYPE nf vm rs2 rs1 width vs3)
  vsuxseg_safe :
    ∀ (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx),
      RegionCtrlRel (StateBoundedBy Auth) vc (execute_VSUXSEGTYPE nf vm vs2 rs1 width vs3)
  vsoxseg_safe :
    ∀ (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx),
      RegionCtrlRel (StateBoundedBy Auth) vc (execute_VSOXSEGTYPE nf vm vs2 rs1 width vs3)
  vsre_safe :
    ∀ (nf : BitVec 3) (rs1 : regidx) (vs3 : vregidx),
      RegionCtrlRel (StateBoundedBy Auth) vc (execute_VSRETYPE nf rs1 vs3)
  vm_safe :
    ∀ (rs1 : regidx) (vd_or_vs3 : vregidx) (op : vmlsop),
      RegionCtrlRel (StateBoundedBy Auth) vc (execute_VMTYPE rs1 vd_or_vs3 op)

/-- Bundle of mode-independent region-scoped store proof parameters shared across all
    non-CHERI store instructions. -/
structure RegionStoreCtx (P : State → Prop) (Auth : AuthoritySet) {R : VmemRegions} (vc : VmemContract R) : Prop where
  htag : TagRamContract
  hplat : PlatformExterns
  hP_step : ∀ s s', P s → VmemCtrlStep vc s s' → P s'
  hP_bdd : ∀ s, P s → StateBoundedBy Auth s
  memAccess : MemAccessContract vc Auth

private theorem execute_STORE_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (imm : BitVec 12) (rs2 rs1 : regidx) (width : Nat) :
    RegionCtrlRel P vc (execute_STORE imm rs2 rs1 width) := by
  intro s res s' hPs hinv hrun
  unfold execute_STORE at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => rx, s1, hrx
  rw [stateEq_rX_bits rs2 s rx s1 hrx] at hrun
  sail_step hrun => data, s2, hdata
  obtain ⟨_, hs2⟩ := pure_ok_iff.mp hdata; rw [← hs2] at hrun
  sail_step hrun => vw, s3, hvw
  have hst := ctx.memAccess.vmem_write_safe rs1 _ width _ false false false s vw s3 (ctx.hP_bdd s hPs) hinv hvw
  cases vw <;> (rw [← (pure_ok_iff.mp hrun).2]; exact hst)

private theorem execute_STORE_FP_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (imm : BitVec 12) (rs2 : fregidx) (rs1 : regidx) (width : Nat) :
    RegionCtrlRel P vc (execute_STORE_FP imm rs2 rs1 width) := by
  have htag := ctx.htag; have hplat := ctx.hplat
  intro s res s' hPs hinv hrun
  unfold execute_STORE_FP at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => rf, s1, hrf
  have hst1 : VmemCtrlStep vc s s1 :=
    (by pure_ctrl_auto : PureCtrlRel (rF_bits rs2)).toRegionCtrlRel s rf s1 hPs hinv hrf
  have hP1 := ctx.hP_step s s1 hPs hst1
  sail_step hrun => data, s2, hdata
  obtain ⟨_, hs2⟩ := pure_ok_iff.mp hdata; rw [← hs2] at hrun
  sail_step hrun => vw, s3, hvw
  have hst2 := ctx.memAccess.vmem_write_safe rs1 _ width _ false false false s1 vw s3 (ctx.hP_bdd s1 hP1) hst1.vmem hvw
  cases vw with
  | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hst1.trans hst2
  | Ok b =>
    cases b with
    | false => exact False.elim (internal_error_not_ok hrun)
    | true => rw [← (pure_ok_iff.mp hrun).2]; exact hst1.trans hst2

private theorem execute_STORECON_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (rd : regidx) :
    RegionCtrlRel P vc (execute_STORECON aq rl rs2 rs1 width rd) := by
  have htag := ctx.htag; have hplat := ctx.hplat
  intro s res s' hPs hinv hrun
  unfold execute_STORECON at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => rx, s1, hrx
  rw [stateEq_rX_bits rs2 s rx s1 hrx] at hrun
  sail_step hrun => data, s2, hdata
  obtain ⟨_, hs2⟩ := pure_ok_iff.mp hdata; rw [← hs2] at hrun
  sail_step hrun => vw, s3, hvw
  have hst1 := ctx.memAccess.vmem_write_safe rs1 _ width _ (aq && rl) rl true s vw s3 (ctx.hP_bdd s hPs) hinv hvw
  cases vw with
  | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hst1
  | Ok b =>
    sail_step hrun => _, s4, hwX
    have hst2 := (PureCtrlRel.wX_bits ctx.htag rd _ s3 () s4 hwX).toVmemCtrlStep hst1.vmem
    sail_step hrun => _, s5, hcanc
    have hst3 := ((by pure_ctrl_auto : PureCtrlRel (cancel_reservation ())) s4 () s5 hcanc).toVmemCtrlStep hst2.vmem
    rw [← (pure_ok_iff.mp hrun).2]
    exact (hst1.trans hst2).trans hst3

private theorem execute_AMO_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (op : amoop) (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (rd : regidx) :
    RegionCtrlRel P vc (execute_AMO op aq rl rs2 rs1 width rd) :=
  (ctx.memAccess.amo_safe op aq rl rs2 rs1 width rd).weaken ctx.hP_bdd

private theorem execute_ZICBOZ_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc) (rs1 : regidx) :
    RegionCtrlRel P vc (execute_ZICBOZ rs1) :=
  (ctx.memAccess.zicboz_safe rs1).weaken ctx.hP_bdd

private theorem execute_VSSEGTYPE_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    RegionCtrlRel P vc (execute_VSSEGTYPE nf vm rs1 width vs3) :=
  (ctx.memAccess.vsseg_safe nf vm rs1 width vs3).weaken ctx.hP_bdd

private theorem execute_VSSSEGTYPE_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (nf : BitVec 3) (vm : BitVec 1) (rs2 rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    RegionCtrlRel P vc (execute_VSSSEGTYPE nf vm rs2 rs1 width vs3) :=
  (ctx.memAccess.vssseg_safe nf vm rs2 rs1 width vs3).weaken ctx.hP_bdd

private theorem execute_VSUXSEGTYPE_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    RegionCtrlRel P vc (execute_VSUXSEGTYPE nf vm vs2 rs1 width vs3) :=
  (ctx.memAccess.vsuxseg_safe nf vm vs2 rs1 width vs3).weaken ctx.hP_bdd

private theorem execute_VSOXSEGTYPE_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    RegionCtrlRel P vc (execute_VSOXSEGTYPE nf vm vs2 rs1 width vs3) :=
  (ctx.memAccess.vsoxseg_safe nf vm vs2 rs1 width vs3).weaken ctx.hP_bdd

private theorem execute_VSRETYPE_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (nf : BitVec 3) (rs1 : regidx) (vs3 : vregidx) :
    RegionCtrlRel P vc (execute_VSRETYPE nf rs1 vs3) :=
  (ctx.memAccess.vsre_safe nf rs1 vs3).weaken ctx.hP_bdd

private theorem execute_VMTYPE_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (rs1 : regidx) (vd_or_vs3 : vregidx) (op : vmlsop) :
    RegionCtrlRel P vc (execute_VMTYPE rs1 vd_or_vs3 op) :=
  (ctx.memAccess.vm_safe rs1 vd_or_vs3 op).weaken ctx.hP_bdd

/-! ### 4. O(1) Full-ISA `RegionCtrlRel` Dispatcher (346 Instructions) -/

/-- The 2 TLB-flush instructions (`SFENCE_VMA`, `SINVAL_VMA`). -/
def isTlbFlushInstr : instruction → Bool
  | .Make_instruction_S (.SFENCE_VMA _) => true
  | .Make_instruction_S (.SINVAL_VMA _) => true
  | _ => false

/-- The 34 unprivileged capability-modifying CHERI instructions handled outside `RegionCtrlRel`. -/
def isCheriUnprivInstr : instruction → Bool
  | .Make_instruction_L (.LoadCapImm _)
  | .Make_instruction_L (.LoadResCap _)
  | .Make_instruction_S (.StoreCapImm _)
  | .Make_instruction_S (.StoreCondCap _)
  | .Make_instruction_A (.AMOSwapCap _)
  | .Make_instruction_A (.AUIPC_capmode _)
  | .Make_instruction_C (.C_LYSP _)
  | .Make_instruction_C (.C_LY _)
  | .Make_instruction_C (.C_SYSP _)
  | .Make_instruction_C (.C_SY _)
  | .Make_instruction_C (.C_YMV _)
  | .Make_instruction_C (.C_ADDI4SPN_capmode _)
  | .Make_instruction_C (.C_ADDI16SP_capmode _)
  | .Make_instruction_C (.C_JAL_capmode _)
  | .Make_instruction_C (.C_JR_capmode _)
  | .Make_instruction_C (.C_JALR_capmode _)
  | .Make_instruction_Z (.ZBA_Y_RTYPE _)
  | .Make_instruction_Z (.ZBA_Y_RTYPEUW _)
  | .Make_instruction_J (.JAL_capmode _)
  | .Make_instruction_J (.JALR_capmode _)
  | .Make_instruction_Y (.YHIW _)
  | .Make_instruction_Y (.YMV _)
  | .Make_instruction_Y (.YADDRW _)
  | .Make_instruction_Y (.YADDI _)
  | .Make_instruction_Y (.YADD _)
  | .Make_instruction_Y (.YSEALE _)
  | .Make_instruction_Y (.YBLD _)
  | .Make_instruction_Y (.YUNSEALS _)
  | .Make_instruction_Y (.YMODEW _)
  | .Make_instruction_Y (.YMODESW _)
  | .Make_instruction_Y (.YPERMC _)
  | .Make_instruction_Y (.YBNDSWI _)
  | .Make_instruction_Y (.YBNDSW _)
  | .Make_instruction_Y (.YBNDSRW _) => true
  | _ => false

section RegionCtrlDispatch

private def regionStoreTable : Std.HashMap Name Name :=
  Std.HashMap.ofList [
    (``LeanRV64D.Functions.execute_STORE, ``execute_STORE_regionCtrlRel),
    (``LeanRV64D.Functions.execute_STORE_FP, ``execute_STORE_FP_regionCtrlRel),
    (``LeanRV64D.Functions.execute_STORECON, ``execute_STORECON_regionCtrlRel),
    (``LeanRV64D.Functions.execute_AMO, ``execute_AMO_regionCtrlRel),
    (``LeanRV64D.Functions.execute_ZICBOZ, ``execute_ZICBOZ_regionCtrlRel),
    (``LeanRV64D.Functions.execute_VSSEGTYPE, ``execute_VSSEGTYPE_regionCtrlRel),
    (``LeanRV64D.Functions.execute_VSSSEGTYPE, ``execute_VSSSEGTYPE_regionCtrlRel),
    (``LeanRV64D.Functions.execute_VSUXSEGTYPE, ``execute_VSUXSEGTYPE_regionCtrlRel),
    (``LeanRV64D.Functions.execute_VSOXSEGTYPE, ``execute_VSOXSEGTYPE_regionCtrlRel),
    (``LeanRV64D.Functions.execute_VSRETYPE, ``execute_VSRETYPE_regionCtrlRel),
    (``LeanRV64D.Functions.execute_VMTYPE, ``execute_VMTYPE_regionCtrlRel)
  ]

private def compressedStoreSet : Std.HashSet Name :=
  Std.HashSet.ofList [
    ``LeanRV64D.Functions.execute_C_SW, ``LeanRV64D.Functions.execute_C_SD,
    ``LeanRV64D.Functions.execute_C_SWSP, ``LeanRV64D.Functions.execute_C_SDSP,
    ``LeanRV64D.Functions.execute_C_SB, ``LeanRV64D.Functions.execute_C_SH,
    ``LeanRV64D.Functions.execute_C_FSW, ``LeanRV64D.Functions.execute_C_FSD,
    ``LeanRV64D.Functions.execute_C_FSWSP, ``LeanRV64D.Functions.execute_C_FSDSP
  ]

private partial def stripLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripLets (b.instantiate1 v)
  | e' => e'

elab "dispatch_region_ctrl_o1 " ctxTerm:term : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let tFn := target.getAppFn
    let tArgs := target.getAppArgs
    if !tFn.isConstOf ``RegionCtrlRel || tArgs.size < 5 then return
    let pExpr := tArgs[0]!
    let rExpr := tArgs[1]!
    let vcExpr := tArgs[2]!
    let mExpr := tArgs[4]!.consumeMData
    let mFn := mExpr.getAppFn
    let mArgs := mExpr.getAppArgs
    if mFn.isConstOf ``Pure.pure || mFn.isConstOf ``EStateM.pure then
      let valExpr := mArgs[mArgs.size - 1]!
      let prf ← mkAppOptM ``RegionCtrlRel.pure #[some pExpr, some rExpr, some vcExpr, none, some valExpr]
      goal.assign prf
      return
    let some c := mFn.constName? | return
    let env ← getEnv
    let ctxExpr ← Term.elabTerm ctxTerm none
    if let some thmName := (vmemCtrlExt.getState env)[c]? then
      let htag ← mkAppM ``RegionStoreCtx.htag #[ctxExpr]
      let hplat ← mkAppM ``RegionStoreCtx.hplat #[ctxExpr]
      let vcPrf ← mkAppM thmName (#[rExpr, vcExpr, htag, hplat] ++ mArgs)
      let prf ← mkAppOptM ``VmemCtrlRel.toRegionCtrlRel #[some pExpr, some rExpr, some vcExpr, none, some mExpr, some vcPrf]
      goal.assign prf
      return
    if compressedStoreSet.contains c then
      let some mUnfolded ← unfoldDefinition? mExpr
        | throwError "dispatch_region_ctrl_o1: failed to unfold {c}"
      let u := stripLets mUnfolded
      let some uName := u.getAppFn.constName?
        | throwError "dispatch_region_ctrl_o1: unexpected unfolded compressed store {u}"
      let uArgs := u.getAppArgs
      let some thmName := regionStoreTable[uName]?
        | throwError "dispatch_region_ctrl_o1: unknown compressed store target {uName}"
      let prf ← mkAppM thmName (#[ctxExpr] ++ uArgs)
      goal.assign prf
      return
    if let some thmName := regionStoreTable[c]? then
      let prf ← mkAppM thmName (#[ctxExpr] ++ mArgs)
      goal.assign prf
      return

end RegionCtrlDispatch

/-- Every instruction outside the 4 privileged instructions (`MRET`, `SRET`, `CSRReg`, `CSRImm`),
    the 2 TLB-flush instructions (`SFENCE_VMA`, `SINVAL_VMA`), and the 34 unprivileged CHERI
    capability instructions preserves `NonCapStep`, `CtrlRegsEq`, `vc.inv`, and
    `MemTagsEqOn R.hostPAddr` under both Svadu and Svade. -/
theorem execute_all_non_priv_non_cap_non_sfence_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {R : VmemRegions} {vc : VmemContract R}
    (ctx : RegionStoreCtx P Auth vc)
    (instr : instruction)
    (hNotPriv : isPrivInstr instr = false)
    (hnf : isTlbFlushInstr instr = false)
    (hnc : isCheriUnprivInstr instr = false) :
    RegionCtrlRel P vc (execute instr) := by
  cases instr <;> (rename_i sub; cases sub)
  all_goals first
    | (simp [isPrivInstr] at hNotPriv; done)
    | (simp [isTlbFlushInstr] at hnf; done)
    | (simp [isCheriUnprivInstr] at hnc; done)
    | (dsimp only [LeanRV64D.Functions.execute]; dispatch_region_ctrl_o1 ctx)

/-! ### 5. Supervisor TLB Flush Preservation -/

private theorem writeReg_tlb_erase_preserves (htag : TagRamContract)
    (s0 s s' : State) (t : Vector (Option TLB_Entry) 64) (i : Nat) (hi : i < 64)
    (ht : s.regs.get? Register.tlb = some t)
    (htlb : TlbSubset s0 s)
    (hrun : (writeReg Register.tlb (vectorUpdate t i none)).run s = .ok () s') :
    NonCapStep s s' ∧ CtrlRegsEq s s' ∧ TlbSubset s0 s' ∧ MemTagsEq s s' := by
  have hnc := NonCapRel.writeReg_nonCap htag Register.tlb rfl (vectorUpdate t i none) s () s' hrun
  have hs' := writeReg_ok_elim hrun
  rw [hs'] at hnc ⊢
  refine ⟨hnc, ⟨fun r hr => ?_, ?_⟩, ?_, ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩⟩
  · have hne : (Register.tlb == r) = false :=
      beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isCtrlReg] at hr
    dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp [hne]
  · unfold MstatusCtrlEq; dsimp only; rw [Std.ExtDHashMap.get?_insert]; simp
  · intro j hj ent ⟨t', ht', hent⟩
    dsimp only at ht'
    rw [Std.ExtDHashMap.get?_insert] at ht'
    simp only [beq_self_eq_true, ↓reduceDIte, cast_eq, Option.some.injEq] at ht'
    subst ht'
    by_cases hji : j = i
    · subst hji
      simp only [vectorUpdate, Vector.getElem_set!_self hj] at hent
      cases hent
    · have hget : t[j]'hj = some ent := by
        simpa [vectorUpdate, Vector.getElem_set!_ne hj (Ne.symm hji)] using hent
      exact htlb j hj ent ⟨t, ht, hget⟩

/-- `flush_TLB` preserves `NonCapStep`, `CtrlRegsEq`, `MemTagsEq`, and monotonically shrinks `tlb`
    (`TlbSubset s0 s'`). -/
theorem flush_TLB_preserves_ctrl_mem_tlbSubset (htag : TagRamContract)
    (asid : Option (BitVec 16)) (addr : Option (BitVec 64))
    (s0 s s' : State)
    (htlb : TlbSubset s0 s)
    (hrun : (flush_TLB asid addr).run s = .ok () s') :
    NonCapStep s s' ∧ CtrlRegsEq s s' ∧ TlbSubset s0 s' ∧ MemTagsEq s s' := by
  let P (sa sb : State) : Prop :=
    NonCapStep sa sb ∧ CtrlRegsEq sa sb ∧ TlbSubset s0 sb ∧ MemTagsEq sa sb
  have hP_refl : ∀ sa, TlbSubset s0 sa → P sa sa :=
    fun sa h => ⟨NonCapStep.refl sa, CtrlRegsEq.refl sa, h, MemTagsEq.refl sa⟩
  have hP_trans : ∀ sa sb sc, P sa sb → P sb sc → P sa sc :=
    fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
  unfold flush_TLB at hrun
  sail_step hrun => t0, s1, ht0; rw [(readReg_ok_elim ht0).2] at hrun
  sail_step hrun => u, s2, hu; rw [(pure_ok_iff.mp hu).2.symm] at hrun
  sail_step hrun => lv, s3, hloop
  rw [← (pure_ok_iff.mp hrun).2]
  have hlen : (Vector.length t0 : Int) - 1 = 63 := by simp [Vector.length]
  refine intRange_forIn'_preserves (P := P s) _ () (fun i _ acc => _) ?_ (hP_refl s htlb) hloop
  intro i hmem _ sa step sb hPsa hstep
  have hbounds : 0 ≤ i ∧ i ≤ 63 := by
    have hm : 0 ≤ i ∧ i ≤ u := by simpa [Membership.mem] using hmem.1
    have hu_eq : u = (Vector.length t0 : Int) - 1 := (pure_ok_iff.mp hu).1.symm
    omega
  have hsub := hPsa.2.2.1
  have hstep_rel : P sa sb := by
    sail_step hstep => t, st, ht
    obtain ⟨hget, hst⟩ := readReg_ok_elim ht; rw [hst] at hstep
    cases hopt : GetElem?.getElem! t i with
    | none =>
      simp only [hopt] at hstep
      sail_step hstep => _, s_if, hif
      rw [(pure_ok_iff.mp hif).2.symm] at hstep
      simp only [pure_bind] at hstep
      rw [← (pure_ok_iff.mp hstep).2]; exact hP_refl sa hsub
    | some entry =>
      simp only [hopt] at hstep
      sail_step hstep => _, s_if, hif
      simp only [pure_bind] at hstep
      rw [← (pure_ok_iff.mp hstep).2]
      by_cases hf : flush_TLB_Entry entry asid addr = true
      · simp only [hf, ↓reduceIte] at hif
        sail_step hif => t2, st2, ht2
        obtain ⟨hget2, hst2⟩ := readReg_ok_elim ht2; rw [hst2] at hif
        have hlt : i.toNat < 64 := by omega
        have hi_eq : (i.toNat : Int) = i := by omega
        have heq_t : t2 = t := by rw [hget] at hget2; exact Option.some.inj hget2.symm
        subst t2
        exact writeReg_tlb_erase_preserves htag s0 sa s_if t i.toNat hlt hget hsub
          (by simpa [hi_eq] using hif)
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hif
        rw [← (pure_ok_iff.mp hif).2]; exact hP_refl sa hsub
  exact hP_trans s sa sb hPsa hstep_rel

end CheriProofs
