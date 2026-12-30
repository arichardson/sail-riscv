/-
  CheriProofs.SandboxConfidentiality
  ==================================
  Mode-independent sandbox read confidentiality (non-interference across out-of-sandbox
  RAM bytes and capability tags) over Sail's `fetch`, `execute` (all 386 instructions),
  and `tick_pc` transitions.

  Virtual-memory non-interference is supplied via `ConfCtx.translate_lowEq`
  (`TODO(svadu-vmem)`; discharged unconditionally for Bare mode by
  `translateAddr_bare_lowEq` / `ConfCtx.ofBare`). Non-CHERI scalar/vector memory
  non-interference is supplied via `MemNonInterfContract` (`TODO(mem-access-contract)`).
  RAM/capability reads, `ext_data_get_addr_read_spec`, `fetch_nonInterf`, all 9 CHERI
  capability load/store/AMO ops, and all non-memory instructions (`LowEqAuto`) are
  proved directly from Sail.

  Key headline theorems:
  - `read_ram_nonInterf` / `mem_read_nonInterf` / `mem_read_cap_nonInterf`
  - `translateAddr_bare_lowEq`
  - `fetch_nonInterf`
  - `execute_all_nonInterf`
  - `user_sandbox_step_confidentiality`
  - `user_sandbox_confidentiality_trace`
  - `user_sandbox_bare_confidentiality`
-/

import CheriProofs.LowEqAuto
import CheriProofs.Sandboxing

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType
open Privilege PointerMode ExecutionResult
open virtaddr physaddr

/-! ### 0. Read/Fetch Authority, Confidentiality Contracts, and `SafeNonInterf` -/

/-- Exact byte-level read authorization matching `ext_data_get_addr`. -/
def CapByteReadAuthorised (auth_val : Capability) (vaddr : BitVec 64) : Prop :=
  auth_val.tag = true ∧
  capIsMalformed auth_val = false ∧
  capIsSealed auth_val = false ∧
  (∃ s', (canR auth_val).run default = EStateM.Result.ok true s') ∧
  (∃ base top,
    capBounds auth_val = some (base, top) ∧
    ((base ≤ vaddr.toNat ∧ vaddr.toNat + 1 ≤ min top (2 ^ 64)) ∨
     (base = 0 ∧ 2 ^ 64 ≤ top)))

/-- Exact byte-level fetch authorization matching `cheri_fetch_addr_check`. -/
def CapByteFetchAuthorised (auth_val : Capability) (vaddr : BitVec 64) : Prop :=
  auth_val.tag = true ∧
  capIsMalformed auth_val = false ∧
  capIsSealed auth_val = false ∧
  (∃ s', (canX auth_val).run default = EStateM.Result.ok true s') ∧
  (∃ base top,
    capBounds auth_val = some (base, top) ∧
    ((base ≤ vaddr.toNat ∧ vaddr.toNat + 1 ≤ min top (2 ^ 64)) ∨
     (base = 0 ∧ 2 ^ 64 ≤ top)))

/-- Every byte-level read or fetch authorized by a capability in `Auth` targets
    a virtual address inside `SandboxVAddr`. -/
def AuthReadFetchBoundedToVAddr (Auth : AuthoritySet) (SandboxVAddr : BitVec 64 → Prop) : Prop :=
  (∀ c va, Auth.holds c → CapByteReadAuthorised c va → SandboxVAddr va) ∧
  (∀ c va, Auth.holds c → CapByteFetchAuthorised c va → SandboxVAddr va)

/-- Non-interference under a state invariant `P` on `s1`. -/
def SafeNonInterf (P : State → Prop) (SecretPAddr : BitVec 64 → Prop)
    {α : Type} (m : SailM α) : Prop :=
  ∀ s1 s2 a s1', P s1 → LowEq SecretPAddr s1 s2 → m.run s1 = .ok a s1' →
    ∃ s2', m.run s2 = .ok a s2' ∧ LowEq SecretPAddr s1' s2'

/-- Non-interference bundled with preservation of invariant `P` on `s1`. -/
def SafeNonInterfP (P : State → Prop) (SecretPAddr : BitVec 64 → Prop)
    {α : Type} (m : SailM α) : Prop :=
  ∀ s1 s2 a s1', P s1 → LowEq SecretPAddr s1 s2 → m.run s1 = .ok a s1' →
    P s1' ∧ ∃ s2', m.run s2 = .ok a s2' ∧ LowEq SecretPAddr s1' s2'

/-- `SailME` variant of `SafeNonInterfP`. -/
abbrev SafeNonInterfPME (P : State → Prop) (SecretPAddr : BitVec 64 → Prop)
    {ε α : Type} (m : SailME ε α) : Prop :=
  SafeNonInterfP P SecretPAddr m

theorem LowEqRel.toSafeNonInterf {P : State → Prop} {S : BitVec 64 → Prop} {α : Type}
    {m : SailM α} (h : LowEqRel S m) : SafeNonInterf P S m :=
  fun s1 s2 a s1' _ hlow hrun => h s1 s2 a s1' hlow hrun

theorem SafeNonInterf.pure {P : State → Prop} {S : BitVec 64 → Prop} {α : Type} (a : α) :
    SafeNonInterf P S (Pure.pure a : SailM α) :=
  LowEqRel.toSafeNonInterf (LowEqRel.pure a)

theorem SafeNonInterf.bind {P : State → Prop} {S : BitVec 64 → Prop} {α β : Type}
    {m : SailM α} {f : α → SailM β}
    (hm : SafeNonInterfP P S m) (hf : ∀ a, SafeNonInterf P S (f a)) :
    SafeNonInterf P S (m >>= f) := by
  intro s1 s2 b s1' hP hlow hrun
  sail_step hrun => a, s1a, h1
  obtain ⟨hP1, s2a, h2, hlow1⟩ := hm s1 s2 a s1a hP hlow h1
  obtain ⟨s2', h2', hlow'⟩ := hf a s1a s2a b s1' hP1 hlow1 hrun
  exact ⟨s2', by rw [esm_bind_ok h2, h2'], hlow'⟩

theorem SafeNonInterfP.of_pureCtrl_lowEq {P : State → Prop} {S : BitVec 64 → Prop} {α : Type}
    {m : SailM α}
    (hP_step : ∀ s s', P s → PureCtrlStep s s' → P s')
    (hpc : PureCtrlRel m) (hle : LowEqRel S m) :
    SafeNonInterfP P S m := by
  intro s1 s2 a s1' hP hlow hrun
  exact ⟨hP_step s1 s1' hP (hpc s1 a s1' hrun), hle s1 s2 a s1' hlow hrun⟩

/-- Explicit contract (zero custom postulates) for non-interference of non-CHERI
    scalar, atomic, cache, and RVV vector memory instructions.

    TODO(mem-access-contract): Discharge misaligned chunk loops and RVV vector loops
    directly from Sail if full byte-level memory-loop verification is desired later. -/
structure MemNonInterfContract {R : VmemRegions} (vc : VmemContract R)
    (SecretPAddr : BitVec 64 → Prop) (Auth : AuthoritySet) : Prop where
  load_ni : ∀ {s0} (imm : BitVec 12) (rs1 rd : regidx) (is_unsigned : Bool) (width : Nat),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_LOAD imm rs1 rd is_unsigned width)
  load_fp_ni : ∀ {s0} (imm : BitVec 12) (rs1 : regidx) (rd : fregidx) (width : Nat),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_LOAD_FP imm rs1 rd width)
  loadres_ni : ∀ {s0} (aq rl : Bool) (rs1 : regidx) (width : Nat) (rd : regidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_LOADRES aq rl rs1 width rd)
  store_ni : ∀ {s0} (imm : BitVec 12) (rs2 rs1 : regidx) (width : Nat),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_STORE imm rs2 rs1 width)
  store_fp_ni : ∀ {s0} (imm : BitVec 12) (rs2 : fregidx) (rs1 : regidx) (width : Nat),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_STORE_FP imm rs2 rs1 width)
  storecon_ni : ∀ {s0} (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (rd : regidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_STORECON aq rl rs2 rs1 width rd)
  amo_ni : ∀ {s0} (op : amoop) (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (rd : regidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_AMO op aq rl rs2 rs1 width rd)
  zicboz_ni : ∀ {s0} (rs1 : regidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_ZICBOZ rs1)
  zicbom_ni : ∀ {s0} (op : cbop_zicbom) (rs1 : regidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_ZICBOM op rs1)
  vlseg_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vd : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VLSEGTYPE nf vm rs1 width vd)
  vlsegff_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vd : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VLSEGFFTYPE nf vm rs1 width vd)
  vlsseg_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (rs2 rs1 : regidx) (width : vlewidth) (vd : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VLSSEGTYPE nf vm rs2 rs1 width vd)
  vluxseg_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vd : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VLUXSEGTYPE nf vm vs2 rs1 width vd)
  vloxseg_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vd : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VLOXSEGTYPE nf vm vs2 rs1 width vd)
  vlre_ni : ∀ {s0} (nf : BitVec 3) (rs1 : regidx) (width : vlewidth) (vd : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VLRETYPE nf rs1 width vd)
  vsseg_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VSSEGTYPE nf vm rs1 width vs3)
  vssseg_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (rs2 rs1 : regidx) (width : vlewidth) (vs3 : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VSSSEGTYPE nf vm rs2 rs1 width vs3)
  vsuxseg_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VSUXSEGTYPE nf vm vs2 rs1 width vs3)
  vsoxseg_ni : ∀ {s0} (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VSOXSEGTYPE nf vm vs2 rs1 width vs3)
  vsre_ni : ∀ {s0} (nf : BitVec 3) (rs1 : regidx) (vs3 : vregidx),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VSRETYPE nf rs1 vs3)
  vm_ni : ∀ {s0} (rs1 : regidx) (vd_or_vs3 : vregidx) (op : vmlsop),
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_VMTYPE rs1 vd_or_vs3 op)

/-- Mode-independent confidentiality context bundling `SandboxCtx` with a disjoint
    secret region, virtual-memory translation non-interference (`TODO(svadu-vmem)`),
    and non-CHERI memory-loop non-interference (`TODO(mem-access-contract)`). -/
structure ConfCtx {R : VmemRegions} (vc : VmemContract R)
    (SecretPAddr : BitVec 64 → Prop) (Auth : AuthoritySet) : Prop where
  sandbox : SandboxCtx R vc Auth
  disjoint : DisjointPAddr R.sandboxPAddr SecretPAddr
  readFetchBound : AuthReadFetchBoundedToVAddr Auth R.sandboxVAddr
  externNi : ExternNonInterf SecretPAddr
  translate_lowEq :
    ∀ vAddr ac s1 s2 res s1',
      vc.inv s1 →
      LowEq SecretPAddr s1 s2 →
      (translateAddr vAddr ac).run s1 = .ok res s1' →
      ∃ s2', (translateAddr vAddr ac).run s2 = .ok res s2' ∧ LowEq SecretPAddr s1' s2'
  memNi : MemNonInterfContract vc SecretPAddr Auth

/-! ### 0b. Automated `LowEqRel` Derivations for Non-Memory Helpers & Instructions -/

derive_loweq
  mmio_read
  mmio_write
  mem_write_ea
  mem_write_value_priv_meta
  mem_write_value_priv
  mem_write_value_meta
  mem_write_value
  mem_write_value_amo
  mem_write_cap
  should_inc_minstret
  run_hart_waiting
  dispatchInterrupt
  ext_decode
  ext_decode_compressed
  handle_interrupt
  ext_handle_fetch_check_error
  handle_mem_exception
  exception_handler
  handle_illegal
  handle_translate_exception
  handle_cheri_exception
  ext_handle_data_check_error
  tick_pc
  get_arch_pc
  ext_data_get_addr
  ext_fetch_check_pc
  split_misaligned
  rX_bits
  rY_bits
  phys_access_check
  cur_privilege
  effectivePrivilege

derive_loweq_execute

private theorem regsEq_cur_privilege {s1 s2 : State} {p : Privilege}
    (hregs : s1.regs = s2.regs) (hrun : (cur_privilege ()).run s1 = .ok p s1) :
    (cur_privilege ()).run s2 = .ok p s2 := by
  unfold cur_privilege at hrun ⊢
  sail_step hrun => dbg, s1a, hdbg
  obtain ⟨hgd, hs1a⟩ := readReg_ok_elim hdbg; subst s1a
  rw [esm_bind_ok (readReg_eval (hregs ▸ hgd))]
  cases dbg with
  | true => exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | false =>
    obtain ⟨hgp, _⟩ := readReg_ok_elim hrun
    exact readReg_eval (hregs ▸ hgp)

private theorem regsEq_effectivePrivilege {s1 s2 : State}
    (_hregs : s1.regs = s2.regs) (ac : AccessType ext_access_type) (m : BitVec 64) (p ep : Privilege)
    (hrun : (effectivePrivilege ac m p).run s1 = .ok ep s1) :
    (effectivePrivilege ac m p).run s2 = .ok ep s2 := by
  unfold effectivePrivilege at hrun ⊢
  by_cases hc : (ac != AccessType.InstructionFetch () && _get_Mstatus_MPRV m == 1#1) = true
  · simp only [hc, ↓reduceIte] at hrun ⊢
    unfold privLevel_of_bits privLevel_bits_backwards at hrun ⊢
    have hc4 : _get_Mstatus_MPP m = 0#2 ∨ _get_Mstatus_MPP m = 1#2 ∨ _get_Mstatus_MPP m = 2#2 ∨ _get_Mstatus_MPP m = 3#2 := by
      generalize _get_Mstatus_MPP m = b; revert b; decide
    rcases hc4 with hm | hm | hm | hm <;> (rw [hm] at hrun ⊢; first | exact (pure_ok_iff.mp hrun).1 ▸ rfl | (exact False.elim (internal_error_not_ok hrun)))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    exact (pure_ok_iff.mp hrun).1 ▸ rfl

derive_loweq within_mmio_readable

/-! ### 1. RAM-Read and Capability-Read Non-Interference -/

/-- Reading RAM outside `SecretPAddr` (with `0 < width` and without wrapping past `2^64`)
    returns the exact same bytes and tag metadata in any two `LowEq SecretPAddr` states. -/
theorem read_ram_nonInterf {SecretPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (rk : read_kind) (paddr : physaddr) (width : Nat) (read_meta : Bool)
    (hwpos : 0 < width)
    (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (houtside : ∀ k < width, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + k)))
    (s1 s2 : State) (res : BitVec (8 * width) × Bool) (s1' : State)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : (read_ram rk paddr width read_meta).run s1 = .ok res s1') :
    s1' = s1 ∧ (read_ram rk paddr width read_meta).run s2 = .ok res s2 := by
  rcases paddr with ⟨pa⟩
  simp only [bits_of_physaddr] at hnowrap houtside
  have hmem_range : ∀ i < width, s1.mem[pa.toNat + i]? = s2.mem[pa.toNat + i]? := by
    intro i hi
    have hlt : pa.toNat + i < 2 ^ 64 := by omega
    have htn : (BitVec.ofNat 64 (pa.toNat + i)).toNat = pa.toNat + i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    simpa [htn] using (hlow.memTags.memEqOutside (BitVec.ofNat 64 (pa.toNat + i)) (houtside i hi)).symm
  have hmeta_congr : ∀ (m : Bool) (sm : State),
      (if read_meta then __ReadRAM_Meta pa width else pure default_meta).run s1 = .ok m sm →
      sm = s1 ∧ (if read_meta then __ReadRAM_Meta pa width else pure default_meta).run s2 = .ok m s2 := by
    intro m sm hm
    cases read_meta
    · obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hm; exact ⟨rfl, rfl⟩
    · simp only [↓reduceIte] at hm ⊢
      unfold __ReadRAM_Meta at hm ⊢
      sail_step hm => tg, stg, htg
      have hstg := htag.read_stateEq _ s1 tg stg htg; subst stg
      have hpa_out : ¬ SecretPAddr pa := by simpa using houtside 0 hwpos
      have htg2 := (hlow.memTags.tagsEqOutside pa hpa_out tg).mpr htg
      have hpmas_eq : s1.regs.get? Register.pma_regions = s2.regs.get? Register.pma_regions := by
        rw [hlow.regs]
      cases tg with
      | false =>
        simp only [andM, pure_bind, toBool] at hm
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hm
        refine ⟨rfl, ?_⟩
        dsimp only
        rw [esm_bind_ok htg2]; rfl
      | true =>
        simp only [andM, pure_bind, toBool] at hm
        sail_step hm => it, sit, hit
        unfold is_taggable at hit
        sail_step hit => pmas, spm, hpm; obtain ⟨hg1, hspm⟩ := readReg_ok_elim hpm; subst spm
        have hpm2 : (readReg Register.pma_regions).run s2 = .ok pmas s2 := readReg_eval (hpmas_eq ▸ hg1)
        cases hmp : matching_pma pmas (Physaddr pa) width with
        | none =>
          simp only [hmp] at hit
          exact False.elim (internal_error_not_ok hit)
        | some reg =>
          simp only [hmp] at hit
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hit
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hm
          refine ⟨rfl, ?_⟩
          dsimp only
          rw [esm_bind_ok htg2]
          simp only [andM, pure_bind, toBool]
          have hit2 : (is_taggable (Physaddr pa) width).run s2 = .ok reg.attributes.taggable s2 := by
            unfold is_taggable; rw [esm_bind_ok hpm2]; simp only [hmp]; rfl
          rw [esm_bind_ok hit2]
          rfl
  unfold read_ram at hrun ⊢
  dsimp only at hrun ⊢
  have hrm : ∀ (m : Bool) (sm : State),
      (if read_meta = true then __ReadRAM_Meta pa width else Pure.pure default_meta).run s1 = .ok m sm →
      sm = s1 ∧ (if read_meta = true then __ReadRAM_Meta pa width else Pure.pure default_meta).run s2 = .ok m s2 :=
    fun m sm hm => hmeta_congr m sm (by simpa using hm)
  cases hmeta_b : read_meta <;> simp only [hmeta_b, Bool.false_eq_true, ↓reduceIte] at hrun ⊢ hrm
  · sail_step hrun => m, sm, hm
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hm
    rw [esm_bind_ok (rfl : (Pure.pure default_meta : SailM Bool).run s2 = .ok default_meta s2)]
    unfold ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hrun ⊢
    dsimp only at hrun ⊢
    sail_step hrun => raw, sraw, hraw
    sail_step hraw => rv, srv, hrv
    have hsrv := readBytes_stateEq width pa.toNat s1 rv srv hrv; subst srv
    have hrv2 := (readBytes_congr width pa.toNat s1 s2 hmem_range rv).mp hrv
    obtain ⟨hraw_eq, hsraw⟩ := pure_ok_iff.mp hraw; subst sraw
    cases raw with
    | Err _ => cases hrun
    | Ok vp =>
      cases hraw_eq
      obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun
      refine ⟨hs'.symm, ?_⟩
      rw [esm_bind_ok (by rw [esm_bind_ok hrv2]; rfl)]
      exact hr ▸ rfl
  · sail_step hrun => m, sm, hm
    obtain ⟨hsm, hm2⟩ := hrm m sm hm; subst sm
    rw [esm_bind_ok hm2]
    unfold ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hrun ⊢
    dsimp only at hrun ⊢
    sail_step hrun => raw, sraw, hraw
    sail_step hraw => rv, srv, hrv
    have hsrv := readBytes_stateEq width pa.toNat s1 rv srv hrv; subst srv
    have hrv2 := (readBytes_congr width pa.toNat s1 s2 hmem_range rv).mp hrv
    obtain ⟨hraw_eq, hsraw⟩ := pure_ok_iff.mp hraw; subst sraw
    cases raw with
    | Err _ => cases hrun
    | Ok vp =>
      cases hraw_eq
      obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun
      refine ⟨hs'.symm, ?_⟩
      rw [esm_bind_ok (by rw [esm_bind_ok hrv2]; rfl)]
      exact hr ▸ rfl

/-- `mem_read_priv_meta` non-interference outside `SecretPAddr`. -/
theorem mem_read_priv_meta_nonInterf {SecretPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (heni : ExternNonInterf SecretPAddr)
    (typ : AccessType ext_access_type) (priv : Privilege) (pbmt : PBMT)
    (paddr : physaddr) (width : Nat) (aq rl res meta' : Bool)
    (hwpos : 0 < width)
    (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (houtside : ∀ k < width, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + k)))
    (s1 s2 : State) (r : Result (BitVec (8 * width) × Bool) ExceptionType) (s1' : State)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : (mem_read_priv_meta typ priv pbmt paddr width aq rl res meta').run s1 = .ok r s1') :
    s1' = s1 ∧ (mem_read_priv_meta typ priv pbmt paddr width aq rl res meta').run s2 = .ok r s2 := by
  unfold mem_read_priv_meta at hrun ⊢
  sail_step hrun => res1, s1a, h1
  unfold checked_mem_read at h1 ⊢
  by_cases hal : ((aq || res) && Functions.not (is_aligned_paddr paddr width)) = true
  · simp only [hal, ↓reduceIte] at h1 ⊢
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h1
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
    exact ⟨rfl, by rw [esm_bind_ok (rfl : (pure (Err (ExceptionType.E_Load_Addr_Align ())) : SailM _).run s2 = _)]; rfl⟩
  · have hal_f : ((aq || res) && Functions.not (is_aligned_paddr paddr width)) = false :=
      Bool.eq_false_iff.mpr hal
    simp only [hal_f, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases h_aq : aq <;> cases h_rl : rl <;> cases h_res : res
    all_goals simp only [h_aq, h_rl, h_res] at h1
    all_goals try (simp [LeanRV64D.sailThrow, PreSail.sailThrow, EStateM.run, EStateM.throw] at h1; done)
    all_goals
      sail_step h1 => pchk, spchk, hpchk
      have hsp := stateEq_phys_access_check _ _ _ _ _ _ s1 pchk spchk hpchk; subst spchk
      obtain ⟨spchk2, hpchk2, _⟩ := loweq_phys_access_check SecretPAddr htag heni _ _ _ _ _ _ s1 s2 pchk s1 hlow hpchk
      have hspchk2 := stateEq_phys_access_check _ _ _ _ _ _ s2 pchk spchk2 hpchk2; subst spchk2
      have h1_eq : s1a = s1 ∧ (checked_mem_read typ priv pbmt paddr width aq rl res meta').run s2 = .ok res1 s2 := by
        unfold checked_mem_read
        simp only [hal_f, Bool.false_eq_true, ↓reduceIte]
        simp only [h_aq, h_rl, h_res]
        rw [esm_bind_ok hpchk2]
        cases pchk with
        | some e =>
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h1
          exact ⟨rfl, rfl⟩
        | none =>
          sail_step h1 => mmio, smmio, hmmio
          have hsm := stateEq_within_mmio_readable _ _ s1 mmio smmio hmmio; subst smmio
          obtain ⟨smmio2, hmmio2, _⟩ := loweq_within_mmio_readable SecretPAddr htag heni _ _ s1 s2 mmio s1 hlow hmmio
          have hsmmio2 := stateEq_within_mmio_readable _ _ s2 mmio smmio2 hmmio2; subst smmio2
          rw [esm_bind_ok hmmio2]
          cases mmio with
          | true =>
            simp only [↓reduceIte] at h1 ⊢
            sail_step h1 => mr, smr, hmr
            have hsmr := stateEq_mmio_read _ _ _ s1 mr smr hmr; subst smr
            obtain ⟨smr2, hmr2, _⟩ := loweq_mmio_read SecretPAddr htag heni typ paddr width s1 s2 mr s1 hlow hmr
            have hsmr2 := stateEq_mmio_read _ _ _ s2 mr smr2 hmr2; subst smr2
            rw [esm_bind_ok hmr2]
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h1
            exact ⟨rfl, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            cases hExt : ext_check_phys_mem_read typ paddr width _ _ _ meta' with
            | Ext_PhysAddr_Error e =>
              simp only [hExt] at h1
              obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h1
              exact ⟨rfl, rfl⟩
            | Ext_PhysAddr_OK u =>
              simp only [hExt] at h1
              unfold phys_mem_read at h1 ⊢
              sail_step h1 => rr_opt, srr, hrr
              dsimp only [read_kind_of_flags] at hrr ⊢
              first
              | (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrr
                 rw [show (pure none : SailM _).run s2 = .ok none s2 from rfl]
                 obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h1
                 exact ⟨rfl, rfl⟩)
              | (obtain ⟨hsrr, hrr2⟩ := read_ram_nonInterf htag _ paddr width meta' hwpos hnowrap houtside s1 s2 rr_opt srr hlow hrr
                 subst srr
                 rw [esm_bind_ok hrr2]
                 dsimp only [get_config_rvfi] at h1 ⊢
                 simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind] at h1 ⊢
                 obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h1
                 exact ⟨rfl, rfl⟩)
      obtain ⟨hs1a, h1_2⟩ := h1_eq; subst s1a
      refine ⟨(pure_ok_iff.mp hrun).2.symm, ?_⟩
      unfold checked_mem_read at h1_2
      simp only [hal_f, Bool.false_eq_true, ↓reduceIte] at h1_2
      simp only [h_aq, h_rl, h_res] at h1_2
      rw [esm_bind_ok h1_2]
      exact (pure_ok_iff.mp hrun).1 ▸ rfl

/-- `mem_read_priv` non-interference outside `SecretPAddr`. -/
theorem mem_read_priv_nonInterf {SecretPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (heni : ExternNonInterf SecretPAddr)
    (typ : AccessType ext_access_type) (priv : Privilege) (pbmt : PBMT)
    (paddr : physaddr) (width : Nat) (aq rl res : Bool)
    (hwpos : 0 < width)
    (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (houtside : ∀ k < width, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + k)))
    (s1 s2 : State) (r : Result (BitVec (8 * width)) ExceptionType) (s1' : State)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : (mem_read_priv typ priv pbmt paddr width aq rl res).run s1 = .ok r s1') :
    s1' = s1 ∧ (mem_read_priv typ priv pbmt paddr width aq rl res).run s2 = .ok r s2 := by
  unfold mem_read_priv at hrun ⊢
  sail_step hrun => mr, smr, hmr
  obtain ⟨hsmr, hmr2⟩ := mem_read_priv_meta_nonInterf htag heni typ priv pbmt paddr width aq rl res false
    hwpos hnowrap houtside s1 s2 mr smr hlow hmr
  subst smr
  obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun
  exact ⟨hs'.symm, by rw [esm_bind_ok hmr2, ← hr]; rfl⟩

/-- `mem_read` non-interference outside `SecretPAddr`. -/
theorem mem_read_nonInterf {SecretPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (heni : ExternNonInterf SecretPAddr)
    (typ : AccessType ext_access_type) (pbmt : PBMT)
    (paddr : physaddr) (width : Nat) (aq rl res : Bool)
    (hwpos : 0 < width)
    (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (houtside : ∀ k < width, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + k)))
    (s1 s2 : State) (r : Result (BitVec (8 * width)) ExceptionType) (s1' : State)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : (mem_read typ pbmt paddr width aq rl res).run s1 = .ok r s1') :
    s1' = s1 ∧ (mem_read typ pbmt paddr width aq rl res).run s2 = .ok r s2 := by
  unfold mem_read at hrun ⊢
  sail_step hrun => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; subst sm
  sail_step hrun => p, sp, hp; have hsp := stateEq_cur_privilege s1 p sp hp; subst sp
  sail_step hrun => ep, sep, hep; have hsep := stateEq_effectivePrivilege _ _ _ s1 ep sep hep; subst sep
  obtain ⟨hs', hr2⟩ := mem_read_priv_nonInterf htag heni typ ep pbmt paddr width aq rl res
    hwpos hnowrap houtside s1 s2 r s1' hlow hrun
  subst s1'
  have hp2 := regsEq_cur_privilege hlow.regs hp
  have hep2 := regsEq_effectivePrivilege hlow.regs typ m p ep hep
  rw [esm_bind_ok (readReg_eval (hlow.regs ▸ hgm)),
      esm_bind_ok hp2,
      esm_bind_ok hep2]
  exact ⟨rfl, hr2⟩

/-- `mem_read_cap` non-interference outside `SecretPAddr`. -/
theorem mem_read_cap_nonInterf {SecretPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (heni : ExternNonInterf SecretPAddr)
    (typ : AccessType ext_access_type) (addr : physaddr) (pbmt : PBMT) (aq rl res : Bool)
    (hnowrap : (bits_of_physaddr addr).toNat + Functions.cap_size.toNat ≤ 2 ^ 64)
    (houtside : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr addr).toNat + k)))
    (s1 s2 : State) (r : Result Capability ExceptionType) (s1' : State)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : (mem_read_cap typ addr pbmt aq rl res).run s1 = .ok r s1') :
    s1' = s1 ∧ (mem_read_cap typ addr pbmt aq rl res).run s2 = .ok r s2 := by
  unfold mem_read_cap mem_read_meta at hrun ⊢
  sail_step hrun => mr, smr, hmr
  sail_step hmr => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; subst sm
  sail_step hmr => p, sp, hp; have hsp := stateEq_cur_privilege s1 p sp hp; subst sp
  sail_step hmr => ep, sep, hep; have hsep := stateEq_effectivePrivilege _ _ _ s1 ep sep hep; subst sep
  obtain ⟨hsmr, hmr2⟩ := mem_read_priv_meta_nonInterf htag heni typ ep pbmt addr Functions.cap_size.toNat aq rl res true
    (by decide) hnowrap houtside s1 s2 mr smr hlow hmr
  subst smr
  have hp2 := regsEq_cur_privilege hlow.regs hp
  have hep2 := regsEq_effectivePrivilege hlow.regs typ m p ep hep
  cases mr with
  | Ok p =>
    obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun
    refine ⟨hs'.symm, ?_⟩
    rw [esm_bind_ok (by
      rw [esm_bind_ok (readReg_eval (hlow.regs ▸ hgm)), esm_bind_ok hp2, esm_bind_ok hep2]
      exact hmr2), ← hr]
    rfl
  | Err e =>
    obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun
    refine ⟨hs'.symm, ?_⟩
    rw [esm_bind_ok (by
      rw [esm_bind_ok (readReg_eval (hlow.regs ▸ hgm)), esm_bind_ok hp2, esm_bind_ok hep2]
      exact hmr2), ← hr]
    rfl


/-! ### 2. Bare-Mode `translateAddr_bare_lowEq` & `ConfCtx.ofBare` -/

/-- In Bare translation mode (`satp.MODE = 0`), `translateAddr` never reads memory
    and yields the exact same result and `LowEq SecretPAddr` state pair (zero `hSvade`). -/
theorem translateAddr_bare_lowEq {SecretPAddr : BitVec 64 → Prop}
    {s1 s2 : State}
    (hbare : ∀ p, (translationMode p).run s1 = .ok .Bare s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (res : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s1' : State)
    (hrun : (translateAddr vAddr ac).run s1 = .ok res s1') :
    ∃ s2', (translateAddr vAddr ac).run s2 = .ok res s2' ∧ LowEq SecretPAddr s1' s2' := by
  obtain ⟨hres, hs1'⟩ := translateAddr_bare_eq hbare hrun
  subst s1'
  have hbare2 : ∀ p, (translationMode p).run s2 = .ok .Bare s2 := fun p =>
    translationMode_congr hlow.ctrlRegsEq.symm p (hbare p)
  have hrun2 : (translateAddr vAddr ac).run s2 = .ok (.Ok (Physaddr (zero_extend (m := 64) (bits_of_virtaddr vAddr)), PBMT.PMA, init_ext_ptw)) s2 := by
    unfold translateAddr
    simp only [pure_bind]
    sail_step hrun => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; subst sm
    have hm2 : (readReg Register.mstatus).run s2 = .ok m s2 := readReg_eval (hlow.regs ▸ hgm)
    rw [esm_bind_ok hm2]
    sail_step hrun => p, sp, hp; have hsp := stateEq_cur_privilege s1 p sp hp; subst sp
    have hp2 := regsEq_cur_privilege hlow.regs hp
    rw [esm_bind_ok hp2]
    sail_step hrun => ep, sep, hep; have hsep := stateEq_effectivePrivilege ac m p s1 ep sep hep; subst sep
    have hep2 := regsEq_effectivePrivilege hlow.regs ac m p ep hep
    rw [esm_bind_ok hep2, esm_bind_ok (hbare2 ep)]
    simp only [show (SATPMode.Bare == SATPMode.Bare) = true by decide, ↓reduceIte]
    rfl
  refine ⟨s2, ?_, hlow⟩
  have hrun1_bare : (translateAddr vAddr ac).run s1 =
      .ok (.Ok (Physaddr (zero_extend (m := 64) (bits_of_virtaddr vAddr)), PBMT.PMA, init_ext_ptw)) s1 := by
    unfold translateAddr
    simp only [pure_bind]
    sail_step hrun => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; subst sm
    rw [esm_bind_ok (readReg_eval hgm)]
    sail_step hrun => p, sp, hp; have hsp := stateEq_cur_privilege s1 p sp hp; subst sp
    rw [esm_bind_ok hp]
    sail_step hrun => ep, sep, hep; have hsep := stateEq_effectivePrivilege ac m p s1 ep sep hep; subst sep
    rw [esm_bind_ok hep, esm_bind_ok (hbare ep)]
    simp only [show (SATPMode.Bare == SATPMode.Bare) = true by decide, ↓reduceIte]
    rfl
  rw [hrun1_bare] at hrun
  cases hrun
  exact hrun2

/-- Unconditional Bare-mode constructor for `ConfCtx` (zero paged-vmem assumptions). -/
theorem ConfCtx.ofBare {P SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (sb : SandboxCtx ⟨P, P, fun a => ¬ P a⟩ (VmemContract.ofBare P) Auth)
    (hdisj : DisjointPAddr P SecretPAddr)
    (hrf : AuthReadFetchBoundedToVAddr Auth P)
    (heni : ExternNonInterf SecretPAddr)
    (hmemNi : MemNonInterfContract (VmemContract.ofBare P) SecretPAddr Auth) :
    ConfCtx (VmemContract.ofBare P) SecretPAddr Auth :=
  ⟨sb, hdisj, hrf, heni,
   fun vAddr ac _ _ res _ hbare hlow hrun => translateAddr_bare_lowEq hbare hlow vAddr ac res _ hrun,
   hmemNi⟩


/-! ### 3. `ext_data_get_addr_read_spec` and `fetch_nonInterf` -/

/-- When `ext_data_get_addr` succeeds for a read or read-write access in a state
    bounded by `Auth`, every byte in `[va, va + width)` satisfies `CapByteReadAuthorised`
    for some capability held by `Auth`. -/
theorem ext_data_get_addr_read_spec {Auth : AuthoritySet}
    (rs : regidx) (offset : BitVec 64) (width : Nat) (acc : AccessType ext_access_type)
    (hacc : acc = .Read .Data ∨ acc = .ReadWrite (.Data, .Data))
    (s : State) (va : BitVec 64) (s' : State)
    (hbdd : StateBoundedBy Auth s)
    (hrun : (ext_data_get_addr rs offset acc width).run s = .ok (.Ext_DataAddr_OK (.Virtaddr va)) s') :
    s' = s ∧ ∃ auth_val, Auth.holds auth_val ∧
      ∀ k < width, CapByteReadAuthorised auth_val (BitVec.ofNat 64 (va.toNat + k)) := by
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
      (hrp = true → ∃ s', (canR auth_val).run default = .ok true s') := by
    rcases hacc with rfl | rfl
    · dsimp only at hperm_run
      sail_step hperm_run => cr, scr, hcr
      have hcr_spec := pureSail_canR auth_val s cr scr hcr
      obtain ⟨heq, hsp⟩ := pure_ok_iff.mp hperm_run
      have hrp_eq : hrp = cr := congrArg (fun x => x.1) heq.symm
      exact ⟨hsp.symm.trans hcr_spec.1, fun h => ⟨default, (hrp_eq ▸ h) ▸ (pureSail_canR auth_val).onDefault hcr⟩⟩
    · dsimp only at hperm_run
      sail_step hperm_run => cr, scr, hcr
      have hcr_spec := pureSail_canR auth_val s cr scr hcr
      rw [hcr_spec.1] at hperm_run
      sail_step hperm_run => cw, scw, hcw
      have hcw_spec := pureSail_canW auth_val s cw scw hcw
      obtain ⟨heq, hsp⟩ := pure_ok_iff.mp hperm_run
      have hrp_eq : hrp = cr := congrArg (fun x => x.1) heq.symm
      exact ⟨hsp.symm.trans hcw_spec.1, fun h => ⟨default, (hrp_eq ▸ h) ▸ (pureSail_canR auth_val).onDefault hcr⟩⟩
  rw [hperm_props.1] at hrun
  sail_step hrun => condB, scond, hcond
  have hraw : raw_va = Virtaddr va := by
    rcases hacc with rfl | rfl <;> (
      dsimp only at hrun
      cases condB
      · simp at hrun
      · have he := (pure_ok_iff.mp hrun).1
        injection he with hv; try exact hv.symm)
  subst hraw
  have hcond_t : condB = true := by
    rcases hacc with rfl | rfl <;> (cases condB <;> simp at hrun ⊢)
  subst hcond_t
  rcases hacc with rfl | rfl <;> (
    dsimp only at hcond
    obtain ⟨sa1, h1_t, h2_t⟩ := andM_ok_true hcond
    have ⟨htag, hnm⟩ : auth_val.tag = true ∧ capIsMalformed auth_val = false := by
      have := (pure_ok_iff.mp h1_t).1
      simpa [capTaggedAndNotMalformed, Bool.and_eq_true, Functions.not] using this
    rw [(pure_ok_iff.mp h1_t).2.symm] at h2_t
    obtain ⟨sa2, h3, h4⟩ := andM_ok_true h2_t
    have huns : capIsSealed auth_val = false := by
      have := (pure_ok_iff.mp h3).1; simpa [Functions.not] using this
    rw [(pure_ok_iff.mp h3).2.symm] at h4
    obtain ⟨sa3, h5, h6⟩ := andM_ok_true h4
    have hrp_t : hrp = true := by have := (pure_ok_iff.mp h5).1; simpa using this
    have hcanR := hperm_props.2 hrp_t
    rw [(pure_ok_iff.mp h5).2.symm] at h6
    obtain ⟨sa4, h7, h8⟩ := andM_ok_true h6
    rw [(pure_ok_iff.mp h7).2.symm] at h8
    obtain ⟨sa5, h9, h10⟩ := andM_ok_true h8
    have h9s : sa5 = s := by
      rcases orM_ok_elim h9 with ⟨h9a, _⟩ | ⟨sa5a, h9a, h9b⟩
      · exact (pure_ok_iff.mp h9a).2.symm
      · rw [(pure_ok_iff.mp h9a).2.symm] at h9b
        exact (pureSail_capBoundsInfinite auth_val s true sa5 h9b).1
    rw [h9s] at h10
    obtain ⟨sa6, h11, h12⟩ := andM_ok_true h10
    have h11s : sa6 = s := by
      unfold anyByteInCapBounds at h11
      sail_step h11 => _, s11a, h11a; rw [(sail_assert_ok_elim h11a).2] at h11
      sail_step h11 => bres, s11b, h11b
      rw [(pureSail_getCapBounds auth_val s bres s11b h11b).1] at h11
      cases bres <;> exact (pure_ok_iff.mp h11).2.symm
    rw [h11s] at h12
    have hib : (inCapBounds auth_val va width).run s = .ok true s := by
      rcases orM_ok_elim h12 with ⟨hfl, _⟩ | ⟨_, hfl, hin⟩
      · have := (pure_ok_iff.mp hfl).1; cases this
      · rw [(pure_ok_iff.mp hfl).2.symm] at hin
        have hps := (pureSail_inCapBounds auth_val va width s true _ hin).1
        exact hps ▸ hin
    obtain ⟨_, hrange_fn, _⟩ := pureSail_inCapBounds_spec auth_val va width s true s hib
    obtain ⟨b, t, hbt, hrange⟩ := hrange_fn rfl
    refine ⟨auth_val, hauth, fun k hk => ⟨htag, hnm, huns, hcanR, b, t, hbt, ?_⟩⟩
    rcases hrange with ⟨hlo, hhi⟩ | ⟨hb0, htbig⟩
    · left
      have hlt : va.toNat + k < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    · right; exact ⟨hb0, htbig⟩)

private theorem sailME_liftM_bind_ok {ε α β : Type} {m : SailM α} {f : α → SailME ε β}
    {a : α} {s : State} (h : m.run s = .ok a s) :
    EStateM.run (((liftM m : SailME ε α) >>= f) : SailME ε β) s = EStateM.run (f a) s := by
  have hlift : EStateM.run (liftM m : SailME ε α) s = .ok (Except.ok a) s := by
    change (m >>= fun x => Pure.pure (Except.ok x)).run s = .ok (Except.ok a) s
    rw [esm_bind_ok h]; rfl
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont]
  exact esm_bind_ok hlift

/-- `SafeNonInterfPME` combinator that exposes the lifted `StateEq` call's result to the continuation. -/
private theorem SafeNonInterfPME.bind_lift_lowEq {P : State → Prop} {S : BitVec 64 → Prop}
    {ε α β : Type} {m : SailM α} {f : α → SailME ε β}
    (hm_se : ∀ s a s', m.run s = .ok a s' → s' = s)
    (hm_le : LowEqRel S m)
    (hP_step : ∀ s1 s2 a r s1', P s1 → LowEq S s1 s2 → m.run s1 = .ok a s1 →
      (ExceptT.run (f a)).run s1 = .ok r s1' →
      P s1' ∧ ∃ s2', (ExceptT.run (f a)).run s2 = .ok r s2' ∧ LowEq S s1' s2') :
    SafeNonInterfPME P S ((liftM m : SailME ε α) >>= f) := by
  intro s1 s2 r s1' hP hlow hrun
  sail_step hrun => e1, s1a, h1
  sail_step h1 => a, s1b, ha
  have hsb := hm_se s1 a s1b ha; subst s1b
  obtain ⟨s2b, ha2, _⟩ := hm_le s1 s2 a s1 hlow ha
  have hsb2 := hm_se s2 a s2b ha2; subst s2b
  obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h1
  obtain ⟨hP', s2', hr2, hlow'⟩ := hP_step s1 s2 a r s1' hP hlow ha hrun
  exact ⟨hP', s2', by rw [sailME_liftM_bind_ok ha2]; exact hr2, hlow'⟩


private theorem stateEq_ext_fetch_check_pc (sp pc : BitVec 64) :
    StateEq (ext_fetch_check_pc sp pc) := by
  intro s r sr hfc
  unfold ext_fetch_check_pc at hfc
  sail_step hfc => _, sa, ha; rw [(sail_assert_ok_elim ha).2] at hfc
  sail_step hfc => pcc, spcc, hpcc; rw [(readReg_ok_elim hpcc).2] at hfc
  unfold cheri_fetch_addr_check at hfc
  sail_step hfc => d, sd, hd; rw [(readReg_ok_elim hd).2] at hfc
  have h_inf : PureSail (capBoundsInfinite pcc) := fun s' a s'' h =>
    let r := pureSail_capBoundsInfinite pcc s' a s'' h; ⟨r.1, trivial, r.2.2⟩
  have h_pure : ∀ (b : Bool), PureSail (Pure.pure b : SailM Bool) := fun b s' a s'' h =>
    let ⟨ha, hs⟩ := pure_ok_iff.mp h; ⟨hs.symm, trivial, fun _ => ha ▸ rfl⟩
  have h_canX : PureSail (canX pcc) := fun s' a s'' h =>
    let r := pureSail_canX pcc s' a s'' h; ⟨r.1, trivial, r.2.2⟩
  have h_icb : PureSail (inCapBounds pcc pc 2) := fun s' a s'' h =>
    let r := pureSail_inCapBounds pcc pc 2 s' a s'' h; ⟨r.1, trivial, r.2.2⟩
  cases d with
  | true => exact (pure_ok_iff.mp hfc).2.symm
  | false =>
    by_cases hsp : (sp == pc) = true
    · simp only [hsp, ↓reduceIte] at hfc
      have hp : PureSail ((pure (capTaggedAndNotMalformed pcc) : SailM Bool) <&&>
          ((pure (Functions.not (capIsSealed pcc)) : SailM Bool) <&&>
            (canX pcc <&&> (((pure (validAddr pc) : SailM Bool) <||> capBoundsInfinite pcc) <&&>
              inCapBounds pcc pc 2)))) :=
        PureSail.andM (h_pure _) (PureSail.andM (h_pure _)
          (PureSail.andM h_canX (PureSail.andM (PureSail.orM (h_pure _) h_inf) h_icb)))
      sail_step hfc => b, sb, hb; rw [(hp s b sb hb).1] at hfc
      cases b <;> exact (pure_ok_iff.mp hfc).2.symm
    · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hfc
      have hp : PureSail (((pure (validAddr (BitVec.addInt pc 1)) : SailM Bool) <||> capBoundsInfinite pcc) <&&>
          inCapBounds pcc pc 2) :=
        PureSail.andM (PureSail.orM (h_pure _) h_inf) h_icb
      sail_step hfc => b, sb, hb; rw [(hp s b sb hb).1] at hfc
      cases b <;> exact (pure_ok_iff.mp hfc).2.symm


private theorem subpage_of_aligned_dvd_4096' {a : Nat} {w : Nat}
    (hdvd_w : w ∣ 4096) (hdvd : w ∣ a) : a % 4096 + w ≤ 4096 := by
  have hm : w ∣ a % 4096 := (Nat.dvd_mod_iff hdvd_w).mpr hdvd
  have hlt : a % 4096 < 4096 := Nat.mod_lt a (by decide)
  obtain ⟨k, hk⟩ := hm
  obtain ⟨m, hm4⟩ := hdvd_w
  rw [hk, hm4] at hlt ⊢
  have hw_pos : 0 < w := by
    by_cases h0 : w = 0
    · subst h0; simp at hm4
    · omega
  have hkm : k < m := Nat.lt_of_mul_lt_mul_left hlt
  have hle : k + 1 ≤ m := hkm
  calc w * k + w = w * (k + 1) := (Nat.mul_succ w k).symm
    _ ≤ w * m := Nat.mul_le_mul_left w hle

/-- `fetch` non-interference under `ConfCtx` and `CoreSandboxInv`. -/
theorem fetch_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth)
    (s1 s2 : State) (fr : FetchResult) (s1' : State)
    (hinv : CoreSandboxInv Auth vc s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : (fetch ()).run s1 = .ok fr s1') :
    ∃ s2', (fetch ()).run s2 = .ok fr s2' ∧ LowEq SecretPAddr s1' s2' := by
  have htag := ctx.sandbox.tagRam
  have heni := ctx.externNi
  have hregs := hlow.regs
  have hfc_low : ∀ (sp pc : BitVec 64) (r : Ext_FetchAddr_Check Unit) (sr : State),
      (ext_fetch_check_pc sp pc).run s1 = .ok r sr →
      sr = s1 ∧ (ext_fetch_check_pc sp pc).run s2 = .ok r s2 := by
    intro sp pc r sr hfc
    have hs1 := stateEq_ext_fetch_check_pc sp pc s1 r sr hfc; subst sr
    obtain ⟨sr2, hfc2, _⟩ := loweq_ext_fetch_check_pc SecretPAddr htag heni sp pc s1 s2 r s1 hlow hfc
    have hs2 := stateEq_ext_fetch_check_pc sp pc s2 r sr2 hfc2; subst sr2
    exact ⟨rfl, hfc2⟩
  unfold fetch get_config_rvfi at hrun ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
  sail_step hrun => pc1, spc1, hpc1; obtain ⟨hgpc1, hspc1⟩ := readReg_ok_elim hpc1; rw [hspc1] at hrun
  sail_step hrun => pc2, spc2, hpc2; obtain ⟨hgpc2, hspc2⟩ := readReg_ok_elim hpc2; rw [hspc2] at hrun
  rw [hgpc1] at hgpc2; cases hgpc2
  rw [esm_bind_ok (readReg_eval (hregs ▸ hgpc1)), esm_bind_ok (readReg_eval (hregs ▸ hgpc1))]
  sail_step hrun => fc1, sfc1, hfc1
  obtain ⟨hsfc1, hfc1_2⟩ := hfc_low pc1 pc1 fc1 sfc1 hfc1; rw [hsfc1] at hrun
  rw [esm_bind_ok hfc1_2]
  cases fc1 with
  | Ext_FetchAddr_Error e =>
    sail_step hrun => pc3, spc3, hpc3; obtain ⟨hg3, hsp3⟩ := readReg_ok_elim hpc3; rw [hsp3] at hrun
    rw [hgpc1] at hg3; cases hg3; rw [esm_bind_ok (readReg_eval (hregs ▸ hgpc1))]
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | Ext_FetchAddr_Ext_Error e =>
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | Ext_FetchAddr_OK use_pc =>
    have hpc_pcc : ∃ pcc, s1.regs.get? Register.PCC = some pcc ∧ Auth.holds pcc ∧ pcc.tag = true ∧ capIsMalformed pcc = false ∧
        capIsSealed pcc = false ∧ (∃ s', (canX pcc).run default = .ok true s') ∧
        use_pc = Virtaddr pc1 ∧ (inCapBounds pcc pc1 2).run s1 = .ok true s1 := by
      unfold ext_fetch_check_pc at hfc1
      sail_step hfc1 => _, sa, ha; rw [(sail_assert_ok_elim ha).2] at hfc1
      sail_step hfc1 => pcc, spcc, hpcc; obtain ⟨hgpcc, hspcc⟩ := readReg_ok_elim hpcc; rw [hspcc] at hfc1
      rw [hsfc1] at hfc1
      obtain ⟨_, hv, htnm, huns, hcx, hib⟩ := cheri_fetch_addr_check_ok_spec pc1 pcc 2 s1 use_pc s1 hinv.noDebug hfc1
      have ⟨htag', hnm⟩ : pcc.tag = true ∧ capIsMalformed pcc = false := by
        simpa [capTaggedAndNotMalformed, Bool.and_eq_true, Functions.not] using htnm
      exact ⟨pcc, hgpcc, (hinv.bounded Register.PCC pcc hgpcc).1, htag', hnm, huns,
             ⟨default, (pureSail_canX pcc).onDefault hcx⟩, hv, hib⟩
    obtain ⟨pcc, hgpcc, hpcc_auth, hpcc_tag, hpcc_nm, hpcc_uns, hpcc_x, huse_eq, hib_lo⟩ := hpc_pcc
    subst huse_eq
    sail_step hrun => bad_al, sba, hba
    have hba_eq : sba = s1 ∧
        ((pure ((BitVec.access pc1 0) != 0#1) : SailM Bool) <||>
          ((pure ((BitVec.access pc1 1) != 0#1) : SailM Bool) <&&>
            (do let z ← currentlyEnabled .Ext_Zca; Pure.pure (Functions.not z)))).run s2 = .ok bad_al s2 := by
      rcases orM_ok_elim hba with ⟨h0t, hbt⟩ | ⟨s0m, h0f, hrest⟩
      · obtain ⟨hb0, hs0⟩ := pure_ok_iff.mp h0t
        refine ⟨hs0.symm, ?_⟩
        unfold orM; rw [esm_bind_ok (show (pure (BitVec.access pc1 0 != 0#1) : SailM Bool).run s2 = .ok true s2 by rw [← hb0]; rfl)]
        subst hbt; rfl
      · obtain ⟨hb0, hs0⟩ := pure_ok_iff.mp h0f; rw [← hs0] at hrest
        rcases andM_ok_elim hrest with ⟨h1f, hbf⟩ | ⟨s1m, h1t, hzrun⟩
        · obtain ⟨hb1, hs1⟩ := pure_ok_iff.mp h1f
          refine ⟨hs1.symm, ?_⟩
          unfold orM; rw [esm_bind_ok (show (pure (BitVec.access pc1 0 != 0#1) : SailM Bool).run s2 = .ok false s2 by rw [← hb0]; rfl)]
          dsimp only [toBool]
          unfold andM; rw [esm_bind_ok (show (pure (BitVec.access pc1 1 != 0#1) : SailM Bool).run s2 = .ok false s2 by rw [← hb1]; rfl)]
          subst hbf; rfl
        · obtain ⟨hb1, hs1⟩ := pure_ok_iff.mp h1t; rw [← hs1] at hzrun
          sail_step hzrun => zca, szca, hzca
          have hsz := stateEq_currentlyEnabled .Ext_Zca s1 zca szca hzca; rw [hsz] at hzca hzrun
          obtain ⟨sz2, hz2, _⟩ := lowEqRel_currentlyEnabled SecretPAddr .Ext_Zca s1 s2 zca s1 hlow hzca
          have hsz2 := stateEq_currentlyEnabled .Ext_Zca s2 zca sz2 hz2; subst sz2
          obtain ⟨hbn, hsb⟩ := pure_ok_iff.mp hzrun
          refine ⟨hsb.symm, ?_⟩
          unfold orM; rw [esm_bind_ok (show (pure (BitVec.access pc1 0 != 0#1) : SailM Bool).run s2 = .ok false s2 by rw [← hb0]; rfl)]
          dsimp only [toBool]
          unfold andM; rw [esm_bind_ok (show (pure (BitVec.access pc1 1 != 0#1) : SailM Bool).run s2 = .ok true s2 by rw [← hb1]; rfl)]
          dsimp only [toBool]
          rw [esm_bind_ok hz2]
          exact hbn ▸ rfl
    rw [hba_eq.1] at hrun
    dsimp only [bits_of_virtaddr]
    rw [esm_bind_ok hba_eq.2]
    cases bad_al with
    | true =>
      simp only [↓reduceIte] at hrun ⊢
      sail_step hrun => pc3, spc3, hpc3; obtain ⟨hg3, hsp3⟩ := readReg_ok_elim hpc3; rw [hsp3] at hrun
      rw [hgpc1] at hg3; cases hg3; rw [esm_bind_ok (readReg_eval (hregs ▸ hgpc1))]
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
      have halign_lo : 2 ∣ pc1.toNat := by
        have h0 : BitVec.access pc1 0 = 0#1 := by
          rcases orM_ok_elim hba with ⟨_, hbt⟩ | ⟨_, h0f, _⟩
          · cases hbt
          · have hb0 : (BitVec.access pc1 0 != 0#1) = false := (pure_ok_iff.mp h0f).1
            cases h : BitVec.access pc1 0 == 0#1
            · simp [bne, h] at hb0
            · exact eq_of_beq h
        have h1 := congrArg BitVec.toNat h0
        simp [BitVec.access] at h1
        exact Nat.dvd_of_mod_eq_zero (by simpa [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] using h1)
      have hsub_lo : pc1.toNat % 4096 + 2 ≤ 4096 := subpage_of_aligned_dvd_4096' (by decide) halign_lo
      have hva_lo : ∀ k < 2, R.sandboxVAddr (BitVec.ofNat 64 (pc1.toNat + k)) := by
        obtain ⟨_, hrange_fn, _⟩ := pureSail_inCapBounds_spec pcc pc1 2 s1 true s1 hib_lo
        obtain ⟨b, t, hbt, hrange⟩ := hrange_fn rfl
        intro k hk
        refine ctx.readFetchBound.2 pcc _ hpcc_auth ⟨hpcc_tag, hpcc_nm, hpcc_uns, hpcc_x, b, t, hbt, ?_⟩
        rcases hrange with ⟨hlo, hhi⟩ | ⟨hb0, htbig⟩
        · left; have hlt : pc1.toNat + k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        · right; exact ⟨hb0, htbig⟩
      sail_step hrun => tr_lo, str_lo, htr_lo
      obtain ⟨str_lo2, htr_lo2, hlow_lo⟩ := ctx.translate_lowEq (Virtaddr pc1) (AccessType.InstructionFetch ())
        s1 s2 tr_lo str_lo hinv.vmem hlow htr_lo
      have ⟨hnc_lo, _, hv_lo, _⟩ := vc.translate_step (Virtaddr pc1) (AccessType.InstructionFetch ()) s1 tr_lo str_lo hinv.vmem htr_lo
      rw [esm_bind_ok htr_lo2]
      cases tr_lo with
      | Err _ =>
        sail_step hrun => pc3, spc3, hpc3; obtain ⟨hg3, hsp3⟩ := readReg_ok_elim hpc3; rw [hsp3] at hrun
        rw [esm_bind_ok (readReg_eval (hlow_lo.regs ▸ hg3))]
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str_lo2, rfl, hlow_lo⟩
      | Ok tup_lo =>
        rcases tup_lo with ⟨ppclo, pbmt_lo, ep_lo⟩
        obtain ⟨hnowrap_lo, hin_lo⟩ := vc.translate_subpage pc1 2 (AccessType.InstructionFetch ()) (bits_of_physaddr ppclo) pbmt_lo ep_lo s1 str_lo
          hinv.vmem (by decide) hsub_lo hva_lo (by cases ppclo; exact htr_lo)
        sail_step hrun => rlo, srlo, hrlo
        unfold ext_fetch_mem_read_lo at hrlo ⊢
        obtain ⟨hsrlo, hrlo2⟩ := mem_read_nonInterf htag heni (AccessType.InstructionFetch ()) pbmt_lo ppclo 2 false false false
          (by decide) hnowrap_lo (fun k hk => ctx.disjoint _ (hin_lo k hk)) str_lo str_lo2 rlo srlo hlow_lo hrlo
        rw [hsrlo] at hrun
        rw [esm_bind_ok hrlo2]
        cases rlo with
        | Err _ =>
          sail_step hrun => pc3, spc3, hpc3; obtain ⟨hg3, hsp3⟩ := readReg_ok_elim hpc3; rw [hsp3] at hrun
          rw [esm_bind_ok (readReg_eval (hlow_lo.regs ▸ hg3))]
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str_lo2, rfl, hlow_lo⟩
        | Ok ilo =>
          by_cases hrvc : isRVC ilo = true
          · simp only [hrvc, ↓reduceIte] at hrun ⊢
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str_lo2, rfl, hlow_lo⟩
          · simp only [hrvc, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
            sail_step hrun => pc3, spc3, hpc3; obtain ⟨hg3, hsp3⟩ := readReg_ok_elim hpc3; rw [hsp3] at hrun
            have hpc_eq : pc3 = pc1 := by
              have h := hnc_lo.2.2.2
              rw [h] at hg3; rw [hgpc1] at hg3; cases hg3; rfl
            rw [hpc_eq] at hg3 hrun
            rw [esm_bind_ok (readReg_eval (hlow_lo.regs ▸ hg3))]
            sail_step hrun => pchi, spchi, hpchi; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hpchi
            rw [esm_bind_ok (rfl : (pure (BitVec.addInt pc1 2) : SailM _).run str_lo2 = _)]
            sail_step hrun => pc4, spc4, hpc4; obtain ⟨hg4, hsp4⟩ := readReg_ok_elim hpc4; rw [hsp4] at hrun
            rw [hg3] at hg4; cases hg4; rw [esm_bind_ok (readReg_eval (hlow_lo.regs ▸ hg3))]
            sail_step hrun => fc2, sfc2, hfc2
            have hsfc2 := stateEq_ext_fetch_check_pc pc1 (BitVec.addInt pc1 2) str_lo fc2 sfc2 hfc2; subst sfc2
            obtain ⟨sfc2_2, hfc2_2, _⟩ := loweq_ext_fetch_check_pc SecretPAddr htag heni pc1 (BitVec.addInt pc1 2) str_lo str_lo2 fc2 str_lo hlow_lo hfc2
            have hsfc2_2 := stateEq_ext_fetch_check_pc pc1 (BitVec.addInt pc1 2) str_lo2 fc2 sfc2_2 hfc2_2; subst sfc2_2
            rw [esm_bind_ok hfc2_2]
            cases fc2 with
            | Ext_FetchAddr_Error _ | Ext_FetchAddr_Ext_Error _ =>
              obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str_lo2, rfl, hlow_lo⟩
            | Ext_FetchAddr_OK use_hi =>
              have hinv_lo := hinv.ofVmemCtrlStep ⟨hnc_lo, (vc.translate_step (Virtaddr pc1) (AccessType.InstructionFetch ()) s1 (.Ok (ppclo, pbmt_lo, ep_lo)) str_lo hinv.vmem htr_lo).2.1, hv_lo, (vc.translate_step (Virtaddr pc1) (AccessType.InstructionFetch ()) s1 (.Ok (ppclo, pbmt_lo, ep_lo)) str_lo hinv.vmem htr_lo).2.2.2⟩
              have hhi_spec : use_hi = Virtaddr (BitVec.addInt pc1 2) ∧
                  ∃ pcc_hi, str_lo.regs.get? Register.PCC = some pcc_hi ∧ Auth.holds pcc_hi ∧
                    (inCapBounds pcc_hi (BitVec.addInt pc1 2) 2).run str_lo = .ok true str_lo := by
                unfold ext_fetch_check_pc at hfc2
                sail_step hfc2 => _, sa, ha; rw [(sail_assert_ok_elim ha).2] at hfc2
                sail_step hfc2 => pcc_hi, spcc, hpcc; obtain ⟨hgpcc_hi, hspcc⟩ := readReg_ok_elim hpcc; rw [hspcc] at hfc2
                have hne_hi : pc1 ≠ BitVec.addInt pc1 2 := by
                  intro heq
                  have h := congrArg BitVec.toNat heq
                  simp [BitVec.addInt, BitVec.toNat_add] at h
                  have := pc1.isLt; omega
                obtain ⟨_, hv, hib, _⟩ := cheri_fetch_addr_check_upper_parcel_spec pc1 (BitVec.addInt pc1 2) pcc_hi 2 str_lo use_hi str_lo hne_hi hinv_lo.noDebug hfc2
                exact ⟨hv, pcc_hi, hgpcc_hi, (hinv_lo.bounded .PCC pcc_hi hgpcc_hi).1, hib⟩
              obtain ⟨huse_hi, pcc_hi, hgpcc_hi, hpcc_hi_auth, hib_hi⟩ := hhi_spec
              have h_pcc_eq : pcc_hi = pcc := by
                rcases hnc_lo.1 .PCC rfl with h | ⟨_, _, h⟩
                · rw [h] at hgpcc_hi; rw [hgpcc] at hgpcc_hi; cases hgpcc_hi; rfl
                · exact False.elim h
              subst h_pcc_eq; subst huse_hi
              have halign_hi : 2 ∣ (BitVec.addInt pc1 2).toNat := by
                have : (BitVec.addInt pc1 2).toNat = (pc1.toNat + 2) % 2 ^ 64 := by
                  simp [BitVec.addInt, BitVec.toNat_add]
                rw [this]
                exact (Nat.dvd_mod_iff (by decide : 2 ∣ 2 ^ 64)).mpr (Nat.dvd_add halign_lo (Nat.dvd_refl 2))
              have hsub_hi : (BitVec.addInt pc1 2).toNat % 4096 + 2 ≤ 4096 :=
                subpage_of_aligned_dvd_4096' (by decide) halign_hi
              have hva_hi : ∀ k < 2, R.sandboxVAddr (BitVec.ofNat 64 ((BitVec.addInt pc1 2).toNat + k)) := by
                obtain ⟨_, hrange_fn, _⟩ := pureSail_inCapBounds_spec pcc_hi (BitVec.addInt pc1 2) 2 str_lo true str_lo hib_hi
                obtain ⟨b, t, hbt, hrange⟩ := hrange_fn rfl
                intro k hk
                refine ctx.readFetchBound.2 pcc_hi _ hpcc_auth ⟨hpcc_tag, hpcc_nm, hpcc_uns, hpcc_x, b, t, hbt, ?_⟩
                rcases hrange with ⟨hlo, hhi⟩ | ⟨hb0, htbig⟩
                · left; have hlt : (BitVec.addInt pc1 2).toNat + k < 2 ^ 64 := by omega
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
                · right; exact ⟨hb0, htbig⟩
              sail_step hrun => tr_hi, str_hi, htr_hi
              obtain ⟨str_hi2, htr_hi2, hlow_hi⟩ := ctx.translate_lowEq (Virtaddr (BitVec.addInt pc1 2)) (AccessType.InstructionFetch ())
                str_lo str_lo2 tr_hi str_hi hv_lo hlow_lo htr_hi
              rw [esm_bind_ok htr_hi2]
              cases tr_hi with
              | Err _ =>
                obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str_hi2, rfl, hlow_hi⟩
              | Ok tup_hi =>
                rcases tup_hi with ⟨ppchi, pbmt_hi, ep_hi⟩
                obtain ⟨hnowrap_hi, hin_hi⟩ := vc.translate_subpage (BitVec.addInt pc1 2) 2 (AccessType.InstructionFetch ()) (bits_of_physaddr ppchi) pbmt_hi ep_hi str_lo str_hi
                  hv_lo (by decide) hsub_hi hva_hi (by cases ppchi; exact htr_hi)
                sail_step hrun => rhi, srhi, hrhi
                unfold ext_fetch_mem_read_hi at hrhi ⊢
                obtain ⟨hsrhi, hrhi2⟩ := mem_read_nonInterf htag heni (AccessType.InstructionFetch ()) pbmt_hi ppchi 2 false false false
                  (by decide) hnowrap_hi (fun k hk => ctx.disjoint _ (hin_hi k hk)) str_hi str_hi2 rhi srhi hlow_hi hrhi
                rw [hsrhi] at hrun
                rw [esm_bind_ok hrhi2]
                cases rhi <;> obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun <;> exact ⟨str_hi2, rfl, hlow_hi⟩


/-! ### 4. CHERI Capability Memory Non-Interference & Full-ISA `execute_all_nonInterf` -/

derive_loweq
  wX_bits
  wY_bits
  wF_bits
  rF_bits
  get_cheri_mode_cap_addr
  cap_mem_standard_errors
  legalizeStoredPermissions
  legalizeLoadedPermissions
  cbo_zero_enabled
  cbo_clean_flush_enabled
  cbop_priv_check
  ext_check_system_priv

private theorem capMemAuthorised_read_bytes (auth_val : Capability) (va : BitVec 64)
    (acc : CapAccessType) (hacc : acc = .Cap_Read ∨ acc = .Cap_ReadWrite)
    (hauth : CapMemAuthorised auth_val va acc) :
    ∀ k < Functions.cap_size.toNat, CapByteReadAuthorised auth_val (BitVec.ofNat 64 (va.toNat + k)) := by
  obtain ⟨htag, hnm, huns, hperm, base, top, hbt, hrange⟩ := hauth
  have hcanR : ∃ s', (canR auth_val).run default = .ok true s' := by
    rcases hacc with rfl | rfl
    · exact hperm
    · exact hperm.1
  intro k hk
  refine ⟨htag, hnm, huns, hcanR, base, top, hbt, ?_⟩
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hb0, htbig⟩
  · left
    have hlt : va.toNat + k < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  · right; exact ⟨hb0, htbig⟩

private theorem is_aligned_16_subpage (va : BitVec 64)
    (halign : is_aligned_vaddr (Virtaddr va) Functions.cap_size.toNat = true) :
    va.toNat % 4096 + Functions.cap_size.toNat ≤ 4096 := by
  have hdvd : Functions.cap_size.toNat ∣ va.toNat := by
    unfold is_aligned_vaddr at halign
    have hmod : va.toNat % Functions.cap_size.toNat = 0 := by
      simp only [Functions.cap_size, BitVec.toNatInt, beq_iff_eq] at halign ⊢
      exact Int.ofNat.inj halign
    exact Nat.dvd_of_mod_eq_zero hmod
  exact subpage_of_aligned_dvd_4096' (by decide) hdvd

private theorem stateEq_legalizeStoredPermissions (c auth_val : Capability) :
    StateEq (legalizeStoredPermissions c auth_val) := by
  intro s r s' h
  unfold legalizeStoredPermissions legalizeSL at h
  sail_step h => cond_b, sc, hc
  have hsc : sc = s := by
    cases hzg : sys_cheri_zylg
    · simp only [hzg, Bind.bind, Pure.pure] at hc
      exact (pure_ok_iff.mp hc).2.symm
    · simp only [hzg] at hc
      dsimp only [andM] at hc
      simp only [pure_bind] at hc
      sail_step hc => b, sb, hb
      have hsb := (pureSail_canSL auth_val s b sb hb).1; subst sb
      exact (pure_ok_iff.mp hc).2.symm
  subst sc
  exact (pure_ok_iff.mp h).2.symm

private theorem execute_LoadCapImm_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth)
    (rd rs1 : regidx) (imm : BitVec 12) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr
      (execute_LoadCapImm rd rs1 imm) := by
  have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  intro s1 s2 res s1' hinv hlow hrun
  unfold execute_LoadCapImm at hrun ⊢
  dsimp only at hrun ⊢
  sail_step hrun => pair, sp, hp; rcases pair with ⟨auth_val, vaddr⟩
  have hsp := stateEq_get_cheri_mode_cap_addr rs1 _ s1 (auth_val, vaddr) sp hp; subst sp
  obtain ⟨sp2, hp2, _⟩ := loweq_get_cheri_mode_cap_addr SecretPAddr htag heni rs1 _ s1 s2 _ s1 hlow hp
  have hsp2 := stateEq_get_cheri_mode_cap_addr rs1 _ s2 _ sp2 hp2; subst sp2
  rw [esm_bind_ok hp2]
  sail_step hrun => err, se, he
  have hspec := pureSail_cap_mem_standard_errors auth_val vaddr .Cap_Read s1 err se he
  have hse := hspec.1; subst se
  rw [esm_bind_ok (hspec.2.2 s2)]
  cases err with
  | some r => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec.2.1 rfl
    rcases vaddr with ⟨va⟩
    have hauth_s1 : Auth.holds auth_val :=
      ((UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s1 htag).get_cheri_mode_cap_addr
        rs1 _ s1 (auth_val, Virtaddr va) s1 hinv.toFullUnprivSelf hp).2.1
    have hva_in : ∀ k < Functions.cap_size.toNat, R.sandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
      fun k hk => ctx.readFetchBound.1 auth_val _ hauth_s1
        (capMemAuthorised_read_bytes auth_val va .Cap_Read (Or.inl rfl) hauth_m k hk)
    have hsub := is_aligned_16_subpage va halign
    sail_step hrun => typ, styp, htyp
    have hstyp : styp = s1 := by
      sail_step htyp => b, sb, hb
      have hsb := (pureSail_canC auth_val s1 b sb hb).1; subst sb
      cases b <;> exact (pure_ok_iff.mp htyp).2.symm
    subst styp
    have htyp2 : ((canC auth_val >>= fun b =>
        if b = true then Pure.pure ext_access_type.Tagged
        else Pure.pure ext_access_type.Data) : SailM ext_access_type).run s2 = .ok typ s2 := by
      sail_step htyp => b, sb, hb
      have hspec_c := pureSail_canC auth_val s1 b sb hb
      have hsb := hspec_c.1; subst sb
      rw [esm_bind_ok (hspec_c.2.2 s2)]
      cases b <;> exact (pure_ok_iff.mp htyp).1 ▸ rfl
    rw [esm_bind_ok htyp2]
    sail_step hrun => acc, sacc, hacc
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hacc
    rw [esm_bind_ok (rfl : (Pure.pure _ : SailM _).run s2 = _)]
    sail_step hrun => tr, str, htr
    obtain ⟨str2, htr2, hlow_tr⟩ := ctx.translate_lowEq (Virtaddr va) (.Read typ) s1 s2 tr str hinv.vmem hlow htr
    have hinv_tr := hinv.ofVmemCtrlStep (by
      have := vc.translate_step (Virtaddr va) (.Read typ) s1 tr str hinv.vmem htr
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩)
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
    | Ok tup =>
      rcases tup with ⟨pa, pbmt, ep⟩
      dsimp only at hrun ⊢
      obtain ⟨hnowrap, hin⟩ := vc.translate_subpage va Functions.cap_size.toNat (.Read typ) (bits_of_physaddr pa) pbmt ep s1 str
        hinv.vmem (by decide) hsub hva_in (by cases pa; exact htr)
      have hout : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
        fun k hk => ctx.disjoint _ (hin k hk)
      sail_step hrun => mr, smr, hmr
      obtain ⟨hsmr, hmr2⟩ := mem_read_cap_nonInterf htag heni (.Read .Data) pa pbmt false false false
        hnowrap hout str str2 mr smr hlow_tr hmr
      subst smr
      simp only [Bool.false_and] at hrun ⊢
      rw [esm_bind_ok hmr2]
      cases mr with
      | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
      | Ok v => exact LowEqRel.toSafeNonInterf (by loweq_auto) str str2 res s1' hinv_tr hlow_tr hrun

private theorem execute_LoadResCap_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth)
    (rd rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr
      (execute_LoadResCap rd rs1 aq rl) := by
  have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  intro s1 s2 res s1' hinv hlow hrun
  unfold execute_LoadResCap at hrun ⊢
  sail_step hrun => pair, sp, hp; rcases pair with ⟨auth_val, vaddr⟩
  have hsp := stateEq_get_cheri_mode_cap_addr rs1 _ s1 (auth_val, vaddr) sp hp; subst sp
  obtain ⟨sp2, hp2, _⟩ := loweq_get_cheri_mode_cap_addr SecretPAddr htag heni rs1 _ s1 s2 _ s1 hlow hp
  have hsp2 := stateEq_get_cheri_mode_cap_addr rs1 _ s2 _ sp2 hp2; subst sp2
  rw [esm_bind_ok hp2]
  sail_step hrun => err, se, he
  have hspec := pureSail_cap_mem_standard_errors auth_val vaddr .Cap_Read s1 err se he
  have hse := hspec.1; subst se
  rw [esm_bind_ok (hspec.2.2 s2)]
  cases err with
  | some r => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec.2.1 rfl
    rcases vaddr with ⟨va⟩
    have hauth_s1 : Auth.holds auth_val :=
      ((UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s1 htag).get_cheri_mode_cap_addr
        rs1 _ s1 (auth_val, Virtaddr va) s1 hinv.toFullUnprivSelf hp).2.1
    have hva_in : ∀ k < Functions.cap_size.toNat, R.sandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
      fun k hk => ctx.readFetchBound.1 auth_val _ hauth_s1
        (capMemAuthorised_read_bytes auth_val va .Cap_Read (Or.inl rfl) hauth_m k hk)
    have hsub := is_aligned_16_subpage va halign
    sail_step hrun => typ, styp, htyp
    have hstyp : styp = s1 := by
      sail_step htyp => b, sb, hb
      have hsb := (pureSail_canC auth_val s1 b sb hb).1; subst sb
      cases b <;> exact (pure_ok_iff.mp htyp).2.symm
    subst styp
    have htyp2 : ((canC auth_val >>= fun b =>
        if b = true then Pure.pure ext_access_type.Tagged
        else Pure.pure ext_access_type.Data) : SailM ext_access_type).run s2 = .ok typ s2 := by
      sail_step htyp => b, sb, hb
      have hspec_c := pureSail_canC auth_val s1 b sb hb
      have hsb := hspec_c.1; subst sb
      rw [esm_bind_ok (hspec_c.2.2 s2)]
      cases b <;> exact (pure_ok_iff.mp htyp).1 ▸ rfl
    rw [esm_bind_ok htyp2]
    sail_step hrun => acc, sacc, hacc
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hacc
    rw [esm_bind_ok (rfl : (Pure.pure _ : SailM _).run s2 = _)]
    sail_step hrun => tr, str, htr
    obtain ⟨str2, htr2, hlow_tr⟩ := ctx.translate_lowEq (Virtaddr va) (.Read typ) s1 s2 tr str hinv.vmem hlow htr
    have hinv_tr := hinv.ofVmemCtrlStep (by
      have := vc.translate_step (Virtaddr va) (.Read typ) s1 tr str hinv.vmem htr
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩)
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
    | Ok tup =>
      rcases tup with ⟨pa, pbmt, ep⟩
      obtain ⟨hnowrap, hin⟩ := vc.translate_subpage va Functions.cap_size.toNat (.Read typ) (bits_of_physaddr pa) pbmt ep s1 str
        hinv.vmem (by decide) hsub hva_in (by cases pa; exact htr)
      have hout : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
        fun k hk => ctx.disjoint _ (hin k hk)
      sail_step hrun => mr, smr, hmr
      obtain ⟨hsmr, hmr2⟩ := mem_read_cap_nonInterf htag heni (.Read .Data) pa pbmt aq (aq && rl) true
        hnowrap hout str str2 mr smr hlow_tr hmr
      subst smr
      rw [esm_bind_ok hmr2]
      cases mr with
      | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
      | Ok v => exact LowEqRel.toSafeNonInterf (by loweq_auto) str str2 res s1' hinv_tr hlow_tr hrun

private theorem execute_StoreCapImm_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth)
    (rs2 rs1 : regidx) (imm : BitVec 12) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr
      (execute_StoreCapImm rs2 rs1 imm) := by
  have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  intro s1 s2 res s1' hinv hlow hrun
  unfold execute_StoreCapImm at hrun ⊢
  dsimp only at hrun ⊢
  sail_step hrun => pair, sp, hp; rcases pair with ⟨auth_val, vaddr⟩
  have hsp := stateEq_get_cheri_mode_cap_addr rs1 _ s1 (auth_val, vaddr) sp hp; subst sp
  obtain ⟨sp2, hp2, _⟩ := loweq_get_cheri_mode_cap_addr SecretPAddr htag heni rs1 _ s1 s2 _ s1 hlow hp
  have hsp2 := stateEq_get_cheri_mode_cap_addr rs1 _ s2 _ sp2 hp2; subst sp2
  rw [esm_bind_ok hp2]
  sail_step hrun => err, se, he
  have hspec := pureSail_cap_mem_standard_errors auth_val vaddr .Cap_Write s1 err se he
  have hse := hspec.1; subst se
  rw [esm_bind_ok (hspec.2.2 s2)]
  cases err with
  | some r => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | none =>
    sail_step hrun => c0, sc0, hc0
    have hsc0 := stateEq_rY_bits rs2 s1 c0 sc0 hc0; subst sc0
    obtain ⟨sc0_2, hc0_2, _⟩ := loweq_rY_bits SecretPAddr htag heni rs2 s1 s2 c0 s1 hlow hc0
    have hsc0_2 := stateEq_rY_bits rs2 s2 c0 sc0_2 hc0_2; subst sc0_2
    rw [esm_bind_ok hc0_2]
    sail_step hrun => bc, sbc, hbc
    have hbc_spec := pureSail_canC auth_val s1 bc sbc hbc
    have hsbc := hbc_spec.1; subst sbc
    rw [esm_bind_ok (hbc_spec.2.2 s2)]
    sail_step hrun => c1, sc1, hc1
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hc1
    rw [esm_bind_ok (rfl : (Pure.pure _ : SailM _).run s2 = _)]
    sail_step hrun => c2, sc2, hc2
    have hsc2 := stateEq_legalizeStoredPermissions _ auth_val s1 c2 sc2 hc2; subst sc2
    obtain ⟨sc2_2, hc2_2, _⟩ := loweq_legalizeStoredPermissions SecretPAddr htag heni _ auth_val s1 s2 c2 s1 hlow hc2
    have hsc2_2 := stateEq_legalizeStoredPermissions _ auth_val s2 c2 sc2_2 hc2_2; subst sc2_2
    rw [esm_bind_ok hc2_2]
    sail_step hrun => tr, str, htr
    obtain ⟨str2, htr2, hlow_tr⟩ := ctx.translate_lowEq vaddr _ s1 s2 tr str hinv.vmem hlow htr
    have hinv_tr := hinv.ofVmemCtrlStep (by
      have := vc.translate_step vaddr _ s1 tr str hinv.vmem htr
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩)
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
    | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto) str str2 res s1' hinv_tr hlow_tr hrun

private theorem execute_StoreCondCap_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr
      (execute_StoreCondCap rd rs2 rs1 aq rl) := by
  have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  intro s1 s2 res s1' hinv hlow hrun
  unfold execute_StoreCondCap at hrun ⊢
  sail_step hrun => pair, sp, hp; rcases pair with ⟨auth_val, vaddr⟩
  have hsp := stateEq_get_cheri_mode_cap_addr rs1 _ s1 (auth_val, vaddr) sp hp; subst sp
  obtain ⟨sp2, hp2, _⟩ := loweq_get_cheri_mode_cap_addr SecretPAddr htag heni rs1 _ s1 s2 _ s1 hlow hp
  have hsp2 := stateEq_get_cheri_mode_cap_addr rs1 _ s2 _ sp2 hp2; subst sp2
  rw [esm_bind_ok hp2]
  sail_step hrun => err, se, he
  have hspec := pureSail_cap_mem_standard_errors auth_val vaddr .Cap_Write s1 err se he
  have hse := hspec.1; subst se
  rw [esm_bind_ok (hspec.2.2 s2)]
  cases err with
  | some r => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | none =>
    sail_step hrun => c0, sc0, hc0
    have hsc0 := stateEq_rY_bits rs2 s1 c0 sc0 hc0; subst sc0
    obtain ⟨sc0_2, hc0_2, _⟩ := loweq_rY_bits SecretPAddr htag heni rs2 s1 s2 c0 s1 hlow hc0
    have hsc0_2 := stateEq_rY_bits rs2 s2 c0 sc0_2 hc0_2; subst sc0_2
    rw [esm_bind_ok hc0_2]
    sail_step hrun => bc, sbc, hbc
    have hbc_spec := pureSail_canC auth_val s1 bc sbc hbc
    have hsbc := hbc_spec.1; subst sbc
    rw [esm_bind_ok (hbc_spec.2.2 s2)]
    sail_step hrun => c1, sc1, hc1
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hc1
    rw [esm_bind_ok (rfl : (Pure.pure _ : SailM _).run s2 = _)]
    sail_step hrun => c2, sc2, hc2
    have hsc2 := stateEq_legalizeStoredPermissions _ auth_val s1 c2 sc2 hc2; subst sc2
    obtain ⟨sc2_2, hc2_2, _⟩ := loweq_legalizeStoredPermissions SecretPAddr htag heni _ auth_val s1 s2 c2 s1 hlow hc2
    have hsc2_2 := stateEq_legalizeStoredPermissions _ auth_val s2 c2 sc2_2 hc2_2; subst sc2_2
    rw [esm_bind_ok hc2_2]
    sail_step hrun => tr, str, htr
    obtain ⟨str2, htr2, hlow_tr⟩ := ctx.translate_lowEq vaddr _ s1 s2 tr str hinv.vmem hlow htr
    have hinv_tr := hinv.ofVmemCtrlStep (by
      have := vc.translate_step vaddr _ s1 tr str hinv.vmem htr
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩)
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
    | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto) str str2 res s1' hinv_tr hlow_tr hrun

private theorem execute_AMOSwapCap_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr
      (execute_AMOSwapCap rd rs2 rs1 aq rl) := by
  have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  intro s1 s2 res s1' hinv hlow hrun
  unfold execute_AMOSwapCap at hrun ⊢
  sail_step hrun => pair, sp, hp; rcases pair with ⟨auth_val, vaddr⟩
  have hsp := stateEq_get_cheri_mode_cap_addr rs1 _ s1 (auth_val, vaddr) sp hp; subst sp
  obtain ⟨sp2, hp2, _⟩ := loweq_get_cheri_mode_cap_addr SecretPAddr htag heni rs1 _ s1 s2 _ s1 hlow hp
  have hsp2 := stateEq_get_cheri_mode_cap_addr rs1 _ s2 _ sp2 hp2; subst sp2
  rw [esm_bind_ok hp2]
  sail_step hrun => err, se, he
  have hspec := pureSail_cap_mem_standard_errors auth_val vaddr .Cap_ReadWrite s1 err se he
  have hse := hspec.1; subst se
  rw [esm_bind_ok (hspec.2.2 s2)]
  cases err with
  | some r => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | none =>
    obtain ⟨hauth_m, halign⟩ := hspec.2.1 rfl
    rcases vaddr with ⟨va⟩
    have hauth_s1 : Auth.holds auth_val :=
      ((UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s1 htag).get_cheri_mode_cap_addr
        rs1 _ s1 (auth_val, Virtaddr va) s1 hinv.toFullUnprivSelf hp).2.1
    have hva_in : ∀ k < Functions.cap_size.toNat, R.sandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
      fun k hk => ctx.readFetchBound.1 auth_val _ hauth_s1
        (capMemAuthorised_read_bytes auth_val va .Cap_ReadWrite (Or.inr rfl) hauth_m k hk)
    have hsub := is_aligned_16_subpage va halign
    sail_step hrun => c0, sc0, hc0
    have hsc0 := stateEq_rY_bits rs2 s1 c0 sc0 hc0; subst sc0
    obtain ⟨sc0_2, hc0_2, _⟩ := loweq_rY_bits SecretPAddr htag heni rs2 s1 s2 c0 s1 hlow hc0
    have hsc0_2 := stateEq_rY_bits rs2 s2 c0 sc0_2 hc0_2; subst sc0_2
    rw [esm_bind_ok hc0_2]
    sail_step hrun => bc, sbc, hbc
    have hbc_spec := pureSail_canC auth_val s1 bc sbc hbc
    have hsbc := hbc_spec.1; subst sbc
    rw [esm_bind_ok (hbc_spec.2.2 s2)]
    sail_step hrun => c1, sc1, hc1
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hc1
    rw [esm_bind_ok (rfl : (Pure.pure _ : SailM _).run s2 = _)]
    sail_step hrun => c2, sc2, hc2
    have hsc2 := stateEq_legalizeStoredPermissions _ auth_val s1 c2 sc2 hc2; subst sc2
    obtain ⟨sc2_2, hc2_2, _⟩ := loweq_legalizeStoredPermissions SecretPAddr htag heni _ auth_val s1 s2 c2 s1 hlow hc2
    have hsc2_2 := stateEq_legalizeStoredPermissions _ auth_val s2 c2 sc2_2 hc2_2; subst sc2_2
    rw [esm_bind_ok hc2_2]
    sail_step hrun => typ, styp, htyp
    have hstyp : styp = s1 := by
      sail_step htyp => b2, sb2, hb2
      have hsb2 := (pureSail_canC auth_val s1 b2 sb2 hb2).1; subst sb2
      cases b2 <;> exact (pure_ok_iff.mp htyp).2.symm
    subst styp
    have htyp2 : ((canC auth_val >>= fun b2 =>
        if b2 = true then Pure.pure ext_access_type.Tagged
        else Pure.pure ext_access_type.Data) : SailM ext_access_type).run s2 = .ok typ s2 := by
      sail_step htyp => b2, sb2, hb2
      have hsp2' := pureSail_canC auth_val s1 b2 sb2 hb2
      have hsb2 := hsp2'.1; subst sb2
      rw [esm_bind_ok (hsp2'.2.2 s2)]
      cases b2 <;> exact (pure_ok_iff.mp htyp).1 ▸ rfl
    rw [esm_bind_ok htyp2]
    sail_step hrun => acc, sacc, hacc
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hacc
    rw [esm_bind_ok (rfl : (Pure.pure _ : SailM _).run s2 = _)]
    sail_step hrun => tr, str, htr
    obtain ⟨str2, htr2, hlow_tr⟩ := ctx.translate_lowEq (Virtaddr va)
      (.ReadWrite (typ, if c2.tag = true then ext_access_type.Tagged else ext_access_type.Data))
      s1 s2 tr str hinv.vmem hlow htr
    have hinv_tr := hinv.ofVmemCtrlStep (by
      have := vc.translate_step (Virtaddr va)
        (.ReadWrite (typ, if c2.tag = true then ext_access_type.Tagged else ext_access_type.Data))
        s1 tr str hinv.vmem htr
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩)
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
    | Ok tup =>
      rcases tup with ⟨pa, pbmt, ep⟩
      obtain ⟨hnowrap, hin⟩ := vc.translate_subpage va Functions.cap_size.toNat
        (.ReadWrite (typ, if c2.tag = true then ext_access_type.Tagged else ext_access_type.Data))
        (bits_of_physaddr pa) pbmt ep s1 str
        hinv.vmem (by decide) hsub hva_in (by cases pa; exact htr)
      have hout : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
        fun k hk => ctx.disjoint _ (hin k hk)
      cases hwea : mem_write_ea_cap pa (aq && rl) rl false with
      | Err _ => simp only [hwea] at hrun ⊢; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
      | Ok _ =>
        simp only [hwea] at hrun ⊢
        sail_step hrun => mr, smr, hmr
        obtain ⟨hsmr, hmr2⟩ := mem_read_cap_nonInterf htag heni
          (.ReadWrite (typ, if c2.tag = true then ext_access_type.Tagged else ext_access_type.Data))
          pa pbmt aq (aq && rl) false
          hnowrap hout str str2 mr smr hlow_tr hmr
        subst smr
        rw [esm_bind_ok hmr2]
        cases mr with
        | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨str2, rfl, hlow_tr⟩
        | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto) str str2 res s1' hinv_tr hlow_tr hrun

section LowEqDispatch

open Lean Meta Elab Tactic

private def memLowEqTable : Std.HashMap Name (Name × Bool) :=
  Std.HashMap.ofList [
    (``LeanRV64D.Functions.execute_LOAD, (``MemNonInterfContract.load_ni, true)),
    (``LeanRV64D.Functions.execute_LOAD_FP, (``MemNonInterfContract.load_fp_ni, true)),
    (``LeanRV64D.Functions.execute_LOADRES, (``MemNonInterfContract.loadres_ni, true)),
    (``LeanRV64D.Functions.execute_STORE, (``MemNonInterfContract.store_ni, true)),
    (``LeanRV64D.Functions.execute_STORE_FP, (``MemNonInterfContract.store_fp_ni, true)),
    (``LeanRV64D.Functions.execute_STORECON, (``MemNonInterfContract.storecon_ni, true)),
    (``LeanRV64D.Functions.execute_AMO, (``MemNonInterfContract.amo_ni, true)),
    (``LeanRV64D.Functions.execute_ZICBOZ, (``MemNonInterfContract.zicboz_ni, true)),
    (``LeanRV64D.Functions.execute_ZICBOM, (``MemNonInterfContract.zicbom_ni, true)),
    (``LeanRV64D.Functions.execute_VLSEGTYPE, (``MemNonInterfContract.vlseg_ni, true)),
    (``LeanRV64D.Functions.execute_VLSEGFFTYPE, (``MemNonInterfContract.vlsegff_ni, true)),
    (``LeanRV64D.Functions.execute_VLSSEGTYPE, (``MemNonInterfContract.vlsseg_ni, true)),
    (``LeanRV64D.Functions.execute_VLUXSEGTYPE, (``MemNonInterfContract.vluxseg_ni, true)),
    (``LeanRV64D.Functions.execute_VLOXSEGTYPE, (``MemNonInterfContract.vloxseg_ni, true)),
    (``LeanRV64D.Functions.execute_VLRETYPE, (``MemNonInterfContract.vlre_ni, true)),
    (``LeanRV64D.Functions.execute_VSSEGTYPE, (``MemNonInterfContract.vsseg_ni, true)),
    (``LeanRV64D.Functions.execute_VSSSEGTYPE, (``MemNonInterfContract.vssseg_ni, true)),
    (``LeanRV64D.Functions.execute_VSUXSEGTYPE, (``MemNonInterfContract.vsuxseg_ni, true)),
    (``LeanRV64D.Functions.execute_VSOXSEGTYPE, (``MemNonInterfContract.vsoxseg_ni, true)),
    (``LeanRV64D.Functions.execute_VSRETYPE, (``MemNonInterfContract.vsre_ni, true)),
    (``LeanRV64D.Functions.execute_VMTYPE, (``MemNonInterfContract.vm_ni, true)),
    (``LeanRV64D.Functions.execute_LoadCapImm, (``execute_LoadCapImm_nonInterf, false)),
    (``LeanRV64D.Functions.execute_LoadResCap, (``execute_LoadResCap_nonInterf, false)),
    (``LeanRV64D.Functions.execute_StoreCapImm, (``execute_StoreCapImm_nonInterf, false)),
    (``LeanRV64D.Functions.execute_StoreCondCap, (``execute_StoreCondCap_nonInterf, false)),
    (``LeanRV64D.Functions.execute_AMOSwapCap, (``execute_AMOSwapCap_nonInterf, false))
  ]

private def compressedMemCapSet : Std.HashSet Name :=
  Std.HashSet.ofList [
    ``LeanRV64D.Functions.execute_C_LW, ``LeanRV64D.Functions.execute_C_LD,
    ``LeanRV64D.Functions.execute_C_LWSP, ``LeanRV64D.Functions.execute_C_LDSP,
    ``LeanRV64D.Functions.execute_C_LBU, ``LeanRV64D.Functions.execute_C_LHU,
    ``LeanRV64D.Functions.execute_C_LH,
    ``LeanRV64D.Functions.execute_C_FLW, ``LeanRV64D.Functions.execute_C_FLD,
    ``LeanRV64D.Functions.execute_C_FLWSP, ``LeanRV64D.Functions.execute_C_FLDSP,
    ``LeanRV64D.Functions.execute_C_SW, ``LeanRV64D.Functions.execute_C_SD,
    ``LeanRV64D.Functions.execute_C_SWSP, ``LeanRV64D.Functions.execute_C_SDSP,
    ``LeanRV64D.Functions.execute_C_SB, ``LeanRV64D.Functions.execute_C_SH,
    ``LeanRV64D.Functions.execute_C_FSW, ``LeanRV64D.Functions.execute_C_FSD,
    ``LeanRV64D.Functions.execute_C_FSWSP, ``LeanRV64D.Functions.execute_C_FSDSP,
    ``LeanRV64D.Functions.execute_C_LY, ``LeanRV64D.Functions.execute_C_LYSP,
    ``LeanRV64D.Functions.execute_C_SY, ``LeanRV64D.Functions.execute_C_SYSP
  ]

private partial def stripLetsLowEq (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripLetsLowEq (b.instantiate1 v)
  | e' => e'

elab "dispatch_loweq_execute " ctxTerm:term : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let tFn := target.getAppFn
    let tArgs := target.getAppArgs
    if !tFn.isConstOf ``SafeNonInterf || tArgs.size < 4 then return
    let pExpr := tArgs[0]!
    let sExpr := tArgs[1]!
    let mExpr := tArgs[3]!.consumeMData
    let mFn := mExpr.getAppFn
    let mArgs := mExpr.getAppArgs
    if mFn.isConstOf ``Pure.pure || mFn.isConstOf ``EStateM.pure then
      let valExpr := mArgs[mArgs.size - 1]!
      let prf ← mkAppOptM ``SafeNonInterf.pure #[some pExpr, some sExpr, none, some valExpr]
      goal.assign prf
      return
    let some c := mFn.constName? | return
    let env ← getEnv
    let ctxExpr ← Term.elabTerm ctxTerm none
    if let some thmName := (LowEqAuto.lowEqExt.getState env)[c]? then
      let sbCtx ← mkAppM ``ConfCtx.sandbox #[ctxExpr]
      let htag ← mkAppM ``SandboxCtx.tagRam #[sbCtx]
      let heni ← mkAppM ``ConfCtx.externNi #[ctxExpr]
      let lePrf ← mkAppM thmName (#[sExpr, htag, heni] ++ mArgs)
      let prf ← mkAppOptM ``LowEqRel.toSafeNonInterf #[some pExpr, some sExpr, none, some mExpr, some lePrf]
      goal.assign prf
      return
    if compressedMemCapSet.contains c then
      let some mUnfolded ← unfoldDefinition? mExpr
        | throwError "dispatch_loweq_execute: failed to unfold {c}"
      let u := stripLetsLowEq mUnfolded
      let some uName := u.getAppFn.constName?
        | throwError "dispatch_loweq_execute: unexpected unfolded compressed op {u}"
      let uArgs := u.getAppArgs
      let some (thmName, isMem) := memLowEqTable[uName]?
        | throwError "dispatch_loweq_execute: unknown compressed target {uName}"
      let base ← if isMem then mkAppM ``ConfCtx.memNi #[ctxExpr] else pure ctxExpr
      let thmInfo ← getConstInfo thmName
      let args ← pure (#[base] ++ uArgs)
      let (mvars, bInfos, _) ← forallMetaTelescope thmInfo.type
      let mut explicitIdx := 0
      for i in [:mvars.size] do
        if bInfos[i]! == .default && explicitIdx < args.size then
          unless ← isDefEq mvars[i]! args[explicitIdx]! do
            throwError "dispatch_loweq_execute ({thmName}): arg {explicitIdx} mismatch"
          explicitIdx := explicitIdx + 1
      let cExpr ← mkConstWithFreshMVarLevels thmName
      let res := mkAppN cExpr mvars
      let ok ← isDefEq (← inferType res) target
      let prf ← instantiateMVars res
      if !ok || prf.hasMVar then
        throwError "dispatch_loweq_execute ({thmName}): ok={ok} hasMVar={prf.hasMVar} type={← inferType prf} target={target}"
      goal.assign prf
      return
    if let some (thmName, isMem) := memLowEqTable[c]? then
      let base ← if isMem then mkAppM ``ConfCtx.memNi #[ctxExpr] else pure ctxExpr
      let thmInfo ← getConstInfo thmName
      let args ← pure (#[base] ++ mArgs)
      let (mvars, bInfos, _) ← forallMetaTelescope thmInfo.type
      let mut explicitIdx := 0
      for i in [:mvars.size] do
        if bInfos[i]! == .default && explicitIdx < args.size then
          unless ← isDefEq mvars[i]! args[explicitIdx]! do
            throwError "dispatch_loweq_execute ({thmName}): arg {explicitIdx} mismatch"
          explicitIdx := explicitIdx + 1
      let cExpr ← mkConstWithFreshMVarLevels thmName
      let res := mkAppN cExpr mvars
      let ok ← isDefEq (← inferType res) target
      let prf ← instantiateMVars res
      if !ok || prf.hasMVar then
        throwError "dispatch_loweq_execute ({thmName}): ok={ok} hasMVar={prf.hasMVar} type={← inferType prf} target={target}"
      goal.assign prf
      return
    throwError "dispatch_loweq_execute: unhandled constructor `{c}` in `{mExpr}`"

end LowEqDispatch

/-- **Full-ISA Instruction Read Non-Interference (All 386 Constructors)**:
    Under `ConfCtx vc SecretPAddr Auth` and `CoreSandboxInv`, every RV64D+CHERI
    instruction preserves `LowEq SecretPAddr` and produces the exact same
    `ExecutionResult` across any two states differing only inside `SecretPAddr`. -/
theorem execute_all_nonInterf
    {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth)
    (inst : instruction) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute inst) := by
  cases inst <;> (rename_i sub; cases sub)
  all_goals
    dsimp only [LeanRV64D.Functions.execute]
    dispatch_loweq_execute ctx

/-! ### 5. `UserSandboxStep` & `UserSandboxTrace` Confidentiality -/

/-- A state relation preserves `LowEq SecretPAddr` in lockstep. -/
def LowEqRelProp (SecretPAddr : BitVec 64 → Prop) (R : State → State → Prop) : Prop :=
  ∀ s1 s2 s1', LowEq SecretPAddr s1 s2 → R s1 s1' → ∃ s2', R s2 s2' ∧ LowEq SecretPAddr s1' s2'

/-- Single-step U-mode sandbox confidentiality over `UserSandboxStep`. -/
theorem user_sandbox_step_confidentiality
    {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (ctx : ConfCtx vc SecretPAddr Auth)
    {calleeRel trapRel : State → State → Prop}
    (hcallee_ni : LowEqRelProp SecretPAddr calleeRel)
    (htrap_ni : LowEqRelProp SecretPAddr trapRel)
    {s0 s1 s2 s1' : State}
    (hinv : UserSandboxInv Auth vc s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (hstep : UserSandboxStep vc Auth ctx.sandbox calleeRel trapRel s1 s1') :
    ∃ s2', UserSandboxStep vc Auth ctx.sandbox calleeRel trapRel s2 s2' ∧
      LowEq SecretPAddr s1' s2' := by
  cases hstep with
  | fetch hf =>
    obtain ⟨s2', hf2, hlow'⟩ := fetch_nonInterf ctx s1 s2 _ s1' hinv.core hlow hf
    exact ⟨s2', .fetch hf2, hlow'⟩
  | exec hns hex htick =>
    obtain ⟨s2a, hex2, hlow1⟩ := execute_all_nonInterf ctx _ s1 s2 _ _ hinv.core hlow hex
    obtain ⟨s2', htick2, hlow'⟩ := loweq_tick_pc SecretPAddr ctx.sandbox.tagRam ctx.externNi () _ s2a () s1' hlow1 htick
    exact ⟨s2', .exec hns hex2 htick2, hlow'⟩
  | sentry_call hsen hex htick hcal =>
    obtain ⟨s2a, hex2, hlow1⟩ := execute_all_nonInterf ctx _ s1 s2 _ _ hinv.core hlow hex
    obtain ⟨s2b, htick2, hlow2⟩ := loweq_tick_pc SecretPAddr ctx.sandbox.tagRam ctx.externNi () _ s2a () _ hlow1 htick
    obtain ⟨s2', hcal2, hlow'⟩ := hcallee_ni _ s2b s1' hlow2 hcal
    exact ⟨s2', .sentry_call hsen hex2 htick2 hcal2, hlow'⟩
  | trap_call htr =>
    obtain ⟨s2', htr2, hlow'⟩ := htrap_ni s1 s2 s1' hlow htr
    exact ⟨s2', .trap_call htr2, hlow'⟩

/-- Multi-step U-mode sandbox confidentiality across arbitrary `UserSandboxTrace`s. -/
theorem user_sandbox_confidentiality_trace
    {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (ctx : ConfCtx vc SecretPAddr Auth)
    {calleeRel trapRel : State → State → Prop}
    (hcallee : UserSentryCalleeContract vc Auth calleeRel)
    (htrap : UserTrapHandlerContract vc Auth trapRel)
    (hcallee_ni : LowEqRelProp SecretPAddr calleeRel)
    (htrap_ni : LowEqRelProp SecretPAddr trapRel)
    {s0 s1 s2 s1' : State}
    (hinv : UserSandboxInv Auth vc s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (htr : UserSandboxTrace vc Auth ctx.sandbox calleeRel trapRel s1 s1') :
    UserSandboxInv Auth vc s0 s1' ∧
    ∃ s2', UserSandboxTrace vc Auth ctx.sandbox calleeRel trapRel s2 s2' ∧
      LowEq SecretPAddr s1' s2' := by
  induction htr generalizing s2 with
  | refl _ => exact ⟨hinv, s2, .refl s2, hlow⟩
  | step h _ ih =>
    have hinv' := user_sandbox_step_isolation hcallee htrap hinv h
    obtain ⟨s2a, hstep2, hlow'⟩ := user_sandbox_step_confidentiality ctx hcallee_ni htrap_ni hinv hlow h
    obtain ⟨hinv_end, s2', htr2, hlow_end⟩ := ih hinv' hlow'
    exact ⟨hinv_end, s2', .step hstep2 htr2, hlow_end⟩

/-- Bare-mode (`satp.MODE = 0`) specialization of `user_sandbox_confidentiality_trace`. -/
theorem user_sandbox_bare_confidentiality
    {P SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (sb : SandboxCtx ⟨P, P, fun a => ¬ P a⟩ (VmemContract.ofBare P) Auth)
    (hdisj : DisjointPAddr P SecretPAddr)
    (hrf : AuthReadFetchBoundedToVAddr Auth P)
    (heni : ExternNonInterf SecretPAddr)
    (hmemNi : MemNonInterfContract (VmemContract.ofBare P) SecretPAddr Auth)
    {calleeRel trapRel : State → State → Prop}
    (hcallee : UserSentryCalleeContract (VmemContract.ofBare P) Auth calleeRel)
    (htrap : UserTrapHandlerContract (VmemContract.ofBare P) Auth trapRel)
    (hcallee_ni : LowEqRelProp SecretPAddr calleeRel)
    (htrap_ni : LowEqRelProp SecretPAddr trapRel)
    {s0 s1 s2 s1' : State}
    (hinv : UserSandboxInv Auth (VmemContract.ofBare P) s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (htr : UserSandboxTrace (VmemContract.ofBare P) Auth sb calleeRel trapRel s1 s1') :
    UserSandboxInv Auth (VmemContract.ofBare P) s0 s1' ∧
    ∃ s2', UserSandboxTrace (VmemContract.ofBare P) Auth sb calleeRel trapRel s2 s2' ∧
      LowEq SecretPAddr s1' s2' :=
  user_sandbox_confidentiality_trace
    (ConfCtx.ofBare sb hdisj hrf heni hmemNi)
    hcallee htrap hcallee_ni htrap_ni hinv hlow htr

end CheriProofs
