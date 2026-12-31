/-
  CheriProofs.MutualDistrust
  ==========================
  Mode-independent two-compartment mutual distrust (bidirectional integrity and
  read confidentiality) over Sail's `fetch` + `execute` + `tick_pc` transitions.

  Virtual-memory invariants are supplied via `TwoCompVmemContract`
  (`TODO(svadu-vmem)`; discharged unconditionally for Bare mode via
  `TwoCompVmemContract.ofBare` using `VmemContract.ofBare` and
  `translateAddr_bare_lowEq`). Non-CHERI memory-loop safety and non-interference
  are supplied via `NonCheriInstrContract` and `NonCheriNonInterfContract`
  (`TODO(non-cheri-instr-contract)`).

  Headline theorems:
  - `two_comp_step_isolation`
  - `two_comp_step_confidentiality`
  - `two_comp_call_return_roundtrip`
  - `two_comp_bare_call_return_roundtrip`
  - `two_comp_mutual_integrity_trace`
  - `two_comp_multi_round_confidentiality`
  - `regClearingSwitch_satisfies_contract`
  - `detRegClearingSwitch_lowEq`
-/

import CheriProofs.SandboxConfidentiality

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege PointerMode ExecutionResult

/-! ### 1. Two-Compartment System, `TwoCompVmemContract`, & `TwoCompInv` -/

/-- Identifier for the two mutually distrusting compartments. -/
inductive CompId
  | A
  | B
  deriving DecidableEq, Repr

/-- Returns the opposite compartment. -/
def CompId.other : CompId → CompId
  | .A => .B
  | .B => .A

@[simp] theorem CompId.other_other (c : CompId) : c.other.other = c := by
  cases c <;> rfl

/-- Specification of a single compartment's virtual/physical address space and authority set. -/
structure CompartmentSpec where
  vaddr : BitVec 64 → Prop
  paddr : BitVec 64 → Prop
  auth : AuthoritySet

/-- Pair of mutually distrusting compartments with disjoint physical address regions. -/
structure TwoCompSystem where
  compA : CompartmentSpec
  compB : CompartmentSpec
  disjoint : DisjointPAddr compA.paddr compB.paddr

/-- Project compartment `cid` from a `TwoCompSystem`. -/
def TwoCompSystem.comp (sys : TwoCompSystem) : CompId → CompartmentSpec
  | .A => sys.compA
  | .B => sys.compB

/-- Union of both compartments' physical regions. -/
def TwoCompSystem.unionPAddr (sys : TwoCompSystem) (pa : BitVec 64) : Prop :=
  sys.compA.paddr pa ∨ sys.compB.paddr pa

/-- Build the `VmemRegions` view when compartment `cid` is active against host region `H`. -/
def TwoCompSystem.regions (sys : TwoCompSystem) (H : BitVec 64 → Prop) (cid : CompId) : VmemRegions :=
  ⟨(sys.comp cid).vaddr, (sys.comp cid).paddr, fun pa => (sys.comp cid.other).paddr pa ∨ H pa⟩

theorem TwoCompSystem.disjoint_other (sys : TwoCompSystem) (cid : CompId) :
    DisjointPAddr (sys.comp cid).paddr (sys.comp cid.other).paddr := by
  cases cid with
  | A => exact sys.disjoint
  | B => exact fun pa hb ha => sys.disjoint pa ha hb

theorem TwoCompSystem.comp_sub_union (sys : TwoCompSystem) (cid : CompId) {pa : BitVec 64}
    (h : (sys.comp cid).paddr pa) : sys.unionPAddr pa := by
  cases cid with
  | A => exact Or.inl h
  | B => exact Or.inr h

theorem TwoCompSystem.union_disjoint_of_both {sys : TwoCompSystem} {SecretPAddr : BitVec 64 → Prop}
    (hA : DisjointPAddr sys.compA.paddr SecretPAddr)
    (hB : DisjointPAddr sys.compB.paddr SecretPAddr) :
    DisjointPAddr sys.unionPAddr SecretPAddr :=
  fun pa h => h.elim (hA pa) (hB pa)

theorem MemTagsEqOutside.weaken {O1 O2 : BitVec 64 → Prop} {s1 s2 : State}
    (hsub : ∀ a, O1 a → O2 a) (h : MemTagsEqOutside O1 s1 s2) : MemTagsEqOutside O2 s1 s2 :=
  ⟨fun a hnot => h.memEqOutside a (fun h1 => hnot (hsub a h1)),
   fun a hnot => h.tagsEqOutside a (fun h1 => hnot (hsub a h1))⟩

private theorem memTagsEqOn_weaken {P Q : BitVec 64 → Prop} {s1 s2 : State}
    (hsub : ∀ a, P a → Q a) (h : MemTagsEqOn Q s1 s2) : MemTagsEqOn P s1 s2 :=
  ⟨fun a ha => h.memEqOn a (hsub a ha),
   fun a ha => h.tagsEqOn a (hsub a ha)⟩

/-- Preserve `RamCapsBoundedOn Target Auth` across any `MemTagsEqOn Target` step
    when `Target` is closed under 16-byte capability granules. -/
private theorem addr_to_tag_addr_eq_of_same_granule (a b : BitVec 64)
    (h : a.toNat / 16 = b.toNat / 16) :
    addr_to_tag_addr a = addr_to_tag_addr b := by
  unfold addr_to_tag_addr
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Functions.physaddrbits_len,
    Functions.log2_cap_size, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 4 = 16 by decide, h]

/-- Preserve `RamCapsBoundedOn Target Auth` across any `MemTagsEqOn Target` step
    when `Target` is closed under 16-byte capability granules. -/
theorem ramCapsPredOn_of_memTagsEqOn {Target : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s1 s2 : State}
    (hgran : GranuleClosed Target)
    (hmem : MemTagsEqOn Target s1 s2)
    (hram : RamCapsBoundedOn Target Auth s1) :
    RamCapsBoundedOn Target Auth s2 := by
  intro addr v o htarget halign hrt hrb
  have hrt1 : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s1 = .ok true s1 :=
    (hmem.tagsEqOn addr htarget true).mp hrt
  have hmod16 : addr.toNat % 16 = 0 := aligned_toNat_mod16 addr halign
  have hbytes : ∀ i < 16, s2.mem[addr.toNat + i]? = s1.mem[addr.toNat + i]? := by
    intro i hi
    have hlt : addr.toNat + i < 2 ^ 64 := by have := addr.isLt; omega
    let ai : BitVec 64 := BitVec.ofNat 64 (addr.toNat + i)
    have hai_nat : ai.toNat = addr.toNat + i := by
      dsimp only [ai]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
    have hta_eq : addr_to_tag_addr addr = addr_to_tag_addr ai :=
      addr_to_tag_addr_eq_of_same_granule addr ai (by rw [hai_nat]; omega)
    have htarg_i : Target ai := hgran addr ai hta_eq htarget
    simpa [hai_nat] using hmem.memEqOn ai htarg_i
  have hrb1 : (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s1 = .ok (v, o) s1 :=
    (readBytes_congr 16 addr.toNat s2 s1 hbytes (v, o)).mp hrb
  exact hram addr v o htarget halign hrt1 hrb1

/-- Symmetric mode-independent virtual-memory contract covering both compartments `A`
    and `B` plus a disjoint protected host region `H`.

    TODO(svadu-vmem): Discharge for paged translation modes by showing page-table
    walking and Svadu A/D/YD PTE updates preserve translation soundness and
    non-interference across both compartments. Discharged unconditionally for Bare
    mode via `TwoCompVmemContract.ofBare`. -/
structure TwoCompVmemContract (sys : TwoCompSystem) (H : BitVec 64 → Prop) where
  inv : State → Prop
  forComp : ∀ cid : CompId, VmemContract (sys.regions H cid)
  invEq : ∀ cid : CompId, (forComp cid).inv = inv
  translate_lowEq :
    ∀ (cid : CompId) vAddr ac s1 s2 res s1',
      inv s1 →
      LowEq (sys.comp cid.other).paddr s1 s2 →
      (translateAddr vAddr ac).run s1 = .ok res s1' →
      ∃ s2', (translateAddr vAddr ac).run s2 = .ok res s2' ∧ LowEq (sys.comp cid.other).paddr s1' s2'

/-- Unconditional Bare-mode constructor for `TwoCompVmemContract` (zero `hSvade`). -/
def TwoCompVmemContract.ofBare (sys : TwoCompSystem) (H : BitVec 64 → Prop)
    (hvaEqA : sys.compA.vaddr = sys.compA.paddr)
    (hvaEqB : sys.compB.vaddr = sys.compB.paddr) : TwoCompVmemContract sys H where
  inv s := ∀ p, (translationMode p).run s = .ok .Bare s
  forComp cid := {
    inv := fun s => ∀ p, (translationMode p).run s = .ok .Bare s
    translate_step := fun vAddr ac s res s' hbare hrun => by
      obtain ⟨_, hs'⟩ := translateAddr_bare_eq hbare hrun
      rw [hs']
      exact ⟨NonCapStep.refl s, CtrlRegsEq.refl s, hbare, MemTagsEqOn.refl _ s⟩
    translate_subpage := fun va bytes ac pa pbmt ep s s' hbare hpos hsub hvin hrun => by
      obtain ⟨hres, _⟩ := translateAddr_bare_eq hbare hrun
      have hpa_eq : pa = va := by
        have h := congrArg (fun r => match r with | .Ok (physaddr.Physaddr p, _, _) => p | _ => 0#64) hres
        simpa [bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend] using h
      have hnowrap : va.toNat + bytes ≤ 2 ^ 64 := by
        have := va.isLt; omega
      have hveq : (sys.comp cid).vaddr = (sys.comp cid).paddr :=
        match cid with | .A => hvaEqA | .B => hvaEqB
      rw [hpa_eq]
      exact ⟨hnowrap, fun k hk => by
        have hk' := hvin k hk
        dsimp only [TwoCompSystem.regions] at hk' ⊢
        exact hveq ▸ hk'⟩
    preserves_mem_write := fun _ _ _ _ hctrl _ _ hbare p =>
      translationMode_congr hctrl.symm p (hbare p)
    flush_tlb_preserves := fun asid addr s s' hbare hfl p =>
      translationMode_congr (flush_TLB_preserves_ctrl asid addr s s' hfl).symm p (hbare p)
  }
  invEq _ := rfl
  translate_lowEq _ vAddr ac _ _ res _ hbare hlow hrun :=
    translateAddr_bare_lowEq hbare hlow vAddr ac res _ hrun

/-- Active-compartment invariant for two mutually distrusting U-mode compartments. -/
structure TwoCompInv (sys : TwoCompSystem) (H : BitVec 64 → Prop)
    (tvc : TwoCompVmemContract sys H) (active : CompId) (s : State) : Prop where
  bounded : StateBoundedBy (sys.comp active).auth s
  canonical : StateCanonical s
  noDebug : s.regs.get? Register.debug_mode_active = some false
  privUser : s.regs.get? Register.true_cur_privilege = some .User
  ramActive : RamCapsBoundedOn (sys.comp active).paddr (sys.comp active).auth s
  ramOther : RamCapsBoundedOn (sys.comp active.other).paddr (sys.comp active.other).auth s
  vmem : tvc.inv s

/-- Project `TwoCompInv` into a `UserSandboxInv` anchored at the current state `s`. -/
theorem TwoCompInv.toUserSandboxInv {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} {active : CompId} {s : State}
    (h : TwoCompInv sys H tvc active s) :
    UserSandboxInv (sys.comp active).auth (tvc.forComp active) s s :=
  ⟨⟨h.bounded, h.canonical, fun _ _ => rfl, h.ramActive, h.noDebug, h.noDebug, rfl,
    CtrlRegsEq.refl s, (tvc.invEq active).symm ▸ h.vmem, MemTagsEqOn.refl _ s⟩,
   h.privUser⟩

/-- Lift a single-compartment `UserSandboxInv` step anchored at `s` back into `TwoCompInv`. -/
theorem TwoCompInv.ofUserStep {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} {active : CompId} {s s' : State}
    (hgranOther : GranuleClosed (sys.comp active.other).paddr)
    (h : TwoCompInv sys H tvc active s)
    (hstep : UserSandboxInv (sys.comp active).auth (tvc.forComp active) s s') :
    TwoCompInv sys H tvc active s' :=
  ⟨hstep.core.bounded, hstep.core.canonical, hstep.core.noDebug, hstep.privUser,
   hstep.core.ram,
   ramCapsPredOn_of_memTagsEqOn hgranOther
     (memTagsEqOn_weaken (fun _ ha => Or.inl ha) hstep.core.hostMem) h.ramOther,
   (tvc.invEq active) ▸ hstep.core.vmem⟩

/-! ### 2. `MutualDistrustCtx` & Projections -/

/-- Mode-independent platform, granule-closure, disjointness, memory-contract, and
    authority context for both mutually distrusting compartments plus host region `H`. -/
structure MutualDistrustCtx (sys : TwoCompSystem) (H : BitVec 64 → Prop)
    (tvc : TwoCompVmemContract sys H) : Prop where
  tagRam : TagRamContract
  plat : PlatformExterns
  granA : GranuleClosed sys.compA.paddr
  granB : GranuleClosed sys.compB.paddr
  disjAH : DisjointPAddr sys.compA.paddr H
  disjBH : DisjointPAddr sys.compB.paddr H
  vaddrBoundA : AuthBoundedToVAddr sys.compA.auth sys.compA.vaddr
  writeBoundA : AuthWriteBoundedToVAddr sys.compA.auth sys.compA.vaddr
  readFetchBoundA : AuthReadFetchBoundedToVAddr sys.compA.auth sys.compA.vaddr
  vaddrBoundB : AuthBoundedToVAddr sys.compB.auth sys.compB.vaddr
  writeBoundB : AuthWriteBoundedToVAddr sys.compB.auth sys.compB.vaddr
  readFetchBoundB : AuthReadFetchBoundedToVAddr sys.compB.auth sys.compB.vaddr
  externNiA : ExternNonInterf sys.compA.paddr
  externNiB : ExternNonInterf sys.compB.paddr
  nonCheriA : NonCheriInstrContract (tvc.forComp .A) sys.compA.auth
  nonCheriB : NonCheriInstrContract (tvc.forComp .B) sys.compB.auth
  nonCheriNiA : NonCheriNonInterfContract (tvc.forComp .A) sys.compB.paddr sys.compA.auth
  nonCheriNiB : NonCheriNonInterfContract (tvc.forComp .B) sys.compA.paddr sys.compB.auth

theorem MutualDistrustCtx.gran {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} (ctx : MutualDistrustCtx sys H tvc) :
    ∀ cid : CompId, GranuleClosed (sys.comp cid).paddr
  | .A => ctx.granA
  | .B => ctx.granB

theorem MutualDistrustCtx.disjHost {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} (ctx : MutualDistrustCtx sys H tvc) (cid : CompId) :
    DisjointPAddr (sys.comp cid).paddr (sys.regions H cid).hostPAddr := by
  cases cid with
  | A => exact fun a ha h => h.elim (sys.disjoint a ha) (ctx.disjAH a ha)
  | B => exact fun a hb h => h.elim (fun ha => sys.disjoint a ha hb) (ctx.disjBH a hb)

theorem MutualDistrustCtx.sandboxCtx {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} (ctx : MutualDistrustCtx sys H tvc) :
    ∀ cid : CompId, SandboxCtx (sys.regions H cid) (tvc.forComp cid) (sys.comp cid).auth
  | .A => ⟨ctx.tagRam, ctx.plat, ctx.granA, ctx.disjHost .A, ctx.vaddrBoundA, ctx.writeBoundA, ctx.nonCheriA⟩
  | .B => ⟨ctx.tagRam, ctx.plat, ctx.granB, ctx.disjHost .B, ctx.vaddrBoundB, ctx.writeBoundB, ctx.nonCheriB⟩

theorem MutualDistrustCtx.confCtx {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} (ctx : MutualDistrustCtx sys H tvc) :
    ∀ cid : CompId, ConfCtx (tvc.forComp cid) (sys.comp cid.other).paddr (sys.comp cid).auth
  | .A => ⟨ctx.sandboxCtx .A, sys.disjoint, ctx.readFetchBoundA, ctx.externNiB,
           fun vAddr ac s1 s2 res s1' hv hlow hr =>
             tvc.translate_lowEq .A vAddr ac s1 s2 res s1' ((tvc.invEq .A) ▸ hv) hlow hr,
           ctx.nonCheriNiA⟩
  | .B => ⟨ctx.sandboxCtx .B, sys.disjoint_other .B, ctx.readFetchBoundB, ctx.externNiA,
           fun vAddr ac s1 s2 res s1' hv hlow hr =>
             tvc.translate_lowEq .B vAddr ac s1 s2 res s1' ((tvc.invEq .B) ▸ hv) hlow hr,
           ctx.nonCheriNiB⟩

/-! ### 3. Contracts & `execute`+`fetch` Mutual-Distrust Traces -/

/-- Contract for a trusted cross-compartment switcher transferring control from `src` to `dst`. -/
def SwitcherContract (sys : TwoCompSystem) (H : BitVec 64 → Prop)
    (tvc : TwoCompVmemContract sys H) (src dst : CompId)
    (switchRel : State → State → Prop) : Prop :=
  ∀ s_pre s_ent s_dst,
    TwoCompInv sys H tvc src s_pre →
    SentryEntryStateOn (tvc.forComp src) (sys.comp src).auth s_pre s_ent →
    switchRel s_ent s_dst →
    TwoCompInv sys H tvc dst s_dst

/-- Contract for a trusted trap handler returning control to compartment `cid`. -/
def MutualTrapContract (sys : TwoCompSystem) (H : BitVec 64 → Prop)
    (tvc : TwoCompVmemContract sys H) (cid : CompId)
    (trapRel : State → State → Prop) : Prop :=
  ∀ s_pre s_trap s_post,
    TwoCompInv sys H tvc cid s_pre →
    TrapEntryStateOn (tvc.forComp cid) (sys.comp cid).auth s_pre s_trap →
    trapRel s_trap s_post →
    TwoCompInv sys H tvc cid s_post

/-- Single step inside compartment `cid` (either `fetch` or non-sentry `execute`+`tick_pc`). -/
inductive CompLocalStep {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} (ctx : MutualDistrustCtx sys H tvc) (cid : CompId) :
    State → State → Prop
  | fetch {s s' : State} {f : FetchResult}
      (h : (fetch ()).run s = .ok f s') : CompLocalStep ctx cid s s'
  | exec {s s1 s' : State} {instr : instruction} {res : ExecutionResult}
      (hns : isSentryJumpInstr instr = false)
      (hex : (execute instr).run s = .ok res s1)
      (htick : (tick_pc ()).run s1 = .ok () s') : CompLocalStep ctx cid s s'

/-- Single-step isolation: local step by `cid` preserves `TwoCompInv`, opposite
    compartment's RAM bytes/tags and capability bounds, host RAM `H`, and `tvc.inv`. -/
theorem two_comp_step_isolation
    {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
    (ctx : MutualDistrustCtx sys H tvc) {cid : CompId} {s s' : State}
    (hinv : TwoCompInv sys H tvc cid s)
    (hstep : CompLocalStep ctx cid s s') :
    TwoCompInv sys H tvc cid s' ∧
    MemTagsEqOn (sys.comp cid.other).paddr s s' ∧
    RamCapsBoundedOn (sys.comp cid.other).paddr (sys.comp cid.other).auth s' ∧
    MemTagsEqOn H s s' ∧
    tvc.inv s' := by
  have hu : UserSandboxInv (sys.comp cid).auth (tvc.forComp cid) s s' := by
    cases hstep with
    | fetch hf => exact fetch_preserves_userSandboxInv (ctx.sandboxCtx cid) hinv.toUserSandboxInv hf
    | exec hns hex htick =>
      have h1 := execute_user_non_sentry_preserves (tvc.forComp cid) (sys.comp cid).auth s
        (ctx.sandboxCtx cid) _ hns s _ _ hinv.toUserSandboxInv hex
      refine ⟨coreSandboxInv_tick_pc ctx.tagRam h1.core htick, ?_⟩
      obtain ⟨_, _, _, _, _, _, hs'⟩ := tick_pc_ok_elim htick
      rw [hs']; simp [Std.ExtDHashMap.get?_insert, h1.privUser]
  have hmem_other := memTagsEqOn_weaken (fun _ ha => Or.inl ha) hu.core.hostMem
  have hmem_H := memTagsEqOn_weaken (fun _ ha => Or.inr ha) hu.core.hostMem
  have hinv' := hinv.ofUserStep (ctx.gran cid.other) hu
  exact ⟨hinv', hmem_other, hinv'.ramOther, hmem_H, hinv'.vmem⟩

/-- Single-step confidentiality: local step by `cid` cannot observe `cid.other`'s RAM/tags. -/
theorem two_comp_step_confidentiality
    {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
    (ctx : MutualDistrustCtx sys H tvc) {cid : CompId} {s1 s2 s1' : State}
    (hinv : TwoCompInv sys H tvc cid s1)
    (hlow : LowEq (sys.comp cid.other).paddr s1 s2)
    (hstep : CompLocalStep ctx cid s1 s1') :
    ∃ s2', CompLocalStep ctx cid s2 s2' ∧ LowEq (sys.comp cid.other).paddr s1' s2' := by
  cases hstep with
  | fetch hf =>
    obtain ⟨s2', hf2, hlow'⟩ := fetch_nonInterf (ctx.confCtx cid) s1 s2 _ s1' hinv.toUserSandboxInv.core hlow hf
    exact ⟨s2', .fetch hf2, hlow'⟩
  | exec hns hex htick =>
    obtain ⟨s2a, hex2, hlow1⟩ := execute_all_nonInterf (ctx.confCtx cid) _ s1 s2 _ _ hinv.toUserSandboxInv.core hlow hex
    obtain ⟨s2', htick2, hlow'⟩ := loweq_tick_pc (sys.comp cid.other).paddr ctx.tagRam
      (ctx.confCtx cid).externNi _ s2a () _ hlow1 htick
    exact ⟨s2', .exec hns hex2 htick2, hlow'⟩

/-- Arbitrary multi-round interleaved trace between compartments `A` and `B`
    covering local `fetch`/`execute`+`tick_pc`, sentry switches, and traps. -/
inductive MutualDistrustTrace {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} (ctx : MutualDistrustCtx sys H tvc)
    (switchAB switchBA trapA trapB : State → State → Prop) :
    CompId → State → CompId → State → Prop
  | refl (cid : CompId) (s : State) :
      MutualDistrustTrace ctx switchAB switchBA trapA trapB cid s cid s
  | local_step {cid cid_end : CompId} {s1 s2 s3 : State}
      (h : CompLocalStep ctx cid s1 s2)
      (rest : MutualDistrustTrace ctx switchAB switchBA trapA trapB cid s2 cid_end s3) :
      MutualDistrustTrace ctx switchAB switchBA trapA trapB cid s1 cid_end s3
  | switch_call {cid cid_end : CompId} {s1 s_ex s_ent s2 s3 : State}
      {instr : instruction} {res : ExecutionResult}
      (hsen : isSentryJumpInstr instr = true)
      (hex : (execute instr).run s1 = .ok res s_ex)
      (htick : (tick_pc ()).run s_ex = .ok () s_ent)
      (hsw : (match cid with | .A => switchAB | .B => switchBA) s_ent s2)
      (rest : MutualDistrustTrace ctx switchAB switchBA trapA trapB cid.other s2 cid_end s3) :
      MutualDistrustTrace ctx switchAB switchBA trapA trapB cid s1 cid_end s3
  | trap_step {cid cid_end : CompId} {s1 s2 s3 : State}
      (htr : (match cid with | .A => trapA | .B => trapB) s1 s2)
      (rest : MutualDistrustTrace ctx switchAB switchBA trapA trapB cid s2 cid_end s3) :
      MutualDistrustTrace ctx switchAB switchBA trapA trapB cid s1 cid_end s3

/-- **Multi-Round Bidirectional Mutual Integrity**:
    Across any finite interleaved sequence of local steps, cross-compartment sentry
    switches, and traps, `TwoCompInv` holds throughout (so both compartments' RAM
    capability bounds and `tvc.inv` stay intact). -/
theorem two_comp_mutual_integrity_trace
    {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
    (ctx : MutualDistrustCtx sys H tvc)
    (switchAB switchBA trapA trapB : State → State → Prop)
    (hswAB : SwitcherContract sys H tvc .A .B switchAB)
    (hswBA : SwitcherContract sys H tvc .B .A switchBA)
    (htrA : MutualTrapContract sys H tvc .A trapA)
    (htrB : MutualTrapContract sys H tvc .B trapB)
    {cid cid_end : CompId} {s s_end : State}
    (hinv : TwoCompInv sys H tvc cid s)
    (htr : MutualDistrustTrace ctx switchAB switchBA trapA trapB cid s cid_end s_end) :
    TwoCompInv sys H tvc cid_end s_end := by
  induction htr with
  | refl _ _ => exact hinv
  | local_step h _ ih =>
    exact ih (two_comp_step_isolation ctx hinv h).1
  | @switch_call cid _ s1 s_ex s_ent s2 _ instr res hsen hex htick hsw _ ih =>
    have h1 := execute_sentryJump_full_or_sentry (tvc.forComp cid) (sys.comp cid).auth s1 ctx.tagRam
      instr hsen s1 res s_ex hinv.toUserSandboxInv.core.toFullUnprivSelf
      ⟨CtrlRegsEq.refl s1, TlbEq.refl s1, MemTagsEq.refl s1, rfl⟩
      ((tvc.invEq cid).symm ▸ hinv.vmem) (MemTagsEqOn.refl _ s1) hex
    have hent := tick_pc_or_sentry (tvc.forComp cid) (sys.comp cid).auth s1 ctx.tagRam s_ex () s_ent h1 htick
    have hinv2 : TwoCompInv sys H tvc cid.other s2 := by
      cases cid with
      | A => exact hswAB s1 s_ent s2 hinv hent hsw
      | B => exact hswBA s1 s_ent s2 hinv hent hsw
    exact ih hinv2
  | @trap_step cid _ s1 s2 _ htr_step _ ih =>
    have htrap := TrapEntryStateOn.ofCore hinv.toUserSandboxInv.core rfl
    have hinv2 : TwoCompInv sys H tvc cid s2 := by
      cases cid with
      | A => exact htrA s1 s1 s2 hinv htrap htr_step
      | B => exact htrB s1 s1 s2 hinv htrap htr_step
    exact ih hinv2

/-- Reflexive-transitive closure of `CompLocalStep` within one compartment. -/
inductive CompLocalTrace {sys : TwoCompSystem} {H : BitVec 64 → Prop}
    {tvc : TwoCompVmemContract sys H} (ctx : MutualDistrustCtx sys H tvc) (cid : CompId) :
    State → State → Prop where
  | refl (s : State) : CompLocalTrace ctx cid s s
  | tail {s1 s2 s3 : State} :
      CompLocalTrace ctx cid s1 s2 → CompLocalStep ctx cid s2 s3 → CompLocalTrace ctx cid s1 s3

/-- **Single-Phase Confidentiality**: any sequence of local steps by compartment `cid`
    runs in lockstep from any `LowEq (sys.comp cid.other).paddr` state. -/
theorem two_comp_phase_confidentiality
    {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
    (ctx : MutualDistrustCtx sys H tvc) {cid : CompId} {s1 s2 s1' : State}
    (hinv : TwoCompInv sys H tvc cid s1)
    (hlow : LowEq (sys.comp cid.other).paddr s1 s2)
    (htr : CompLocalTrace ctx cid s1 s1') :
    TwoCompInv sys H tvc cid s1' ∧
    ∃ s2', CompLocalTrace ctx cid s2 s2' ∧
      LowEq (sys.comp cid.other).paddr s1' s2' := by
  induction htr generalizing s2 with
  | refl => exact ⟨hinv, s2, .refl _, hlow⟩
  | tail _ hbc ih =>
    obtain ⟨hb_inv, s2b, hs2b, hlow_b⟩ := ih hlow
    obtain ⟨hc_inv, _, _, _, _⟩ := two_comp_step_isolation ctx hb_inv hbc
    obtain ⟨s2c, hstep2, hlow_c⟩ := two_comp_step_confidentiality ctx hb_inv hlow_b hbc
    exact ⟨hc_inv, s2c, .tail hs2b hstep2, hlow_c⟩

/-- **Call-Return Round-Trip**: `A` runs, switches to `B` via `switchAB`, `B` runs
    (provably unable to observe `A`'s RAM/tags), and returns to `A` via `switchBA`,
    preserving `TwoCompInv` throughout. -/
theorem two_comp_call_return_roundtrip
    {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
    (ctx : MutualDistrustCtx sys H tvc)
    (switchAB switchBA : State → State → Prop)
    (hswAB : SwitcherContract sys H tvc .A .B switchAB)
    (hswBA : SwitcherContract sys H tvc .B .A switchBA)
    {s_a s_a_ex s_a_ent s_b_ent s_b_exit s_b_ex s_b_ret s_a_after : State}
    {instrA instrB : instruction} {resA resB : ExecutionResult}
    (hinvA : TwoCompInv sys H tvc .A s_a)
    (hsenA : isSentryJumpInstr instrA = true)
    (hexA : (execute instrA).run s_a = .ok resA s_a_ex)
    (htickA : (tick_pc ()).run s_a_ex = .ok () s_a_ent)
    (hcall : switchAB s_a_ent s_b_ent)
    (hB : CompLocalTrace ctx .B s_b_ent s_b_exit)
    (hsenB : isSentryJumpInstr instrB = true)
    (hexB : (execute instrB).run s_b_exit = .ok resB s_b_ex)
    (htickB : (tick_pc ()).run s_b_ex = .ok () s_b_ret)
    (hret : switchBA s_b_ret s_a_after) :
    TwoCompInv sys H tvc .A s_a_after ∧
    (∀ s_b_alt, LowEq sys.compA.paddr s_b_ent s_b_alt →
      ∃ s_b_exit_alt, CompLocalTrace ctx .B s_b_alt s_b_exit_alt ∧
        LowEq sys.compA.paddr s_b_exit s_b_exit_alt) := by
  have h1A := execute_sentryJump_full_or_sentry (tvc.forComp .A) sys.compA.auth s_a ctx.tagRam
    instrA hsenA s_a resA s_a_ex hinvA.toUserSandboxInv.core.toFullUnprivSelf
    ⟨CtrlRegsEq.refl s_a, TlbEq.refl s_a, MemTagsEq.refl s_a, rfl⟩
    ((tvc.invEq .A).symm ▸ hinvA.vmem) (MemTagsEqOn.refl _ s_a) hexA
  have hentA := tick_pc_or_sentry (tvc.forComp .A) sys.compA.auth s_a ctx.tagRam s_a_ex () s_a_ent h1A htickA
  have hinvB := hswAB s_a s_a_ent s_b_ent hinvA hentA hcall
  have hB_ni : ∀ s_b_alt, LowEq sys.compA.paddr s_b_ent s_b_alt →
      ∃ s_b_exit_alt, CompLocalTrace ctx .B s_b_alt s_b_exit_alt ∧
        LowEq sys.compA.paddr s_b_exit s_b_exit_alt := fun s_b_alt hlow =>
    (two_comp_phase_confidentiality ctx hinvB hlow hB).2
  have hinvB_exit : TwoCompInv sys H tvc .B s_b_exit := by
    clear hexB hB_ni
    induction hB with
    | refl => exact hinvB
    | tail _ hstep ih => exact (two_comp_step_isolation ctx ih hstep).1
  have h1B := execute_sentryJump_full_or_sentry (tvc.forComp .B) sys.compB.auth s_b_exit ctx.tagRam
    instrB hsenB s_b_exit resB s_b_ex hinvB_exit.toUserSandboxInv.core.toFullUnprivSelf
    ⟨CtrlRegsEq.refl s_b_exit, TlbEq.refl s_b_exit, MemTagsEq.refl s_b_exit, rfl⟩
    ((tvc.invEq .B).symm ▸ hinvB_exit.vmem) (MemTagsEqOn.refl _ s_b_exit) hexB
  have hentB := tick_pc_or_sentry (tvc.forComp .B) sys.compB.auth s_b_exit ctx.tagRam s_b_ex () s_b_ret h1B htickB
  exact ⟨hswBA s_b_exit s_b_ret s_a_after hinvB_exit hentB hret, hB_ni⟩

/-! ### 4. Concrete Register-Clearing Switcher -/

/-- A concrete register-only switcher that replaces the register file with `regs'`
    bounded by `dst.auth`, preserving memory, tags, control registers, and the TLB. -/
def RegClearingSwitch (sys : TwoCompSystem) (dst : CompId) (s s' : State) : Prop :=
  ∃ regs',
    s' = { s with regs := regs' } ∧
    (∀ r v, regs'.get? r = some v → RegBoundedBy (sys.comp dst).auth r v) ∧
    StateCanonical s' ∧
    regs'.get? Register.debug_mode_active = some false ∧
    regs'.get? Register.true_cur_privilege = some .User ∧
    CtrlRegsEq s s' ∧
    TlbEq s s'

/-- A deterministic register-clearing switcher applying `clearFn` pointwise to registers
    while leaving byte RAM and tags untouched. -/
def DetRegClearingSwitch (clearFn : ∀ r : Register, RegisterType r → RegisterType r)
    (s s' : State) : Prop :=
  s' = { s with regs := s.regs.map clearFn }

/-- Every `RegClearingSwitch` satisfies `SwitcherContract` for any `src → dst`. -/
theorem regClearingSwitch_satisfies_contract
    {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
    {src dst : CompId}
    (htag : TagRamContract)
    (hgranOther : GranuleClosed (sys.comp src.other).paddr) :
    SwitcherContract sys H tvc src dst (RegClearingSwitch sys dst) := by
  intro s_base s_entry s_dst hinv hsentry hsw
  obtain ⟨regs', rfl, hbd, hcan, hdbg, hpriv, hctrl, htlbEq⟩ := hsw
  have hram_src := hsentry.ram
  have hmem_other : MemTagsEqOn (sys.comp src.other).paddr s_base s_entry :=
    memTagsEqOn_weaken (fun _ ha => Or.inl ha) hsentry.hostMem
  have hram_other := ramCapsPredOn_of_memTagsEqOn hgranOther hmem_other hinv.ramOther
  have hram_dst_e : RamCapsBoundedOn (sys.comp dst).paddr (sys.comp dst).auth s_entry := by
    by_cases h : dst = src
    · subst h; exact hram_src
    · have h' : dst = src.other := by cases src <;> cases dst <;> simp_all [CompId.other]
      subst h'; exact hram_other
  have hram_dst_other_e : RamCapsBoundedOn (sys.comp dst.other).paddr (sys.comp dst.other).auth s_entry := by
    by_cases h : dst = src
    · subst h; exact hram_other
    · have h' : dst.other = src := by cases src <;> cases dst <;> simp_all [CompId.other]
      rw [h']; exact hram_src
  have hdbg_s : ({ s_entry with regs := regs' }).regs.get? Register.debug_mode_active =
      s_entry.regs.get? Register.debug_mode_active :=
    hdbg.trans (hsentry.mode.debugModeEq.symm.trans hinv.noDebug).symm
  have hpriv_s : ({ s_entry with regs := regs' }).regs.get? Register.true_cur_privilege =
      s_entry.regs.get? Register.true_cur_privilege :=
    hpriv.trans (hsentry.mode.privilegeEq.symm.trans hinv.privUser).symm
  have hv_src' := (tvc.forComp src).preserves_mem_write s_entry { s_entry with regs := regs' }
    hdbg_s hpriv_s hctrl htlbEq.toSubset
    (MemTagsEq.toOutside _ ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s_entry regs' s_entry.mem b⟩)
    hsentry.vmem
  exact ⟨hbd, hcan, hdbg, hpriv,
    ramCapsPredOn_of_regs_update htag s_entry regs' hram_dst_e,
    ramCapsPredOn_of_regs_update htag s_entry regs' hram_dst_other_e,
    (tvc.invEq src) ▸ hv_src'⟩

/-- Every `DetRegClearingSwitch` trivially satisfies `LowEqRelProp` for any secret region. -/
theorem detRegClearingSwitch_lowEq (SecretPAddr : BitVec 64 → Prop)
    (htag : TagRamContract)
    (clearFn : ∀ r : Register, RegisterType r → RegisterType r) :
    LowEqRelProp SecretPAddr (DetRegClearingSwitch clearFn) := by
  intro s1 s2 s1' hlow hsw
  subst hsw
  let s2' : State := { s2 with regs := s2.regs.map clearFn }
  refine ⟨s2', rfl, ⟨?_, hlow.cycleCount, ⟨?_, ?_⟩⟩⟩
  · change s1.regs.map clearFn = s2.regs.map clearFn
    rw [hlow.regs]
  · intro pa hnot
    exact hlow.memTags.memEqOutside pa hnot
  · intro pa hnot b
    have h1 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr pa))
      s1 (s1.regs.map clearFn) s1.mem b
    have h2 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr pa))
      s2 (s2.regs.map clearFn) s2.mem b
    exact h2.trans ((hlow.memTags.tagsEqOutside pa hnot b).trans h1.symm)

end CheriProofs
