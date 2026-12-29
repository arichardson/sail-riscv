/-
  CheriProofs.MutualDistrust
  ==========================
  Two-compartment mutual distrust across sentry call and return over Sail's
  RV64D+CHERI model under Svade (`Functions.plat_enable_dirty_update = false`).

  Builds cleanly as a leaf module on `CheriProofs.Sandboxing`,
  `CheriProofs.SandboxConfidentiality`, and `CheriProofs.VmemIsolation`
  without modifying any existing proof file.

  Key headline theorems:
  - `two_comp_step_isolation`
  - `two_comp_step_confidentiality`
  - `two_comp_phase_isolation_and_confidentiality`
  - `two_comp_call_return_roundtrip`
  - `two_comp_bare_call_return_roundtrip`
  - `two_comp_mutual_integrity_trace`
  - `two_comp_multi_round_confidentiality`
  - `regClearingSwitch_satisfies_contract`
  - `detRegClearingSwitch_lowEq`
-/

import CheriProofs.Sandboxing
import CheriProofs.SandboxConfidentiality
import CheriProofs.VmemIsolation

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege
open virtaddr physaddr

/-! ### 1. Two-Compartment System, Region Equality, & Shared Invariant -/

/-- Identifier for one of two mutually distrusting U-mode compartments. -/
inductive CompId
  | A
  | B
  deriving DecidableEq, Repr

/-- The opposite compartment. -/
def CompId.other : CompId → CompId
  | .A => .B
  | .B => .A

@[simp] theorem CompId.other_other (c : CompId) : c.other.other = c := by
  cases c <;> rfl

/-- Capability authority and virtual/physical address region of one compartment. -/
structure CompartmentSpec where
  auth : AuthoritySet
  vaddr : BitVec 64 → Prop
  paddr : BitVec 64 → Prop

/-- A pair of mutually distrusting compartments with disjoint physical address regions. -/
structure TwoCompSystem where
  compA : CompartmentSpec
  compB : CompartmentSpec
  disjoint : DisjointPAddr compA.paddr compB.paddr

/-- Select a compartment specification by identifier. -/
def TwoCompSystem.comp (sys : TwoCompSystem) : CompId → CompartmentSpec
  | .A => sys.compA
  | .B => sys.compB

/-- Union of both compartments' physical address regions. -/
def TwoCompSystem.unionPAddr (sys : TwoCompSystem) (pa : BitVec 64) : Prop :=
  sys.compA.paddr pa ∨ sys.compB.paddr pa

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
  fun pa hp => hp.elim (hA pa) (hB pa)

/-- Every raw byte and capability-tag slot inside `Region` agrees between `s1` and `s2`. -/
structure MemTagsEqOn (Region : BitVec 64 → Prop) (s1 s2 : State) : Prop where
  memEqOn : ∀ addr : BitVec 64, Region addr → s2.mem[addr.toNat]? = s1.mem[addr.toNat]?
  tagsEqOn : ∀ addr : BitVec 64, Region addr → ∀ b : Bool,
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s2 = .ok b s2 ↔
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s1 = .ok b s1

theorem MemTagsEqOn.refl (Region : BitVec 64 → Prop) (s : State) :
    MemTagsEqOn Region s s :=
  ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem MemTagsEqOn.symm {Region : BitVec 64 → Prop} {s1 s2 : State}
    (h : MemTagsEqOn Region s1 s2) : MemTagsEqOn Region s2 s1 :=
  ⟨fun a ha => (h.memEqOn a ha).symm, fun a ha b => (h.tagsEqOn a ha b).symm⟩

theorem MemTagsEqOn.trans {Region : BitVec 64 → Prop} {s1 s2 s3 : State}
    (h12 : MemTagsEqOn Region s1 s2) (h23 : MemTagsEqOn Region s2 s3) :
    MemTagsEqOn Region s1 s3 :=
  ⟨fun a ha => (h23.memEqOn a ha).trans (h12.memEqOn a ha),
   fun a ha b => (h23.tagsEqOn a ha b).trans (h12.tagsEqOn a ha b)⟩

theorem MemTagsEqOn.weaken {R1 R2 : BitVec 64 → Prop} {s1 s2 : State}
    (hsub : ∀ a, R1 a → R2 a) (h : MemTagsEqOn R2 s1 s2) : MemTagsEqOn R1 s1 s2 :=
  ⟨fun a ha => h.memEqOn a (hsub a ha), fun a ha b => h.tagsEqOn a (hsub a ha) b⟩

theorem MemTagsEqOutside.toMemTagsEqOn {Outside Region : BitVec 64 → Prop} {s1 s2 : State}
    (hdisj : DisjointPAddr Outside Region) (h : MemTagsEqOutside Outside s1 s2) :
    MemTagsEqOn Region s1 s2 :=
  ⟨fun a ha => h.memEqOutside a (fun ho => hdisj a ho ha),
   fun a ha b => h.tagsEqOutside a (fun ho => hdisj a ho ha) b⟩

theorem MemTagsEq.toMemTagsEqOn {Region : BitVec 64 → Prop} {s1 s2 : State}
    (h : MemTagsEq s1 s2) : MemTagsEqOn Region s1 s2 :=
  ⟨fun _ _ => by rw [h.memEq], fun _ _ b => h.tagsEq _ b⟩

theorem MemTagsEqOutside.weaken {O1 O2 : BitVec 64 → Prop} {s1 s2 : State}
    (hsub : ∀ a, O1 a → O2 a) (h : MemTagsEqOutside O1 s1 s2) :
    MemTagsEqOutside O2 s1 s2 :=
  ⟨fun a ha => h.memEqOutside a (fun h1 => ha (hsub a h1)),
   fun a ha b => h.tagsEqOutside a (fun h1 => ha (hsub a h1)) b⟩

private theorem addr_to_tag_addr_toNat' (a : BitVec 64) :
    (addr_to_tag_addr a).toNat = a.toNat / 16 := by
  show (BitVec.extractLsb' 4 60 a).toNat = a.toNat / 16
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt : a.toNat / 2 ^ 4 < 2 ^ 60 := by have := a.isLt; omega
  exact Nat.mod_eq_of_lt hlt

/-- Any state transition preserving bytes and tags outside `Changed` preserves
    `RamCapsPredOn Target P` whenever `Target` is granule-closed and disjoint from `Changed`. -/
theorem ramCapsPredOn_of_memTagsEqOutside {Changed Target : BitVec 64 → Prop}
    {P : Capability → Prop} {s1 s2 : State}
    (hgran : GranuleClosed Target)
    (hdisj : DisjointPAddr Changed Target)
    (hmem : MemTagsEqOutside Changed s1 s2)
    (hram : RamCapsPredOn Target P s1) :
    RamCapsPredOn Target P s2 := by
  intro addr v o htarg halign hrt2 hrb2
  have hnot : ¬ Changed addr := fun hc => hdisj addr hc htarg
  have hrt1 : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s1 = .ok true s1 :=
    (hmem.tagsEqOutside addr hnot true).mp hrt2
  have hmod16 : addr.toNat % 16 = 0 := aligned_toNat_mod16 addr halign
  have hbytes : ∀ i < 16, s2.mem[addr.toNat + i]? = s1.mem[addr.toNat + i]? := by
    intro i hi
    have hlt : addr.toNat + i < 2 ^ 64 := by have := addr.isLt; omega
    let ai : BitVec 64 := BitVec.ofNat 64 (addr.toNat + i)
    have hai_nat : ai.toNat = addr.toNat + i := by
      dsimp only [ai]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
    have hta_eq : addr_to_tag_addr addr = addr_to_tag_addr ai := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_to_tag_addr_toNat', addr_to_tag_addr_toNat', hai_nat]
      omega
    have htarg_i : Target ai := hgran addr ai hta_eq htarg
    have hnot_i : ¬ Changed ai := fun hc => hdisj ai hc htarg_i
    simpa [hai_nat] using hmem.memEqOutside ai hnot_i
  have hrb1 : (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s1 = .ok (v, o) s1 :=
    (readBytes_congr 16 addr.toNat s2 s1 hbytes (v, o)).mp hrb2
  exact hram addr v o htarg halign hrt1 hrb1

/-- Active-compartment invariant for two mutually distrusting U-mode compartments:
    the CPU runs in U-mode with all registers bounded by `active.auth`, and both
    compartments' physical RAM regions contain only capabilities bounded by their own
    authority sets. -/
structure TwoCompInv (sys : TwoCompSystem) (active : CompId) (s : State) : Prop where
  bounded : StateBoundedBy (sys.comp active).auth s
  canonical : StateCanonical s
  noDebug : s.regs.get? Register.debug_mode_active = some false
  privUser : s.regs.get? Register.true_cur_privilege = some .User
  ramActive : RamCapsBoundedOn (sys.comp active).paddr (sys.comp active).auth s
  ramOther : RamCapsBoundedOn (sys.comp active.other).paddr (sys.comp active.other).auth s

/-- Project `TwoCompInv` into a `UserSandboxInv` anchored at the current state `s`. -/
theorem TwoCompInv.toUserSandboxInv {sys : TwoCompSystem} {active : CompId} {s : State}
    (h : TwoCompInv sys active s) :
    UserSandboxInv (sys.comp active).auth (sys.comp active).paddr s s :=
  ⟨⟨h.bounded, h.canonical, fun _ _ => rfl, h.ramActive, h.noDebug, h.noDebug, rfl,
    CtrlRegsEq.refl s, TlbSubset.refl s, MemTagsEqOutside.refl _ s⟩, h.privUser⟩

/-- Lift a single-compartment `UserSandboxInv` step anchored at `s` back into `TwoCompInv`. -/
theorem TwoCompInv.ofUserStep {sys : TwoCompSystem} {active : CompId} {s s' : State}
    (hgranOther : GranuleClosed (sys.comp active.other).paddr)
    (h : TwoCompInv sys active s)
    (hstep : UserSandboxInv (sys.comp active).auth (sys.comp active).paddr s s') :
    TwoCompInv sys active s' :=
  ⟨hstep.core.bounded, hstep.core.canonical, hstep.core.noDebug, hstep.privUser,
   hstep.core.ram,
   ramCapsPredOn_of_memTagsEqOutside hgranOther (sys.disjoint_other active)
     hstep.core.memOutside h.ramOther⟩

/-! ### 2. `MutualDistrustCtx` & Page-Table Transfer -/

/-- Bundled platform, Svade, granule-closure, page-table protection, and authority
    context for both mutually distrusting compartments anchored at initial state `s0`. -/
structure MutualDistrustCtx (sys : TwoCompSystem) (s0 : State) : Prop where
  svade : Functions.plat_enable_dirty_update = false
  tagRam : TagRamContract
  plat : PlatformExterns
  granA : GranuleClosed sys.compA.paddr
  granB : GranuleClosed sys.compB.paddr
  unionPtProtected : PtTreeProtected sys.unionPAddr s0
  vmemA : InitialVmemSafe sys.compA.vaddr sys.compA.paddr s0
  vmemB : InitialVmemSafe sys.compB.vaddr sys.compB.paddr s0
  vaddrBoundA : AuthBoundedToVAddr sys.compA.auth sys.compA.vaddr
  writeBoundA : AuthWriteBoundedToVAddr sys.compA.auth sys.compA.vaddr
  readFetchBoundA : AuthReadFetchBoundedToVAddr sys.compA.auth sys.compA.vaddr
  vaddrBoundB : AuthBoundedToVAddr sys.compB.auth sys.compB.vaddr
  writeBoundB : AuthWriteBoundedToVAddr sys.compB.auth sys.compB.vaddr
  readFetchBoundB : AuthReadFetchBoundedToVAddr sys.compB.auth sys.compB.vaddr
  externNiA : ExternNonInterf sys.compA.paddr
  externNiB : ExternNonInterf sys.compB.paddr

theorem MutualDistrustCtx.gran (ctx : MutualDistrustCtx sys s0) :
    ∀ cid : CompId, GranuleClosed (sys.comp cid).paddr
  | .A => ctx.granA
  | .B => ctx.granB

theorem MutualDistrustCtx.vmem (ctx : MutualDistrustCtx sys s0) :
    ∀ cid : CompId, InitialVmemSafe (sys.comp cid).vaddr (sys.comp cid).paddr s0
  | .A => ctx.vmemA
  | .B => ctx.vmemB

theorem MutualDistrustCtx.vaddrBound (ctx : MutualDistrustCtx sys s0) :
    ∀ cid : CompId, AuthBoundedToVAddr (sys.comp cid).auth (sys.comp cid).vaddr
  | .A => ctx.vaddrBoundA
  | .B => ctx.vaddrBoundB

theorem MutualDistrustCtx.writeBound (ctx : MutualDistrustCtx sys s0) :
    ∀ cid : CompId, AuthWriteBoundedToVAddr (sys.comp cid).auth (sys.comp cid).vaddr
  | .A => ctx.writeBoundA
  | .B => ctx.writeBoundB

theorem MutualDistrustCtx.readFetchBound (ctx : MutualDistrustCtx sys s0) :
    ∀ cid : CompId, AuthReadFetchBoundedToVAddr (sys.comp cid).auth (sys.comp cid).vaddr
  | .A => ctx.readFetchBoundA
  | .B => ctx.readFetchBoundB

theorem MutualDistrustCtx.externNi (ctx : MutualDistrustCtx sys s0) :
    ∀ cid : CompId, ExternNonInterf (sys.comp cid).paddr
  | .A => ctx.externNiA
  | .B => ctx.externNiB

/-- Construct a `MutualDistrustCtx` in Bare translation mode (`satp.MODE = 0`). -/
theorem MutualDistrustCtx.ofBare {sys : TwoCompSystem} {s0 : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgranA : GranuleClosed sys.compA.paddr)
    (hgranB : GranuleClosed sys.compB.paddr)
    (hvaEqA : sys.compA.vaddr = sys.compA.paddr)
    (hvaEqB : sys.compB.vaddr = sys.compB.paddr)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
    (hvaA : AuthBoundedToVAddr sys.compA.auth sys.compA.vaddr)
    (hwrA : AuthWriteBoundedToVAddr sys.compA.auth sys.compA.vaddr)
    (hrdA : AuthReadFetchBoundedToVAddr sys.compA.auth sys.compA.vaddr)
    (hvaB : AuthBoundedToVAddr sys.compB.auth sys.compB.vaddr)
    (hwrB : AuthWriteBoundedToVAddr sys.compB.auth sys.compB.vaddr)
    (hrdB : AuthReadFetchBoundedToVAddr sys.compB.auth sys.compB.vaddr)
    (heniA : ExternNonInterf sys.compA.paddr)
    (heniB : ExternNonInterf sys.compB.paddr) :
    MutualDistrustCtx sys s0 :=
  ⟨hSvade, htag, hplat, hgranA, hgranB,
   ptTreeProtected_of_bare sys.unionPAddr s0 hbare,
   hvaEqA ▸ initialVmemSafe_of_bare sys.compA.paddr s0 hbare,
   hvaEqB ▸ initialVmemSafe_of_bare sys.compB.paddr s0 hbare,
   hvaA, hwrA, hrdA, hvaB, hwrB, hrdB, heniA, heniB⟩

/-- Transfer `PtTreeProtected Target s0` to `s1` across any transition preserving
    `debug_mode_active`, `true_cur_privilege`, `CtrlRegsEq`, and RAM outside `Protected`. -/
theorem ptTreeProtected_transfer {Protected Target : BitVec 64 → Prop} {s0 s1 : State}
    (hdbg : s1.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s1.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl : CtrlRegsEq s0 s1)
    (hmem : MemTagsEqOutside Protected s0 s1)
    (hprot_p : PtTreeProtected Protected s0)
    (hprot_t : PtTreeProtected Target s0) :
    PtTreeProtected Target s1 := by
  intro ac m1 p effPriv mode sv_width satp_sxlen hgm1 hp1 hep1 hmode1 hne hsv1 hsatp1
  obtain ⟨m0, hgm0⟩ := mstatus_some_of_ctrl hctrl hgm1
  have hp0 := cur_privilege_ctrl_congr hdbg hpriv hp1
  have hep0 := effectivePrivilege_congr hctrl ac (m0 := m0) (m := m1) p hgm0 hgm1 hep1
  have hmode0 := translationMode_congr hctrl effPriv hmode1
  have hsv0 : (satp_mode_width_forwards mode).run s0 = .ok (sv_width : Int) s0 := by
    cases mode <;> first | exact absurd rfl hne | (simpa [satp_mode_width_forwards] using hsv1)
  have hsatp0 := get_satp_congr hctrl sv_width hsatp1
  exact ptTreeProtectedAt_transfer hctrl hmem sv_width (satp_to_ppn satp_sxlen).toNat
    (svInitialLevel sv_width)
    (hprot_p ac m0 p effPriv mode sv_width satp_sxlen hgm0 hp0 hep0 hmode0 hne hsv0 hsatp0)
    (hprot_t ac m0 p effPriv mode sv_width satp_sxlen hgm0 hp0 hep0 hmode0 hne hsv0 hsatp0)

private theorem ctrlRegsEq_emptyTlbState (s : State) : CtrlRegsEq s (emptyTlbState s) :=
  ⟨fun r hr => by
    have hne : (Register.tlb == r) = false :=
      beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isCtrlReg] at hr
    simp [emptyTlbState, Std.ExtDHashMap.get?_insert, hne],
   by unfold MstatusCtrlEq; simp [emptyTlbState, Std.ExtDHashMap.get?_insert]⟩

private theorem tlbSubset_emptyTlbState (s0 s : State) : TlbSubset s0 (emptyTlbState s) := by
  intro i hi ent ⟨t, ht, hent⟩
  simp [emptyTlbState] at ht
  subst t
  simp at hent

/-- Transfer `InitialVmemSafe V P s0` to `s1` across any transition preserving
    `debug_mode_active`, `true_cur_privilege`, `CtrlRegsEq`, `TlbSubset`, and RAM
    outside `Protected` (where `s0`'s page-table tree also avoids `Protected`). -/
theorem initialVmemSafe_transfer {Protected V P : BitVec 64 → Prop} {s0 s1 : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract)
    (hdbg : s1.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s1.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl : CtrlRegsEq s0 s1)
    (htlb : TlbSubset s0 s1)
    (hmem : MemTagsEqOutside Protected s0 s1)
    (hprot_p : PtTreeProtected Protected s0)
    (hvmem : InitialVmemSafe V P s0) :
    InitialVmemSafe V P s1 := by
  have hprot1 := ptTreeProtected_transfer hdbg hpriv hctrl hmem hprot_p hvmem.ptTreeProtected
  have htok1 : PointwiseTranslateOk V P s1 := by
    intro va ac pa pbmt ep s' hva hrun
    rcases (translateAddr_matches_s0_or_emptyTlb hSvade hdbg hpriv hctrl htlb hmem hprot_p
        (Virtaddr va) ac _ s' hrun).2 with h0 | he
    · exact hvmem.translateOk va ac pa pbmt ep s0 hva h0
    · exact hvmem.emptyTlbTranslateOk va ac pa pbmt ep (emptyTlbState s0) hva he
  have hdbg_e : (emptyTlbState s1).regs.get? Register.debug_mode_active =
      s0.regs.get? Register.debug_mode_active := by
    simpa [emptyTlbState, Std.ExtDHashMap.get?_insert] using hdbg
  have hpriv_e : (emptyTlbState s1).regs.get? Register.true_cur_privilege =
      s0.regs.get? Register.true_cur_privilege := by
    simpa [emptyTlbState, Std.ExtDHashMap.get?_insert] using hpriv
  have hctrl_e : CtrlRegsEq s0 (emptyTlbState s1) := hctrl.trans (ctrlRegsEq_emptyTlbState s1)
  have hmem_e : MemTagsEqOutside Protected s0 (emptyTlbState s1) :=
    hmem.trans (MemTagsEq.toOutside Protected
      ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s1 _ s1.mem b⟩)
  have htok_e : PointwiseTranslateOk V P (emptyTlbState s1) := by
    intro va ac pa pbmt ep s' hva hrun
    rcases (translateAddr_matches_s0_or_emptyTlb hSvade hdbg_e hpriv_e hctrl_e
        (tlbSubset_emptyTlbState s0 s1) hmem_e hprot_p (Virtaddr va) ac _ s' hrun).2 with h0 | he
    · exact hvmem.translateOk va ac pa pbmt ep s0 hva h0
    · exact hvmem.emptyTlbTranslateOk va ac pa pbmt ep (emptyTlbState s0) hva he
  exact ⟨hprot1, htok1, htok_e⟩

/-- Build a `SandboxCtx` for compartment `cid` anchored at any reachable state `s`. -/
theorem MutualDistrustCtx.sandboxCtxAt {sys : TwoCompSystem} {s0 s : State}
    (ctx : MutualDistrustCtx sys s0) (cid : CompId)
    (hdbg : s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl : CtrlRegsEq s0 s)
    (htlb : TlbSubset s0 s)
    (hmem : MemTagsEqOutside sys.unionPAddr s0 s) :
    SandboxCtx (sys.comp cid).vaddr (sys.comp cid).paddr (sys.comp cid).auth s :=
  ⟨ctx.svade, ctx.tagRam, ctx.plat, ctx.gran cid,
   initialVmemSafe_transfer ctx.svade ctx.tagRam hdbg hpriv hctrl htlb hmem ctx.unionPtProtected (ctx.vmem cid),
   ctx.vaddrBound cid, ctx.writeBound cid⟩

/-- Build a `ConfCtx` for compartment `cid` against any disjoint `SecretPAddr` whose
    page-table tree is protected in `s0`. -/
theorem MutualDistrustCtx.confCtxForSecret {sys : TwoCompSystem} {s0 s : State}
    {SecretPAddr : BitVec 64 → Prop}
    (ctx : MutualDistrustCtx sys s0) (cid : CompId)
    (hdisj : DisjointPAddr (sys.comp cid).paddr SecretPAddr)
    (hsecPt : PtTreeProtected SecretPAddr s0)
    (heni : ExternNonInterf SecretPAddr)
    (hdbg : s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl : CtrlRegsEq s0 s)
    (htlb : TlbSubset s0 s)
    (hmem : MemTagsEqOutside sys.unionPAddr s0 s) :
    ConfCtx (sys.comp cid).vaddr (sys.comp cid).paddr SecretPAddr (sys.comp cid).auth s :=
  ⟨ctx.sandboxCtxAt cid hdbg hpriv hctrl htlb hmem,
   hdisj,
   ptTreeProtected_transfer hdbg hpriv hctrl hmem ctx.unionPtProtected hsecPt,
   ctx.readFetchBound cid,
   heni⟩

/-- Build a `ConfCtx` for compartment `cid` treating the opposite compartment `cid.other`
    as the confidential secret region. -/
theorem MutualDistrustCtx.confCtxAt {sys : TwoCompSystem} {s0 s : State}
    (ctx : MutualDistrustCtx sys s0) (cid : CompId)
    (hdbg : s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv : s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl : CtrlRegsEq s0 s)
    (htlb : TlbSubset s0 s)
    (hmem : MemTagsEqOutside sys.unionPAddr s0 s) :
    ConfCtx (sys.comp cid).vaddr (sys.comp cid).paddr (sys.comp cid.other).paddr
      (sys.comp cid).auth s :=
  ctx.confCtxForSecret cid (sys.disjoint_other cid) (ctx.vmem cid.other).ptTreeProtected
    (ctx.externNi cid.other) hdbg hpriv hctrl htlb hmem

/-! ### 3. Single-Step & Phase Isolation and Confidentiality -/

/-- **Single-Step Two-Compartment Isolation**:
    Every succeeding `try_step` by active compartment `cid` either stays in
    `TwoCompInv sys cid`, enters a sentry call (`SentryEntryStateOn`), or enters a
    hardware trap (`TrapEntryStateOn`). In all three cases it preserves the opposite
    compartment's RAM bytes/tags and capability bounds, control registers, TLB subset,
    and all RAM bytes/tags outside `A ∪ B`. -/
theorem two_comp_step_isolation
    {sys : TwoCompSystem} {s0 s s' : State} {cid : CompId}
    (ctx : MutualDistrustCtx sys s0)
    (hdbg0 : s0.regs.get? Register.debug_mode_active = some false)
    (hpriv0 : s0.regs.get? Register.true_cur_privilege = some .User)
    (hctrl0 : CtrlRegsEq s0 s)
    (htlb0 : TlbSubset s0 s)
    (hmem0 : MemTagsEqOutside sys.unionPAddr s0 s)
    (hinv : TwoCompInv sys cid s)
    (step_no : Nat) (exit_wait b : Bool)
    (hrun : (try_step step_no exit_wait).run s = .ok b s') :
    (TwoCompInv sys cid s' ∨
     SentryEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s s' ∨
     TrapEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s s') ∧
    MemTagsEqOn (sys.comp cid.other).paddr s s' ∧
    RamCapsBoundedOn (sys.comp cid.other).paddr (sys.comp cid.other).auth s' ∧
    MemTagsEqOutside sys.unionPAddr s s' ∧
    TlbSubset s0 s' := by
  have hsb := ctx.sandboxCtxAt cid (hinv.noDebug.trans hdbg0.symm)
    (hinv.privUser.trans hpriv0.symm) hctrl0 htlb0 hmem0
  have htri := try_step_user_sandbox_trichotomy hsb step_no exit_wait s b s' hinv.toUserSandboxInv hrun
  have hmem_cid : MemTagsEqOutside (sys.comp cid).paddr s s' := by
    rcases htri with h | h | h
    · exact h.core.memOutside
    · exact h.memOutside
    · exact h.memOutside
  have htlb_cid : TlbSubset s s' := by
    rcases htri with h | h | h
    · exact h.core.tlbSub
    · exact h.tlb.toSubset
    · exact h.tlbSub
  have hmem_other : MemTagsEqOn (sys.comp cid.other).paddr s s' :=
    hmem_cid.toMemTagsEqOn (sys.disjoint_other cid)
  have hram_other : RamCapsBoundedOn (sys.comp cid.other).paddr (sys.comp cid.other).auth s' :=
    ramCapsPredOn_of_memTagsEqOutside (ctx.gran cid.other) (sys.disjoint_other cid) hmem_cid hinv.ramOther
  have hmem_union : MemTagsEqOutside sys.unionPAddr s s' :=
    hmem_cid.weaken (fun _ h => sys.comp_sub_union cid h)
  refine ⟨?_, hmem_other, hram_other, hmem_union, htlb0.trans htlb_cid⟩
  rcases htri with h | h | h
  · exact Or.inl (hinv.ofUserStep (ctx.gran cid.other) h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **Single-Step Two-Compartment Confidentiality**:
    Active compartment `cid` cannot observe any difference in the opposite compartment's
    RAM bytes or capability tags during a `try_step`. -/
theorem two_comp_step_confidentiality
    {sys : TwoCompSystem} {s0 s1 s2 s1' : State} {cid : CompId}
    (ctx : MutualDistrustCtx sys s0)
    (hdbg0 : s0.regs.get? Register.debug_mode_active = some false)
    (hpriv0 : s0.regs.get? Register.true_cur_privilege = some .User)
    (hctrl0 : CtrlRegsEq s0 s1)
    (htlb0 : TlbSubset s0 s1)
    (hmem0 : MemTagsEqOutside sys.unionPAddr s0 s1)
    (hinv : TwoCompInv sys cid s1)
    (hlow : LowEq (sys.comp cid.other).paddr s1 s2)
    (step_no : Nat) (exit_wait b : Bool)
    (hrun : (try_step step_no exit_wait).run s1 = .ok b s1') :
    ∃ s2', (try_step step_no exit_wait).run s2 = .ok b s2' ∧
      LowEq (sys.comp cid.other).paddr s1' s2' :=
  let hc := ctx.confCtxAt cid (hinv.noDebug.trans hdbg0.symm)
    (hinv.privUser.trans hpriv0.symm) hctrl0 htlb0 hmem0
  try_step_sandbox_confidentiality hc step_no exit_wait s1 s2 b s1' hinv.toUserSandboxInv.core hlow hrun

/-- **Multi-Step Phase Isolation & Confidentiality Until First Exit**:
    While compartment `cid` executes a `TryStepRun` without exiting via a sentry or trap,
    every step preserves `TwoCompInv`, keeps the opposite compartment's RAM intact,
    preserves `CtrlRegsEq`, `TlbSubset`, and `MemTagsEqOutside sys.unionPAddr`, and runs
    in lockstep from any `LowEq (sys.comp cid.other).paddr`-equivalent state. -/
theorem two_comp_phase_isolation_and_confidentiality
    {sys : TwoCompSystem} {s0 s1 s2 s1' : State} {cid : CompId}
    {sched : List (Nat × Bool × Bool)}
    (ctx : MutualDistrustCtx sys s0)
    (hdbg0 : s0.regs.get? Register.debug_mode_active = some false)
    (hpriv0 : s0.regs.get? Register.true_cur_privilege = some .User)
    (hctrl0 : CtrlRegsEq s0 s1)
    (htlb0 : TlbSubset s0 s1)
    (hmem0 : MemTagsEqOutside sys.unionPAddr s0 s1)
    (hinv : TwoCompInv sys cid s1)
    (hlow : LowEq (sys.comp cid.other).paddr s1 s2)
    (hrun : TryStepRun sched s1 s1') :
    (TwoCompInv sys cid s1' ∧
     CtrlRegsEq s0 s1' ∧
     TlbSubset s0 s1' ∧
     MemTagsEqOutside sys.unionPAddr s0 s1' ∧
     MemTagsEqOn (sys.comp cid.other).paddr s1 s1' ∧
     ∃ s2', TryStepRun sched s2 s2' ∧ LowEq (sys.comp cid.other).paddr s1' s2') ∨
    ∃ sched1 sched2 s1_prev s1_exit s2_exit,
      sched = sched1 ++ sched2 ∧
      CtrlRegsEq s0 s1_prev ∧
      TlbSubset s0 s1_prev ∧
      MemTagsEqOutside sys.unionPAddr s0 s1_prev ∧
      TwoCompInv sys cid s1_prev ∧
      (SentryEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s1_prev s1_exit ∨
       TrapEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s1_prev s1_exit) ∧
      TryStepRun sched1 s1 s1_exit ∧
      TryStepRun sched1 s2 s2_exit ∧
      LowEq (sys.comp cid.other).paddr s1_exit s2_exit ∧
      MemTagsEqOn (sys.comp cid.other).paddr s1 s1_exit ∧
      RamCapsBoundedOn (sys.comp cid.other).paddr (sys.comp cid.other).auth s1_exit ∧
      MemTagsEqOutside sys.unionPAddr s0 s1_exit ∧
      TlbSubset s0 s1_exit ∧
      TryStepRun sched2 s1_exit s1' := by
  induction hrun generalizing s2 with
  | nil s =>
    exact Or.inl ⟨hinv, hctrl0, htlb0, hmem0, MemTagsEqOn.refl _ s, s2, .nil s2, hlow⟩
  | @cons step_no exit_wait b rest s s_mid s_end hstep hrest ih =>
    obtain ⟨hiso, hother_step, hram_other, hmem_union_step, htlb_step⟩ :=
      two_comp_step_isolation ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv step_no exit_wait b hstep
    obtain ⟨s2_mid, hstep2, hlow_mid⟩ :=
      two_comp_step_confidentiality ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv hlow step_no exit_wait b hstep
    have hmem_union_mid : MemTagsEqOutside sys.unionPAddr s0 s_mid := hmem0.trans hmem_union_step
    rcases hiso with hinv_mid | hsentry | htrap
    · have hsb := ctx.sandboxCtxAt cid (hinv.noDebug.trans hdbg0.symm)
        (hinv.privUser.trans hpriv0.symm) hctrl0 htlb0 hmem0
      have hctrl_step : CtrlRegsEq s s_mid := by
        rcases try_step_user_sandbox_trichotomy hsb step_no exit_wait s b s_mid
            hinv.toUserSandboxInv hstep with h | h | h
        · exact h.core.ctrl
        · exact h.ctrl
        · -- `hinv_mid` implies `s_mid` stayed in U-mode, contradicting `TrapEntryStateOn.tvec_entry`.
          obtain ⟨dp, _, _, _, _, _, hdp, hget_dp, _⟩ := h.tvec_entry
          rw [hinv_mid.privUser] at hget_dp
          rcases hdp with rfl | rfl <;> cases hget_dp
      have hctrl_mid : CtrlRegsEq s0 s_mid := hctrl0.trans hctrl_step
      rcases ih hctrl_mid htlb_step hmem_union_mid hinv_mid hlow_mid with
        ⟨hie, hce, hte, hme, hoe, s2e, hr2e, hle⟩ |
        ⟨sc1, sc2, sp, se, se2, hsc, hcp, htp, hmp, hsp, hex, hr1, hr2, hle, hoe, hroe, hme, hte, htail⟩
      · exact Or.inl ⟨hie, hce, hte, hme, hother_step.trans hoe, s2e, .cons hstep2 hr2e, hle⟩
      · exact Or.inr ⟨(step_no, exit_wait, b) :: sc1, sc2, sp, se, se2,
          by simp [hsc], hcp, htp, hmp, hsp, hex, .cons hstep hr1, .cons hstep2 hr2, hle,
          hother_step.trans hoe, hroe, hme, hte, htail⟩
    · exact Or.inr ⟨[(step_no, exit_wait, b)], rest, s, s_mid, s2_mid,
        rfl, hctrl0, htlb0, hmem0, hinv, Or.inl hsentry,
        .cons hstep (.nil _), .cons hstep2 (.nil _), hlow_mid,
        hother_step, hram_other, hmem_union_mid, htlb_step, hrest⟩
    · exact Or.inr ⟨[(step_no, exit_wait, b)], rest, s, s_mid, s2_mid,
        rfl, hctrl0, htlb0, hmem0, hinv, Or.inr htrap,
        .cons hstep (.nil _), .cons hstep2 (.nil _), hlow_mid,
        hother_step, hram_other, hmem_union_mid, htlb_step, hrest⟩

/-! ### 4. Switcher / Trap Contracts & Call-Return Round-Trip Theorem -/

/-- **Trusted Switcher Contract** for a sentry call or return from compartment `src` to `dst`:
    starting from `src`'s `SentryEntryStateOn`, the switcher leaves all RAM bytes and
    capability tags untouched, preserves control registers and TLB subset relative to `s0`,
    and establishes `TwoCompInv sys dst s_dst`. -/
def SwitcherContract (sys : TwoCompSystem) (s0 : State) (src dst : CompId)
    (switchRel : State → State → Prop) : Prop :=
  ∀ s_base s_entry s_dst,
    CtrlRegsEq s0 s_entry →
    TlbSubset s0 s_entry →
    MemTagsEqOutside sys.unionPAddr s0 s_entry →
    TwoCompInv sys src s_base →
    SentryEntryStateOn (sys.comp src).paddr (sys.comp src).auth s_base s_entry →
    switchRel s_entry s_dst →
    TwoCompInv sys dst s_dst ∧
    MemTagsEq s_entry s_dst ∧
    CtrlRegsEq s_entry s_dst ∧
    TlbSubset s0 s_dst

/-- **Trusted Trap Handler Contract** for a compartment `cid`:
    starting from `TrapEntryStateOn` (which preserves all `isCtrlReg` registers while
    updating `mstatus` trap-stack fields), the handler leaves all RAM bytes and capability
    tags untouched, restores full `CtrlRegsEq s0 s_ret` and `TlbSubset s0 s_ret`, and
    re-establishes `TwoCompInv sys cid s_ret`. -/
def MutualTrapContract (sys : TwoCompSystem) (s0 : State) (cid : CompId)
    (trapRel : State → State → Prop) : Prop :=
  ∀ s_base s_trap s_ret,
    (∀ r, isCtrlReg r = true → s_trap.regs.get? r = s0.regs.get? r) →
    TlbSubset s0 s_trap →
    MemTagsEqOutside sys.unionPAddr s0 s_trap →
    TwoCompInv sys cid s_base →
    TrapEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s_base s_trap →
    trapRel s_trap s_ret →
    TwoCompInv sys cid s_ret ∧
    MemTagsEq s_trap s_ret ∧
    CtrlRegsEq s0 s_ret ∧
    TlbSubset s0 s_ret

/-- A single-compartment phase executing zero or more hardware steps staying inside
    `sys.comp cid` and concluding with a single sentry-call exit step. -/
inductive PhaseToSentryExit (sys : TwoCompSystem) (cid : CompId) :
    List (Nat × Bool × Bool) → State → State → Prop
  | exit {step_no : Nat} {exit_wait b : Bool} {s s_exit : State} :
      (try_step step_no exit_wait).run s = .ok b s_exit →
      SentryEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s s_exit →
      PhaseToSentryExit sys cid [(step_no, exit_wait, b)] s s_exit
  | step {step_no : Nat} {exit_wait b : Bool} {rest : List (Nat × Bool × Bool)}
      {s s_mid s_exit : State} :
      (try_step step_no exit_wait).run s = .ok b s_mid →
      StayedInSandbox (sys.comp cid).auth s s_mid →
      PhaseToSentryExit sys cid rest s_mid s_exit →
      PhaseToSentryExit sys cid ((step_no, exit_wait, b) :: rest) s s_exit

/-- Soundness of `PhaseToSentryExit`: proves mutual integrity, preservation of the opposite
    compartment's RAM, and lockstep non-interference against the opposite compartment. -/
theorem phase_to_sentry_exit_sound
    {sys : TwoCompSystem} {s0 s1 s1_exit : State} {cid : CompId}
    {sched : List (Nat × Bool × Bool)}
    (ctx : MutualDistrustCtx sys s0)
    (hdbg0 : s0.regs.get? Register.debug_mode_active = some false)
    (hpriv0 : s0.regs.get? Register.true_cur_privilege = some .User)
    (hctrl0 : CtrlRegsEq s0 s1)
    (htlb0 : TlbSubset s0 s1)
    (hmem0 : MemTagsEqOutside sys.unionPAddr s0 s1)
    (hinv : TwoCompInv sys cid s1)
    (hphase : PhaseToSentryExit sys cid sched s1 s1_exit) :
    (∃ s1_prev,
      CtrlRegsEq s0 s1_prev ∧
      TwoCompInv sys cid s1_prev ∧
      SentryEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s1_prev s1_exit ∧
      MemTagsEqOutside sys.unionPAddr s0 s1_exit ∧
      TlbSubset s0 s1_exit ∧
      MemTagsEqOn (sys.comp cid.other).paddr s1 s1_exit ∧
      RamCapsBoundedOn (sys.comp cid.other).paddr (sys.comp cid.other).auth s1_exit) ∧
    TryStepRun sched s1 s1_exit ∧
    (∀ s2, LowEq (sys.comp cid.other).paddr s1 s2 →
      ∃ s2_exit, TryStepRun sched s2 s2_exit ∧
        LowEq (sys.comp cid.other).paddr s1_exit s2_exit) := by
  induction hphase with
  | @exit step_no exit_wait b s s_e hstep hsentry =>
    obtain ⟨_, hother, hram_other, hmem_u, htlb_e⟩ :=
      two_comp_step_isolation ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv step_no exit_wait b hstep
    refine ⟨⟨s, hctrl0, hinv, hsentry, hmem0.trans hmem_u, htlb_e, hother, hram_other⟩,
      .cons hstep (.nil _), fun s2 hlow => ?_⟩
    obtain ⟨s2_e, hstep2, hlow_e⟩ :=
      two_comp_step_confidentiality ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv hlow step_no exit_wait b hstep
    exact ⟨s2_e, .cons hstep2 (.nil _), hlow_e⟩
  | @step step_no exit_wait b rest s s_mid s_e hstep hstay hrest ih =>
    have hsb := ctx.sandboxCtxAt cid (hinv.noDebug.trans hdbg0.symm)
      (hinv.privUser.trans hpriv0.symm) hctrl0 htlb0 hmem0
    have hinv_u : UserSandboxInv (sys.comp cid).auth (sys.comp cid).paddr s s_mid := by
      rcases try_step_user_sandbox_trichotomy hsb step_no exit_wait s b s_mid
          hinv.toUserSandboxInv hstep with h | h | h
      · exact h
      · exact h.toUserSandboxInv_of_inAuth hinv.toUserSandboxInv hstay.pcc hstay.nextPcc
      · exact h.toUserSandboxInv_of_stayed hinv.toUserSandboxInv hstay
    have hinv_mid := hinv.ofUserStep (ctx.gran cid.other) hinv_u
    have hother_step : MemTagsEqOn (sys.comp cid.other).paddr s s_mid :=
      hinv_u.core.memOutside.toMemTagsEqOn (sys.disjoint_other cid)
    have hctrl_mid := hctrl0.trans hinv_u.core.ctrl
    have htlb_mid := htlb0.trans hinv_u.core.tlbSub
    have hmem_mid := hmem0.trans (hinv_u.core.memOutside.weaken (fun _ h => sys.comp_sub_union cid h))
    obtain ⟨⟨sp, hcp, hip, hse, hme, hte, hoe, hroe⟩, hrun_r, hni_r⟩ :=
      ih hctrl_mid htlb_mid hmem_mid hinv_mid
    refine ⟨⟨sp, hcp, hip, hse, hme, hte, hother_step.trans hoe, hroe⟩,
      .cons hstep hrun_r, fun s2 hlow => ?_⟩
    obtain ⟨s2_mid, hstep2, hlow_mid⟩ :=
      two_comp_step_confidentiality ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv hlow step_no exit_wait b hstep
    obtain ⟨s2_e, hrun2_r, hlow_e⟩ := hni_r s2_mid hlow_mid
    exact ⟨s2_e, .cons hstep2 hrun2_r, hlow_e⟩

/-- **Two-Compartment Call-Return Round-Trip Theorem (`A → B → A`)**:
    When compartment `A` runs to a sentry exit, invokes a contract-satisfying switcher
    into `B`, compartment `B` runs to a sentry exit, and the return switcher resumes `A`:
    1. `TwoCompInv sys .A s_a_after` holds.
    2. Caller `A`'s RAM bytes and tags are completely unchanged from `s_a_entry` to `s_a_after`,
       and `RamCapsBoundedOn sys.compA.paddr sys.compA.auth s_a_after` holds.
    3. Callee `B`'s RAM bytes and tags are completely unchanged by `A`'s phase, and
       `RamCapsBoundedOn sys.compB.paddr sys.compB.auth s_a_after` holds.
    4. Confidentiality against untrusted `B`: for any `s_b_alt` agreeing with `s_b_entry`
       outside `A`'s physical RAM (`LowEq sys.compA.paddr s_b_entry s_b_alt`), `B` executes
       `schedB` in lockstep ending `LowEq sys.compA.paddr`-equivalent. -/
theorem two_comp_call_return_roundtrip
    {sys : TwoCompSystem} {s0 s_a s_a_entry s_b_entry s_b_exit s_a_after : State}
    {schedA schedB : List (Nat × Bool × Bool)}
    (ctx : MutualDistrustCtx sys s0)
    (callRel retRel : State → State → Prop)
    (hcallC : SwitcherContract sys s0 .A .B callRel)
    (hretC : SwitcherContract sys s0 .B .A retRel)
    (hdbg0 : s0.regs.get? Register.debug_mode_active = some false)
    (hpriv0 : s0.regs.get? Register.true_cur_privilege = some .User)
    (hctrl0 : CtrlRegsEq s0 s_a)
    (htlb0 : TlbSubset s0 s_a)
    (hmem0 : MemTagsEqOutside sys.unionPAddr s0 s_a)
    (hinvA : TwoCompInv sys .A s_a)
    (hphaseA : PhaseToSentryExit sys .A schedA s_a s_a_entry)
    (hcall : callRel s_a_entry s_b_entry)
    (hphaseB : PhaseToSentryExit sys .B schedB s_b_entry s_b_exit)
    (hret : retRel s_b_exit s_a_after) :
    TwoCompInv sys .A s_a_after ∧
    MemTagsEqOn sys.compA.paddr s_a_entry s_a_after ∧
    MemTagsEqOn sys.compB.paddr s_a s_a_entry ∧
    RamCapsBoundedOn sys.compA.paddr sys.compA.auth s_a_after ∧
    RamCapsBoundedOn sys.compB.paddr sys.compB.auth s_a_after ∧
    (∀ s_b_alt, LowEq sys.compA.paddr s_b_entry s_b_alt →
      ∃ s_b_exit_alt, TryStepRun schedB s_b_alt s_b_exit_alt ∧
        LowEq sys.compA.paddr s_b_exit s_b_exit_alt) := by
  obtain ⟨⟨s_a_prev, hctrlAp, hinvAp, hsentryA, hmemA_out, htlbA_e, hA_preserves_B, _⟩, _, _⟩ :=
    phase_to_sentry_exit_sound ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinvA hphaseA
  have hctrlAe : CtrlRegsEq s0 s_a_entry := hctrlAp.trans hsentryA.ctrl
  obtain ⟨hinvB, hmem_call, hctrl_call, htlbB⟩ :=
    hcallC s_a_prev s_a_entry s_b_entry hctrlAe htlbA_e hmemA_out hinvAp hsentryA hcall
  have hctrlBe_in : CtrlRegsEq s0 s_b_entry := hctrlAe.trans hctrl_call
  have hmemBe_in : MemTagsEqOutside sys.unionPAddr s0 s_b_entry :=
    hmemA_out.trans (hmem_call.toOutside sys.unionPAddr)
  obtain ⟨⟨s_b_prev, hctrlBp, hinvBp, hsentryB, hmemB_out, htlbB_e, hB_preserves_A, _⟩, _, hB_ni⟩ :=
    phase_to_sentry_exit_sound ctx hdbg0 hpriv0 hctrlBe_in htlbB hmemBe_in hinvB hphaseB
  have hctrlBe : CtrlRegsEq s0 s_b_exit := hctrlBp.trans hsentryB.ctrl
  obtain ⟨hinvA_after, hmem_ret, _, _⟩ :=
    hretC s_b_prev s_b_exit s_a_after hctrlBe htlbB_e hmemB_out hinvBp hsentryB hret
  have hA_unchanged : MemTagsEqOn sys.compA.paddr s_a_entry s_a_after :=
    ((hmem_call.toMemTagsEqOn (Region := sys.compA.paddr)).trans hB_preserves_A).trans
      (hmem_ret.toMemTagsEqOn (Region := sys.compA.paddr))
  exact ⟨hinvA_after, hA_unchanged, hA_preserves_B, hinvA_after.ramActive, hinvA_after.ramOther, hB_ni⟩

/-- End-to-end Bare-mode specialization of `two_comp_call_return_roundtrip`. -/
theorem two_comp_bare_call_return_roundtrip
    {sys : TwoCompSystem} {s0 s_a s_a_entry s_b_entry s_b_exit s_a_after : State}
    {schedA schedB : List (Nat × Bool × Bool)}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgranA : GranuleClosed sys.compA.paddr)
    (hgranB : GranuleClosed sys.compB.paddr)
    (hvaEqA : sys.compA.vaddr = sys.compA.paddr)
    (hvaEqB : sys.compB.vaddr = sys.compB.paddr)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
    (hvaA : AuthBoundedToVAddr sys.compA.auth sys.compA.vaddr)
    (hwrA : AuthWriteBoundedToVAddr sys.compA.auth sys.compA.vaddr)
    (hrdA : AuthReadFetchBoundedToVAddr sys.compA.auth sys.compA.vaddr)
    (hvaB : AuthBoundedToVAddr sys.compB.auth sys.compB.vaddr)
    (hwrB : AuthWriteBoundedToVAddr sys.compB.auth sys.compB.vaddr)
    (hrdB : AuthReadFetchBoundedToVAddr sys.compB.auth sys.compB.vaddr)
    (heniA : ExternNonInterf sys.compA.paddr)
    (heniB : ExternNonInterf sys.compB.paddr)
    (callRel retRel : State → State → Prop)
    (hcallC : SwitcherContract sys s0 .A .B callRel)
    (hretC : SwitcherContract sys s0 .B .A retRel)
    (hdbg0 : s0.regs.get? Register.debug_mode_active = some false)
    (hpriv0 : s0.regs.get? Register.true_cur_privilege = some .User)
    (hctrl0 : CtrlRegsEq s0 s_a)
    (htlb0 : TlbSubset s0 s_a)
    (hmem0 : MemTagsEqOutside sys.unionPAddr s0 s_a)
    (hinvA : TwoCompInv sys .A s_a)
    (hphaseA : PhaseToSentryExit sys .A schedA s_a s_a_entry)
    (hcall : callRel s_a_entry s_b_entry)
    (hphaseB : PhaseToSentryExit sys .B schedB s_b_entry s_b_exit)
    (hret : retRel s_b_exit s_a_after) :
    TwoCompInv sys .A s_a_after ∧
    MemTagsEqOn sys.compA.paddr s_a_entry s_a_after ∧
    MemTagsEqOn sys.compB.paddr s_a s_a_entry ∧
    RamCapsBoundedOn sys.compA.paddr sys.compA.auth s_a_after ∧
    RamCapsBoundedOn sys.compB.paddr sys.compB.auth s_a_after ∧
    (∀ s_b_alt, LowEq sys.compA.paddr s_b_entry s_b_alt →
      ∃ s_b_exit_alt, TryStepRun schedB s_b_alt s_b_exit_alt ∧
        LowEq sys.compA.paddr s_b_exit s_b_exit_alt) :=
  two_comp_call_return_roundtrip
    (MutualDistrustCtx.ofBare hSvade htag hplat hgranA hgranB hvaEqA hvaEqB hbare
      hvaA hwrA hrdA hvaB hwrB hrdB heniA heniB)
    callRel retRel hcallC hretC hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinvA hphaseA hcall hphaseB hret

/-! ### 5. Arbitrary Multi-Round Interleaved Traces -/

/-- Observable event tag for multi-round two-compartment traces. -/
inductive MutualEvent
  | hw (step_no : Nat) (exit_wait b : Bool)
  | switchCall (step_no : Nat) (exit_wait b : Bool)
  | trap (step_no : Nat) (exit_wait b : Bool)

/-- Multi-round trace of interleaved hardware steps, cross-compartment sentry calls
    (flipping `active` to `active.other`), and trap handler returns. -/
inductive MutualDistrustTrace (sys : TwoCompSystem)
    (callRel : CompId → CompId → State → State → Prop)
    (trapRel : CompId → State → State → Prop) :
    CompId → CompId → List MutualEvent → State → State → Prop
  | nil (cid : CompId) (s : State) :
      MutualDistrustTrace sys callRel trapRel cid cid [] s s
  | hw {cid cid_end : CompId} {step_no : Nat} {exit_wait b : Bool} {evs : List MutualEvent}
      {s s_mid s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_mid →
      StayedInSandbox (sys.comp cid).auth s s_mid →
      MutualDistrustTrace sys callRel trapRel cid cid_end evs s_mid s' →
      MutualDistrustTrace sys callRel trapRel cid cid_end (.hw step_no exit_wait b :: evs) s s'
  | switchCall {cid cid_end : CompId} {step_no : Nat} {exit_wait b : Bool} {evs : List MutualEvent}
      {s s_entry s_dst s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_entry →
      SentryEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s s_entry →
      callRel cid cid.other s_entry s_dst →
      MutualDistrustTrace sys callRel trapRel cid.other cid_end evs s_dst s' →
      MutualDistrustTrace sys callRel trapRel cid cid_end (.switchCall step_no exit_wait b :: evs) s s'
  | trap {cid cid_end : CompId} {step_no : Nat} {exit_wait b : Bool} {evs : List MutualEvent}
      {s s_trap s_ret s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_trap →
      TrapEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s s_trap →
      trapRel cid s_trap s_ret →
      MutualDistrustTrace sys callRel trapRel cid cid_end evs s_ret s' →
      MutualDistrustTrace sys callRel trapRel cid cid_end (.trap step_no exit_wait b :: evs) s s'

/-- Lockstep execution trace matching `MutualEvent` transitions. -/
inductive MutualDistrustRun
    (callRel : CompId → CompId → State → State → Prop)
    (trapRel : CompId → State → State → Prop) :
    CompId → List MutualEvent → State → State → Prop
  | nil (cid : CompId) (s : State) :
      MutualDistrustRun callRel trapRel cid [] s s
  | hw {cid : CompId} {step_no : Nat} {exit_wait b : Bool} {evs : List MutualEvent}
      {s s_mid s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_mid →
      MutualDistrustRun callRel trapRel cid evs s_mid s' →
      MutualDistrustRun callRel trapRel cid (.hw step_no exit_wait b :: evs) s s'
  | switchCall {cid : CompId} {step_no : Nat} {exit_wait b : Bool} {evs : List MutualEvent}
      {s s_entry s_dst s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_entry →
      callRel cid cid.other s_entry s_dst →
      MutualDistrustRun callRel trapRel cid.other evs s_dst s' →
      MutualDistrustRun callRel trapRel cid (.switchCall step_no exit_wait b :: evs) s s'
  | trap {cid : CompId} {step_no : Nat} {exit_wait b : Bool} {evs : List MutualEvent}
      {s s_trap s_ret s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_trap →
      trapRel cid s_trap s_ret →
      MutualDistrustRun callRel trapRel cid evs s_ret s' →
      MutualDistrustRun callRel trapRel cid (.trap step_no exit_wait b :: evs) s s'

/-- **Arbitrary Multi-Round Mutual Integrity Trace Theorem**:
    Every `MutualDistrustTrace` preserves `TwoCompInv`, `CtrlRegsEq`, `TlbSubset`,
    `MemTagsEqOutside sys.unionPAddr`, and `RamCapsBoundedOn` for both compartments. -/
theorem two_comp_mutual_integrity_trace
    {sys : TwoCompSystem} {s0 s s' : State} {cid cid_end : CompId}
    {evs : List MutualEvent}
    (ctx : MutualDistrustCtx sys s0)
    (callRel : CompId → CompId → State → State → Prop)
    (trapRel : CompId → State → State → Prop)
    (hcallC : ∀ c, SwitcherContract sys s0 c c.other (callRel c c.other))
    (htrapC : ∀ c, MutualTrapContract sys s0 c (trapRel c))
    (hdbg0 : s0.regs.get? Register.debug_mode_active = some false)
    (hpriv0 : s0.regs.get? Register.true_cur_privilege = some .User)
    (hctrl0 : CtrlRegsEq s0 s)
    (htlb0 : TlbSubset s0 s)
    (hmem0 : MemTagsEqOutside sys.unionPAddr s0 s)
    (hinv : TwoCompInv sys cid s)
    (htrace : MutualDistrustTrace sys callRel trapRel cid cid_end evs s s') :
    TwoCompInv sys cid_end s' ∧
    CtrlRegsEq s0 s' ∧
    TlbSubset s0 s' ∧
    MemTagsEqOutside sys.unionPAddr s0 s' ∧
    RamCapsBoundedOn sys.compA.paddr sys.compA.auth s' ∧
    RamCapsBoundedOn sys.compB.paddr sys.compB.auth s' := by
  induction htrace with
  | nil c st =>
    refine ⟨hinv, hctrl0, htlb0, hmem0, ?_, ?_⟩
    · cases c with | A => exact hinv.ramActive | B => exact hinv.ramOther
    · cases c with | A => exact hinv.ramOther | B => exact hinv.ramActive
  | @hw c ce step_no exit_wait b rest st st_mid st_end hstep hstay hrest ih =>
    have hsb := ctx.sandboxCtxAt c (hinv.noDebug.trans hdbg0.symm)
      (hinv.privUser.trans hpriv0.symm) hctrl0 htlb0 hmem0
    have hinv_u : UserSandboxInv (sys.comp c).auth (sys.comp c).paddr st st_mid := by
      rcases try_step_user_sandbox_trichotomy hsb step_no exit_wait st b st_mid
          hinv.toUserSandboxInv hstep with h | h | h
      · exact h
      · exact h.toUserSandboxInv_of_inAuth hinv.toUserSandboxInv hstay.pcc hstay.nextPcc
      · exact h.toUserSandboxInv_of_stayed hinv.toUserSandboxInv hstay
    have hinv_mid := hinv.ofUserStep (ctx.gran c.other) hinv_u
    have hctrl_mid := hctrl0.trans hinv_u.core.ctrl
    have htlb_mid := htlb0.trans hinv_u.core.tlbSub
    have hmem_mid := hmem0.trans (hinv_u.core.memOutside.weaken (fun _ h => sys.comp_sub_union c h))
    exact ih hctrl_mid htlb_mid hmem_mid hinv_mid
  | @switchCall c ce step_no exit_wait b rest st st_e st_dst st_end hstep hsentry hcall hrest ih =>
    obtain ⟨_, _, _, hmem_u, htlb_e⟩ :=
      two_comp_step_isolation ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv step_no exit_wait b hstep
    have hctrl_e := hctrl0.trans hsentry.ctrl
    have hmem_e := hmem0.trans hmem_u
    obtain ⟨hinv_dst, hmem_sw, hctrl_sw, htlb_dst⟩ :=
      hcallC c st st_e st_dst hctrl_e htlb_e hmem_e hinv hsentry hcall
    have hmem_dst := hmem_e.trans (hmem_sw.toOutside sys.unionPAddr)
    exact ih (hctrl_e.trans hctrl_sw) htlb_dst hmem_dst hinv_dst
  | @trap c ce step_no exit_wait b rest st st_t st_ret st_end hstep htrap hrel hrest ih =>
    obtain ⟨_, _, _, hmem_u, htlb_t⟩ :=
      two_comp_step_isolation ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv step_no exit_wait b hstep
    have hmem_t := hmem0.trans hmem_u
    have hctrl_t : ∀ r, isCtrlReg r = true → st_t.regs.get? r = s0.regs.get? r :=
      fun r hr => (htrap.ctrlRegs r hr).trans (hctrl0.regs r hr)
    obtain ⟨hinv_ret, hmem_tr, hctrl_ret, htlb_ret⟩ :=
      htrapC c st st_t st_ret hctrl_t htlb_t hmem_t hinv htrap hrel
    have hmem_ret := hmem_t.trans (hmem_tr.toOutside sys.unionPAddr)
    exact ih hctrl_ret htlb_ret hmem_ret hinv_ret

/-- **Arbitrary Multi-Round Confidentiality Theorem** (for any `SecretPAddr` disjoint from
    `A ∪ B` with a protected page-table tree in `s0`):
    If both switchers and trap handlers respect `LowEq SecretPAddr`, then every
    `MutualDistrustTrace` preserves mutual integrity AND runs in lockstep from any
    `LowEq SecretPAddr`-equivalent state ending `LowEq SecretPAddr`-equivalent. -/
theorem two_comp_multi_round_confidentiality
    {sys : TwoCompSystem} {SecretPAddr : BitVec 64 → Prop}
    {s0 s1 s2 s1' : State} {cid cid_end : CompId} {evs : List MutualEvent}
    (ctx : MutualDistrustCtx sys s0)
    (hdisjA : DisjointPAddr sys.compA.paddr SecretPAddr)
    (hdisjB : DisjointPAddr sys.compB.paddr SecretPAddr)
    (hsecPt : PtTreeProtected SecretPAddr s0)
    (heni : ExternNonInterf SecretPAddr)
    (callRel : CompId → CompId → State → State → Prop)
    (trapRel : CompId → State → State → Prop)
    (hcallC : ∀ c, SwitcherContract sys s0 c c.other (callRel c c.other))
    (htrapC : ∀ c, MutualTrapContract sys s0 c (trapRel c))
    (hcallNI : ∀ c, LowEqRelProp SecretPAddr (callRel c c.other))
    (htrapNI : ∀ c, LowEqRelProp SecretPAddr (trapRel c))
    (hdbg0 : s0.regs.get? Register.debug_mode_active = some false)
    (hpriv0 : s0.regs.get? Register.true_cur_privilege = some .User)
    (hctrl0 : CtrlRegsEq s0 s1)
    (htlb0 : TlbSubset s0 s1)
    (hmem0 : MemTagsEqOutside sys.unionPAddr s0 s1)
    (hinv : TwoCompInv sys cid s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (htrace : MutualDistrustTrace sys callRel trapRel cid cid_end evs s1 s1') :
    TwoCompInv sys cid_end s1' ∧
    ∃ s2', MutualDistrustRun callRel trapRel cid evs s2 s2' ∧
      LowEq SecretPAddr s1' s2' := by
  have hdisj : ∀ c, DisjointPAddr (sys.comp c).paddr SecretPAddr
    | .A => hdisjA
    | .B => hdisjB
  induction htrace generalizing s2 with
  | nil c st => exact ⟨hinv, s2, .nil c s2, hlow⟩
  | @hw c ce step_no exit_wait b rest st st_mid st_end hstep hstay hrest ih =>
    have hc := ctx.confCtxForSecret c (hdisj c) hsecPt heni
      (hinv.noDebug.trans hdbg0.symm) (hinv.privUser.trans hpriv0.symm) hctrl0 htlb0 hmem0
    obtain ⟨s2_mid, hstep2, hlow_mid⟩ :=
      try_step_sandbox_confidentiality hc step_no exit_wait st s2 b st_mid hinv.toUserSandboxInv.core hlow hstep
    have hinv_u : UserSandboxInv (sys.comp c).auth (sys.comp c).paddr st st_mid := by
      rcases try_step_user_sandbox_trichotomy hc.sandbox step_no exit_wait st b st_mid
          hinv.toUserSandboxInv hstep with h | h | h
      · exact h
      · exact h.toUserSandboxInv_of_inAuth hinv.toUserSandboxInv hstay.pcc hstay.nextPcc
      · exact h.toUserSandboxInv_of_stayed hinv.toUserSandboxInv hstay
    have hinv_mid := hinv.ofUserStep (ctx.gran c.other) hinv_u
    obtain ⟨hinv_end, s2_end, hrest2, hlow_end⟩ :=
      ih (hctrl0.trans hinv_u.core.ctrl) (htlb0.trans hinv_u.core.tlbSub)
        (hmem0.trans (hinv_u.core.memOutside.weaken (fun _ h => sys.comp_sub_union c h)))
        hinv_mid hlow_mid
    exact ⟨hinv_end, s2_end, .hw hstep2 hrest2, hlow_end⟩
  | @switchCall c ce step_no exit_wait b rest st st_e st_dst st_end hstep hsentry hcall hrest ih =>
    have hc := ctx.confCtxForSecret c (hdisj c) hsecPt heni
      (hinv.noDebug.trans hdbg0.symm) (hinv.privUser.trans hpriv0.symm) hctrl0 htlb0 hmem0
    obtain ⟨s2_e, hstep2, hlow_e⟩ :=
      try_step_sandbox_confidentiality hc step_no exit_wait st s2 b st_e hinv.toUserSandboxInv.core hlow hstep
    obtain ⟨s2_dst, hcall2, hlow_dst⟩ := hcallNI c st_e s2_e st_dst hlow_e hcall
    obtain ⟨_, _, _, hmem_u, htlb_e⟩ :=
      two_comp_step_isolation ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv step_no exit_wait b hstep
    have hctrl_e := hctrl0.trans hsentry.ctrl
    have hmem_e := hmem0.trans hmem_u
    obtain ⟨hinv_dst, hmem_sw, hctrl_sw, htlb_dst⟩ :=
      hcallC c st st_e st_dst hctrl_e htlb_e hmem_e hinv hsentry hcall
    obtain ⟨hinv_end, s2_end, hrest2, hlow_end⟩ :=
      ih (hctrl_e.trans hctrl_sw) htlb_dst (hmem_e.trans (hmem_sw.toOutside sys.unionPAddr))
        hinv_dst hlow_dst
    exact ⟨hinv_end, s2_end, .switchCall hstep2 hcall2 hrest2, hlow_end⟩
  | @trap c ce step_no exit_wait b rest st st_t st_ret st_end hstep htrap hrel hrest ih =>
    have hc := ctx.confCtxForSecret c (hdisj c) hsecPt heni
      (hinv.noDebug.trans hdbg0.symm) (hinv.privUser.trans hpriv0.symm) hctrl0 htlb0 hmem0
    obtain ⟨s2_t, hstep2, hlow_t⟩ :=
      try_step_sandbox_confidentiality hc step_no exit_wait st s2 b st_t hinv.toUserSandboxInv.core hlow hstep
    obtain ⟨s2_ret, hrel2, hlow_ret⟩ := htrapNI c st_t s2_t st_ret hlow_t hrel
    obtain ⟨_, _, _, hmem_u, htlb_t⟩ :=
      two_comp_step_isolation ctx hdbg0 hpriv0 hctrl0 htlb0 hmem0 hinv step_no exit_wait b hstep
    have hmem_t := hmem0.trans hmem_u
    have hctrl_t : ∀ r, isCtrlReg r = true → st_t.regs.get? r = s0.regs.get? r :=
      fun r hr => (htrap.ctrlRegs r hr).trans (hctrl0.regs r hr)
    obtain ⟨hinv_ret, hmem_tr, hctrl_ret, htlb_ret⟩ :=
      htrapC c st st_t st_ret hctrl_t htlb_t hmem_t hinv htrap hrel
    obtain ⟨hinv_end, s2_end, hrest2, hlow_end⟩ :=
      ih hctrl_ret htlb_ret (hmem_t.trans (hmem_tr.toOutside sys.unionPAddr))
        hinv_ret hlow_ret
    exact ⟨hinv_end, s2_end, .trap hstep2 hrel2 hrest2, hlow_end⟩

/-! ### 6. Concrete Register-Clearing Switcher -/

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

/-- A deterministic register-clearing switcher given by applying `clearFn` pointwise
    to every register entry while leaving byte RAM and tags untouched. -/
def DetRegClearingSwitch (clearFn : ∀ r : Register, RegisterType r → RegisterType r)
    (s s' : State) : Prop :=
  s' = { s with regs := s.regs.map clearFn }

/-- Every `RegClearingSwitch` satisfies `SwitcherContract` for any `src → dst`. -/
theorem regClearingSwitch_satisfies_contract
    {sys : TwoCompSystem} {s0 : State} {src dst : CompId}
    (htag : TagRamContract)
    (hgranOther : GranuleClosed (sys.comp src.other).paddr) :
    SwitcherContract sys s0 src dst (RegClearingSwitch sys dst) := by
  intro s_base s_entry s_dst _ htlb _ hinv hsentry hsw
  obtain ⟨regs', rfl, hbd, hcan, hdbg, hpriv, hctrl, htlbEq⟩ := hsw
  have hram_src : RamCapsBoundedOn (sys.comp src).paddr (sys.comp src).auth s_entry := hsentry.ram
  have hram_other : RamCapsBoundedOn (sys.comp src.other).paddr (sys.comp src.other).auth s_entry :=
    ramCapsPredOn_of_memTagsEqOutside hgranOther (sys.disjoint_other src) hsentry.memOutside hinv.ramOther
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
  refine ⟨⟨hbd, hcan, hdbg, hpriv,
    ramCapsPredOn_of_regs_update htag s_entry regs' hram_dst_e,
    ramCapsPredOn_of_regs_update htag s_entry regs' hram_dst_other_e⟩,
    ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s_entry regs' s_entry.mem b⟩,
    hctrl,
    htlb.trans htlbEq.toSubset⟩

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
