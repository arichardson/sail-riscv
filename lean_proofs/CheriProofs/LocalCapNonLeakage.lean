/-
  CheriProofs.LocalCapNonLeakage
  ==============================
  Full-ISA (all 386 instructions + arbitrary traces) local-capability (`G` / `SL` /
  `LG` / `LM`) non-leakage theorem:

  1. Region-scoped local-capability non-leakage (`execute_all_local_cap_non_leakage`,
     `execInstrTrace_local_cap_non_leakage`):
     Given a shared/global-only physical memory region `SharedPAddr` and virtual
     address region `SharedVAddr` such that:
     - `SharedAddrTranslation SharedVAddr SharedPAddr`: any `translateAddr` landing
       in `SharedPAddr` came from `SharedVAddr`, and
     - `AuthHasNoSLOn Auth SharedVAddr`: no tagged, unsealed, non-malformed capability
       in `Auth` with `SL = true` authorizes a 16-byte access to `SharedVAddr`,
     if every tagged 16-byte RAM slot in `SharedPAddr` initially holds a global
     capability (`g = 1#1`, `RamGlobalOn SharedPAddr s`), then across ANY finite
     sequence of instructions (all 386 opcodes), no local capability (`g = 0#1`) can
     ever be stored with its tag set into `SharedPAddr`.
  2. Unconditional global corollary (`execInstrTrace_no_SL_ram_global`):
     When `AuthHasNoSL Auth` (no tagged capability in `Auth` has `SL = true`),
     `SharedVAddr = SharedPAddr = fun _ => True` needs ZERO translation hypothesis —
     no local capability can ever be stored with its tag set anywhere in RAM.
  3. Load-side `¬LG` / `¬LM` companions (`LoadStoreAndPte.execute_LoadCapImm_no_LG`,
     `execute_LoadCapImm_no_LM`).
-/

import Lean
import CheriProofs.NonCapAuto
import CheriProofs.CapMonotonicity
import CheriProofs.LoadStoreAndPte

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType physaddr

/-! ### 1. Region & Authority Predicates -/

/-- Every 16-byte aligned physical RAM slot in `SharedPAddr` that holds a tagged
    capability has `g = 1#1` (global). -/
def RamGlobalOn (SharedPAddr : BitVec 64 → Prop) (s : State) : Prop :=
  ∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
    SharedPAddr addr →
    Sail.BitVec.extractLsb addr 3 0 = 0#4 →
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s →
    (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s →
    (bitsToCap true v).g = 1#1

/-- No tagged, unsealed, non-malformed capability in `Auth` with `SL = true` authorizes
    a 16-byte memory access to any virtual address in `SharedVAddr`. -/
def AuthHasNoSLOn (Auth : AuthoritySet) (SharedVAddr : BitVec 64 → Prop) : Prop :=
  ∀ (c : Capability) (va : BitVec 64),
    Auth.holds c →
    SharedVAddr va →
    CapMemAuthorised c va Cap_Write ∨ CapMemAuthorised c va Cap_ReadWrite →
    (canSL c).run default = .ok false default

/-- Stronger global policy: no tagged capability in `Auth` has `SL = true`. -/
def AuthHasNoSL (Auth : AuthoritySet) : Prop :=
  ∀ c : Capability, Auth.holds c → c.tag = true → (canSL c).run default = .ok false default

theorem AuthHasNoSL.toNoSLOn {Auth : AuthoritySet} (h : AuthHasNoSL Auth)
    (SharedVAddr : BitVec 64 → Prop) : AuthHasNoSLOn Auth SharedVAddr := by
  intro c va hc _ hauth
  rcases hauth with ha | ha <;> exact h c hc ha.1

/-- Translation soundness for the shared region: any `translateAddr` succeeding with
    a physical address in `SharedPAddr` originated from a virtual address in `SharedVAddr`.
    Holds vacuously when `SharedVAddr = fun _ => True`. -/
def SharedAddrTranslation (SharedVAddr SharedPAddr : BitVec 64 → Prop) : Prop :=
  ∀ (vaddr : virtaddr) (typ : AccessType ext_access_type) (s s' : State)
    (pa : physaddr) (pbmt : PBMT) (ext_ptw : ext_ptw),
    (translateAddr vaddr typ).run s = .ok (.Ok (pa, pbmt, ext_ptw)) s' →
    SharedPAddr (bits_of_physaddr pa) →
    SharedVAddr (bits_of_virtaddr vaddr)

theorem sharedAddrTranslation_univ (SharedPAddr : BitVec 64 → Prop) :
    SharedAddrTranslation (fun _ => True) SharedPAddr :=
  fun _ _ _ _ _ _ _ _ _ => trivial

/-! ### 2. `NonCapStep`, `writeReg`, & `mem_write_cap` Preservation of `RamGlobalOn` -/

theorem NonCapStep.preserves_ramGlobalOn {SharedPAddr : BitVec 64 → Prop} {s s' : State}
    (hstep : NonCapStep s s') (hram : RamGlobalOn SharedPAddr s) :
    RamGlobalOn SharedPAddr s' := by
  intro addr v o hsh halign hrt hrb
  obtain ⟨hrt_s, hrb_s⟩ := hstep.2 addr v o halign hrt hrb
  exact hram addr v o hsh halign hrt_s hrb_s

theorem NonCapRel.toPreservesRamGlobalOn {α : Type} {m : SailM α}
    (SharedPAddr : BitVec 64 → Prop) (h : NonCapRel m) :
    PreservesInv (RamGlobalOn SharedPAddr) m :=
  fun s a s' hram hrun => ⟨(h s a s' hrun).preserves_ramGlobalOn hram, trivial⟩

private theorem writeReg_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (r : Register) (v : RegisterType r) :
    PreservesInv (RamGlobalOn SharedPAddr) (writeReg r v) := by
  intro s _ s' hram hrun
  unfold writeReg PreSail.writeReg at hrun
  simp only [modify, modifyGet, MonadStateOf.modifyGet, EStateM.run, EStateM.modifyGet,
             EStateM.Result.ok.injEq] at hrun
  obtain ⟨_, hs'⟩ := hrun
  subst hs'
  refine ⟨fun addr w o hsh halign hrt hrb => ?_, trivial⟩
  have hrt_s : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s :=
    htag.read_indep_regs_mem _ s (s.regs.insert r v) s.mem true hrt
  have hrb_s : (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (w, o) s :=
    (readBytes_congr 16 addr.toNat { s with regs := s.regs.insert r v } s (fun _ _ => rfl) (w, o)).mp hrb
  exact hram addr w o hsh halign hrt_s hrb_s

private theorem aligned_mod16_local (a : BitVec 64) (h : Sail.BitVec.extractLsb a 3 0 = 0#4) :
    a.toNat % 16 = 0 := by
  unfold Sail.BitVec.extractLsb at h
  have hnat := congrArg BitVec.toNat h
  rw [BitVec.extractLsb_toNat] at hnat
  simpa using hnat

private theorem addr_to_tag_addr_toNat_local (a : BitVec 64) :
    (addr_to_tag_addr a).toNat = a.toNat / 16 := by
  unfold addr_to_tag_addr Functions.physaddrbits_len Functions.log2_cap_size Sail.BitVec.extractLsb
  rw [BitVec.extractLsb_toNat]
  have ha := a.isLt
  rw [Nat.shiftRight_eq_div_pow]
  change a.toNat / 16 % 2 ^ 60 = a.toNat / 16
  exact Nat.mod_eq_of_lt (by omega)

private theorem aligned_distinct_tag_ne_local (a b : BitVec 64)
    (ha : Sail.BitVec.extractLsb a 3 0 = 0#4)
    (hb : Sail.BitVec.extractLsb b 3 0 = 0#4)
    (hne : a ≠ b) :
    zero_extend (m := 64) (addr_to_tag_addr a) ≠ zero_extend (m := 64) (addr_to_tag_addr b) := by
  intro heq
  have ha0 := aligned_mod16_local a ha
  have hb0 := aligned_mod16_local b hb
  have htoNat := congrArg BitVec.toNat heq
  have hze : ∀ x : BitVec 60, (zero_extend (m := 64) x).toNat = x.toNat := fun x => by
    unfold zero_extend Sail.BitVec.zeroExtend
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  rw [hze, hze, addr_to_tag_addr_toNat_local, addr_to_tag_addr_toNat_local] at htoNat
  exact hne (BitVec.eq_of_toNat_eq (by omega))

private theorem cap_eq_of_beq_local {c1 c2 : Capability} (h : (c1 == c2) = true) : c1 = c2 := by
  cases c1 with | mk t1 sd1 ap1 g1 s1 ie1 e1 b1 top1 r01 r11 a1 =>
  cases c2 with | mk t2 sd2 ap2 g2 s2 ie2 e2 b2 top2 r02 r12 a2 =>
  cases t1 <;> cases t2 <;> simp_all [BEq.beq, instBEqCapability.beq]

private theorem write_ram_tag_false_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (wk : write_kind) (paddr : physaddr) (width : Nat)
    (_hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width)) :
    PreservesInv (RamGlobalOn SharedPAddr) (write_ram wk paddr width data false) := by
  intro s res s' hram hrun
  obtain ⟨_, hslots⟩ := write_ram_tag_false_effect htag wk paddr width hw_bound data s res s' hrun
  refine ⟨fun a v o hsh halign hrt hrb => ?_, trivial⟩
  obtain ⟨hrt_s, hrb_s⟩ := hslots a v o halign hrt hrb
  exact hram a v o hsh halign hrt_s hrb_s

private theorem write_ram_cap_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (wk : write_kind) (paddr : physaddr)
    (data : BitVec 128)
    (hdata : SharedPAddr (bits_of_physaddr paddr) → (bitsToCap true data).g = 1#1) :
    PreservesInv (RamGlobalOn SharedPAddr) (write_ram wk paddr 16 data true) := by
  cases paddr with | Physaddr waddr =>
  intro s res s' hram hrun
  unfold write_ram at hrun
  dsimp only at hrun
  sail_step hrun => smw, s1, hsmw
  unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write at hsmw
  dsimp only at hsmw
  obtain ⟨mem', hwb, hkeep, hwritten⟩ := writeBytes_spec (n := 16) waddr.toNat data s
  rw [esm_bind_ok hwb] at hsmw
  obtain ⟨hsmw_val, hs1⟩ := pure_ok_iff.mp hsmw
  rw [← hsmw_val, ← hs1] at hrun
  dsimp only at hrun
  sail_step hrun => u, sm, hmeta
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']
  by_cases halign_w : Sail.BitVec.extractLsb waddr 3 0 = 0#4
  · rw [WriteRAM_Meta_tag_true_aligned_eval waddr _ halign_w] at hmeta
    sail_step hmeta => tgb, sm1, htgb
    have hsm1 := stateEq_is_taggable (Physaddr waddr) 16 _ tgb sm1 htgb
    rw [hsm1] at hmeta
    obtain ⟨_, hmem_eq⟩ := htag.write_regs_mem _ tgb _ () sm hmeta
    refine ⟨fun a v o hsh halign_a hrt_sm hrb_sm => ?_, trivial⟩
    by_cases heq : a = waddr
    · subst heq
      have hrb_exact : (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run sm = .ok (data, none) sm :=
        readBytes_of_mem_bytes (by omega) a.toNat data sm fun i => by
          rw [hmem_eq]; exact hwritten i
      rw [hrb_exact] at hrb_sm
      cases hrb_sm
      exact hdata hsh
    · have hne_tag := aligned_distinct_tag_ne_local a waddr halign_a halign_w heq
      have hrt_mid := htag.write_read_other _ _ tgb _ () sm hne_tag hmeta true hrt_sm
      have hrt_s : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr a))).run s = .ok true s :=
        htag.read_indep_regs_mem _ s s.regs mem' true hrt_mid
      have ha_mod := aligned_mod16_local a halign_a
      have hw_mod := aligned_mod16_local waddr halign_w
      have hne_nat : a.toNat ≠ waddr.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hmem_agree : ∀ i < 16, sm.mem[a.toNat + i]? = s.mem[a.toNat + i]? := by
        intro i hi
        rw [hmem_eq]
        exact hkeep (a.toNat + i) (by omega)
      have hrb_s : (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s :=
        (readBytes_congr 16 a.toNat sm s hmem_agree (v, o)).mp hrb_sm
      exact hram a v o hsh halign_a hrt_s hrb_s
  · exfalso
    exact WriteRAM_Meta_tag_true_fails_unaligned waddr 16 _ sm (Or.inr halign_w) hmeta

/-- **Region-Aware `mem_write_cap` Preservation of `RamGlobalOn`**:
    Writing any capability `cap` that is global whenever `SharedPAddr paddr` and `cap.tag = true`
    preserves `RamGlobalOn SharedPAddr`. -/
theorem mem_write_cap_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (hglobal : SharedPAddr (bits_of_physaddr paddr) → cap.tag = true → cap.g = 1#1) :
    PreservesInv (RamGlobalOn SharedPAddr) (mem_write_cap paddr pbmt cap aq rl con) := by
  unfold mem_write_cap
  dsimp only
  generalize (capToMetadataBits cap +++ cap.address) = cb
  refine PreservesInv.bind (PreservesInv.assertAny _ _) fun _ hrt => ?_
  have hbits_eq : bitsToCap cap.tag cb = cap := cap_eq_of_beq_local hrt
  unfold mem_write_value_meta mem_write_value_priv_meta
  refine PreservesInv.bind (StateEq.readReg Register.mstatus).toPreservesInv fun m _ =>
    PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun priv _ =>
    PreservesInv.bind (stateEq_effectivePrivilege _ m priv).toPreservesInv fun ep _ => ?_
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
    unfold checked_mem_write
    split
    · exact PreservesInv.pure trivial
    · refine PreservesInv.bind (stateEq_phys_access_check _ ep pbmt paddr 16 con).toPreservesInv fun pac _ => ?_
      cases pac with
      | some _ => exact PreservesInv.pure trivial
      | none =>
        refine PreservesInv.bind (stateEq_within_mmio_writable paddr 16).toPreservesInv fun mmio _ => ?_
        cases mmio with
        | true =>
          simp only [↓reduceIte]
          exact (capState_mmio_write htag hplat paddr 16 _).toNonCapRel.toPreservesRamGlobalOn SharedPAddr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine PreservesInv.bind (stateEq_write_kind_of_flags aq rl con).toPreservesInv fun wk _ => ?_
          simp only [ext_check_phys_mem_write]
          unfold phys_mem_write
          split
          · exact PreservesInv.pure trivial
          · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
            cases htag_c : cap.tag with
            | false =>
              exact write_ram_tag_false_preserves_ramGlobalOn SharedPAddr htag wk paddr 16 (by omega) (by omega) _
            | true =>
              refine write_ram_cap_preserves_ramGlobalOn SharedPAddr htag wk paddr _ fun hsh => ?_
              rw [htag_c] at hbits_eq
              rw [hbits_eq]
              exact hglobal hsh htag_c

/-! ### 3. `UnprivCapInv` for `RamGlobalOn` & Capability Load/Store Proofs -/

private def UnprivCapInv.ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) : UnprivCapInv where
  inv := RamGlobalOn SharedPAddr
  cap := fun _ => True
  pcc_cap := fun _ => True
  pcc_to_cap _ := trivial
  untagged _ _ _ := trivial
  downwardOf _ _ _ _ := trivial
  downward_pair _ _ _ _ _ _ _ _ := trivial
  downward_pcc _ _ _ _ _ _ := trivial
  rX_full r := fun s c s' hram hrun => by
    rw [stateEq_rX_full r s c s' hrun]; exact ⟨hram, trivial⟩
  wX_full r {_} _ := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact writeReg_preserves_ramGlobalOn SharedPAddr htag _ _
  readPCC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  readNextPCC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  readDDC := fun s _ s' hram hrun => by
    obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  writePC pc := writeReg_preserves_ramGlobalOn SharedPAddr htag Register.PC pc
  writeNextPC pc := writeReg_preserves_ramGlobalOn SharedPAddr htag Register.nextPC pc
  writePCC {c} _ _ := writeReg_preserves_ramGlobalOn SharedPAddr htag Register.PCC c
  writeNextPCC {c} _ := writeReg_preserves_ramGlobalOn SharedPAddr htag Register.nextPCC c

private theorem mem_read_cap_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (typ : AccessType ext_access_type)
    (paddr : physaddr) (pbmt : PBMT) (aq rl res : Bool) :
    PreservesInv (RamGlobalOn SharedPAddr) (mem_read_cap typ paddr pbmt aq rl res) := by
  have hpred := mem_read_cap_pred (R := RamGlobalOn SharedPAddr) (P := fun _ => True)
    (fun _ _ => trivial) htag typ paddr pbmt aq rl res
  intro s r s' hram hrun
  exact ⟨(hpred s r s' ⟨hram, fun _ _ _ _ _ _ => trivial⟩ hrun).1.1, trivial⟩

private theorem load_reservation_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (hplat : PlatformExterns) (addr : BitVec 64) :
    PreservesInv (RamGlobalOn SharedPAddr) (load_reservation addr) :=
  (hplat.load_reservation_capState addr).toNonCapRel.toPreservesRamGlobalOn SharedPAddr

private theorem cancel_reservation_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (hplat : PlatformExterns) :
    PreservesInv (RamGlobalOn SharedPAddr) (cancel_reservation ()) :=
  (hplat.cancel_reservation_capState).toNonCapRel.toPreservesRamGlobalOn SharedPAddr

private theorem translateAddr_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (vaddr : virtaddr) (typ : AccessType ext_access_type) :
    PreservesInv (RamGlobalOn SharedPAddr) (translateAddr vaddr typ) :=
  (by noncap_auto : NonCapRel (translateAddr vaddr typ)).toPreservesRamGlobalOn SharedPAddr

private theorem execute_LoadCapImm_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns) (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute_LoadCapImm rd rs1 imm) := by
  let U := UnprivCapInv.ramGlobalOn SharedPAddr htag
  unfold execute_LoadCapImm
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun p _ => ?_
  rcases p with ⟨auth_val, vaddr⟩
  refine PreservesInv.bind (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read).toPreservesInvAny fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (PureSail.bind (pureSail_canC auth_val) fun b _ => by
      cases b <;> exact PureSail.pure (Q := fun _ => True) trivial).toPreservesInvAny fun _ _ => ?_
    refine PreservesInv.bind (PreservesInv.pure (Q := fun _ => True) trivial) fun _ _ => ?_
    refine PreservesInv.bind (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok t =>
      refine PreservesInv.bind (mem_read_cap_preserves_ramGlobalOn SharedPAddr htag _ t.1 t.2.1 false false false) fun mr _ => ?_
      dsimp only
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind (PureSail.orM (PureSail.pure trivial)
            (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial)).toPreservesInvAny fun _ _ => ?_
          refine PreservesInv.bind (pureSail_legalizeLoadedPermissions _ auth_val).toPreservesInvAny fun _ _ => ?_
          refine PreservesInv.bind (U.wY_bits rd trivial) fun _ _ => ?_
          exact PreservesInv.pure trivial

private theorem execute_C_LYSP_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns) (rd : regidx) (uimm : BitVec 10) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute_C_LYSP rd uimm) := by
  unfold execute_C_LYSP
  exact execute_LoadCapImm_ramGlobalOn SharedPAddr htag hplat rd _ _

private theorem execute_C_LY_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns) (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute_C_LY rdc rsc1 uimm) := by
  unfold execute_C_LY
  exact execute_LoadCapImm_ramGlobalOn SharedPAddr htag hplat _ _ _

private theorem execute_LoadResCap_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns) (rd rs1 : regidx) (aq rl : Bool) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute_LoadResCap rd rs1 aq rl) := by
  let U := UnprivCapInv.ramGlobalOn SharedPAddr htag
  unfold execute_LoadResCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun p _ => ?_
  rcases p with ⟨auth_val, vaddr⟩
  refine PreservesInv.bind (pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read).toPreservesInvAny fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (PureSail.bind (pureSail_canC auth_val) fun b _ => by
      cases b <;> exact PureSail.pure (Q := fun _ => True) trivial).toPreservesInvAny fun _ _ => ?_
    refine PreservesInv.bind (PreservesInv.pure (Q := fun _ => True) trivial) fun _ _ => ?_
    refine PreservesInv.bind (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr _) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok t =>
      refine PreservesInv.bind (mem_read_cap_preserves_ramGlobalOn SharedPAddr htag _ t.1 t.2.1 aq (aq && rl) true) fun mr _ => ?_
      dsimp only
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind (load_reservation_preserves_ramGlobalOn SharedPAddr hplat _) fun _ _ => ?_
          refine PreservesInv.bind (PureSail.orM (PureSail.pure trivial)
            (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial)).toPreservesInvAny fun _ _ => ?_
          refine PreservesInv.bind (pureSail_legalizeLoadedPermissions _ auth_val).toPreservesInvAny fun _ _ => ?_
          refine PreservesInv.bind (U.wY_bits rd trivial) fun _ _ => ?_
          exact PreservesInv.pure trivial

/-- Core SL-check helper: if `(canSL auth_val).run default = .ok false default`, then any
    capability returned by `legalizeStoredPermissions c auth_val` with `tag = true` MUST
    be global (`g = 1#1`). -/
private theorem legalized_stored_global_of_no_SL (c auth_val res : Capability) (s s' : State)
    (hnoSL : (canSL auth_val).run default = .ok false default)
    (hrun : (legalizeStoredPermissions c auth_val).run s = .ok res s')
    (htag : res.tag = true) :
    res.g = 1#1 := by
  have hcanSL : (canSL auth_val).run s = .ok false s :=
    (pureSail_canSL auth_val).transfer hnoSL s
  unfold legalizeStoredPermissions legalizeSL clearTagIf at hrun
  rw [esm_bind_ok hcanSL] at hrun
  obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
  subst hres
  have h01 : c.g = 0#1 ∨ c.g = 1#1 := by bv_decide
  rcases h01 with hg | hg
  · simp [hg, zeros, Functions.not] at htag
  · exact hg

private theorem execute_StoreCapImm_local_non_leakage
    (Auth : AuthoritySet) (s0 : State)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation SharedVAddr SharedPAddr)
    (rs2 rs1 : regidx) (imm : BitVec 12)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullUnprivInv Auth s0 s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute_StoreCapImm rs2 rs1 imm).run s = .ok res s') :
    RamGlobalOn SharedPAddr s' := by
  let U := UnprivCapInv.fullUnpriv Auth s0 htag
  unfold execute_StoreCapImm at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have ⟨_, hauth_in⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hinv h1
  have hram1 := ((UnprivCapInv.ramGlobalOn SharedPAddr htag).get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hram h1).1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ =>
    rw [← (pure_ok_iff.mp hrun).2]; exact hram1
  | none =>
    have hauth_ok : CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_Write := (hspec2.2.1 rfl).1
    sail_step hrun => rs2_cap, s3, h3
    rw [stateEq_rY_bits rs2 s1 rs2_cap s3 h3] at hrun
    sail_step hrun => b_canC, s4, h4
    have hs4 : s4 = s1 := (pureSail_canC auth_val).stateEq h4
    rw [hs4] at hrun
    sail_step hrun => c1, s4b, h4b
    rw [← (pure_ok_iff.mp h4b).2] at hrun
    sail_step hrun => c2, s5, h5
    have hs5 := (pureSail_legalizeStoredPermissions c1 auth_val).stateEq h5
    rw [hs5] at hrun
    sail_step hrun => tr, s6, h6
    have hram6 := (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr _ s1 tr s6 hram1 h6).1
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram6
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      dsimp only at hrun
      cases h_ea : mem_write_ea_cap pa (false && false) false false with
      | Err _ => simp only [h_ea] at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram6
      | Ok _ =>
        simp only [h_ea] at hrun
        sail_step hrun => wr, s7, h7
        have hglobal : SharedPAddr (bits_of_physaddr pa) → c2.tag = true → c2.g = 1#1 := by
          intro hsh htag_c2
          have hva_sh : SharedVAddr (bits_of_virtaddr vaddr) := htrans vaddr _ s1 s6 pa pbmt ext_ptw h6 hsh
          have hnoSL_auth := hnoSL auth_val (bits_of_virtaddr vaddr) hauth_in.1 hva_sh (Or.inl hauth_ok)
          exact legalized_stored_global_of_no_SL c1 auth_val c2 s1 s5 hnoSL_auth h5 htag_c2
        have hram7 := (mem_write_cap_preserves_ramGlobalOn SharedPAddr htag hplat pa pbmt c2 (false && false) false false hglobal s6 wr s7 hram6 h7).1
        cases wr with
        | Ok b =>
          cases b with
          | true => rw [← (pure_ok_iff.mp hrun).2]; exact hram7
          | false => exact False.elim (internal_error_not_ok hrun)
        | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram7

private theorem execute_StoreCondCap_local_non_leakage
    (Auth : AuthoritySet) (s0 : State)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation SharedVAddr SharedPAddr)
    (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullUnprivInv Auth s0 s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute_StoreCondCap rd rs2 rs1 aq rl).run s = .ok res s') :
    RamGlobalOn SharedPAddr s' := by
  let U := UnprivCapInv.fullUnpriv Auth s0 htag
  let UR := UnprivCapInv.ramGlobalOn SharedPAddr htag
  unfold execute_StoreCondCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have ⟨_, hauth_in⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hinv h1
  have hram1 := (UR.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hram h1).1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram1
  | none =>
    have hauth_ok : CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_Write := (hspec2.2.1 rfl).1
    sail_step hrun => rs2_cap, s3, h3
    rw [stateEq_rY_bits rs2 s1 rs2_cap s3 h3] at hrun
    sail_step hrun => b_canC, s4, h4
    have hs4 : s4 = s1 := (pureSail_canC auth_val).stateEq h4
    rw [hs4] at hrun
    sail_step hrun => c1, s4b, h4b
    rw [← (pure_ok_iff.mp h4b).2] at hrun
    sail_step hrun => c2, s5, h5
    have hs5 := (pureSail_legalizeStoredPermissions c1 auth_val).stateEq h5
    rw [hs5] at hrun
    sail_step hrun => tr, s6, h6
    have hram6 := (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr _ s1 tr s6 hram1 h6).1
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram6
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      dsimp only at hrun
      split at hrun
      · sail_step hrun => _, s7, h7
        have hram7 := (UR.wX_bits rd _ s6 _ s7 hram6 h7).1
        sail_step hrun => _, s8, h8
        have hram8 := (cancel_reservation_preserves_ramGlobalOn SharedPAddr hplat s7 _ s8 hram7 h8).1
        rw [← (pure_ok_iff.mp hrun).2]; exact hram8
      · cases h_ea : mem_write_ea_cap pa (aq && rl) rl true with
        | Err _ => simp only [h_ea] at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram6
        | Ok _ =>
          simp only [h_ea] at hrun
          sail_step hrun => wr, s7, h7
          have hglobal : SharedPAddr (bits_of_physaddr pa) → c2.tag = true → c2.g = 1#1 := by
            intro hsh htag_c2
            have hva_sh : SharedVAddr (bits_of_virtaddr vaddr) := htrans vaddr _ s1 s6 pa pbmt ext_ptw h6 hsh
            have hnoSL_auth := hnoSL auth_val (bits_of_virtaddr vaddr) hauth_in.1 hva_sh (Or.inl hauth_ok)
            exact legalized_stored_global_of_no_SL c1 auth_val c2 s1 s5 hnoSL_auth h5 htag_c2
          have hram7 := (mem_write_cap_preserves_ramGlobalOn SharedPAddr htag hplat pa pbmt c2 (aq && rl) rl true hglobal s6 wr s7 hram6 h7).1
          cases wr with
          | Ok b =>
            cases b <;> (
              sail_step hrun => _, s8, h8
              have hram8 := (UR.wX_bits rd _ s7 _ s8 hram7 h8).1
              sail_step hrun => _, s9, h9
              have hram9 := (cancel_reservation_preserves_ramGlobalOn SharedPAddr hplat s8 _ s9 hram8 h9).1
              rw [← (pure_ok_iff.mp hrun).2]; exact hram9)
          | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram7

private theorem execute_AMOSwapCap_local_non_leakage
    (Auth : AuthoritySet) (s0 : State)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation SharedVAddr SharedPAddr)
    (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (res : ExecutionResult) (s' : State)
    (hinv : FullUnprivInv Auth s0 s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = .ok res s') :
    RamGlobalOn SharedPAddr s' := by
  let U := UnprivCapInv.fullUnpriv Auth s0 htag
  let UR := UnprivCapInv.ramGlobalOn SharedPAddr htag
  unfold execute_AMOSwapCap at hrun
  sail_step hrun => p, s1, h1
  rcases p with ⟨auth_val, vaddr⟩
  have ⟨_, hauth_in⟩ := U.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hinv h1
  have hram1 := (UR.get_cheri_mode_cap_addr rs1 _ s (auth_val, vaddr) s1 hram h1).1
  sail_step hrun => err, s2, h2
  have hspec2 := pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite s1 err s2 h2
  rw [hspec2.1] at hrun
  cases err with
  | some _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram1
  | none =>
    have hauth_ok : CapMemAuthorised auth_val (bits_of_virtaddr vaddr) Cap_ReadWrite := (hspec2.2.1 rfl).1
    sail_step hrun => rs2_cap, s3, h3
    rw [stateEq_rY_bits rs2 s1 rs2_cap s3 h3] at hrun
    sail_step hrun => b_canC, s4, h4
    have hs4 : s4 = s1 := (pureSail_canC auth_val).stateEq h4
    rw [hs4] at hrun
    sail_step hrun => c1, s4b, h4b
    rw [← (pure_ok_iff.mp h4b).2] at hrun
    sail_step hrun => c2, s5, h5
    have hs5 := (pureSail_legalizeStoredPermissions c1 auth_val).stateEq h5
    rw [hs5] at hrun
    sail_step hrun => typ, s5b, h5b
    have hs5b : s5b = s1 :=
      (PureSail.bind (pureSail_canC auth_val) fun b _ => by
        cases b <;> exact PureSail.pure (Q := fun _ => True) trivial).stateEq h5b
    rw [hs5b] at hrun
    sail_step hrun => acc, s5c, h5c
    rw [← (pure_ok_iff.mp h5c).2] at hrun
    sail_step hrun => tr, s6, h6
    have hram6 := (translateAddr_preserves_ramGlobalOn SharedPAddr htag hplat vaddr acc s1 tr s6 hram1 h6).1
    cases tr with
    | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hram6
    | Ok t =>
      rcases t with ⟨pa, pbmt, ext_ptw⟩
      dsimp only at hrun
      cases h_ea : mem_write_ea_cap pa (aq && rl) rl false with
      | Err _ => simp only [h_ea] at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram6
      | Ok _ =>
        simp only [h_ea] at hrun
        sail_step hrun => mr, s7, h7
        have hram7 := (mem_read_cap_preserves_ramGlobalOn SharedPAddr htag acc pa pbmt aq (aq && rl) false s6 mr s7 hram6 h7).1
        cases mr with
        | Err _ => dsimp only at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram7
        | Ok v =>
          dsimp only at hrun
          split at hrun
          · rw [← (pure_ok_iff.mp hrun).2]; exact hram7
          · sail_step hrun => wr, s8, h8
            have hglobal : SharedPAddr (bits_of_physaddr pa) → c2.tag = true → c2.g = 1#1 := by
              intro hsh htag_c2
              have hva_sh : SharedVAddr (bits_of_virtaddr vaddr) := htrans vaddr acc s1 s6 pa pbmt ext_ptw h6 hsh
              have hnoSL_auth := hnoSL auth_val (bits_of_virtaddr vaddr) hauth_in.1 hva_sh (Or.inr hauth_ok)
              exact legalized_stored_global_of_no_SL c1 auth_val c2 s1 s5 hnoSL_auth h5 htag_c2
            have hram8 := (mem_write_cap_preserves_ramGlobalOn SharedPAddr htag hplat pa pbmt c2 (aq && rl) rl false hglobal s7 wr s8 hram7 h8).1
            cases wr with
            | Err _ => dsimp only at hrun; rw [← (pure_ok_iff.mp hrun).2]; exact hram8
            | Ok _ =>
              dsimp only at hrun
              sail_step hrun => ct, s9, h9
              have hs9 : s9 = s8 :=
                (PureSail.orM (PureSail.pure trivial)
                  (PureSail.bind (pureSail_canC auth_val) fun _ _ => PureSail.pure trivial)).stateEq h9
              rw [hs9] at hrun
              sail_step hrun => cl, s10, h10
              rw [(pureSail_legalizeLoadedPermissions _ auth_val).stateEq h10] at hrun
              sail_step hrun => _, s11, h11
              have hram11 := (UR.wY_bits rd trivial s8 _ s11 hram8 h11).1
              rw [← (pure_ok_iff.mp hrun).2]; exact hram11

/-! ### 4. O(1) Dispatcher for All 373 Non-Store, Non-Privileged Instructions -/

section RamGlobalDispatch

open Lean Meta Elab Tactic

private def cheriRegOnlyTable : Std.HashMap Name (Name × Nat) :=
  Std.HashMap.ofList [
    (``LeanRV64D.Functions.execute_YHIW, (``execute_YHIW_inv, 0)),
    (``LeanRV64D.Functions.execute_YMV, (``execute_YMV_inv, 0)),
    (``LeanRV64D.Functions.execute_C_YMV, (``execute_C_YMV_inv, 0)),
    (``LeanRV64D.Functions.execute_YADDRW, (``execute_YADDRW_inv, 0)),
    (``LeanRV64D.Functions.execute_YADDI, (``execute_YADDI_inv, 0)),
    (``LeanRV64D.Functions.execute_C_ADDI4SPN_capmode, (``execute_C_ADDI4SPN_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_C_ADDI16SP_capmode, (``execute_C_ADDI16SP_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_YADD, (``execute_YADD_inv, 0)),
    (``LeanRV64D.Functions.execute_ZBA_Y_RTYPE, (``execute_ZBA_Y_RTYPE_inv, 0)),
    (``LeanRV64D.Functions.execute_ZBA_Y_RTYPEUW, (``execute_ZBA_Y_RTYPEUW_inv, 0)),
    (``LeanRV64D.Functions.execute_YSEALE, (``execute_YSEALE_inv, 0)),
    (``LeanRV64D.Functions.execute_YBLD, (``execute_YBLD_inv, 0)),
    (``LeanRV64D.Functions.execute_YUNSEALS, (``execute_YUNSEALS_inv, 0)),
    (``LeanRV64D.Functions.execute_YMODEW, (``execute_YMODEW_inv, 0)),
    (``LeanRV64D.Functions.execute_YMODESW, (``execute_YMODESW_inv, 0)),
    (``LeanRV64D.Functions.execute_YPERMC, (``execute_YPERMC_inv, 0)),
    (``LeanRV64D.Functions.execute_YBNDSWI, (``execute_YBNDSWI_inv, 2)),
    (``LeanRV64D.Functions.execute_YBNDSW, (``execute_YBNDSW_inv, 2)),
    (``LeanRV64D.Functions.execute_YBNDSRW, (``execute_YBNDSRW_inv, 2)),
    (``LeanRV64D.Functions.execute_AUIPC_capmode, (``execute_AUIPC_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_JAL_capmode, (``execute_JAL_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_C_JAL_capmode, (``execute_C_JAL_capmode_inv, 0)),
    (``LeanRV64D.Functions.execute_JALR_capmode, (``execute_JALR_capmode_inv, 3)),
    (``LeanRV64D.Functions.execute_C_JR_capmode, (``execute_C_JR_capmode_inv, 3)),
    (``LeanRV64D.Functions.execute_C_JALR_capmode, (``execute_C_JALR_capmode_inv, 3)),
    (``LeanRV64D.Functions.execute_LoadCapImm, (``execute_LoadCapImm_ramGlobalOn, 4)),
    (``LeanRV64D.Functions.execute_LoadResCap, (``execute_LoadResCap_ramGlobalOn, 4)),
    (``LeanRV64D.Functions.execute_C_LYSP, (``execute_C_LYSP_ramGlobalOn, 4)),
    (``LeanRV64D.Functions.execute_C_LY, (``execute_C_LY_ramGlobalOn, 4))
  ]

private theorem ramGlobalOn_bounds_closed (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract) :
    BoundsNarrowingClosed (UnprivCapInv.ramGlobalOn SharedPAddr htag) :=
  fun _ _ _ _ _ _ _ _ _ _ _ => trivial

private theorem ramGlobalOn_unseal_closed (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract) :
    ∀ c, (UnprivCapInv.ramGlobalOn SharedPAddr htag).cap c →
      (UnprivCapInv.ramGlobalOn SharedPAddr htag).cap (unsealCap c) :=
  fun _ _ => trivial

elab "dispatch_ram_global_o1 " uTerm:term ", " shTerm:term : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let tFn := target.getAppFn
    let tArgs := target.getAppArgs
    if !tFn.isConstOf ``PreservesInv || tArgs.size < 4 then return
    let invExpr := tArgs[0]!.consumeMData
    let retTy := tArgs[1]!
    let mExpr := tArgs[2]!.consumeMData
    let postExpr := tArgs[3]!
    let mFn := mExpr.getAppFn
    let mArgs := mExpr.getAppArgs
    if mFn.isConstOf ``Pure.pure || mFn.isConstOf ``EStateM.pure then
      let valExpr := mArgs[mArgs.size - 1]!
      let prf ← mkAppOptM ``PreservesInv.pure #[some invExpr, some retTy, some valExpr, some postExpr, some (mkConst ``True.intro)]
      goal.assign prf
      return
    let env ← getEnv
    let some c := mFn.constName? | return
    if let some thmName := (NonCapAuto.nonCapExt.getState env)[c]? then
      let (htag, hplat) ← NonCapAuto.findContextHypotheses
      let ncPrf ← mkAppM thmName (#[htag, hplat] ++ mArgs)
      let shExpr ← Term.elabTerm shTerm none
      let prf ← mkAppM ``NonCapRel.toPreservesRamGlobalOn #[shExpr, ncPrf]
      goal.assign prf
      return
    if let some (thmName, kind) := cheriRegOnlyTable[c]? then
      let uExpr ← Term.elabTerm uTerm none
      let (htag, hplat) ← NonCapAuto.findContextHypotheses
      let shExpr ← Term.elabTerm shTerm none
      let leadArgs ← match kind with
        | 0 => pure #[uExpr]
        | 2 => pure #[uExpr, ← mkAppM ``ramGlobalOn_bounds_closed #[shExpr, htag]]
        | 4 => pure #[shExpr, htag, hplat]
        | _ => pure #[uExpr, ← mkAppM ``ramGlobalOn_unseal_closed #[shExpr, htag]]
      let prf ← mkAppM thmName (leadArgs ++ mArgs)
      goal.assign prf
      return

end RamGlobalDispatch

/-- Capability-store instruction predicate (the 5 instructions that call `mem_write_cap`). -/
def isCapStoreInstr : instruction → Bool
  | .Make_instruction_S (.StoreCapImm _) => true
  | .Make_instruction_S (.StoreCondCap _) => true
  | .Make_instruction_A (.AMOSwapCap _) => true
  | .Make_instruction_C (.C_SYSP _) => true
  | .Make_instruction_C (.C_SY _) => true
  | _ => false

/-- Privileged instruction predicate (`MRET`, `SRET`, `CSRReg`, `CSRImm`). -/
private def isPrivInstrLocal : instruction → Bool
  | .Make_instruction_M (.MRET _) => true
  | .Make_instruction_S (.SRET _) => true
  | .Make_instruction_C (.CSRReg _) => true
  | .Make_instruction_C (.CSRImm _) => true
  | _ => false

set_option maxHeartbeats 2000000 in
/-- All 377 non-privileged, non-capability-store instructions unconditionally preserve
    `RamGlobalOn SharedPAddr`. -/
theorem execute_all_non_capstore_ramGlobalOn
    (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction)
    (hnp : isPrivInstrLocal instr = false)
    (hncs : isCapStoreInstr instr = false) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute instr) := by
  cases instr <;> (rename_i sub; cases sub)
  all_goals dsimp only [LeanRV64D.Functions.execute]
  all_goals dispatch_ram_global_o1 (UnprivCapInv.ramGlobalOn SharedPAddr htag), SharedPAddr
  all_goals first
    | exact Bool.noConfusion hnp
    | exact Bool.noConfusion hncs

/-! ### 5. Privileged Instructions (`MRET`, `SRET`, `CSRReg`, `CSRImm`) Preserve `RamGlobalOn` -/

private def allCapInv_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) : AllCapInv where
  inv := RamGlobalOn SharedPAddr
  cap := fun _ => True
  untagged _ _ := trivial
  readY r := by
    cases r <;> exact fun s _ s' hram hrun => by
      obtain ⟨_, rfl⟩ := readReg_ok_elim hrun; exact ⟨hram, trivial⟩
  writeY r _ _ := by
    cases r <;> exact writeReg_preserves_ramGlobalOn SharedPAddr htag _ _
  downward _ _ _ _ _ := trivial

private theorem read_ylen_csr_ramGlobalOn (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract)
    (csr : BitVec 12) (w : Capability) :
    PreservesInv (RamGlobalOn SharedPAddr) (read_ylen_csr csr w) := by
  unfold read_ylen_csr
  let A := allCapInv_ramGlobalOn SharedPAddr htag
  split
  · exact A.readY .mtvec_y
  · exact A.readY .mscratch_y
  · exact get_epc_y_inv A .mepc_y
  · exact A.readY .stvec_y
  · exact A.readY .sscratch_y
  · exact get_epc_y_inv A .sepc_y
  · exact A.readY .ddc
  · exact A.readY .mtidc
  · exact A.readY .stidc
  · exact A.readY .utidc
  · exact preservesInv_internal_error _ _ _ _

private theorem handle_csr_op_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PreservesInv (RamGlobalOn SharedPAddr) (handle_csr_op csr rs1 rd is_imm op isW isR) := by
  unfold handle_csr_op
  cases hyl : is_ylen_csr csr with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (noncap_default_handle_csr_op_non_ylen htag hplat csr hyl rs1 rd is_imm op isW isR).toPreservesRamGlobalOn SharedPAddr
  | true =>
    simp only [↓reduceIte]
    let U := UnprivCapInv.ramGlobalOn SharedPAddr htag
    let A := allCapInv_ramGlobalOn SharedPAddr htag
    refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
    refine PreservesInv.bind (P := fun _ => True) (PreservesInv.pure trivial) fun yw _ => ?_
    cases is_imm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (refine PreservesInv.bind (P := fun _ => True) ?_ fun wv _ => ?_;
       · first
         | exact PreservesInv.pure trivial
         | (cases yw
            · exact PreservesInv.bind (stateEq_rX_bits rs1).toPreservesInv fun _ _ => PreservesInv.pure trivial
            · exact (stateEq_rY_bits rs1).toPreservesInv)
       · cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
           (refine PreservesInv.bind (P := fun _ => True) ?_ fun cv _ => ?_;
            · first
              | exact PreservesInv.pure trivial
              | exact read_ylen_csr_ramGlobalOn SharedPAddr htag csr wv
            · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
              · cases isW
                · exact PreservesInv.pure trivial
                · cases yw
                  · exact write_ylen_csr_with_xlen_inv A csr _
                  · exact write_ylen_csr_inv A csr wv trivial
              · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
                refine PreservesInv.bind stateEq_effective_cheri_mode.toPreservesInv fun _ _ => ?_
                split
                · exact U.wY_bits rd trivial
                · exact (NonCapRel.wX_bits htag rd cv.address).toPreservesRamGlobalOn SharedPAddr))

private theorem doCSR_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (rs1 rd : regidx) (op : csrop) (isW isImm : Bool) :
    PreservesInv (RamGlobalOn SharedPAddr) (doCSR csr rs1 rd op isW isImm) := by
  unfold doCSR
  refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
  refine PreservesInv.bind ((noncap_check_CSR htag hplat csr p isW).toPreservesRamGlobalOn SharedPAddr) fun ok _ => ?_
  split
  · exact PreservesInv.pure trivial
  · exact handle_csr_op_ramGlobalOn SharedPAddr htag hplat csr rs1 rd isImm op isW _

private theorem exception_handler_xret_ramGlobalOn (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (cur_priv : Privilege) (ctl : ctl_result)
    (hctl : ctl = .CTL_MRET () ∨ ctl = .CTL_SRET ()) (pc : BitVec 64) :
    PreservesInv (RamGlobalOn SharedPAddr) (exception_handler cur_priv ctl pc) := by
  let U := UnprivCapInv.ramGlobalOn SharedPAddr htag
  rcases hctl with rfl | rfl <;> (
    unfold exception_handler get_config_print_platform; dsimp only
    repeat (first
      | exact prepare_xret_target_wf_inv (allCapInv_ramGlobalOn SharedPAddr htag) (fun _ _ => trivial) _
      | (refine PreservesInv.bind (U.set_next_pcc trivial) fun _ _ => PreservesInv.pure trivial)
      | (refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ?_
         · exact (by noncap_auto : NonCapRel _).toPreservesRamGlobalOn SharedPAddr)))

private theorem priv_instr_preserves_ramGlobalOn
    (SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (instr : instruction) (hpriv : isPrivInstrLocal instr = true) :
    PreservesInv (RamGlobalOn SharedPAddr) (execute instr) := by
  cases instr with
  | Make_instruction_M sub =>
    cases sub with
    | MRET arg =>
      unfold execute execute_MRET
      refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
      have hcond : NonCapRel (pure (p != Privilege.Machine) <||>
          (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
        unfold ext_check_system_priv pcc_access_system_regs
        noncap_auto
      refine PreservesInv.bind (hcond.toPreservesRamGlobalOn SharedPAddr) fun c _ => ?_
      split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p2 _ => ?_
        refine PreservesInv.bind ((NonCapRel.readReg Register.PC).toPreservesRamGlobalOn SharedPAddr) fun pc _ => ?_
        refine PreservesInv.bind (exception_handler_xret_ramGlobalOn SharedPAddr htag hplat p2 (.CTL_MRET ()) (.inl rfl) pc) fun npc _ => ?_
        refine PreservesInv.bind ((NonCapRel.set_next_pc htag npc).toPreservesRamGlobalOn SharedPAddr) fun _ _ => ?_
        exact PreservesInv.pure trivial
    | _ => simp [isPrivInstrLocal] at hpriv
  | Make_instruction_S sub =>
    cases sub with
    | SRET arg =>
      unfold execute execute_SRET
      have hcond : NonCapRel ((do
          match ← cur_privilege () with
          | Privilege.User => pure true
          | Privilege.Supervisor =>
            pure (Functions.not (← currentlyEnabled extension.Ext_S)) <||>
            (do pure (_get_Mstatus_TSR (← readReg Register.mstatus) == 1#1))
          | Privilege.Machine => pure (Functions.not (← currentlyEnabled extension.Ext_S))) <||>
          (do let a ← ext_check_system_priv (); pure (Functions.not a))) := by
        unfold ext_check_system_priv pcc_access_system_regs
        noncap_auto
      refine PreservesInv.bind (hcond.toPreservesRamGlobalOn SharedPAddr) fun c _ => ?_
      dsimp only
      split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun p _ => ?_
        refine PreservesInv.bind ((NonCapRel.readReg Register.PC).toPreservesRamGlobalOn SharedPAddr) fun pc _ => ?_
        refine PreservesInv.bind (exception_handler_xret_ramGlobalOn SharedPAddr htag hplat p (.CTL_SRET ()) (.inr rfl) pc) fun npc _ => ?_
        refine PreservesInv.bind ((NonCapRel.set_next_pc htag npc).toPreservesRamGlobalOn SharedPAddr) fun _ _ => ?_
        exact PreservesInv.pure trivial
    | _ => simp [isPrivInstrLocal] at hpriv
  | Make_instruction_C sub =>
    cases sub with
    | CSRReg arg =>
      exact doCSR_preserves_ramGlobalOn SharedPAddr htag hplat arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 _ false
    | CSRImm arg =>
      exact doCSR_preserves_ramGlobalOn SharedPAddr htag hplat arg.1 (.Regidx arg.2.1) arg.2.2.1 arg.2.2.2 _ true
    | _ => simp [isPrivInstrLocal] at hpriv
  | _ => simp [isPrivInstrLocal] at hpriv

/-! ### 6. Headline Full-ISA & Trace Local-Capability Non-Leakage Theorems -/

/-- `tick_pc ()` preserves `RamGlobalOn SharedPAddr` (never writes RAM). -/
theorem tick_pc_preserves_ramGlobalOn (SharedPAddr : BitVec 64 → Prop) (htag : TagRamContract) :
    PreservesInv (RamGlobalOn SharedPAddr) (tick_pc ()) :=
  (UnprivCapInv.ramGlobalOn SharedPAddr htag).tick_pc

/-- Single-step `RamGlobalOn SharedPAddr` preservation for ALL 386 instructions
    with ZERO `hsentry`, `AuthHasNoASR`, or `TidcReadableBounded` assumptions
    (only requires `FullUnprivInv Auth s0 s` to bound cap-store authorizing caps). -/
theorem execute_all_preserves_ramGlobalOn
    (Auth : AuthoritySet) (s0 : State)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation SharedVAddr SharedPAddr)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute instr).run s = .ok res s') :
    RamGlobalOn SharedPAddr s' := by
  cases hpriv : isPrivInstrLocal instr with
  | true =>
    exact (priv_instr_preserves_ramGlobalOn SharedPAddr htag hplat instr hpriv s res s' hram hrun).1
  | false =>
    cases hcs : isCapStoreInstr instr with
    | false =>
      exact (execute_all_non_capstore_ramGlobalOn SharedPAddr htag hplat instr hpriv hcs s res s' hram hrun).1
    | true =>
      cases instr with
      | Make_instruction_S sub =>
        cases sub with
        | StoreCapImm arg =>
          exact execute_StoreCapImm_local_non_leakage Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans arg.1 arg.2.1 arg.2.2 s res s' hfull hram hrun
        | StoreCondCap arg =>
          rcases arg with ⟨rd, rs2, rs1, aq, rl⟩
          exact execute_StoreCondCap_local_non_leakage Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans rd rs2 rs1 aq rl s res s' hfull hram hrun
        | _ => simp [isCapStoreInstr] at hcs
      | Make_instruction_A sub =>
        cases sub with
        | AMOSwapCap arg =>
          rcases arg with ⟨rd, rs2, rs1, aq, rl⟩
          exact execute_AMOSwapCap_local_non_leakage Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans rd rs2 rs1 aq rl s res s' hfull hram hrun
        | _ => simp [isCapStoreInstr] at hcs
      | Make_instruction_C sub =>
        cases sub with
        | C_SYSP arg =>
          unfold execute execute_C_SYSP at hrun
          exact execute_StoreCapImm_local_non_leakage Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans arg.1 _ _ s res s' hfull hram hrun
        | C_SY arg =>
          unfold execute execute_C_SY at hrun
          exact execute_StoreCapImm_local_non_leakage Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans _ _ _ s res s' hfull hram hrun
        | _ => simp [isCapStoreInstr] at hcs
      | _ => simp [isCapStoreInstr] at hcs

/-- **Full-ISA Single-Step Local-Capability Non-Leakage (ALL 386 Instructions)**:
    Starting from a compartment state satisfying `FullUnprivInv Auth s0 s` and
    `RamGlobalOn SharedPAddr s` (every tagged slot in `SharedPAddr` is global) with
    `AuthHasNoASR Auth`, `AuthHasNoSLOn Auth SharedVAddr`, and `SharedAddrTranslation`,
    EVERY instruction `instr : LeanRV64D.instruction` preserves BOTH `FullUnprivInv Auth s0`
    and `RamGlobalOn SharedPAddr` — no local capability (`g = 0#1`) can ever be stored
    with its tag set into `SharedPAddr`. -/
theorem execute_all_local_cap_non_leakage
    (Auth : AuthoritySet) (s0 : State)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (htidc : TidcReadableBounded Auth s0)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation SharedVAddr SharedPAddr)
    (instr : instruction) (s : State) (res : ExecutionResult) (s' : State)
    (hfull : FullUnprivInv Auth s0 s) (hpcc_tag : PccTagged s)
    (hram : RamGlobalOn SharedPAddr s)
    (hrun : (execute instr).run s = .ok res s') :
    FullUnprivInv Auth s0 s' ∧ RamGlobalOn SharedPAddr s' :=
  ⟨execute_all_monotonicity Auth s0 htag hplat hno_asr hsentry htidc instr s res s' hfull hpcc_tag hrun,
   execute_all_preserves_ramGlobalOn Auth s0 SharedVAddr SharedPAddr htag hplat hnoSL htrans instr s res s' hfull hram hrun⟩

/-- **Multi-Step Trace Local-Capability Non-Leakage (ALL 386 Instructions)**:
    Across an arbitrary finite trace `execInstrTrace trace` of instructions, starting from
    `FullUnprivInv Auth s0 s ∧ RamGlobalOn SharedPAddr s`, no local capability (`g = 0#1`)
    can ever be leaked (stored with `tag = true`) into `SharedPAddr`. -/
theorem execInstrTrace_local_cap_non_leakage
    (Auth : AuthoritySet) (s0 : State)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (htidc : TidcReadableBounded Auth s0)
    (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
    (htrans : SharedAddrTranslation SharedVAddr SharedPAddr)
    (trace : List instruction) :
    PreservesInv (fun s => FullUnprivInv Auth s0 s ∧ RamGlobalOn SharedPAddr s)
      (execInstrTrace trace) := by
  induction trace with
  | nil => exact PreservesInv.pure trivial
  | cons instr rest ih =>
    unfold execInstrTrace
    refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => ih
    intro s _ s' ⟨hfull, hram⟩ hstep
    unfold execInstrStep at hstep
    sail_step hstep => pcc, s1, h1
    obtain ⟨hpcc_get, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hstep
    split at hstep
    · rename_i htag_pcc
      have hpcc_tag : PccTagged s := fun c hc => by rw [hpcc_get] at hc; cases hc; exact htag_pcc
      sail_step hstep => r, s2, h2
      have ⟨hfull2, hram2⟩ :=
        execute_all_local_cap_non_leakage Auth s0 SharedVAddr SharedPAddr htag hplat
          hno_asr hsentry htidc hnoSL htrans instr s r s2 hfull hpcc_tag hram h2
      have hfull' := (UnprivCapInv.fullUnpriv Auth s0 htag).tick_pc s2 () s' hfull2 hstep |>.1
      have hram' := (UnprivCapInv.ramGlobalOn SharedPAddr htag).tick_pc s2 () s' hram2 hstep |>.1
      exact ⟨⟨hfull', hram'⟩, trivial⟩
    · rw [← (pure_ok_iff.mp hstep).2]
      exact ⟨⟨hfull, hram⟩, trivial⟩

/-- **Unconditional Global Corollary (`AuthHasNoSL Auth`)**:
    When a compartment holds NO `SL`-capable capability (`AuthHasNoSL Auth`), no local
    capability (`g = 0#1`) can ever be stored with its tag set ANYWHERE in RAM across
    an arbitrary trace of all 386 instructions (with ZERO translation assumption). -/
theorem execInstrTrace_no_SL_ram_global
    (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hno_asr : AuthHasNoASR Auth)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (htidc : TidcReadableBounded Auth s0)
    (hnoSL : AuthHasNoSL Auth)
    (trace : List instruction) :
    PreservesInv (fun s => FullUnprivInv Auth s0 s ∧ RamGlobalOn (fun _ => True) s)
      (execInstrTrace trace) :=
  execInstrTrace_local_cap_non_leakage Auth s0 (fun _ => True) (fun _ => True)
    htag hplat hno_asr hsentry htidc (hnoSL.toNoSLOn _) (sharedAddrTranslation_univ _) trace

end CheriProofs
