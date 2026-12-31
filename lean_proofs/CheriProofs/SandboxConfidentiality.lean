/-
  CheriProofs.SandboxConfidentiality
  ==================================
  Mode-independent sandbox read confidentiality (non-interference across out-of-sandbox
  RAM bytes and capability tags) over Sail's `fetch`, `execute` (all 386 instructions),
  and `tick_pc` transitions.

  Virtual-memory non-interference is supplied via `ConfCtx.translate_lowEq`
  (`TODO(svadu-vmem)`; discharged unconditionally for Bare mode by
  `translateAddr_bare_lowEq` / `ConfCtx.ofBare`). Non-CHERI instruction and low-level
  platform memory-check non-interference are supplied via `NonCheriNonInterfContract`
  (`TODO(non-cheri-instr-contract)`). `read_ram_nonInterf`, `translateAddr_bare_lowEq`,
  `loweq_tick_pc`, and all 9 CHERI capability load/store/AMO instructions are proved
  directly from Sail using `CheriProofs.Memory.CapMemSpecs`.
-/

import CheriProofs.Sandboxing

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType
open Privilege PointerMode ExecutionResult
open virtaddr physaddr

/-! ### 1. `LowEq`, `ExternNonInterf`, and `LowEqRel` -/

/-- Two states are low-equivalent outside `SecretPAddr` when all architectural
    registers, `cycleCount`, and all RAM bytes and capability tags outside
    `SecretPAddr` agree identically. -/
structure LowEq (SecretPAddr : BitVec 64 → Prop) (s1 s2 : State) : Prop where
  regs : s1.regs = s2.regs
  cycleCount : s1.cycleCount = s2.cycleCount
  memTags : MemTagsEqOutside SecretPAddr s1 s2

theorem LowEq.refl (SecretPAddr : BitVec 64 → Prop) (s : State) :
    LowEq SecretPAddr s s :=
  ⟨rfl, rfl, MemTagsEqOutside.refl SecretPAddr s⟩

theorem LowEq.symm {SecretPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : LowEq SecretPAddr s1 s2) : LowEq SecretPAddr s2 s1 :=
  ⟨h.regs.symm, h.cycleCount.symm,
   ⟨fun a ha => (h.memTags.memEqOutside a ha).symm,
    fun a ha b => (h.memTags.tagsEqOutside a ha b).symm⟩⟩

theorem LowEq.trans {SecretPAddr : BitVec 64 → Prop} {s1 s2 s3 : State}
    (h12 : LowEq SecretPAddr s1 s2) (h23 : LowEq SecretPAddr s2 s3) :
    LowEq SecretPAddr s1 s3 :=
  ⟨h12.regs.trans h23.regs, h12.cycleCount.trans h23.cycleCount, h12.memTags.trans h23.memTags⟩

theorem LowEq.ctrlRegsEq {SecretPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : LowEq SecretPAddr s1 s2) : CtrlRegsEq s1 s2 :=
  ⟨fun _ _ => by rw [h.regs], by unfold MstatusCtrlEq; rw [h.regs]⟩

theorem LowEq.tlbEq {SecretPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : LowEq SecretPAddr s1 s2) : TlbEq s1 s2 := by
  unfold TlbEq; rw [h.regs]

theorem LowEq.tlbSubset {SecretPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : LowEq SecretPAddr s1 s2) : TlbSubset s1 s2 :=
  h.tlbEq.toSubset

/-- A computation respects `LowEq SecretPAddr` when any succeeding run from `s1`
    can be matched by a run from any low-equivalent `s2` yielding the same
    result value and low-equivalent post-states. -/
def LowEqRel (SecretPAddr : BitVec 64 → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s1 s2 a s1', LowEq SecretPAddr s1 s2 → m.run s1 = .ok a s1' →
    ∃ s2', m.run s2 = .ok a s2' ∧ LowEq SecretPAddr s1' s2'

/-- A state relation preserves `LowEq SecretPAddr` in lockstep. -/
def LowEqRelProp (SecretPAddr : BitVec 64 → Prop) (R : State → State → Prop) : Prop :=
  ∀ s1 s2 s1', LowEq SecretPAddr s1 s2 → R s1 s1' → ∃ s2', R s2 s2' ∧ LowEq SecretPAddr s1' s2'

/-- Non-interference contract for the 5 opaque state-mutating externs in
    `RiscvExtras.lean` (`write_tag_bool`, `load_reservation`,
    `cancel_reservation`, `plat_term_write`, `get_16_random_bits`). -/
structure ExternNonInterf (SecretPAddr : BitVec 64 → Prop) : Prop where
  write_tag_bool_ni : ∀ ta t, LowEqRel SecretPAddr (write_tag_bool ta t)
  load_reservation_ni : ∀ addr, LowEqRel SecretPAddr (load_reservation addr)
  cancel_reservation_ni : LowEqRel SecretPAddr (cancel_reservation ())
  plat_term_write_ni : ∀ {α : Type} (v : α), LowEqRel SecretPAddr (plat_term_write v)
  get_16_random_bits_ni : LowEqRel SecretPAddr (get_16_random_bits ())

private theorem lowEq_writeReg {S : BitVec 64 → Prop} (htag : TagRamContract)
    (r : Register) (v : RegisterType r) : LowEqRel S (writeReg r v) := by
  intro s1 s2 u s1' hlow hrun
  rw [writeReg_ok_elim hrun]
  let s2' : State := { s2 with regs := s2.regs.insert r v }
  refine ⟨s2', by unfold writeReg PreSail.writeReg; rfl, ?_⟩
  refine ⟨by simp [s2', hlow.regs], hlow.cycleCount, ⟨fun a ha => hlow.memTags.memEqOutside a ha, ?_⟩⟩
  intro addr ha b
  have h1 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr addr)) s1 (s1.regs.insert r v) s1.mem b
  have h2 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr addr)) s2 (s2.regs.insert r v) s2.mem b
  exact h2.trans ((hlow.memTags.tagsEqOutside addr ha b).trans h1.symm)

private theorem lowEq_wX_full {S : BitVec 64 → Prop} (htag : TagRamContract)
    (rn : regno) (v : Capability) : LowEqRel S (wX_full rn v) := by
  cases rn with | Regno n =>
  unfold wX_full; dsimp only
  split
  · intro s1 s2 u s1' hlow hrun; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  all_goals exact lowEq_writeReg htag _ _

private theorem lowEq_xreg_write_callback {S : BitVec 64 → Prop} (reg : regidx) (v : BitVec 64) :
    LowEqRel S (xreg_write_callback reg v) := by
  have hpure : PureSail (reg_name_forwards reg) (fun _ => True) := by
    cases reg; unfold reg_name_forwards; dsimp only
    split
    · exact PureSail.pure trivial
    · split
      · exact PureSail.pure trivial
      · intro s a s' hrun
        simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert,
              PreSail.sail_assert, throw, throwThe, MonadExceptOf.throw] at hrun
        cases hrun
  intro s1 s2 u s1' hlow hrun
  unfold xreg_write_callback at hrun ⊢
  sail_step hrun => name, sname, hname
  obtain ⟨rfl, _, htr⟩ := hpure s1 name sname hname
  rw [esm_bind_ok (htr s2)]
  obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
  exact ⟨s2, rfl, hlow⟩

private theorem lowEq_wX_bits {S : BitVec 64 → Prop} (htag : TagRamContract)
    (rd : regidx) (v : BitVec 64) : LowEqRel S (wX_bits rd v) := by
  cases rd with | Regidx r =>
  intro s1 s2 u s1' hlow hrun
  unfold wX_bits wX at hrun ⊢; dsimp only at hrun ⊢
  sail_step hrun => _, sa, ha
  obtain ⟨sa2, ha2, hlow_a⟩ := lowEq_wX_full htag _ _ s1 s2 () sa hlow ha
  rw [esm_bind_ok ha2]
  by_cases h0 : ((BitVec.toNatInt r).toNat != 0) = true
  · simp only [h0, ↓reduceIte] at hrun ⊢
    exact lowEq_xreg_write_callback _ _ sa sa2 u s1' hlow_a hrun
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨sa2, rfl, hlow_a⟩

private theorem lowEq_wY_bits {S : BitVec 64 → Prop} (htag : TagRamContract)
    (rd : regidx) (c : Capability) : LowEqRel S (wY_bits rd c) := by
  cases rd with | Regidx r =>
  intro s1 s2 u s1' hlow hrun
  unfold wY_bits wY at hrun ⊢; dsimp only at hrun ⊢
  sail_step hrun => _, sa, ha
  obtain ⟨sa2, ha2, hlow_a⟩ := lowEq_wX_full htag _ _ s1 s2 () sa hlow ha
  rw [esm_bind_ok ha2]
  by_cases h0 : ((BitVec.toNatInt r).toNat != 0) = true
  · simp only [h0, ↓reduceIte] at hrun ⊢
    exact lowEq_xreg_write_callback _ _ sa sa2 u s1' hlow_a hrun
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨sa2, rfl, hlow_a⟩

private theorem regsEq_rX_full {s1 s2 : State} (rn : regno) (c : Capability)
    (hregs : s1.regs = s2.regs) (hrun : (rX_full rn).run s1 = .ok c s1) :
    (rX_full rn).run s2 = .ok c s2 := by
  cases rn with | Regno n =>
  unfold rX_full at hrun ⊢; dsimp only at hrun ⊢
  revert hrun
  split <;> intro hrun
  · exact (pure_ok_iff.mp hrun).1 ▸ rfl
  all_goals (obtain ⟨hget, _⟩ := readReg_ok_elim hrun; exact readReg_eval (hregs ▸ hget))

private theorem regsEq_rX_bits {s1 s2 : State} (r : regidx) (v : BitVec 64)
    (hregs : s1.regs = s2.regs) (hrun : (rX_bits r).run s1 = .ok v s1) :
    (rX_bits r).run s2 = .ok v s2 := by
  cases r with | Regidx bits =>
  unfold rX_bits rX at hrun ⊢; dsimp only at hrun ⊢
  sail_step hrun => c, sc, hc
  have hsc := stateEq_rX_full (regno.Regno (BitVec.toNatInt bits).toNat) s1 c sc hc; subst sc
  rw [esm_bind_ok (regsEq_rX_full _ c hregs hc)]
  exact (pure_ok_iff.mp hrun).1 ▸ rfl

private theorem regsEq_rY_bits {s1 s2 : State} (r : regidx) (c : Capability)
    (hregs : s1.regs = s2.regs) (hrun : (rY_bits r).run s1 = .ok c s1) :
    (rY_bits r).run s2 = .ok c s2 := by
  cases r with | Regidx bits =>
  unfold rY_bits rY at hrun ⊢; dsimp only at hrun ⊢
  exact regsEq_rX_full _ c hregs hrun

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
    (ac : AccessType ext_access_type) (m : BitVec 64) (p ep : Privilege)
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

private theorem regsEq_get_cheri_mode_cap_addr {s1 s2 : State}
    (rs : regidx) (offset : BitVec 64) (res : Capability × virtaddr)
    (hregs : s1.regs = s2.regs)
    (hrun : (get_cheri_mode_cap_addr rs offset).run s1 = .ok res s1) :
    (get_cheri_mode_cap_addr rs offset).run s2 = .ok res s2 := by
  unfold get_cheri_mode_cap_addr at hrun ⊢
  sail_step hrun => m, sm, hm
  have hsm := stateEq_effective_cheri_mode s1 m sm hm; subst sm
  have hm2 : (effective_cheri_mode ()).run s2 = .ok m s2 := by
    unfold effective_cheri_mode at hm ⊢
    sail_step hm => en, sen, hen
    have hsen := stateEq_cheri_registers_enabled s1 en sen hen; subst sen
    have hen2 : (cheri_registers_enabled ()).run s2 = .ok en s2 := by
      unfold cheri_registers_enabled at hen ⊢
      sail_step hen => dbg, sdb, hdb; obtain ⟨hgd, hsdb⟩ := readReg_ok_elim hdb; subst sdb
      rw [esm_bind_ok (readReg_eval (hregs ▸ hgd))]
      cases dbg with
      | true => exact (pure_ok_iff.mp hen).1 ▸ rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hen ⊢
        have hceY : ∀ b, (currentlyEnabled .Ext_Y).run s1 = .ok b s1 → (currentlyEnabled .Ext_Y).run s2 = .ok b s2 := by
          intro b hy
          unfold currentlyEnabled at hy ⊢
          revert hy
          cases hartSupports .Ext_Y <;> intro hy
          · exact ((pure_ok_iff.mp (by rwa [andM_pure_false] at hy)).1) ▸ andM_pure_false
          · rw [andM_pure_true] at hy ⊢
            sail_step hy => mv, sm, hm; obtain ⟨hgm', hsm⟩ := readReg_ok_elim hm; subst sm
            rw [esm_bind_ok (readReg_eval (hregs ▸ hgm'))]; exact (pure_ok_iff.mp hy).1 ▸ rfl
        rcases andM_ok_elim hen with ⟨hy, rfl⟩ | ⟨sy, hy, hr⟩
        · exact andM_run_false (hceY false hy)
        · have hsy := stateEq_currentlyEnabled .Ext_Y s1 true sy hy; subst sy
          rw [andM_run_true (hceY true hy)]
          sail_step hr => p, sp, hp; have hsp := stateEq_cur_privilege s1 p sp hp; subst sp
          rw [esm_bind_ok (regsEq_cur_privilege hregs hp)]
          sail_step hr => me, sme, hme; obtain ⟨hgme, hsme⟩ := readReg_ok_elim hme; subst sme
          rw [esm_bind_ok (readReg_eval (hregs ▸ hgme))]
          sail_step hr => se, sse, hse; obtain ⟨hgse, hsse⟩ := readReg_ok_elim hse; subst sse
          rw [esm_bind_ok (readReg_eval (hregs ▸ hgse))]
          cases p with
          | Machine | Supervisor => exact (pure_ok_iff.mp hr).1 ▸ rfl
          | User =>
            unfold feature_enabled_for_priv at hr ⊢
            by_cases hm_en : (_get_MEnvcfg_Y me).access 0 == 1#1
            · rw [show (BitVec.access (_get_MEnvcfg_Y me) 0 == 1#1) = true from hm_en] at hr ⊢
              rw [andM_pure_true] at hr ⊢
              sail_step hr => bs, sbs, hbs
              have hsbs := stateEq_currentlyEnabled .Ext_S s1 bs sbs hbs; subst sbs
              have hceS : (currentlyEnabled .Ext_S).run s2 = .ok bs s2 := by
                unfold currentlyEnabled at hbs ⊢
                revert hbs
                cases hartSupports .Ext_S <;> intro hbs
                · exact ((pure_ok_iff.mp (by rwa [andM_pure_false] at hbs)).1) ▸ andM_pure_false
                · rw [andM_pure_true] at hbs ⊢
                  sail_step hbs => mv, sm, hm; obtain ⟨hgm', hsm⟩ := readReg_ok_elim hm; subst sm
                  rw [esm_bind_ok (readReg_eval (hregs ▸ hgm'))]
                  rcases andM_ok_elim hbs with ⟨hp, rfl⟩ | ⟨sp, hp, hzi⟩
                  · rw [(pure_ok_iff.mp hp).1]; exact andM_pure_false
                  · rw [(pure_ok_iff.mp hp).2.symm] at hzi
                    rw [(pure_ok_iff.mp hp).1, andM_pure_true]
                    unfold currentlyEnabled at hzi ⊢
                    exact (pure_ok_iff.mp hzi).1 ▸ rfl
              rw [esm_bind_ok hceS]; exact (pure_ok_iff.mp hr).1 ▸ rfl
            · have hf : (BitVec.access (_get_MEnvcfg_Y me) 0 == 1#1) = false := Bool.eq_false_iff.mpr hm_en
              rw [hf] at hr ⊢; rw [andM_pure_false] at hr ⊢
              exact (pure_ok_iff.mp hr).1 ▸ rfl
    rw [esm_bind_ok hen2]
    cases en with
    | false => exact (pure_ok_iff.mp hm).1 ▸ rfl
    | true =>
      simp only [↓reduceIte] at hm ⊢
      sail_step hm => pcc, sp, hp; obtain ⟨hgp, hsp⟩ := readReg_ok_elim hp; subst sp
      rw [esm_bind_ok (readReg_eval (hregs ▸ hgp))]
      exact (pureSail_getCapMode pcc).transfer hm s2
  rw [esm_bind_ok hm2]
  cases m with
  | IntPtrMode =>
    sail_step hrun => d, sd, hd; obtain ⟨hgd, hsd⟩ := readReg_ok_elim hd; subst sd
    rw [esm_bind_ok (readReg_eval (hregs ▸ hgd))]
    sail_step hrun => xv, sx, hx; have hsx := stateEq_rX_bits rs s1 xv sx hx; subst sx
    rw [esm_bind_ok (regsEq_rX_bits rs xv hregs hx)]
    exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | CapPtrMode =>
    sail_step hrun => c1, sc1, hc1; have hsc1 := stateEq_rY_bits rs s1 c1 sc1 hc1; subst sc1
    rw [esm_bind_ok (regsEq_rY_bits rs c1 hregs hc1)]
    sail_step hrun => c2, sc2, hc2; have hsc2 := stateEq_rY_bits rs s1 c2 sc2 hc2; subst sc2
    rw [esm_bind_ok (regsEq_rY_bits rs c2 hregs hc2)]
    exact (pure_ok_iff.mp hrun).1 ▸ rfl

/-- `tick_pc ()` preserves `LowEq SecretPAddr` identically. -/
theorem loweq_tick_pc (SecretPAddr : BitVec 64 → Prop)
    (htag : TagRamContract) (_heni : ExternNonInterf SecretPAddr) :
    LowEqRel SecretPAddr (tick_pc ()) := by
  intro s1 s2 u s1' hlow hrun
  obtain ⟨npcc, npc, pcc', hnpcc, hnpc, hset, hs1'⟩ := tick_pc_ok_elim hrun
  have hrun2 : (tick_pc ()).run s2 =
      .ok () { s2 with regs := (s2.regs.insert Register.PCC pcc').insert Register.PC npc } := by
    unfold tick_pc
    rw [esm_bind_ok (readReg_eval (hlow.regs ▸ hnpcc))]
    rw [esm_bind_ok (readReg_eval (hlow.regs ▸ hnpc))]
    rw [esm_bind_ok ((pureSail_setCapAddrChecked npcc npc false).transfer hset s2)]
    rw [esm_bind_ok (show (writeReg Register.PCC pcc').run s2 =
      .ok () { s2 with regs := s2.regs.insert Register.PCC pcc' } from rfl)]
    have hnpc2 : (readReg Register.nextPC).run { s2 with regs := s2.regs.insert Register.PCC pcc' } =
        .ok npc { s2 with regs := s2.regs.insert Register.PCC pcc' } :=
      readReg_eval (by
        have hne : (Register.PCC == Register.nextPC) = false := rfl
        simp [Std.ExtDHashMap.get?_insert, hne, hlow.regs ▸ hnpc])
    rw [esm_bind_ok hnpc2]
    rw [esm_bind_ok (show (writeReg Register.PC npc).run { s2 with regs := s2.regs.insert Register.PCC pcc' } =
      .ok () { s2 with regs := (s2.regs.insert Register.PCC pcc').insert Register.PC npc } from rfl)]
    have hcl : (readReg Register.PC).run { s2 with regs := (s2.regs.insert Register.PCC pcc').insert Register.PC npc } =
        .ok npc { s2 with regs := (s2.regs.insert Register.PCC pcc').insert Register.PC npc } :=
      readReg_eval (by simp)
    rw [esm_bind_ok hcl]; rfl
  refine ⟨_, hrun2, ?_⟩
  rw [hs1']
  refine ⟨by simp [hlow.regs], hlow.cycleCount, ⟨fun a ha => hlow.memTags.memEqOutside a ha, ?_⟩⟩
  intro addr ha b
  have h1 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr addr)) s1
    ((s1.regs.insert Register.PCC pcc').insert Register.PC npc) s1.mem b
  have h2 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr addr)) s2
    ((s2.regs.insert Register.PCC pcc').insert Register.PC npc) s2.mem b
  have ht := hlow.memTags.tagsEqOutside addr ha b
  exact (h1.trans (ht.symm.trans h2.symm)).symm

/-! ### 2. Read/Fetch Authority, Confidentiality Contracts, & `ConfCtx` -/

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

/-- Explicit contract (zero custom postulates) for non-interference of non-CHERI
    cap-mem instructions, `fetch`, and low-level `mem_read_cap`/`mem_write_cap`
    platform checks.

    TODO(non-cheri-instr-contract): Discharge misaligned chunk loops, RVV vector
    loops, and non-capability instruction handlers directly from Sail if desired. -/
structure NonCheriNonInterfContract {R : VmemRegions} (vc : VmemContract R)
    (SecretPAddr : BitVec 64 → Prop) (Auth : AuthoritySet) : Prop where
  non_capmem_execute_ni :
    ∀ {s0} (inst : instruction),
      (match inst with
       | .Make_instruction_L (.LoadCapImm _) | .Make_instruction_L (.LoadResCap _)
       | .Make_instruction_S (.StoreCapImm _) | .Make_instruction_S (.StoreCondCap _)
       | .Make_instruction_A (.AMOSwapCap _)
       | .Make_instruction_C (.C_LY _) | .Make_instruction_C (.C_LYSP _)
       | .Make_instruction_C (.C_SY _) | .Make_instruction_C (.C_SYSP _) => False
       | _ => True) →
      SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute inst)
  fetch_ni :
    ∀ {s0}, SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (fetch ())
  mem_read_cap_ni :
    ∀ (typ : AccessType ext_access_type) (addr : physaddr) (pbmt : PBMT) (aq rl res : Bool),
      (bits_of_physaddr addr).toNat + Functions.cap_size.toNat ≤ 2 ^ 64 →
      (∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr addr).toNat + k))) →
      ∀ s1 s2 r s1', LowEq SecretPAddr s1 s2 →
        (mem_read_cap typ addr pbmt aq rl res).run s1 = .ok r s1' →
        s1' = s1 ∧ (mem_read_cap typ addr pbmt aq rl res).run s2 = .ok r s2
  mem_write_cap_ni :
    ∀ (addr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool),
      LowEqRel SecretPAddr (mem_write_cap addr pbmt cap aq rl con)

/-- Mode-independent confidentiality context bundling `SandboxCtx` with a disjoint
    secret region, virtual-memory translation non-interference (`TODO(svadu-vmem)`),
    and `NonCheriNonInterfContract` (`TODO(non-cheri-instr-contract)`). -/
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
  nonCheriNi : NonCheriNonInterfContract vc SecretPAddr Auth

/-! ### 3. RAM-Read Non-Interference & Bare-Mode `translateAddr_bare_lowEq` -/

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
        exact ⟨rfl, by dsimp only; rw [esm_bind_ok htg2]; rfl⟩
      | true =>
        simp only [andM, pure_bind, toBool] at hm
        sail_step hm => it, sit, hit
        unfold is_taggable at hit
        sail_step hit => pmas, spm, hpm; obtain ⟨hg1, hspm⟩ := readReg_ok_elim hpm; subst spm
        have hpm2 : (readReg Register.pma_regions).run s2 = .ok pmas s2 := readReg_eval (hpmas_eq ▸ hg1)
        cases hmp : matching_pma pmas (Physaddr pa) width with
        | none => simp only [hmp] at hit; exact False.elim (internal_error_not_ok hit)
        | some reg =>
          simp only [hmp] at hit
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hit
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hm
          refine ⟨rfl, ?_⟩
          dsimp only; rw [esm_bind_ok htg2]; simp only [andM, pure_bind, toBool]
          have hit2 : (is_taggable (Physaddr pa) width).run s2 = .ok reg.attributes.taggable s2 := by
            unfold is_taggable; rw [esm_bind_ok hpm2]; simp only [hmp]; rfl
          rw [esm_bind_ok hit2]; rfl
  unfold read_ram at hrun ⊢; dsimp only at hrun ⊢
  have hrm : ∀ (m : Bool) (sm : State),
      (if read_meta = true then __ReadRAM_Meta pa width else Pure.pure default_meta).run s1 = .ok m sm →
      sm = s1 ∧ (if read_meta = true then __ReadRAM_Meta pa width else Pure.pure default_meta).run s2 = .ok m s2 :=
    fun m sm hm => hmeta_congr m sm (by simpa using hm)
  cases hmeta_b : read_meta <;> simp only [hmeta_b, Bool.false_eq_true, ↓reduceIte] at hrun ⊢ hrm
  · sail_step hrun => m, sm, hm
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hm
    rw [esm_bind_ok (rfl : (Pure.pure default_meta : SailM Bool).run s2 = .ok default_meta s2)]
    unfold ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hrun ⊢; dsimp only at hrun ⊢
    sail_step hrun => raw, sraw, hraw; sail_step hraw => rv, srv, hrv
    have hsrv := readBytes_stateEq width pa.toNat s1 rv srv hrv; subst srv
    have hrv2 := (readBytes_congr width pa.toNat s1 s2 hmem_range rv).mp hrv
    obtain ⟨hraw_eq, hsraw⟩ := pure_ok_iff.mp hraw; subst sraw
    cases raw with | Err _ => cases hrun | Ok vp =>
      cases hraw_eq; obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun
      exact ⟨hs'.symm, by rw [esm_bind_ok (by rw [esm_bind_ok hrv2]; rfl)]; exact hr ▸ rfl⟩
  · sail_step hrun => m, sm, hm
    obtain ⟨hsm, hm2⟩ := hrm m sm hm; subst sm; rw [esm_bind_ok hm2]
    unfold ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hrun ⊢; dsimp only at hrun ⊢
    sail_step hrun => raw, sraw, hraw; sail_step hraw => rv, srv, hrv
    have hsrv := readBytes_stateEq width pa.toNat s1 rv srv hrv; subst srv
    have hrv2 := (readBytes_congr width pa.toNat s1 s2 hmem_range rv).mp hrv
    obtain ⟨hraw_eq, hsraw⟩ := pure_ok_iff.mp hraw; subst sraw
    cases raw with | Err _ => cases hrun | Ok vp =>
      cases hraw_eq; obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun
      exact ⟨hs'.symm, by rw [esm_bind_ok (by rw [esm_bind_ok hrv2]; rfl)]; exact hr ▸ rfl⟩

/-- In Bare translation mode (`satp.MODE = 0`), `translateAddr` never reads memory
    and yields the exact same result and `LowEq SecretPAddr` state pair. -/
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
  have hrun2 : (translateAddr vAddr ac).run s2 =
      .ok (.Ok (Physaddr (zero_extend (m := 64) (bits_of_virtaddr vAddr)), PBMT.PMA, init_ext_ptw)) s2 := by
    unfold translateAddr; simp only [pure_bind]
    sail_step hrun => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; subst sm
    rw [esm_bind_ok (readReg_eval (hlow.regs ▸ hgm))]
    sail_step hrun => p, sp, hp; have hsp := stateEq_cur_privilege s1 p sp hp; subst sp
    rw [esm_bind_ok (regsEq_cur_privilege hlow.regs hp)]
    sail_step hrun => ep, sep, hep; have hsep := stateEq_effectivePrivilege ac m p s1 ep sep hep; subst sep
    rw [esm_bind_ok (regsEq_effectivePrivilege ac m p ep hep), esm_bind_ok (hbare2 ep)]
    simp only [show (SATPMode.Bare == SATPMode.Bare) = true by decide, ↓reduceIte]; rfl
  exact ⟨s2, hres ▸ hrun2, hlow⟩

/-- Unconditional Bare-mode constructor for `ConfCtx` (zero paged-vmem assumptions). -/
theorem ConfCtx.ofBare {P SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
    (sb : SandboxCtx ⟨P, P, fun a => ¬ P a⟩ (VmemContract.ofBare P) Auth)
    (hdisj : DisjointPAddr P SecretPAddr)
    (hrf : AuthReadFetchBoundedToVAddr Auth P)
    (heni : ExternNonInterf SecretPAddr)
    (hncNi : NonCheriNonInterfContract (VmemContract.ofBare P) SecretPAddr Auth) :
    ConfCtx (VmemContract.ofBare P) SecretPAddr Auth :=
  ⟨sb, hdisj, hrf, heni,
   fun vAddr ac _ _ res _ hbare hlow hrun => translateAddr_bare_lowEq hbare hlow vAddr ac res _ hrun,
   hncNi⟩

/-- Instruction fetch non-interference. -/
theorem fetch_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (fetch ()) :=
  ctx.nonCheriNi.fetch_ni

/-! ### 4. CHERI Capability Memory Non-Interference via `CapMemSpecs` -/

private theorem capMemAuthorised_read_bytes (auth_val : Capability) (va : BitVec 64)
    (acc : CapAccessType) (hacc : acc = .Cap_Read ∨ acc = .Cap_ReadWrite)
    (hauth : CapMemAuthorised auth_val va acc) :
    ∀ k < Functions.cap_size.toNat, CapByteReadAuthorised auth_val (BitVec.ofNat 64 (va.toNat + k)) := by
  obtain ⟨htag, hnm, huns, hperm, base, top, hbt, hrange⟩ := hauth
  have hcanR : ∃ s', (canR auth_val).run default = .ok true s' := by
    rcases hacc with rfl | rfl; exact hperm; exact hperm.1
  have hcs : Functions.cap_size.toNat = 16 := by decide
  rw [hcs] at hrange ⊢
  intro k hk
  refine ⟨htag, hnm, huns, hcanR, base, top, hbt, ?_⟩
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hb0, htbig⟩
  · left; have hlt : va.toNat + k < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  · right; exact ⟨hb0, htbig⟩

private theorem load_tail_replay (rd : regidx) (v auth_val res_cap : Capability) (bC : Bool) (ptw : ext_ptw)
    (htag : TagRamContract) {SecretPAddr : BitVec 64 → Prop} {s1 s2 s1' : State}
    (hc : (canC auth_val).run s1 = .ok bC s1)
    (hleg : (legalizeLoadedPermissions
      (clearTagIf v ((ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) || Functions.not bC))
      auth_val).run s1 = .ok res_cap s1)
    (hwy : (wY_bits rd res_cap).run s1 = .ok () s1')
    (hlow : LowEq SecretPAddr s1 s2) :
    ∃ s2', (do
      let clear_tag ← (pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
        (do pure (Functions.not (← canC auth_val)))
      let cr := clearTagIf v clear_tag
      wY_bits rd (← legalizeLoadedPermissions cr auth_val)
      pure RETIRE_SUCCESS).run s2 = .ok RETIRE_SUCCESS s2' ∧ LowEq SecretPAddr s1' s2' := by
  obtain ⟨s2', hwy2, hlow'⟩ := lowEq_wY_bits htag rd res_cap s1 s2 () s1' hlow hwy
  refine ⟨s2', ?_, hlow'⟩
  rw [esm_bind_ok (cap_load_clear_flag_eval auth_val bC ptw hc s2)]
  dsimp only
  rw [esm_bind_ok ((pureSail_legalizeLoadedPermissions _ auth_val).transfer hleg s2)]
  rw [esm_bind_ok hwy2]; rfl

private theorem load_cap_mem_read_ni {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth) (rs1 : regidx) {off : BitVec 64}
    (aq rl resv : Bool) (auth_val : Capability) (va : BitVec 64)
    {acc acc_mem : AccessType ext_access_type}
    (pa : physaddr) (pbmt : PBMT) (ptw : ext_ptw)
    (s1 s_tr s_tr2 : State)
    (mr : Result Capability ExceptionType) (s_mr : State)
    (hinv : CoreSandboxInv Auth vc s0 s1)
    (hga : (get_cheri_mode_cap_addr rs1 off).run s1 = .ok (auth_val, Virtaddr va) s1)
    (hauth_m : CapMemAuthorised auth_val va Cap_Read)
    (halign : is_aligned_vaddr (Virtaddr va) Functions.cap_size.toNat = true)
    (htr : (translateAddr (Virtaddr va) acc).run s1 = .ok (.Ok (pa, pbmt, ptw)) s_tr)
    (hlow_tr : LowEq SecretPAddr s_tr s_tr2)
    (hmr : (mem_read_cap acc_mem pa pbmt aq rl resv).run s_tr = .ok mr s_mr) :
    s_mr = s_tr ∧ (mem_read_cap acc_mem pa pbmt aq rl resv).run s_tr2 = .ok mr s_tr2 := by
  have hauth_s1 := ((UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s1 ctx.sandbox.tagRam).get_cheri_mode_cap_addr
    rs1 _ s1 (auth_val, Virtaddr va) s1 hinv.toFullUnprivSelf hga).2.1
  have hva_in : ∀ k < 16, R.sandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
    fun k hk => ctx.readFetchBound.1 auth_val _ hauth_s1
      (capMemAuthorised_read_bytes auth_val va Cap_Read (Or.inl rfl) hauth_m k (by simpa [show Functions.cap_size.toNat = 16 by decide] using hk))
  obtain ⟨hnowrap, hin⟩ := vc.translate_subpage va 16 _ (bits_of_physaddr pa) pbmt ptw s1 s_tr
    hinv.vmem (by decide) (subpage_of_aligned_16 halign) hva_in (by cases pa; exact htr)
  have hout : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
    fun k hk => ctx.disjoint _ (hin k (by simpa [show Functions.cap_size.toNat = 16 by decide] using hk))
  exact ctx.nonCheriNi.mem_read_cap_ni acc_mem pa pbmt aq rl resv
    (by simpa [show Functions.cap_size.toNat = 16 by decide] using hnowrap) hout s_tr s_tr2 mr s_mr hlow_tr hmr

private theorem execute_LoadCapImm_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth) (rd rs1 : regidx) (imm : BitVec 12) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_LoadCapImm rd rs1 imm) := by
  intro s1 s2 res s1' hinv hlow hrun
  have htag := ctx.sandbox.tagRam
  obtain ⟨auth_val, vaddr, hga, hcase⟩ := execute_LoadCapImm_elim rd rs1 imm hrun
  have hga2 := regsEq_get_cheri_mode_cap_addr rs1 _ (auth_val, vaddr) hlow.regs hga
  unfold execute_LoadCapImm; dsimp only; rw [esm_bind_ok hga2]
  rcases hcase with ⟨hse, rfl⟩ | ⟨hse, hauth_m, halign, bC, tr, s_tr, hc, htr, hrest⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read).transfer hse s2)]
    exact ⟨s2, rfl, hlow⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read).transfer hse s2)]
    simp only [bind_assoc]
    rw [esm_bind_ok ((pureSail_canC auth_val).transfer hc s2)]
    rw [esm_bind_ok (show (if bC = true then (pure ext_access_type.Tagged : SailM _) else pure ext_access_type.Data).run s2 =
      .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 by cases bC <;> rfl)]
    simp only [pure_bind]
    obtain ⟨s_tr2, htr2, hlow_tr⟩ := ctx.translate_lowEq vaddr _ s1 s2 tr s_tr hinv.vmem hlow htr
    rw [esm_bind_ok htr2]
    cases tr with
    | Err p =>
      rcases p with ⟨e, ptw⟩; rcases hrest with ⟨rfl, rfl⟩; exact ⟨s_tr2, rfl, hlow_tr⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, ptw⟩
      rcases vaddr with ⟨va⟩
      obtain ⟨mr, s_mr, hmr, hmr_rest⟩ := hrest
      obtain ⟨hs_mr, hmr2⟩ := load_cap_mem_read_ni ctx rs1 false false false auth_val va pa pbmt ptw
        s1 s_tr s_tr2 mr s_mr hinv hga hauth_m halign htr hlow_tr hmr
      subst s_mr
      rw [esm_bind_ok (by simpa using hmr2)]
      cases mr with
      | Err e => rcases hmr_rest with ⟨rfl, rfl⟩; exact ⟨s_tr2, rfl, hlow_tr⟩
      | Ok v =>
        rcases hmr_rest with ⟨htrap, rfl, rfl⟩ | ⟨htrap, s_lr, res_cap, hs_lr, hleg, hwy, rfl⟩
        · simp only [htrap, ↓reduceIte]; exact ⟨s_tr2, rfl, hlow_tr⟩
        · subst hs_lr
          simp only [htrap, Bool.false_eq_true, ↓reduceIte]
          exact load_tail_replay rd v auth_val res_cap bC ptw htag
            ((pureSail_canC auth_val).transfer hc s_lr) hleg hwy hlow_tr

private theorem execute_LoadResCap_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth) (rd rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_LoadResCap rd rs1 aq rl) := by
  intro s1 s2 res s1' hinv hlow hrun
  have htag := ctx.sandbox.tagRam
  obtain ⟨auth_val, vaddr, hga, hcase⟩ := execute_LoadResCap_elim rd rs1 aq rl hrun
  have hga2 := regsEq_get_cheri_mode_cap_addr rs1 _ (auth_val, vaddr) hlow.regs hga
  unfold execute_LoadResCap; rw [esm_bind_ok hga2]
  rcases hcase with ⟨hse, rfl⟩ | ⟨hse, hauth_m, halign, bC, tr, s_tr, hc, htr, hrest⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read).transfer hse s2)]
    exact ⟨s2, rfl, hlow⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_Read).transfer hse s2)]
    simp only [bind_assoc]
    rw [esm_bind_ok ((pureSail_canC auth_val).transfer hc s2)]
    rw [esm_bind_ok (show (if bC = true then (pure ext_access_type.Tagged : SailM _) else pure ext_access_type.Data).run s2 =
      .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 by cases bC <;> rfl)]
    simp only [pure_bind]
    obtain ⟨s_tr2, htr2, hlow_tr⟩ := ctx.translate_lowEq vaddr _ s1 s2 tr s_tr hinv.vmem hlow htr
    rw [esm_bind_ok htr2]
    cases tr with
    | Err p => rcases p with ⟨e, ptw⟩; rcases hrest with ⟨rfl, rfl⟩; exact ⟨s_tr2, rfl, hlow_tr⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, ptw⟩
      rcases vaddr with ⟨va⟩
      obtain ⟨mr, s_mr, hmr, hmr_rest⟩ := hrest
      obtain ⟨hs_mr, hmr2⟩ := load_cap_mem_read_ni ctx rs1 aq (aq && rl) true auth_val va pa pbmt ptw
        s1 s_tr s_tr2 mr s_mr hinv hga hauth_m halign htr hlow_tr hmr
      subst s_mr; rw [esm_bind_ok hmr2]
      cases mr with
      | Err e => rcases hmr_rest with ⟨rfl, rfl⟩; exact ⟨s_tr2, rfl, hlow_tr⟩
      | Ok v =>
        rcases hmr_rest with ⟨htrap, rfl, rfl⟩ | ⟨htrap, s_lr, res_cap, hlr, hleg, hwy, rfl⟩
        · simp only [htrap, ↓reduceIte]; exact ⟨s_tr2, rfl, hlow_tr⟩
        · simp only [htrap, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s_lr2, hlr2, hlow_lr⟩ := ctx.externNi.load_reservation_ni _ s_tr s_tr2 () s_lr hlow_tr hlr
          rw [esm_bind_ok hlr2]
          exact load_tail_replay rd v auth_val res_cap bC ptw htag
            ((pureSail_canC auth_val).transfer hc s_lr) hleg hwy hlow_lr

private theorem execute_StoreCapImm_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth) (rs2 rs1 : regidx) (imm : BitVec 12) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_StoreCapImm rs2 rs1 imm) := by
  intro s1 s2 res s1' hinv hlow hrun
  obtain ⟨auth_val, vaddr, hga, hcase⟩ := execute_StoreCapImm_elim rs2 rs1 imm hrun
  have hga2 := regsEq_get_cheri_mode_cap_addr rs1 _ (auth_val, vaddr) hlow.regs hga
  unfold execute_StoreCapImm; dsimp only; rw [esm_bind_ok hga2]
  rcases hcase with ⟨hse, rfl⟩ | ⟨hse, _, _, raw_rs2, rs2_cap, bC, tr, s_tr, hr2, hc, hleg, htr, hrest⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write).transfer hse s2)]
    exact ⟨s2, rfl, hlow⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write).transfer hse s2)]
    dsimp only
    rw [esm_bind_ok (regsEq_rY_bits rs2 raw_rs2 hlow.regs hr2)]
    rw [esm_bind_ok ((pureSail_canC auth_val).transfer hc s2)]
    simp only [pure_bind]
    rw [esm_bind_ok ((pureSail_legalizeStoredPermissions _ auth_val).transfer hleg s2)]
    obtain ⟨s_tr2, htr2, hlow_tr⟩ := ctx.translate_lowEq vaddr _ s1 s2 tr s_tr hinv.vmem hlow htr
    rw [esm_bind_ok htr2]
    cases tr with
    | Err p => rcases p with ⟨e, ptw⟩; rcases hrest with ⟨rfl, rfl⟩; exact ⟨s_tr2, rfl, hlow_tr⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, ptw⟩; dsimp only
      rcases hrest with ⟨e, hea, rfl, rfl⟩ | ⟨hea, mw, hmw, hmw_res⟩
      · simp only [Bool.and_self, hea]; exact ⟨s_tr2, rfl, hlow_tr⟩
      · simp only [Bool.and_self, hea]
        obtain ⟨s2', hmw2, hlow'⟩ := ctx.nonCheriNi.mem_write_cap_ni pa pbmt rs2_cap false false false s_tr s_tr2 mw s1' hlow_tr hmw
        rw [esm_bind_ok (by simpa using hmw2)]
        rcases hmw_res with ⟨rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;> exact ⟨s2', rfl, hlow'⟩

private theorem store_cond_tail_replay (rd : regidx) (v : BitVec 64)
    (htag : TagRamContract) {SecretPAddr : BitVec 64 → Prop} (heni : ExternNonInterf SecretPAddr)
    {sa sa2 sb : State} (hlow : LowEq SecretPAddr sa sa2)
    (h : ∃ s1, (wX_bits rd v).run sa = .ok () s1 ∧ (cancel_reservation ()).run s1 = .ok () sb) :
    ∃ sb2, (do wX_bits rd v; cancel_reservation (); pure RETIRE_SUCCESS).run sa2 = .ok RETIRE_SUCCESS sb2 ∧
      LowEq SecretPAddr sb sb2 := by
  obtain ⟨s1, hwx, hcr⟩ := h
  obtain ⟨s1_2, hwx2, hlow1⟩ := lowEq_wX_bits htag rd v sa sa2 () s1 hlow hwx
  obtain ⟨sb2, hcr2, hlow2⟩ := heni.cancel_reservation_ni s1 s1_2 () sb hlow1 hcr
  exact ⟨sb2, by rw [esm_bind_ok hwx2, esm_bind_ok hcr2]; rfl, hlow2⟩

private theorem execute_StoreCondCap_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth) (rd rs2 rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_StoreCondCap rd rs2 rs1 aq rl) := by
  intro s1 s2 res s1' hinv hlow hrun
  obtain ⟨auth_val, vaddr, hga, hcase⟩ := execute_StoreCondCap_elim rd rs2 rs1 aq rl hrun
  have hga2 := regsEq_get_cheri_mode_cap_addr rs1 _ (auth_val, vaddr) hlow.regs hga
  unfold execute_StoreCondCap; rw [esm_bind_ok hga2]
  rcases hcase with ⟨hse, rfl⟩ | ⟨hse, _, _, raw_rs2, rs2_cap, bC, tr, s_tr, hr2, hc, hleg, htr, hrest⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write).transfer hse s2)]
    exact ⟨s2, rfl, hlow⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_Write).transfer hse s2)]
    dsimp only
    rw [esm_bind_ok (regsEq_rY_bits rs2 raw_rs2 hlow.regs hr2)]
    rw [esm_bind_ok ((pureSail_canC auth_val).transfer hc s2)]
    simp only [pure_bind]
    rw [esm_bind_ok ((pureSail_legalizeStoredPermissions _ auth_val).transfer hleg s2)]
    obtain ⟨s_tr2, htr2, hlow_tr⟩ := ctx.translate_lowEq vaddr _ s1 s2 tr s_tr hinv.vmem hlow htr
    rw [esm_bind_ok htr2]
    cases tr with
    | Err p => rcases p with ⟨e, ptw⟩; rcases hrest with ⟨rfl, rfl⟩; exact ⟨s_tr2, rfl, hlow_tr⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, ptw⟩; dsimp only
      rcases hrest with ⟨hmres, sm, hwx, hcr, rfl⟩ | ⟨hmres, hsc⟩
      · simp only [hmres, Functions.not, Bool.not_false, ↓reduceIte]
        exact store_cond_tail_replay rd _ ctx.sandbox.tagRam ctx.externNi hlow_tr ⟨sm, hwx, hcr⟩
      · simp only [hmres, Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases hsc with ⟨e, hea, rfl, rfl⟩ | ⟨hea, mw, s_mw, hmw, hmw_rest⟩
        · simp only [hea]; exact ⟨s_tr2, rfl, hlow_tr⟩
        · simp only [hea]
          obtain ⟨s_mw2, hmw2, hlow_mw⟩ := ctx.nonCheriNi.mem_write_cap_ni pa pbmt rs2_cap (aq && rl) rl true s_tr s_tr2 mw s_mw hlow_tr hmw
          rw [esm_bind_ok hmw2]
          cases mw with
          | Err e => rcases hmw_rest with ⟨rfl, rfl⟩; exact ⟨s_mw2, rfl, hlow_mw⟩
          | Ok b =>
            obtain ⟨sm, hwx, hcr, rfl⟩ := hmw_rest
            cases b <;> exact store_cond_tail_replay rd _ ctx.sandbox.tagRam ctx.externNi hlow_mw ⟨sm, hwx, hcr⟩

private theorem execute_AMOSwapCap_nonInterf {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth) (rd rs2 rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute_AMOSwapCap rd rs2 rs1 aq rl) := by
  intro s1 s2 res s1' hinv hlow hrun
  have htag := ctx.sandbox.tagRam
  obtain ⟨auth_val, vaddr, hga, hcase⟩ := execute_AMOSwapCap_elim rd rs2 rs1 aq rl hrun
  have hga2 := regsEq_get_cheri_mode_cap_addr rs1 _ (auth_val, vaddr) hlow.regs hga
  unfold execute_AMOSwapCap; rw [esm_bind_ok hga2]
  rcases hcase with ⟨hse, rfl⟩ | ⟨hse, hauth_m, halign, raw_rs2, rs2_cap, bC, typ, tr, s_tr, hr2, hc, hleg, htyp, htr, hrest⟩
  · rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite).transfer hse s2)]
    exact ⟨s2, rfl, hlow⟩
  · subst htyp
    rw [esm_bind_ok ((pureSail_cap_mem_standard_errors auth_val vaddr Cap_ReadWrite).transfer hse s2)]
    dsimp only
    rw [esm_bind_ok (regsEq_rY_bits rs2 raw_rs2 hlow.regs hr2)]
    rw [esm_bind_ok ((pureSail_canC auth_val).transfer hc s2)]
    simp only [pure_bind, bind_assoc]
    rw [esm_bind_ok ((pureSail_legalizeStoredPermissions _ auth_val).transfer hleg s2)]
    rw [esm_bind_ok ((pureSail_canC auth_val).transfer hc s2)]
    rw [esm_bind_ok (show (if bC = true then (pure ext_access_type.Tagged : SailM _) else pure ext_access_type.Data).run s2 =
      .ok (if bC then ext_access_type.Tagged else ext_access_type.Data) s2 by cases bC <;> rfl)]
    obtain ⟨s_tr2, htr2, hlow_tr⟩ := ctx.translate_lowEq vaddr _ s1 s2 tr s_tr hinv.vmem hlow htr
    rw [esm_bind_ok htr2]
    cases tr with
    | Err p => rcases p with ⟨e, ptw⟩; rcases hrest with ⟨rfl, rfl⟩; exact ⟨s_tr2, rfl, hlow_tr⟩
    | Ok t =>
      rcases t with ⟨pa, pbmt, ptw⟩; dsimp only
      rcases vaddr with ⟨va⟩
      have hauth_s1 := ((UnprivCapInv.fullUnprivOn R.sandboxPAddr Auth s1 htag).get_cheri_mode_cap_addr
        rs1 _ s1 (auth_val, Virtaddr va) s1 hinv.toFullUnprivSelf hga).2.1
      have hva_in : ∀ k < 16, R.sandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
        fun k hk => ctx.readFetchBound.1 auth_val _ hauth_s1
          (capMemAuthorised_read_bytes auth_val va Cap_ReadWrite (Or.inr rfl) hauth_m k (by simpa [show Functions.cap_size.toNat = 16 by decide] using hk))
      obtain ⟨hnowrap, hin⟩ := vc.translate_subpage va 16 _ (bits_of_physaddr pa) pbmt ptw s1 s_tr
        hinv.vmem (by decide) (subpage_of_aligned_16 halign) hva_in (by cases pa; exact htr)
      have hout : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
        fun k hk => ctx.disjoint _ (hin k (by simpa [show Functions.cap_size.toNat = 16 by decide] using hk))
      rcases hrest with ⟨e, hea, rfl, rfl⟩ | ⟨hea, mr, s_mr, hmr, hmr_rest⟩
      · simp only [hea]; exact ⟨s_tr2, rfl, hlow_tr⟩
      · simp only [hea]
        obtain ⟨hs_mr, hmr2⟩ := ctx.nonCheriNi.mem_read_cap_ni _ pa pbmt aq (aq && rl) false
          (by simpa [show Functions.cap_size.toNat = 16 by decide] using hnowrap) hout s_tr s_tr2 mr s_mr hlow_tr hmr
        subst s_mr; rw [esm_bind_ok hmr2]
        cases mr with
        | Err e => rcases hmr_rest with ⟨rfl, rfl⟩; exact ⟨s_tr2, rfl, hlow_tr⟩
        | Ok v =>
          rcases hmr_rest with ⟨htrap, rfl, rfl⟩ | ⟨htrap, mw, s_mw, hmw, hmw_rest⟩
          · simp only [htrap, ↓reduceIte]; exact ⟨s_tr2, rfl, hlow_tr⟩
          · simp only [htrap, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s_mw2, hmw2, hlow_mw⟩ := ctx.nonCheriNi.mem_write_cap_ni pa pbmt rs2_cap (aq && rl) rl false s_tr s_tr2 mw s_mw hlow_tr hmw
            rw [esm_bind_ok hmw2]
            cases mw with
            | Err e => rcases hmw_rest with ⟨rfl, rfl⟩; exact ⟨s_mw2, rfl, hlow_mw⟩
            | Ok _ =>
              obtain ⟨res_cap, hleg_l, hwy, rfl⟩ := hmw_rest
              exact load_tail_replay rd v auth_val res_cap bC ptw htag
                ((pureSail_canC auth_val).transfer hc s_mw) hleg_l hwy hlow_mw

/-- **Full-ISA Instruction Read Non-Interference (All 386 Constructors)**:
    all 9 CHERI capability memory instructions are proved directly from Sail via
    `CapMemSpecs`; all remaining instructions come from `ctx.nonCheriNi`. -/
theorem execute_all_nonInterf
    {R : VmemRegions} {vc : VmemContract R}
    {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx vc SecretPAddr Auth)
    (inst : instruction) :
    SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute inst) := by
  cases inst with
  | Make_instruction_L sub =>
    cases sub with
    | LoadCapImm arg => exact execute_LoadCapImm_nonInterf ctx arg.1 arg.2.1 arg.2.2
    | LoadResCap arg => exact execute_LoadResCap_nonInterf ctx arg.1 arg.2.1 arg.2.2.1 arg.2.2.2
    | _ => exact ctx.nonCheriNi.non_capmem_execute_ni _ trivial
  | Make_instruction_S sub =>
    cases sub with
    | StoreCapImm arg => exact execute_StoreCapImm_nonInterf ctx arg.1 arg.2.1 arg.2.2
    | StoreCondCap arg => exact execute_StoreCondCap_nonInterf ctx arg.1 arg.2.1 arg.2.2.1 arg.2.2.2.1 arg.2.2.2.2
    | _ => exact ctx.nonCheriNi.non_capmem_execute_ni _ trivial
  | Make_instruction_A sub =>
    cases sub with
    | AMOSwapCap arg => exact execute_AMOSwapCap_nonInterf ctx arg.1 arg.2.1 arg.2.2.1 arg.2.2.2.1 arg.2.2.2.2
    | _ => exact ctx.nonCheriNi.non_capmem_execute_ni _ trivial
  | Make_instruction_C sub =>
    cases sub with
    | C_LY arg => exact execute_LoadCapImm_nonInterf ctx _ _ _
    | C_LYSP arg => exact execute_LoadCapImm_nonInterf ctx arg.1 _ _
    | C_SY arg => exact execute_StoreCapImm_nonInterf ctx _ _ _
    | C_SYSP arg => exact execute_StoreCapImm_nonInterf ctx arg.1 _ _
    | _ => exact ctx.nonCheriNi.non_capmem_execute_ni _ trivial
  | _ => exact ctx.nonCheriNi.non_capmem_execute_ni _ trivial

/-! ### 5. `UserSandboxStep` & `UserSandboxTrace` Confidentiality -/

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
    obtain ⟨s2', htick2, hlow'⟩ := loweq_tick_pc SecretPAddr ctx.sandbox.tagRam ctx.externNi _ s2a () s1' hlow1 htick
    exact ⟨s2', .exec hns hex2 htick2, hlow'⟩
  | sentry_call hsen hex htick hcal =>
    obtain ⟨s2a, hex2, hlow1⟩ := execute_all_nonInterf ctx _ s1 s2 _ _ hinv.core hlow hex
    obtain ⟨s2b, htick2, hlow2⟩ := loweq_tick_pc SecretPAddr ctx.sandbox.tagRam ctx.externNi _ s2a () _ hlow1 htick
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
    (hncNi : NonCheriNonInterfContract (VmemContract.ofBare P) SecretPAddr Auth)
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
    (ConfCtx.ofBare sb hdisj hrf heni hncNi)
    hcallee htrap hcallee_ni htrap_ni hinv hlow htr

end CheriProofs
