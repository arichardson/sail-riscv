/-
  CheriProofs.CtrlAndMemSafety
  ============================
  Control-CSR, TLB, and raw byte+tag RAM isolation proofs across the RV64D+CHERI ISA
  under Svade (`plat_enable_dirty_update = false`):
    1. `pureCtrlRel_write_CSR_user_non_ylen`, `pureCtrlRel_default_handle_csr_op_user_non_ylen`,
       `pureCtrlRel_fetch`, `pureCtrlRel_ext_decode`, `pureCtrlRel_ext_decode_compressed`,
       `pureCtrlRel_try_step_post_tick`, and `derive_pure_ctrl_execute` (312 pure/load opcodes).
    2. `CapByteWriteAuthorised`, `AuthWriteBoundedToVAddr`, `ext_data_get_addr_write_spec`,
       `ValidMemWidth`, `ValidMemWidthInstr`, `ext_decode_validMemWidth`, and
       `ext_decode_compressed_validMemWidth`.
    3. `SubpageTranslateOk`, `split_misaligned_subpage_spec`, and region-scoped `RegionCtrlRel`
       proofs for `vmem_write`, all scalar/atomic/cache/compressed/vector stores, and the
       full-ISA O(1) dispatcher `execute_all_non_priv_non_cap_non_sfence_regionCtrlRel`.
    4. `flush_TLB_preserves_ctrl_mem_tlbSubset` for supervisor TLB flushes.
-/

import CheriProofs.AllInstructions
import CheriProofs.NotXret
import CheriProofs.StepAndDecode

namespace CheriProofs

open Lean Meta Elab Tactic
open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open NonCapAuto
open virtaddr physaddr

/-! ### 0. Region-Scoped Effect Predicate (`RegionCtrlStep` / `RegionCtrlRel`) -/

/-- State relation for instructions that preserve capability monotonicity, control CSRs,
    `tlb`, and every raw byte and capability-tag slot outside `SandboxPAddr`. -/
def RegionCtrlStep (SandboxPAddr : BitVec 64 → Prop) (s s' : State) : Prop :=
  NonCapStep s s' ∧ CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s'

theorem RegionCtrlStep.refl (SandboxPAddr : BitVec 64 → Prop) (s : State) :
    RegionCtrlStep SandboxPAddr s s :=
  ⟨NonCapStep.refl s, CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩

theorem RegionCtrlStep.trans {SandboxPAddr : BitVec 64 → Prop} {s1 s2 s3 : State}
    (h12 : RegionCtrlStep SandboxPAddr s1 s2) (h23 : RegionCtrlStep SandboxPAddr s2 s3) :
    RegionCtrlStep SandboxPAddr s1 s3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩

theorem PureCtrlStep.toRegion {s s' : State} (SandboxPAddr : BitVec 64 → Prop)
    (h : PureCtrlStep s s') : RegionCtrlStep SandboxPAddr s s' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.toOutside SandboxPAddr⟩

/-- State-guarded `RegionCtrlStep` relation for `SailM α`. -/
def RegionCtrlRel (P : State → Prop) (SandboxPAddr : BitVec 64 → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', P s → m.run s = .ok a s' → RegionCtrlStep SandboxPAddr s s'

/-- State-guarded `RegionCtrlStep` relation for `SailME ε α`. -/
private def RegionCtrlRelME (P : State → Prop) (SandboxPAddr : BitVec 64 → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  ∀ s r s', P s → (ExceptT.run m).run s = .ok r s' → RegionCtrlStep SandboxPAddr s s'

theorem PureCtrlRel.toRegionCtrlRel {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {α : Type} {m : SailM α} (h : PureCtrlRel m) : RegionCtrlRel P SandboxPAddr m :=
  fun s a s' _ hr => (h s a s' hr).toRegion SandboxPAddr

private theorem PureCtrlRelME.toRegionCtrlRelME {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α : Type} {m : SailME ε α} (hm : PureCtrlRelME m) :
    RegionCtrlRelME P SandboxPAddr m :=
  fun s r s' _ hr => (hm s r s' hr).toRegion SandboxPAddr

theorem RegionCtrlRel.pure {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop} {α : Type} (a : α) :
    RegionCtrlRel P SandboxPAddr (Pure.pure a : SailM α) :=
  fun s _ s' _ hr => by rw [← (pure_ok_iff.mp hr).2]; exact RegionCtrlStep.refl SandboxPAddr s

theorem RegionCtrlRel.bind {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop} {α β : Type}
    (hP : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    {m : SailM α} {f : α → SailM β}
    (hm : RegionCtrlRel P SandboxPAddr m) (hf : ∀ a, RegionCtrlRel P SandboxPAddr (f a)) :
    RegionCtrlRel P SandboxPAddr (m >>= f) := fun s b s' hPs hr => by
  sail_step hr => a, s1, h1
  have hst1 := hm s a s1 hPs h1
  exact hst1.trans (hf a s1 b s' (hP s s1 hPs hst1) hr)

theorem RegionCtrlRelME.pure {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α : Type} (a : α) : RegionCtrlRelME P SandboxPAddr (Pure.pure a : SailME ε α) :=
  fun s _ s' _ hr => by rw [← (pure_ok_iff.mp hr).2]; exact RegionCtrlStep.refl SandboxPAddr s

theorem RegionCtrlRelME.throw {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α : Type} (e : ε) : RegionCtrlRelME P SandboxPAddr (SailME.throw e : SailME ε α) :=
  fun s _ s' _ hr => by rw [← (pure_ok_iff.mp hr).2]; exact RegionCtrlStep.refl SandboxPAddr s

theorem RegionCtrlRelME.internal_error {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α : Type} (f : String) (l : Int) (msg : String) :
    RegionCtrlRelME P SandboxPAddr (internal_error f l msg : SailME ε α) :=
  fun _ _ _ _ hr => False.elim (internal_error_not_ok hr)

theorem RegionCtrlRelME.lift {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α : Type} {m : SailM α} (hm : RegionCtrlRel P SandboxPAddr m) :
    RegionCtrlRelME P SandboxPAddr (liftM m : SailME ε α) := fun s r s' hPs hr => by
  sail_step hr => a, s1, h1
  rw [← (pure_ok_iff.mp hr).2]; exact hm s a s1 hPs h1

theorem RegionCtrlRelME.bind {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α β : Type} (hP : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    {m : SailME ε α} {f : α → SailME ε β}
    (hm : RegionCtrlRelME P SandboxPAddr m) (hf : ∀ a, RegionCtrlRelME P SandboxPAddr (f a)) :
    RegionCtrlRelME P SandboxPAddr (m >>= f) := fun s r s' hPs hr => by
  sail_step hr => e1, s1, h1
  have hst1 := hm s e1 s1 hPs h1
  cases e1 with
  | error _ => rw [← (pure_ok_iff.mp hr).2]; exact hst1
  | ok a => exact hst1.trans (hf a s1 r s' (hP s s1 hPs hst1) hr)

theorem RegionCtrlRelME.ite {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : RegionCtrlRelME P SandboxPAddr t) (he : RegionCtrlRelME P SandboxPAddr e) :
    RegionCtrlRelME P SandboxPAddr (if c then t else e) := by
  by_cases hc : c <;> simp [hc, ht, he]

theorem RegionCtrlRelME.run {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {α : Type} {m : SailME α α} (hm : RegionCtrlRelME P SandboxPAddr m) :
    RegionCtrlRel P SandboxPAddr (SailME.run m) := fun s a s' hPs hr => by
  sail_step hr => r, s1, h1
  have hst1 := hm s r s1 hPs h1
  cases r with
  | ok _ => rw [← (pure_ok_iff.mp hr).2]; exact hst1
  | error e =>
    cases e with
    | inl _ => simp [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hr
    | inr _ => rw [← (pure_ok_iff.mp hr).2]; exact hst1

private theorem RegionCtrlRelME.forIn_loop_terminating {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε β : Type} (hP : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    (Inv : β → Prop) (measure : β → Nat)
    (f : Unit → β → SailME ε (ForInStep β))
    (hf : ∀ b, Inv b → RegionCtrlRelME P SandboxPAddr (f () b))
    (hdec : ∀ b s b' s', Inv b →
      (ExceptT.run (f () b)).run s = .ok (.ok (.yield b')) s' →
      Inv b' ∧ measure b' < measure b)
    (init : β) (hinit : Inv init) :
    RegionCtrlRelME P SandboxPAddr (ForIn.forIn (Lean.Loop.mk) init f) :=
  fun _ _ _ hPs hr =>
    (forIn_loop_terminating_rel
      (R := fun s1 s2 => P s1 → P s2 ∧ RegionCtrlStep SandboxPAddr s1 s2)
      (fun h1 h2 h => let ⟨hp1, hs1⟩ := h1 h; let ⟨hp2, hs2⟩ := h2 hp1; ⟨hp2, hs1.trans hs2⟩)
      Inv measure f
      (fun b hb s r s' hstep hps => let hst := hf b hb s r s' hps hstep; ⟨hP s s' hps hst, hst⟩)
      hdec init hinit hr hPs).2

theorem RegionCtrlRelME.forIn'_intRange {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε β : Type} (hP : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b, RegionCtrlRelME P SandboxPAddr (f i hi b)) :
    RegionCtrlRelME P SandboxPAddr (ForIn'.forIn' r init f) :=
  fun _ _ _ hPs hr =>
    (intRange_forIn'_rel_ME
      (R := fun s1 s2 => P s1 → P s2 ∧ RegionCtrlStep SandboxPAddr s1 s2)
      (fun s h => ⟨h, RegionCtrlStep.refl SandboxPAddr s⟩)
      (fun h1 h2 h => let ⟨hp1, hs1⟩ := h1 h; let ⟨hp2, hs2⟩ := h2 hp1; ⟨hp2, hs1.trans hs2⟩)
      r init f
      (fun i hi b s res s' hstep hps => let hst := hf i hi b s res s' hps hstep; ⟨hP s s' hps hst, hst⟩)
      hr hPs).2

theorem RegionCtrlRelME.forIn_intRange {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε β : Type} (hP : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    (r : _root_.IntRange) (init : β)
    (f : Int → β → SailME ε (ForInStep β))
    (hf : ∀ i b, RegionCtrlRelME P SandboxPAddr (f i b)) :
    RegionCtrlRelME P SandboxPAddr (ForIn.forIn r init f) :=
  RegionCtrlRelME.forIn'_intRange hP r init (fun i _ b => f i b) (fun i _ b => hf i b)

/-! ### 1. User Non-YLEN CSRs, Fetch, Decode, Post-Tick, and `derive_pure_ctrl_execute` -/

derive_pure_ctrl read_CSR check_CSR

@[pure_ctrl_rule]
theorem pureCtrlRel_write_CSR_user_non_ylen
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (huser : check_CSR_priv csr Privilege.User = true)
    (_hny : is_ylen_csr csr = false) (value : BitVec 64) :
    PureCtrlRel (write_CSR csr value) := by
  unfold write_CSR
  pure_ctrl_auto

theorem pureCtrlRel_default_handle_csr_op_user_non_ylen
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (csr : BitVec 12) (huser : check_CSR_priv csr Privilege.User = true)
    (hny : is_ylen_csr csr = false) (rs1 rd : regidx)
    (is_imm : Bool) (op : csrop) (isW isR : Bool) :
    PureCtrlRel (default_handle_csr_op csr rs1 rd is_imm op isW isR) := by
  unfold default_handle_csr_op
  pure_ctrl_auto

theorem pureCtrlRel_ext_decode (_hdu : Functions.plat_enable_dirty_update = false)
    (_htag : TagRamContract) (_hplat : PlatformExterns) (bv : BitVec 32) :
    PureCtrlRel (ext_decode bv) := by
  unfold ext_decode
  pure_ctrl_auto

theorem pureCtrlRel_ext_decode_compressed (_hdu : Functions.plat_enable_dirty_update = false)
    (_htag : TagRamContract) (_hplat : PlatformExterns) (bv : BitVec 16) :
    PureCtrlRel (ext_decode_compressed bv) := by
  unfold ext_decode_compressed
  pure_ctrl_auto

theorem pureCtrlRel_fetch (hdu : Functions.plat_enable_dirty_update = false)
    (_htag : TagRamContract) (_hplat : PlatformExterns) :
    PureCtrlRel (fetch ()) := by
  unfold fetch get_config_rvfi
  simp only [Bool.false_eq_true, ↓reduceIte]
  pure_ctrl_auto

/-- Post-execute / post-`tick_pc` bookkeeping writes in `try_step`. -/
abbrev tryStepPostTick (retired : Bool) : SailM Bool := do
  let _ ← (do
    if (← (pure retired <&&> readReg Register.minstret_increment))
    then writeReg Register.minstret (BitVec.addInt (← readReg Register.minstret) 1)
    else pure () : SailM Unit)
  let _ ← (do
    if get_config_rvfi ()
    then
      writeReg Register.rvfi_pc_data (Sail.BitVec.updateSubrange (← readReg Register.rvfi_pc_data) 127 64
        (zero_extend (m := 64) (← get_arch_pc ())))
    else pure () : SailM Unit)
  let _ : Unit := ext_post_step_hook ()
  pure false

/-- Post-execute / post-`tick_pc` bookkeeping writes in `try_step` preserve `PureCtrlStep`. -/
theorem pureCtrlRel_try_step_post_tick (htag : TagRamContract) (retired : Bool) :
    PureCtrlRel (tryStepPostTick retired) := by
  refine PureCtrlRel.bind ?_ fun _ =>
    PureCtrlRel.bind ?_ fun _ => PureCtrlRel.pure false
  · refine PureCtrlRel.bind
      (PureCtrlRel.andM (PureCtrlRel.pure retired) (PureCtrlRel.readReg Register.minstret_increment))
      fun b => by
        cases b
        · exact PureCtrlRel.pure ()
        · exact PureCtrlRel.bind (PureCtrlRel.readReg Register.minstret) fun v =>
            PureCtrlRel.writeReg_unprotected htag Register.minstret rfl _
  · unfold get_config_rvfi
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact PureCtrlRel.pure ()

derive_pure_ctrl_execute

/-! ### 2. Write Authorization & Valid Memory Widths Across Decoders -/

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

/-- Any `CapByteWriteAuthorised` check implies `SandboxVAddr` for every byte offset `k < width`
    when `inCapBounds auth_val vaddr width = true`. -/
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
private theorem ext_data_get_addr_write_spec {Auth : AuthoritySet}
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

/-- Valid scalar/atomic memory access widths (`1`, `2`, `4`, or `8` bytes). -/
def ValidMemWidth (w : Nat) : Prop := w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8

private theorem ValidMemWidth.pos {w : Nat} (h : ValidMemWidth w) : 0 < w := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem ValidMemWidth.dvd_4096 {w : Nat} (h : ValidMemWidth w) : w ∣ 4096 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem ValidMemWidth.le_16 {w : Nat} (h : ValidMemWidth w) : w ≤ 16 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem size_enc_backwards_valid (b : BitVec 2) : ValidMemWidth (size_enc_backwards b).toNat := by
  have : b = 0b00#2 ∨ b = 0b01#2 ∨ b = 0b10#2 ∨ b = 0b11#2 := by revert b; decide
  rcases this with rfl | rfl | rfl | rfl <;> (unfold ValidMemWidth size_enc_backwards; decide)

private theorem vlewidth_bytesnumber_valid (w : vlewidth) :
    ValidMemWidth (vlewidth_bytesnumber_forwards w).toNat := by
  cases w <;> (unfold ValidMemWidth vlewidth_bytesnumber_forwards; decide)

private theorem get_sew_bytes_valid :
    ∀ s b s', (get_sew_bytes ()).run s = .ok b s' → s' = s ∧ ValidMemWidth b.toNat := by
  intro s b s' hrun
  unfold get_sew_bytes get_sew get_sew_pow at hrun
  sail_step hrun => p, s1, hp
  sail_step hp => vt, svt, hvt
  dsimp only at hvt
  sail_step hvt => vr, svr, hvr; rw [(readReg_ok_elim hvr).2] at hvt
  sail_step hvt => se, sse, hse; rw [← (pure_ok_iff.mp hse).2] at hvt
  unfold sew_pow_val_forwards at hvt
  have hvt_case : svt = s ∧ (vt = 3 ∨ vt = 4 ∨ vt = 5 ∨ vt = 6) := by
    split at hvt
    · exact ⟨(pure_ok_iff.mp hvt).2.symm, Or.inl (pure_ok_iff.mp hvt).1.symm⟩
    · exact ⟨(pure_ok_iff.mp hvt).2.symm, Or.inr (Or.inl (pure_ok_iff.mp hvt).1.symm)⟩
    · exact ⟨(pure_ok_iff.mp hvt).2.symm, Or.inr (Or.inr (Or.inl (pure_ok_iff.mp hvt).1.symm))⟩
    · exact ⟨(pure_ok_iff.mp hvt).2.symm, Or.inr (Or.inr (Or.inr (pure_ok_iff.mp hvt).1.symm))⟩
    · sail_step hvt => _, _, ha; exact False.elim (by have := (sail_assert_ok_elim ha).1; cases this)
  obtain ⟨hsvt, hvtc⟩ := hvt_case
  rw [hsvt] at hp
  obtain ⟨hp_eq, hs1⟩ := pure_ok_iff.mp hp
  rw [← hs1] at hrun
  obtain ⟨hb, hs'⟩ := pure_ok_iff.mp hrun
  refine ⟨hs'.symm, ?_⟩
  rcases hvtc with rfl | rfl | rfl | rfl <;> (rw [← hb, ← hp_eq]; unfold ValidMemWidth; decide)

/-- Instruction predicate asserting that `STORE`, `STORE_FP`, `STORECON`, and `AMO`
    have width in `{1, 2, 4, 8}`. -/
def ValidMemWidthInstr : instruction → Prop
  | .Make_instruction_S (.STORE (_, _, _, w)) => ValidMemWidth w
  | .Make_instruction_S (.STORE_FP (_, _, _, w)) => ValidMemWidth w
  | .Make_instruction_S (.STORECON (_, _, _, _, w, _)) => ValidMemWidth w
  | .Make_instruction_A (.AMO (_, _, _, _, _, w, _)) => ValidMemWidth w
  | _ => True

private def OptValidMemWidthInstr : Option instruction → Prop
  | none => True
  | some inst => ValidMemWidthInstr inst

/-- Project field `idx` out of a right-associated `Prod.mk` tuple of length `total`. -/
private partial def projTuple (e : Expr) (idx total : Nat) : MetaM Expr := do
  let e' ← unwrapLetFVar e
  let e' := e'.consumeMData
  if idx == 0 then
    if total == 1 then return e'
    if e'.getAppFn.isConstOf ``Prod.mk && e'.getAppArgs.size == 4 then
      return e'.getAppArgs[2]!
    return e'
  else
    if e'.getAppFn.isConstOf ``Prod.mk && e'.getAppArgs.size == 4 then
      return ← projTuple e'.getAppArgs[3]! (idx - 1) (total - 1)
    return e'

private def isValidMemWidthExpr (w : Expr) : MetaM (Option Expr) := do
  let w' ← unwrapLetFVar w
  let w' := w'.consumeMData
  if w'.getAppFn.isConstOf ``Int.toNat && w'.getAppArgs.size == 1 then
    let inner ← unwrapLetFVar w'.getAppArgs[0]!
    let inner := inner.consumeMData
    if inner.getAppFn.isConstOf ``LeanRV64D.Functions.size_enc_backwards && inner.getAppArgs.size == 1 then
      return some (← mkAppM ``size_enc_backwards_valid #[inner.getAppArgs[0]!])
  if w'.getAppFn.isConstOf ``LeanRV64D.Functions.size_enc_backwards && w'.getAppArgs.size == 1 then
    return some (← mkAppM ``size_enc_backwards_valid #[w'.getAppArgs[0]!])
  let lctx ← getLCtx
  for d in lctx do
    if !d.isImplementationDetail then
      let ty := d.type.consumeMData
      if ty.getAppFn.isConstOf ``ValidMemWidth && ty.getAppArgs.size == 1 then
        if ← isDefEq ty.getAppArgs[0]! w then
          return some d.toExpr
  return none

private def proveInstValid (inst : Expr) (instVars : Std.HashMap FVarId Expr) : MetaM Expr := do
  let inst ← unwrapLetFVar inst
  let inst := inst.consumeMData
  let args := inst.getAppArgs
  if inst.getAppFn.isConstOf ``instruction.Make_instruction_S && args.size == 1 then
    let sub := (← unwrapLetFVar args[0]!).consumeMData
    let sfn := sub.getAppFn
    let sargs := sub.getAppArgs
    if (sfn.isConstOf ``instruction_S.STORE || sfn.isConstOf ``instruction_S.STORE_FP) && sargs.size == 1 then
      let w ← projTuple sargs[0]! 3 4
      if let some p ← isValidMemWidthExpr w then return p
    else if sfn.isConstOf ``instruction_S.STORECON && sargs.size == 1 then
      let w ← projTuple sargs[0]! 4 6
      if let some p ← isValidMemWidthExpr w then return p
    else
      return mkConst ``True.intro
  else if inst.getAppFn.isConstOf ``instruction.Make_instruction_A && args.size == 1 then
    let sub := (← unwrapLetFVar args[0]!).consumeMData
    let sfn := sub.getAppFn
    let sargs := sub.getAppArgs
    if sfn.isConstOf ``instruction_A.AMO && sargs.size == 1 then
      let w ← projTuple sargs[0]! 5 7
      if let some p ← isValidMemWidthExpr w then return p
    else
      return mkConst ``True.intro
  else if inst.getAppFn.isConstOf ``instruction.Make_instruction_S ||
          inst.getAppFn.isConstOf ``instruction.Make_instruction_A then
    throwError "decode_valid_width: unexpected STORE/AMO constructor `{inst}`"
  else if inst.isFVar then
    if let some h := instVars[inst.fvarId!]? then
      return h
    throwError "decode_valid_width: untracked instruction variable `{inst}`"
  else
    return mkConst ``True.intro
  let goalTy ← mkAppM ``ValidMemWidthInstr #[inst]
  let mvar ← mkFreshExprMVar goalTy
  let rem ← (Elab.Tactic.run mvar.mvarId! (Elab.Tactic.evalTactic
    (← `(tactic| dsimp only [ValidMemWidthInstr, ValidMemWidth]; first | trivial | decide)))).run' {} {}
  if rem.isEmpty then instantiateMVars mvar
  else throwError "decode_valid_width: cannot prove `{goalTy}`"

private theorem OptValidMemWidthInstr.ite_intro {c : Prop} [Decidable c]
    {t e : Option instruction}
    (ht : c → OptValidMemWidthInstr t) (he : ¬ c → OptValidMemWidthInstr e) :
    OptValidMemWidthInstr (if c then t else e) := by
  by_cases hc : c <;> simp [hc, ht, he]

private theorem OptValidMemWidthInstr.dite_intro {c : Prop} [Decidable c]
    {t : c → Option instruction} {e : ¬ c → Option instruction}
    (ht : ∀ h : c, OptValidMemWidthInstr (t h)) (he : ∀ h : ¬ c, OptValidMemWidthInstr (e h)) :
    OptValidMemWidthInstr (if h : c then t h else e h) := by
  by_cases hc : c <;> simp [hc, ht, he]

private partial def proveOptValid (e : Expr) (instVars : Std.HashMap FVarId Expr := {}) : MetaM Expr := do
  let e := e.consumeMData
  if let .letE n t v b _ := e then
    return ← withLetDecl n t v fun x => do
      let p ← proveOptValid (b.instantiate1 x) instVars
      mkLetFVars #[x] p
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isLambda then
    return ← proveOptValid e.headBeta instVars
  if let .letE n t v b _ := fn then
    return ← withLetDecl n t v fun x => do
      let p ← proveOptValid (mkAppN (b.instantiate1 x) args) instVars
      mkLetFVars #[x] p
  if fn.isConstOf ``Option.none then
    return mkConst ``True.intro
  if fn.isConstOf ``Option.some && args.size == 2 then
    return ← proveInstValid args[1]! instVars
  if fn.isConstOf ``id && args.size ≥ 2 then
    return ← proveOptValid (mkAppN args[1]! args[2:]) instVars
  if fn.isConstOf ``ite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tBr := mkAppN args[3]! args[5:]
    let eBr := mkAppN args[4]! args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveOptValid tBr instVars)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveOptValid eBr instVars)
    return ← mkAppOptM ``OptValidMemWidthInstr.ite_intro #[some condP, some decInst, some tBr, some eBr, some pt, some pe]
  if fn.isConstOf ``dite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tFn := args[3]!
    let eFn := args[4]!
    let extra := args[5:]
    let tFn' ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (mkAppN (mkApp tFn hc).headBeta extra)
    let eFn' ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (mkAppN (mkApp eFn hc).headBeta extra)
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveOptValid (mkAppN (mkApp tFn hc).headBeta extra) instVars)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveOptValid (mkAppN (mkApp eFn hc).headBeta extra) instVars)
    return ← mkAppOptM ``OptValidMemWidthInstr.dite_intro #[some condP, some decInst, some tFn', some eFn', some pt, some pe]
  if fn.isConstOf ``Prod.casesOn && args.size ≥ 5 then
    let maj ← unwrapLetFVar args[3]!
    let maj := maj.consumeMData
    if maj.isAppOfArity ``Prod.mk 4 then
      let f := args[4]!
      let extra := args[5:]
      let e' := (mkAppN (mkApp2 f maj.getAppArgs[2]! maj.getAppArgs[3]!) extra).headBeta
      return ← proveOptValid e' instVars
  let some c := fn.constName? | throwError "decode_valid_width: cannot prove pure Option `{e}`"
  if ← Meta.isMatcher c then
    if let some info := (← getEnv).find? c then
      if let some val := info.value? then
        let e' := (mkAppN (val.instantiateLevelParams info.levelParams fn.constLevels!) args).headBeta
        return ← proveOptValid e' instVars
  let env ← getEnv
  if isCasesOnRecursor env c then
    let indName := c.getPrefix
    if let some (.inductInfo indVal) := env.find? indName then
      let numParams := indVal.numParams
      let numIndices := indVal.numIndices
      let numCtors := indVal.numCtors
      let motiveIdx := numParams
      let majorIdx := numParams + 1 + numIndices
      let minorsStart := majorIdx + 1
      if args.size ≥ minorsStart + numCtors then
        let lvls := fn.constLevels!
        let propLvls := Level.zero :: lvls.tail!
        let params := args[:numParams].toArray
        let oldMotive := args[motiveIdx]!
        let indices := args[numParams + 1 : majorIdx].toArray
        let major := args[majorIdx]!
        let minors := args[minorsStart : minorsStart + numCtors].toArray
        let extra := args[minorsStart + numCtors :].toArray
        let newMotive ← forallTelescope (← inferType oldMotive) fun mVars _ => do
          let eAbstract := mkAppN (mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ mVars ++ minors)) extra
          let g ← mkAppM ``OptValidMemWidthInstr #[eAbstract]
          mkLambdaFVars mVars g
        let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive] ++ indices ++ #[major])
        let mut newMinors : Array Expr := #[]
        let mut curType ← inferType headPrefix
        for i in [:numCtors] do
          curType ← whnfD curType
          let .forallE _ minorExpectedTy restTy _ := curType | throwError "unexpected casesOn"
          let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
            let branchBody := (mkAppN (mkAppN minors[i]! allVars) extra).headBeta
            let prf ← proveOptValid branchBody instVars
            mkLambdaFVars allVars prf
          newMinors := newMinors.push newMinor
          curType := restTy.instantiate1 newMinor
        return mkAppN headPrefix newMinors
  throwError "decode_valid_width: cannot prove pure Option `{e}`"

/-- Syntax-directed `MetaM` prover for `PostSail P m` on decoder functions, tracking
    `size_enc_backwards` bindings without unfolding unrelated definitions. -/
private partial def proveDecodeValidWidth (e : Expr) (isOpt : Bool)
    (optVars : Std.HashMap FVarId Expr := {})
    (instVars : Std.HashMap FVarId Expr := {}) : MetaM Expr := do
  let e := e.consumeMData
  let predConst := if isOpt then ``OptValidMemWidthInstr else ``ValidMemWidthInstr
  let mkGoal (x : Expr) : MetaM Expr := mkAppM ``PostSail #[mkConst predConst, x]
  let proveElem (val : Expr) : MetaM Expr := do
    if isOpt then
      proveOptValid val instVars
    else
      proveInstValid val instVars
  if let .letE n t v b _ := e then
    return ← withLetDecl n t v fun x => do
      let p ← proveDecodeValidWidth (b.instantiate1 x) isOpt optVars instVars
      mkLetFVars #[x] p
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isLambda then
    return ← proveDecodeValidWidth e.headBeta isOpt optVars instVars
  if let .letE n t v b _ := fn then
    return ← withLetDecl n t v fun x => do
      let p ← proveDecodeValidWidth (mkAppN (b.instantiate1 x) args) isOpt optVars instVars
      mkLetFVars #[x] p
  if fn.isFVar then
    if let some val ← fn.fvarId!.getValue? then
      return ← proveDecodeValidWidth (mkAppN val args).headBeta isOpt optVars instVars
  let some c := fn.constName? | throwError "decode_valid_width: non-constant head in {e}"
  if c == ``id && args.size ≥ 2 then
    return ← proveDecodeValidWidth (mkAppN args[1]! args[2:]) isOpt optVars instVars
  if c == ``Pure.pure || c == ``EStateM.pure then
    let val := args[args.size - 1]!
    let hp ← proveElem val
    return ← mkAppOptM ``PostSail.pure #[none, some (mkConst predConst), some val, some hp]
  if c == ``Bind.bind || c == ``EStateM.bind then
    let m := args[args.size - 2]!
    let f := args[args.size - 1]!
    let mTy ← inferType m
    let carriesOpt ← do
      let b := (← whnfR mTy).getAppArgs
      if h : b.size > 0 then
        let r := b[b.size - 1].consumeMData
        pure (r.getAppFn.isConstOf ``Option && r.getAppArgs.size == 1 && r.getAppArgs[0]!.consumeMData.isConstOf ``instruction)
      else pure false
    if carriesOpt then
      let pm ← proveDecodeValidWidth m true optVars instVars
      let fTy ← inferType f
      let dom ← match ← whnfD fTy with | .forallE _ d _ _ => pure d | _ => throwError "expected fn"
      let pf ← withLocalDeclD `opt dom fun x => do
        let hoptTy ← mkAppM ``OptValidMemWidthInstr #[x]
        withLocalDeclD `_hopt hoptTy fun hopt => do
          let pb ← proveDecodeValidWidth (mkApp f x).headBeta isOpt (optVars.insert x.fvarId! hopt) instVars
          mkLambdaFVars #[x, hopt] pb
      return ← mkAppOptM ``PostSail.bind_spec #[none, none, some (mkConst ``OptValidMemWidthInstr), some (mkConst predConst), some m, some f, some pm, some pf]
    let fTy ← inferType f
    let dom ← match ← whnfD fTy with | .forallE _ d _ _ => pure d | _ => throwError "expected fn"
    let pf ← withLocalDeclD `x dom fun x => do
      let pb ← proveDecodeValidWidth (mkApp f x).headBeta isOpt optVars instVars
      mkLambdaFVars #[x] pb
    return ← mkAppOptM ``PostSail.bind #[none, none, some (mkConst predConst), some m, some f, some pf]
  if c == ``SeqRight.seqRight then
    let p2 ← proveDecodeValidWidth args[args.size - 1]! isOpt optVars instVars
    return ← mkAppOptM ``PostSail.seqRight #[none, none, some (mkConst predConst), some args[args.size - 2]!, some args[args.size - 1]!, some p2]
  if c == ``ite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tBr := mkAppN args[3]! args[5:]
    let eBr := mkAppN args[4]! args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveDecodeValidWidth tBr isOpt optVars instVars)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveDecodeValidWidth eBr isOpt optVars instVars)
    return ← mkAppOptM ``PostSail.ite_ctx #[none, some (mkConst predConst), some condP, some decInst, some tBr, some eBr, some pt, some pe]
  if c == ``dite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tFn := args[3]!
    let eFn := args[4]!
    let extra := args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveDecodeValidWidth (mkAppN (mkApp tFn hc).headBeta extra) isOpt optVars instVars)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveDecodeValidWidth (mkAppN (mkApp eFn hc).headBeta extra) isOpt optVars instVars)
    return ← mkAppOptM ``PostSail.dite #[none, some (mkConst predConst), some condP, some decInst, some tFn, some eFn, some pt, some pe]
  if c == ``LeanRV64D.Functions.internal_error then
    return ← mkAppOptM ``PostSail.internal_error #[none, some (mkConst predConst), some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
  if c == ``LeanRV64D.sailThrow || c == ``PreSail.sailThrow then
    return ← mkAppOptM ``PostSail.sailThrow #[none, some (mkConst predConst), some args[args.size - 1]!]
  if c == ``MonadExcept.throw || c == ``throwThe || c == ``EStateM.throw then
    return ← mkAppOptM ``PostSail.throwThe_error #[none, some (mkConst predConst), some args[args.size - 1]!]
  if ← Meta.isMatcher c then
    if let some info := (← getEnv).find? c then
      if let some val := info.value? then
        let e' := (mkAppN (val.instantiateLevelParams info.levelParams fn.constLevels!) args).headBeta
        let prf ← proveDecodeValidWidth e' isOpt optVars instVars
        return mkApp2 (mkConst ``id [Level.zero]) (← mkGoal e) prf
  let env ← getEnv
  if c == ``Prod.casesOn && args.size ≥ 5 then
    let maj ← unwrapLetFVar args[3]!
    let maj := maj.consumeMData
    if maj.isAppOfArity ``Prod.mk 4 then
      let f := args[4]!
      let extra := args[5:]
      let e' := (mkAppN (mkApp2 f maj.getAppArgs[2]! maj.getAppArgs[3]!) extra).headBeta
      let prf ← proveDecodeValidWidth e' isOpt optVars instVars
      return mkApp2 (mkConst ``id [Level.zero]) (← mkGoal e) prf
  if isCasesOnRecursor env c then
    let indName := c.getPrefix
    if let some (.inductInfo indVal) := env.find? indName then
      let numParams := indVal.numParams
      let numIndices := indVal.numIndices
      let numCtors := indVal.numCtors
      let motiveIdx := numParams
      let majorIdx := numParams + 1 + numIndices
      let minorsStart := majorIdx + 1
      if args.size ≥ minorsStart + numCtors then
        let lvls := fn.constLevels!
        let propLvls := Level.zero :: lvls.tail!
        let params := args[:numParams].toArray
        let oldMotive := args[motiveIdx]!
        let indices := args[numParams + 1 : majorIdx].toArray
        let major := args[majorIdx]!
        let minors := args[minorsStart : minorsStart + numCtors].toArray
        let extra := args[minorsStart + numCtors :].toArray
        let optHyp? : Option Expr ←
          if indName == ``Option then
            let majTy := (← whnfR (← inferType major)).consumeMData
            if majTy.getAppFn.isConstOf ``Option && majTy.getAppArgs.size == 1 &&
               majTy.getAppArgs[0]!.consumeMData.isConstOf ``instruction then
              if major.consumeMData.isFVar then
                if let some h := optVars[major.consumeMData.fvarId!]? then
                  pure (some h)
                else
                  pure (some (← proveOptValid major instVars))
              else
                pure (some (← proveOptValid major instVars))
            else
              pure none
          else
            pure none
        let newMotive ← forallTelescope (← inferType oldMotive) fun mVars _ => do
          let eAbstract := mkAppN (mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ mVars ++ minors)) extra
          let g ← mkGoal eAbstract
          if optHyp?.isSome then
            let hTy ← mkAppM ``OptValidMemWidthInstr #[mVars.back!]
            mkLambdaFVars mVars (mkForall `_hopt .default hTy g)
          else
            mkLambdaFVars mVars g
        let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive] ++ indices ++ #[major])
        let mut newMinors : Array Expr := #[]
        let mut curType ← inferType headPrefix
        for i in [:numCtors] do
          curType ← whnfD curType
          let .forallE _ minorExpectedTy restTy _ := curType | throwError "unexpected casesOn"
          let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
            let fields := if optHyp?.isSome then allVars[:allVars.size - 1].toArray else allVars
            let branchBody := (mkAppN (mkAppN minors[i]! fields) extra).headBeta
            let mut instVars' := instVars
            if optHyp?.isSome && fields.size == 1 then
              let fTy ← whnfR (← inferType fields[0]!)
              if fTy.isConstOf ``LeanRV64D.instruction then
                instVars' := instVars.insert fields[0]!.fvarId! allVars.back!
            let prf ← proveDecodeValidWidth branchBody isOpt optVars instVars'
            mkLambdaFVars allVars prf
          newMinors := newMinors.push newMinor
          curType := restTy.instantiate1 newMinor
        let mut res := mkAppN headPrefix newMinors
        if let some h := optHyp? then res := mkApp res h
        return res
  if c == ``LeanRV64D.Functions.encdec_backwards ||
     c == ``LeanRV64D.Functions.encdec_capmode_backwards ||
     c == ``LeanRV64D.Functions.encdec_compressed_backwards ||
     c == ``LeanRV64D.Functions.encdec_compressed_capmode_backwards then
    if let some e' ← unfoldDefinition? e then
      let prf ← proveDecodeValidWidth e' isOpt optVars instVars
      return mkApp2 (mkConst ``id [Level.zero]) (← mkGoal e) prf
  throwError "decode_valid_width: cannot discharge `{c}` in `{e}`"

elab "decode_valid_width_auto" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let args := target.consumeMData.getAppArgs
    if h : args.size ≥ 2 then
      let m := args[args.size - 1]
      let prf ← proveDecodeValidWidth m false
      goal.assign prf
    else
      throwError "decode_valid_width_auto: expected `PostSail ValidMemWidthInstr _`"

set_option maxRecDepth 4096 in
private theorem postSail_encdec_backwards_validWidth (bv : BitVec 32) :
    PostSail ValidMemWidthInstr (encdec_backwards bv) := by
  decode_valid_width_auto

set_option maxRecDepth 4096 in
private theorem postSail_encdec_capmode_backwards_validWidth (bv : BitVec 32) :
    PostSail ValidMemWidthInstr (encdec_capmode_backwards bv) := by
  decode_valid_width_auto

set_option maxRecDepth 4096 in
private theorem postSail_encdec_compressed_backwards_validWidth (bv : BitVec 16) :
    PostSail ValidMemWidthInstr (encdec_compressed_backwards bv) := by
  decode_valid_width_auto

set_option maxRecDepth 4096 in
private theorem postSail_encdec_compressed_capmode_backwards_validWidth (bv : BitVec 16) :
    PostSail ValidMemWidthInstr (encdec_compressed_capmode_backwards bv) := by
  decode_valid_width_auto

theorem ext_decode_validMemWidth (bv : BitVec 32) :
    PostSail ValidMemWidthInstr (ext_decode bv) := by
  unfold ext_decode
  refine PostSail.bind (effective_cheri_mode ()) fun m => ?_
  cases m with
  | IntPtrMode => exact postSail_encdec_backwards_validWidth bv
  | CapPtrMode =>
    refine PostSail.bind_spec (postSail_encdec_capmode_backwards_validWidth bv) fun inst hinst => ?_
    cases inst with
    | Make_instruction_N n =>
      cases n with
      | NOT_CAPMODE _ => exact postSail_encdec_backwards_validWidth bv
      | _ => exact PostSail.pure trivial
    | _ => exact PostSail.pure hinst

theorem ext_decode_compressed_validMemWidth (bv : BitVec 16) :
    PostSail ValidMemWidthInstr (ext_decode_compressed bv) := by
  unfold ext_decode_compressed
  refine PostSail.bind (effective_cheri_mode ()) fun m => ?_
  cases m with
  | IntPtrMode => exact postSail_encdec_compressed_backwards_validWidth bv
  | CapPtrMode =>
    refine PostSail.bind_spec (postSail_encdec_compressed_capmode_backwards_validWidth bv) fun inst hinst => ?_
    cases inst with
    | Make_instruction_N n =>
      cases n with
      | NOT_C_CAPMODE _ => exact postSail_encdec_compressed_backwards_validWidth bv
      | _ => exact PostSail.pure trivial
    | _ => exact PostSail.pure hinst

/-! ### 3. Sub-Page Translation, `split_misaligned`, & Region-Scoped Store Proofs -/

/-- Every successful `translateAddr` on a sub-page virtual range lying inside `SandboxVAddr`
    returns a non-wrapping physical range lying inside `SandboxPAddr`. -/
def SubpageTranslateOk (SandboxVAddr SandboxPAddr : BitVec 64 → Prop) (s : State) : Prop :=
  ∀ (va : BitVec 64) (bytes : Nat) (ac : AccessType ext_access_type)
    (pa : BitVec 64) (pbmt : PBMT) (ep : ext_ptw) (s' : State),
    0 < bytes →
    va.toNat % 4096 + bytes ≤ 4096 →
    (∀ k < bytes, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k))) →
    (translateAddr (Virtaddr va) ac).run s = .ok (.Ok (Physaddr pa, pbmt, ep)) s' →
    pa.toNat + bytes ≤ 2 ^ 64 ∧ ∀ k < bytes, SandboxPAddr (BitVec.ofNat 64 (pa.toNat + k))

/-- Any width dividing both `4096` and `addr.toNat` never crosses a 4 KiB page boundary. -/
private theorem subpage_of_aligned_dvd_4096 {addr : BitVec 64} {bytes : Nat}
    (hdvd4096 : bytes ∣ 4096) (hdvd : bytes ∣ addr.toNat) :
    addr.toNat % 4096 + bytes ≤ 4096 := by
  have hdvd_mod : bytes ∣ addr.toNat % 4096 := (Nat.dvd_mod_iff hdvd4096).mpr hdvd
  have hlt : addr.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
  obtain ⟨q, hq⟩ := hdvd_mod
  obtain ⟨m, hm⟩ := hdvd4096
  have hqlt : q < m := Nat.lt_of_mul_lt_mul_left (by omega : bytes * q < bytes * m)
  have hle : bytes * (q + 1) ≤ bytes * m := Nat.mul_le_mul_left bytes hqlt
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega

private theorem subpage_of_aligned_validWidth {addr : BitVec 64} {bytes : Nat}
    (hb : ValidMemWidth bytes) (hdvd : bytes ∣ addr.toNat) :
    addr.toNat % 4096 + bytes ≤ 4096 :=
  subpage_of_aligned_dvd_4096 hb.dvd_4096 hdvd

/-- For any `width ∈ {1, 2, 4, 8}`, `split_misaligned` decomposes the access into `n` aligned
    sub-page chunks of size `bytes ∈ {1, 2, 4, 8}` with `n * bytes = width`. -/
private theorem split_misaligned_subpage_spec (va : BitVec 64) (width : Nat) (hw : ValidMemWidth width) :
    ∀ s res s', (split_misaligned (Virtaddr va) width).run s = .ok res s' →
      s' = s ∧ 0 < res.1 ∧ 0 < res.2 ∧
      res.1.toNat * res.2.toNat = width ∧
      ValidMemWidth res.2.toNat ∧
      (∀ i < res.1.toNat,
        let caddr := BitVec.addInt va ((i : Int) * res.2)
        caddr.toNat % 4096 + res.2.toNat ≤ 4096 ∧
        ∀ k < res.2.toNat,
          BitVec.ofNat 64 (caddr.toNat + k) = BitVec.ofNat 64 (va.toNat + (i * res.2.toNat + k))) := by
  intro s res s' hrun
  have hchunk : ∀ (n bytes : Nat), 0 < n → n * bytes = width → ValidMemWidth bytes →
      bytes ∣ va.toNat →
      0 < (n : Int) ∧ 0 < (bytes : Int) ∧ n * bytes = width ∧ ValidMemWidth bytes ∧
      (∀ i < n,
        let caddr := BitVec.addInt va ((i : Int) * (bytes : Int))
        caddr.toNat % 4096 + bytes ≤ 4096 ∧
        ∀ k < bytes, BitVec.ofNat 64 (caddr.toNat + k) = BitVec.ofNat 64 (va.toNat + (i * bytes + k))) := by
    intro n bytes hn hprod hbv hdvd
    refine ⟨by omega, by have := hbv.pos; omega, hprod, hbv, fun i hi => ?_⟩
    have hc_eq : (BitVec.addInt va ((i : Int) * (bytes : Int))).toNat =
        (va.toNat + i * bytes) % 2 ^ 64 := by
      unfold Sail.BitVec.addInt
      change (va.toNat + (BitVec.ofInt 64 ((i * bytes : Nat) : Int)).toNat) % 2 ^ 64 = _
      rw [BitVec.toNat_ofInt]
      have hlt : i * bytes < 2 ^ 64 := by
        have h1 : i * bytes < n * bytes := Nat.mul_lt_mul_of_pos_right hi hbv.pos
        have := hw.le_16; omega
      have hof : (((i * bytes : Nat) : Int) % ((2 ^ 64 : Nat) : Int)).toNat = i * bytes := by
        omega
      rw [hof]
    have hdvd_264 : bytes ∣ 2 ^ 64 := by rcases hbv with rfl | rfl | rfl | rfl <;> decide
    have hdvd_c : bytes ∣ (BitVec.addInt va ((i : Int) * (bytes : Int))).toNat := by
      rw [hc_eq]
      exact (Nat.dvd_mod_iff hdvd_264).mpr (Nat.dvd_add hdvd ⟨i, Nat.mul_comm i bytes⟩)
    refine ⟨subpage_of_aligned_validWidth hbv hdvd_c, fun k _ => ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, hc_eq]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  unfold split_misaligned at hrun
  dsimp only at hrun
  split at hrun
  · rename_i hal
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
    refine ⟨rfl, ?_⟩
    have hdvd_va : width ∣ va.toNat := by
      simp only [Bool.or_eq_true] at hal
      rcases hal with ha | hallow
      · unfold is_aligned_vaddr at ha
        have hm : va.toNat % width = 0 := by
          simp only [BitVec.toNatInt, beq_iff_eq, Int.ofNat_eq_natCast] at ha
          rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] at ha
          omega
        exact Nat.dvd_of_mod_eq_zero hm
      · unfold allowed_misaligned sys_misaligned_allowed_within_exp at hallow
        rcases hw with rfl | rfl | rfl | rfl
        · exact Nat.one_dvd _
        all_goals (simp at hallow; omega)
    exact hchunk 1 width (by decide) (by omega) hw hdvd_va
  · rename_i hna
    split at hrun
    · obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
      refine ⟨rfl, ?_⟩
      exact hchunk width 1 hw.pos (by omega) (Or.inl rfl) (Nat.one_dvd _)
    · sail_step hrun => _, s1, ha
      obtain ⟨hprod_eq, hs1⟩ := sail_assert_ok_elim ha
      rw [hs1] at hrun
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
      refine ⟨rfl, ?_⟩
      dsimp only at hprod_eq ⊢
      let ctz : Nat := BitVec.countTrailingZeros va
      have hctz_spec : ctz < 3 ∧ 2 ^ ctz ∣ va.toNat := by
        have hnot8 : va.toNat % 8 ≠ 0 := by
          intro h8
          have hdvd8 : 8 ∣ va.toNat := Nat.dvd_of_mod_eq_zero h8
          have hdw : width ∣ va.toNat := by
            rcases hw with rfl | rfl | rfl | rfl
            · exact Nat.one_dvd _
            · exact Nat.dvd_trans (by decide : 2 ∣ 8) hdvd8
            · exact Nat.dvd_trans (by decide : 4 ∣ 8) hdvd8
            · exact hdvd8
          have hal : is_aligned_vaddr (Virtaddr va) width = true := by
            unfold is_aligned_vaddr
            simp only [BitVec.toNatInt, beq_iff_eq, Int.ofNat_eq_natCast]
            rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
            exact_mod_cast Nat.mod_eq_zero_of_dvd hdw
          simp [hal] at hna
        have hrev_bit : ∀ i (hi : i < 64), va.reverse.getLsbD (63 - i) = va[i]'hi := by
          intro i hi
          rw [BitVec.getLsbD_reverse]
          simp only [show 63 - i < 64 by omega, decide_true, Bool.true_and, BitVec.getMsbD]
          rw [show 64 - 1 - (63 - i) = i by omega]
          simp [BitVec.getLsbD, BitVec.getElem_eq_testBit_toNat]
        have hclz : ctz = (va.reverse.clzAuxRec 63).toNat := rfl
        rw [hclz]
        by_cases h0 : va[0]'(by decide) = true
        · have hr0 : va.reverse.getLsbD 63 = true := (hrev_bit 0 (by decide)).trans h0
          rw [BitVec.clzAuxRec]; simp [hr0]
        · by_cases h1 : va[1]'(by decide) = true
          · have hr0 : va.reverse.getLsbD 63 = false := (hrev_bit 0 (by decide)).trans (Bool.eq_false_iff.mpr h0)
            have hr1 : va.reverse.getLsbD 62 = true := (hrev_bit 1 (by decide)).trans h1
            have hc : va.reverse.clzAuxRec 63 = 1#64 := by
              rw [BitVec.clzAuxRec]; simp only [hr0, Bool.false_eq_true, ↓reduceIte]
              rw [BitVec.clzAuxRec]; simp [hr1]
            rw [hc]; refine ⟨by decide, ?_⟩
            have hodd : va.toNat % 2 = 0 := by
              have hb0 : va.toNat.testBit 0 = false := by
                simpa [BitVec.getElem_eq_testBit_toNat] using Bool.eq_false_iff.mpr h0
              simpa [Nat.testBit_zero] using hb0
            exact Nat.dvd_of_mod_eq_zero hodd
          · by_cases h2 : va[2]'(by decide) = true
            · have hr0 : va.reverse.getLsbD 63 = false := (hrev_bit 0 (by decide)).trans (Bool.eq_false_iff.mpr h0)
              have hr1 : va.reverse.getLsbD 62 = false := (hrev_bit 1 (by decide)).trans (Bool.eq_false_iff.mpr h1)
              have hr2 : va.reverse.getLsbD 61 = true := (hrev_bit 2 (by decide)).trans h2
              have hc : va.reverse.clzAuxRec 63 = 2#64 := by
                rw [BitVec.clzAuxRec]; simp only [hr0, Bool.false_eq_true, ↓reduceIte]
                rw [BitVec.clzAuxRec]; simp only [hr1, Bool.false_eq_true, ↓reduceIte]
                rw [BitVec.clzAuxRec]; simp [hr2]
              rw [hc]; refine ⟨by decide, ?_⟩
              have hb0 : va.toNat.testBit 0 = false := by
                simpa [BitVec.getElem_eq_testBit_toNat] using Bool.eq_false_iff.mpr h0
              have hb1 : va.toNat.testBit 1 = false := by
                simpa [BitVec.getElem_eq_testBit_toNat] using Bool.eq_false_iff.mpr h1
              have hmod4 : va.toNat % 4 = 0 := by
                have h0' : va.toNat % 2 = 0 := by simpa [Nat.testBit_zero] using hb0
                have h1' : (va.toNat / 2) % 2 = 0 := by simpa [Nat.testBit_succ] using hb1
                omega
              exact Nat.dvd_of_mod_eq_zero hmod4
            · exfalso; apply hnot8
              have hb0 : va.toNat.testBit 0 = false := by
                simpa [BitVec.getElem_eq_testBit_toNat] using Bool.eq_false_iff.mpr h0
              have hb1 : va.toNat.testBit 1 = false := by
                simpa [BitVec.getElem_eq_testBit_toNat] using Bool.eq_false_iff.mpr h1
              have hb2 : va.toNat.testBit 2 = false := by
                simpa [BitVec.getElem_eq_testBit_toNat] using Bool.eq_false_iff.mpr h2
              have h0' : va.toNat % 2 = 0 := by simpa [Nat.testBit_zero] using hb0
              have h1' : (va.toNat / 2) % 2 = 0 := by simpa [Nat.testBit_succ] using hb1
              have h2' : (va.toNat / 4) % 2 = 0 := by simpa [Nat.testBit_succ, Nat.div_div_eq_div_mul] using hb2
              omega
      have hctz_lt : ctz < 3 := hctz_spec.1
      have hdvd_va : (2 ^ ctz) ∣ va.toNat := hctz_spec.2
      have hctz_bv : BitVec.countTrailingZeros (bits_of_virtaddr (Virtaddr va)) = ctz := rfl
      have hbv : ValidMemWidth (2 ^ ctz) := by
        match ctz, hctz_lt with
        | 0, _ | 1, _ | 2, _ => unfold ValidMemWidth; decide
      have hmul : (Int.tdiv (width : Int) (2 ^ ctz : Int)).toNat * 2 ^ ctz = width := by
        rw [hctz_bv] at hprod_eq
        simp only [beq_iff_eq] at hprod_eq
        match ctz, hctz_lt with
        | 0, _ | 1, _ | 2, _ =>
          rcases hw with rfl | rfl | rfl | rfl <;> simp at hprod_eq ⊢ <;> omega
      have hn_pos : 0 < (Int.tdiv (width : Int) (2 ^ ctz : Int)).toNat := by
        have hne : (Int.tdiv (width : Int) (2 ^ ctz : Int)).toNat ≠ 0 := fun h0 => by
          rw [h0] at hmul; simp at hmul; have := hw.pos; omega
        omega
      exact hchunk _ (2 ^ ctz) hn_pos hmul hbv hdvd_va

/-! ### 3b. `RegionCtrlRel` Lift Helpers & Raw Store Proofs -/

theorem RegionCtrlRelME.bind_lift_spec {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α β : Type} {Q : α → Prop} {m : SailM α} {f : α → SailME ε β}
    (hm : ∀ s a s', m.run s = .ok a s' → s' = s ∧ Q a)
    (hf : ∀ a, Q a → RegionCtrlRelME P SandboxPAddr (f a)) :
    RegionCtrlRelME P SandboxPAddr ((liftM m : SailME ε α) >>= f) := fun s r s' hPs hr => by
  change (EStateM.bind (EStateM.bind m (fun a => EStateM.pure (Except.ok a)))
    (ExceptT.bindCont f)).run s = .ok r s' at hr
  unfold EStateM.run EStateM.bind EStateM.pure at hr
  cases hma : m s with
  | error _ _ => rw [hma] at hr; cases hr
  | ok a s2 =>
    obtain ⟨rfl, hqa⟩ := hm s a s2 hma
    rw [hma] at hr
    exact hf a hqa _ r s' hPs hr

private theorem RegionCtrlRelME.bind_lift_stateEq {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    {ε α β : Type} {m : SailM α} {f : α → SailME ε β}
    (hm : StateEq m)
    (hf : ∀ s a, P s → m.run s = .ok a s →
      ∀ r s', (ExceptT.run (f a)).run s = .ok r s' → RegionCtrlStep SandboxPAddr s s') :
    RegionCtrlRelME P SandboxPAddr ((liftM m : SailME ε α) >>= f) := fun s r s' hPs hr => by
  change (EStateM.bind (EStateM.bind m (fun a => EStateM.pure (Except.ok a)))
    (ExceptT.bindCont f)).run s = .ok r s' at hr
  unfold EStateM.run EStateM.bind EStateM.pure at hr
  cases hma : m s with
  | error _ _ => rw [hma] at hr; cases hr
  | ok a s2 =>
    have hs2 : s2 = s := hm s a s2 hma
    subst s2
    rw [hma] at hr
    exact hf s a hPs hma r s' hr

private theorem RegionCtrlRel.mem_write_value_region {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) (aq rl con : Bool)
    (hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16)
    (hguard : ∀ s, P s → (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64 ∧
      ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i))) :
    RegionCtrlRel P SandboxPAddr (mem_write_value pbmt paddr width data aq rl con) :=
  fun s res s' hPs hr => by
    obtain ⟨hnowrap, hin⟩ := hguard s hPs
    exact ⟨NonCapRel.mem_write_value_false htag hplat pbmt paddr width hw_bound data aq rl con s res s' hr,
           mem_write_value_region_safe htag hplat hgran pbmt paddr width data aq rl con
             hw_pos hnowrap hin s res s' hr⟩

private theorem RegionCtrlRel.mem_write_value_amo_region {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) (aq rl con : Bool)
    (hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16)
    (hguard : ∀ s, P s → (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64 ∧
      ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i))) :
    RegionCtrlRel P SandboxPAddr (mem_write_value_amo pbmt paddr width data aq rl con) :=
  fun s res s' hPs hr => by
    obtain ⟨hnowrap, hin⟩ := hguard s hPs
    have hnc : NonCapStep s s' := by
      unfold mem_write_value_amo at hr
      sail_step hr => m, s1, hm; rw [(readReg_ok_elim hm).2] at hr
      sail_step hr => p, s2, hp; rw [stateEq_cur_privilege s p s2 hp] at hr
      sail_step hr => ep, s3, hep; rw [stateEq_effectivePrivilege _ m p s ep s3 hep] at hr
      exact NonCapRel.mem_write_value_priv_meta_false htag hplat pbmt paddr width hw_bound data _ ep aq rl con s res s' hr
    exact ⟨hnc, mem_write_value_amo_region_safe htag hplat hgran pbmt paddr width data aq rl con
             hw_pos hnowrap hin s res s' hr⟩

private theorem RegionCtrlRel.mem_write_value_priv_meta_region {P : State → Prop} {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width))
    (typ : AccessType ext_access_type) (priv : Privilege) (aq rl con : Bool)
    (hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16)
    (hguard : ∀ s, P s → (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64 ∧
      ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i))) :
    RegionCtrlRel P SandboxPAddr (mem_write_value_priv_meta pbmt paddr width data typ priv false aq rl con) :=
  fun s res s' hPs hr => by
    obtain ⟨hnowrap, hin⟩ := hguard s hPs
    exact ⟨NonCapRel.mem_write_value_priv_meta_false htag hplat pbmt paddr width hw_bound data typ priv aq rl con s res s' hr,
           mem_write_value_priv_meta_region_safe htag hplat hgran pbmt paddr width data typ priv false aq rl con
             hw_pos hnowrap hin s res s' hr⟩

/-- Region-scoped safety of `vmem_write_addr` when every byte of `[va, va + width)` is in
    `SandboxVAddr` (wrapping mod `2^64`). -/
private theorem vmem_write_addr_regionCtrlRel
    {P : State → Prop} {SandboxVAddr SandboxPAddr : BitVec 64 → Prop}
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (hP_step : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    (hP_trans : ∀ s, P s → SubpageTranslateOk SandboxVAddr SandboxPAddr s)
    (va : BitVec 64) (width : Nat) (hw : ValidMemWidth width)
    (hva_in : ∀ k < width, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)))
    (data : BitVec (8 * width)) (aq rl res : Bool) :
    RegionCtrlRel P SandboxPAddr (vmem_write_addr (Virtaddr va) width data (.Write .Data) aq rl res) := by
  unfold vmem_write_addr
  refine RegionCtrlRelME.run ?_
  refine RegionCtrlRelME.bind_lift_spec (split_misaligned_subpage_spec va width hw)
    fun ⟨n, bytes⟩ ⟨hn_pos, hb_pos, hprod, hbv, hchunks⟩ => ?_
  dsimp only at hn_pos hb_pos hprod hbv hchunks
  have hb_nat_bound : bytes.toNat ≤ 2 ^ 64 - 16 := by have := hbv.le_16; omega
  dsimp only
  unfold misaligned_order
  split
  · refine RegionCtrlRelME.bind hP_step ?_ (fun _ => RegionCtrlRelME.pure _)
    refine RegionCtrlRelME.bind hP_step
      (RegionCtrlRelME.forIn_loop_terminating hP_step
        (Inv := fun st => st.2.1 < n.toNat) (measure := fun st => st.2.1) _ ?_ ?_ _ (by dsimp only; omega))
      (fun _ => RegionCtrlRelME.pure _)
    · intro ⟨f, i, ws⟩ hi
      dsimp only at hi
      obtain ⟨hsub, hbytes_eq⟩ := hchunks i hi
      have hcv_va : ∀ k < bytes.toNat,
          SandboxVAddr (BitVec.ofNat 64 ((BitVec.addInt va ((i : Int) * bytes)).toNat + k)) := by
        intro k hk; rw [hbytes_eq k hk]; apply hva_in
        have h1 : i * bytes.toNat + bytes.toNat ≤ n.toNat * bytes.toNat := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right bytes.toNat hi
        omega
      refine RegionCtrlRelME.bind hP_step
        (RegionCtrlRelME.bind_lift_stateEq (stateEq_translateAddr_of_svade hdu _ _) fun s tr hPs htr r s' hrun => ?_)
        fun _ => by
          dsimp only; split <;> exact RegionCtrlRelME.bind hP_step (RegionCtrlRelME.pure _) fun _ =>
            RegionCtrlRelME.ite (RegionCtrlRelME.pure _)
              (RegionCtrlRelME.bind hP_step (RegionCtrlRelME.pure _) fun _ => RegionCtrlRelME.pure _)
      cases tr with
      | Err _ => exact RegionCtrlRelME.throw _ s r s' hPs hrun
      | Ok tup =>
        rcases tup with ⟨paddr, pbmt, ep⟩
        have ⟨hnowrap, hin⟩ := hP_trans s hPs _ bytes.toNat (.Write .Data)
          (bits_of_physaddr paddr) pbmt ep s hbv.pos hsub hcv_va (by cases paddr; exact htr)
        refine RegionCtrlRelME.ite ?_ ?_ s r s' hPs hrun
        · refine RegionCtrlRelME.bind hP_step
            (RegionCtrlRelME.lift (PureCtrlRel.readReg Register.mstatus).toRegionCtrlRel) fun m =>
            RegionCtrlRelME.bind hP_step
              (RegionCtrlRelME.lift stateEq_cur_privilege.toPureCtrlRel.toRegionCtrlRel) fun p =>
            RegionCtrlRelME.bind hP_step
              (RegionCtrlRelME.lift (stateEq_effectivePrivilege (.Write .Data) m p).toPureCtrlRel.toRegionCtrlRel) fun effPriv =>
            RegionCtrlRelME.bind hP_step
              (RegionCtrlRelME.lift (stateEq_phys_access_check (.Write .Data) effPriv pbmt paddr bytes.toNat true).toPureCtrlRel.toRegionCtrlRel)
              fun pac => by cases pac <;> first | exact RegionCtrlRelME.throw _ | exact RegionCtrlRelME.pure _
        · refine RegionCtrlRelME.bind hP_step
            (RegionCtrlRelME.lift (stateEq_mem_write_ea _ _ _ _ _).toPureCtrlRel.toRegionCtrlRel) fun ea => ?_
          cases ea with
          | Err _ => exact RegionCtrlRelME.throw _
          | Ok _ =>
            refine RegionCtrlRelME.bind hP_step
              (RegionCtrlRelME.lift (RegionCtrlRel.mem_write_value_region htag hplat hgran pbmt paddr bytes.toNat _ aq rl res
                hbv.pos hb_nat_bound (fun _ _ => ⟨hnowrap, hin⟩)))
              fun mw => by cases mw <;> first | exact RegionCtrlRelME.throw _ | exact RegionCtrlRelME.pure _
    · intro ⟨finished, i, ws⟩ st ⟨f', i', ws'⟩ st' hlt hstep
      sail_step hstep => r1, s1, _
      cases r1 with
      | error _ => cases (pure_ok_iff.mp hstep).1
      | ok ws1 =>
        simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                   EStateM.run, EStateM.pure, EStateM.bind] at hstep
        by_cases hi0 : i = 0
        · simp [hi0, EStateM.pure] at hstep
        · have hbeq : (i == (0 : Int).toNat) = false := beq_false_of_ne (by simpa using hi0)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep; dsimp only at hlt ⊢; exact ⟨by omega, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep; cases hstep
  · refine RegionCtrlRelME.bind hP_step ?_ (fun _ => RegionCtrlRelME.pure _)
    refine RegionCtrlRelME.bind hP_step
      (RegionCtrlRelME.forIn_loop_terminating hP_step
        (Inv := fun st => st.2.1 ≤ (n - 1).toNat) (measure := fun st => (n - 1).toNat - st.2.1) _ ?_ ?_ _ (Nat.zero_le _))
      (fun _ => RegionCtrlRelME.pure _)
    · intro ⟨f, i, ws⟩ hle
      dsimp only at hle
      have hi : i < n.toNat := by omega
      obtain ⟨hsub, hbytes_eq⟩ := hchunks i hi
      have hcv_va : ∀ k < bytes.toNat,
          SandboxVAddr (BitVec.ofNat 64 ((BitVec.addInt va ((i : Int) * bytes)).toNat + k)) := by
        intro k hk; rw [hbytes_eq k hk]; apply hva_in
        have h1 : i * bytes.toNat + bytes.toNat ≤ n.toNat * bytes.toNat := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right bytes.toNat hi
        omega
      refine RegionCtrlRelME.bind hP_step
        (RegionCtrlRelME.bind_lift_stateEq (stateEq_translateAddr_of_svade hdu _ _) fun s tr hPs htr r s' hrun => ?_)
        fun _ => by
          dsimp only; split <;> exact RegionCtrlRelME.bind hP_step (RegionCtrlRelME.pure _) fun _ =>
            RegionCtrlRelME.ite (RegionCtrlRelME.pure _)
              (RegionCtrlRelME.bind hP_step (RegionCtrlRelME.pure _) fun _ => RegionCtrlRelME.pure _)
      cases tr with
      | Err _ => exact RegionCtrlRelME.throw _ s r s' hPs hrun
      | Ok tup =>
        rcases tup with ⟨paddr, pbmt, ep⟩
        have ⟨hnowrap, hin⟩ := hP_trans s hPs _ bytes.toNat (.Write .Data)
          (bits_of_physaddr paddr) pbmt ep s hbv.pos hsub hcv_va (by cases paddr; exact htr)
        refine RegionCtrlRelME.ite ?_ ?_ s r s' hPs hrun
        · refine RegionCtrlRelME.bind hP_step
            (RegionCtrlRelME.lift (PureCtrlRel.readReg Register.mstatus).toRegionCtrlRel) fun m =>
            RegionCtrlRelME.bind hP_step
              (RegionCtrlRelME.lift stateEq_cur_privilege.toPureCtrlRel.toRegionCtrlRel) fun p =>
            RegionCtrlRelME.bind hP_step
              (RegionCtrlRelME.lift (stateEq_effectivePrivilege (.Write .Data) m p).toPureCtrlRel.toRegionCtrlRel) fun effPriv =>
            RegionCtrlRelME.bind hP_step
              (RegionCtrlRelME.lift (stateEq_phys_access_check (.Write .Data) effPriv pbmt paddr bytes.toNat true).toPureCtrlRel.toRegionCtrlRel)
              fun pac => by cases pac <;> first | exact RegionCtrlRelME.throw _ | exact RegionCtrlRelME.pure _
        · refine RegionCtrlRelME.bind hP_step
            (RegionCtrlRelME.lift (stateEq_mem_write_ea _ _ _ _ _).toPureCtrlRel.toRegionCtrlRel) fun ea => ?_
          cases ea with
          | Err _ => exact RegionCtrlRelME.throw _
          | Ok _ =>
            refine RegionCtrlRelME.bind hP_step
              (RegionCtrlRelME.lift (RegionCtrlRel.mem_write_value_region htag hplat hgran pbmt paddr bytes.toNat _ aq rl res
                hbv.pos hb_nat_bound (fun _ _ => ⟨hnowrap, hin⟩)))
              fun mw => by cases mw <;> first | exact RegionCtrlRelME.throw _ | exact RegionCtrlRelME.pure _
    · intro ⟨finished, i, ws⟩ st ⟨f', i', ws'⟩ st' hle hstep
      sail_step hstep => r1, s1, _
      cases r1 with
      | error _ => cases (pure_ok_iff.mp hstep).1
      | ok ws1 =>
        simp only [ExceptT.mk, ExceptT.bindCont, Pure.pure, ExceptT.pure, Bind.bind, ExceptT.bind,
                   EStateM.run, EStateM.pure, EStateM.bind] at hstep
        by_cases hil : i = (n - 1).toNat
        · simp [hil, EStateM.pure] at hstep
        · have hbeq : (i == (n - 1).toNat) = false := beq_false_of_ne hil
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
          cases finished
          · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind] at hstep
            cases hstep; dsimp only at hle ⊢; exact ⟨by omega, by omega⟩
          · simp only [↓reduceIte, EStateM.pure] at hstep; cases hstep

/-- Region-scoped safety of `vmem_write` for any `width ∈ {1, 2, 4, 8}` and `acc = .Write .Data`. -/
private theorem vmem_write_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {SandboxVAddr SandboxPAddr : BitVec 64 → Prop}
    (hdu : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (hP_step : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    (hP_bdd : ∀ s, P s → StateBoundedBy Auth s)
    (hP_trans : ∀ s, P s → SubpageTranslateOk SandboxVAddr SandboxPAddr s)
    (hva_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
    (rs_addr : regidx) (offset : BitVec 64) (width : Nat) (hw : ValidMemWidth width)
    (data : BitVec (8 * width)) (aq rl res : Bool) :
    RegionCtrlRel P SandboxPAddr (vmem_write rs_addr offset width data (.Write .Data) aq rl res) := by
  unfold vmem_write
  refine RegionCtrlRelME.run ?_
  intro s r s' hPs hrun
  sail_step hrun => e1, s1, h1
  sail_step h1 => ev, sv, hev
  sail_step hev => eda, sda, heda
  have hsda : sda = s := stateEq_ext_data_get_addr rs_addr offset (.Write .Data) width s eda sda heda
  rw [hsda] at hev
  cases eda with
  | Ext_DataAddr_Error _ =>
    obtain ⟨hev_eq, hsv⟩ := pure_ok_iff.mp hev; rw [← hev_eq, ← hsv] at h1
    obtain ⟨he1, hs1⟩ := pure_ok_iff.mp h1; rw [← he1, ← hs1] at hrun
    rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
  | Ext_DataAddr_OK vaddr =>
    rcases vaddr with ⟨va⟩
    obtain ⟨_, auth_val, hauth_in, hauth_bytes⟩ :=
      ext_data_get_addr_write_spec rs_addr offset width (.Write .Data) (Or.inl rfl) s va sda (hP_bdd s hPs) (hsda ▸ heda)
    have hva_in : ∀ k < width, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
      fun k hk => hva_bound auth_val _ hauth_in (hauth_bytes k hk)
    obtain ⟨hev_eq, hsv⟩ := pure_ok_iff.mp hev; rw [← hev_eq, ← hsv] at h1
    obtain ⟨he1, hs1⟩ := pure_ok_iff.mp h1; rw [← he1, ← hs1] at hrun
    dsimp only [ExceptT.bindCont] at hrun
    split at hrun
    · rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
    · sail_step hrun => vw, svw, hvw
      have hst := vmem_write_addr_regionCtrlRel hdu htag hplat hgran hP_step hP_trans va width hw hva_in data aq rl res
        s vw svw hPs hvw
      rw [← (pure_ok_iff.mp hrun).2]; exact hst

/-- Bundle of region-scoped store proof parameters shared across all 21 store instructions. -/
structure RegionStoreCtx (P : State → Prop) (Auth : AuthoritySet)
    (SandboxVAddr SandboxPAddr : BitVec 64 → Prop) : Prop where
  hdu : Functions.plat_enable_dirty_update = false
  htag : TagRamContract
  hplat : PlatformExterns
  hgran : GranuleClosed SandboxPAddr
  hP_step : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s'
  hP_bdd : ∀ s, P s → StateBoundedBy Auth s
  hP_trans : ∀ s, P s → SubpageTranslateOk SandboxVAddr SandboxPAddr s
  hva_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr

private theorem dvd_of_is_aligned_bits {va : BitVec 64} {w : Nat}
    (hw : ValidMemWidth w) (h : is_aligned_bits va w = true) : w ∣ va.toNat := by
  rcases hw with rfl | rfl | rfl | rfl
  · exact Nat.one_dvd _
  all_goals
    simp only [is_aligned_bits, beq_iff_eq, Sail.BitVec.extractLsb, zeros] at h
    have hm := congrArg BitVec.toNat h
    simp [BitVec.extractLsb_toNat] at hm
    exact Nat.dvd_of_mod_eq_zero hm

private theorem execute_STORE_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (imm : BitVec 12) (rs2 rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) :
    RegionCtrlRel P SandboxPAddr (execute_STORE imm rs2 rs1 width) := by
  intro s res s' hPs hrun
  unfold execute_STORE at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => rx, s1, hrx
  rw [stateEq_rX_bits rs2 s rx s1 hrx] at hrun
  sail_step hrun => data, s2, hdata
  obtain ⟨_, hs2⟩ := pure_ok_iff.mp hdata; rw [← hs2] at hrun
  sail_step hrun => vw, s3, hvw
  have hst := vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
    ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ width hw _ false false false s vw s3 hPs hvw
  cases vw <;> (rw [← (pure_ok_iff.mp hrun).2]; exact hst)

private theorem execute_STORE_FP_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (imm : BitVec 12) (rs2 : fregidx) (rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) :
    RegionCtrlRel P SandboxPAddr (execute_STORE_FP imm rs2 rs1 width) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  intro s res s' hPs hrun
  unfold execute_STORE_FP at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => rf, s1, hrf
  have hst1 : RegionCtrlStep SandboxPAddr s s1 :=
    (by pure_ctrl_auto : PureCtrlRel (rF_bits rs2)).toRegionCtrlRel s rf s1 hPs hrf
  have hP1 := ctx.hP_step s s1 hPs hst1
  sail_step hrun => data, s2, hdata
  obtain ⟨_, hs2⟩ := pure_ok_iff.mp hdata; rw [← hs2] at hrun
  sail_step hrun => vw, s3, hvw
  have hst2 := vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
    ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ width hw _ false false false s1 vw s3 hP1 hvw
  cases vw with
  | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hst1.trans hst2
  | Ok b =>
    cases b with
    | false => exact False.elim (internal_error_not_ok hrun)
    | true => rw [← (pure_ok_iff.mp hrun).2]; exact hst1.trans hst2

private theorem execute_STORECON_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) (rd : regidx) :
    RegionCtrlRel P SandboxPAddr (execute_STORECON aq rl rs2 rs1 width rd) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  intro s res s' hPs hrun
  unfold execute_STORECON at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => rx, s1, hrx
  rw [stateEq_rX_bits rs2 s rx s1 hrx] at hrun
  sail_step hrun => data, s2, hdata
  obtain ⟨_, hs2⟩ := pure_ok_iff.mp hdata; rw [← hs2] at hrun
  sail_step hrun => vw, s3, hvw
  have hst1 := vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
    ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ width hw _ (aq && rl) rl true s vw s3 hPs hvw
  cases vw with
  | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hst1
  | Ok b =>
    sail_step hrun => _, s4, hwX
    have hst2 := (PureCtrlRel.wX_bits ctx.htag rd _ s3 () s4 hwX).toRegion SandboxPAddr
    sail_step hrun => _, s5, hcanc
    have hst3 := ((by pure_ctrl_auto : PureCtrlRel (cancel_reservation ())) s4 () s5 hcanc).toRegion SandboxPAddr
    rw [← (pure_ok_iff.mp hrun).2]
    exact (hst1.trans hst2).trans hst3

private theorem execute_AMO_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (op : amoop) (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) (rd : regidx) :
    RegionCtrlRel P SandboxPAddr (execute_AMO op aq rl rs2 rs1 width rd) := by
  intro s res s' hPs hrun
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold execute_AMO at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => eda, s1, heda
  have hs1 : s1 = s := stateEq_ext_data_get_addr rs1 _ _ width s eda s1 heda
  rw [hs1] at hrun
  cases eda with
  | Ext_DataAddr_Error _ => rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
  | Ext_DataAddr_OK vaddr =>
    rcases vaddr with ⟨va⟩
    obtain ⟨_, auth_val, hauth_in, hauth_bytes⟩ :=
      ext_data_get_addr_write_spec rs1 _ width _ (Or.inr (Or.inl rfl)) s va s1 (ctx.hP_bdd s hPs) heda
    have hva_in : ∀ k < width, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
      fun k hk => ctx.hva_bound auth_val _ hauth_in (hauth_bytes k hk)
    dsimp only at hrun
    split at hrun
    · rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
    · rename_i halign
      have halign_t : is_aligned_bits (bits_of_virtaddr (Virtaddr va)) width = true := by
        simpa [Functions.not] using halign
      have hdvd : width ∣ va.toNat := dvd_of_is_aligned_bits hw halign_t
      have hsub := subpage_of_aligned_validWidth hw hdvd
      sail_step hrun => tr, s2, htr
      rw [stateEq_translateAddr_of_svade ctx.hdu _ _ s tr s2 htr] at hrun
      cases tr with
      | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
      | Ok tup =>
        rcases tup with ⟨pa, pbmt, ep⟩
        obtain ⟨hnowrap, hin⟩ := ctx.hP_trans s hPs va width _ (bits_of_physaddr pa) pbmt ep s
          hw.pos hsub hva_in (by cases pa; exact stateEq_translateAddr_of_svade ctx.hdu _ _ s _ s2 htr ▸ htr)
        sail_step hrun => rx, s3, hrx
        rw [stateEq_rX_bits rs2 s rx s3 hrx] at hrun
        sail_step hrun => rs2v, s3b, hrs2v
        obtain ⟨_, hs3b⟩ := pure_ok_iff.mp hrs2v; rw [← hs3b] at hrun
        sail_step hrun => ea, s4, hea
        rw [stateEq_mem_write_ea _ _ _ _ _ s ea s4 hea] at hrun
        cases ea with
        | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
        | Ok _ =>
          sail_step hrun => mr, s5, hmr
          rw [stateEq_mem_read _ _ _ _ _ _ _ s mr s5 hmr] at hrun
          cases mr with
          | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
          | Ok loaded =>
            sail_step hrun => mw, s6, hmw
            have hst1 := RegionCtrlRel.mem_write_value_amo_region ctx.htag ctx.hplat ctx.hgran
              pbmt pa width _ (aq && rl) rl true hw.pos (by have := hw.le_16; omega)
              (fun _ _ => ⟨hnowrap, hin⟩) s mw s6 hPs hmw
            cases mw with
            | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hst1
            | Ok b =>
              cases b with
              | false => exact False.elim (internal_error_not_ok hrun)
              | true =>
                sail_step hrun => _, s7, hwX
                have hst2 := (PureCtrlRel.wX_bits ctx.htag rd _ s6 () s7 hwX).toRegion SandboxPAddr
                rw [← (pure_ok_iff.mp hrun).2]
                exact hst1.trans hst2

private theorem stateEq_cbo_zero_enabled (p : Privilege) :
    ∀ s res s', (cbo_zero_enabled p).run s = .ok res s' → s' = s := by
  intro s res s' hrun
  unfold cbo_zero_enabled at hrun
  sail_step hrun => me, s1, hme; rw [(readReg_ok_elim hme).2] at hrun
  sail_step hrun => se, s2, hse; rw [(readReg_ok_elim hse).2] at hrun
  exact stateEq_feature_enabled_for_priv _ _ _ s res s' hrun

private theorem ext_data_get_addr_newAddr_eq (rs : regidx) (offset : BitVec 64)
    (acc : AccessType ext_access_type) (width : Nat) (s : State) (rs_val va : BitVec 64) (s' : State)
    (hrs : (rX_bits rs).run s = .ok rs_val s)
    (hrun : (ext_data_get_addr rs offset acc width).run s = .ok (.Ext_DataAddr_OK (.Virtaddr va)) s') :
    va = rs_val + offset := by
  unfold ext_data_get_addr at hrun
  dsimp only at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => pair, s1, hgc
  rcases pair with ⟨auth_val, raw_va⟩
  have hs1 : s1 = s := stateEq_get_cheri_mode_cap_addr rs offset s (auth_val, raw_va) s1 hgc
  rw [hs1] at hrun
  have hraw : bits_of_virtaddr raw_va = rs_val + offset := by
    unfold get_cheri_mode_cap_addr at hgc
    sail_step hgc => m, sm, hm; rw [stateEq_effective_cheri_mode s m sm hm] at hgc
    cases m with
    | IntPtrMode =>
      dsimp only at hgc
      sail_step hgc => c1, sc1, hc1; rw [(readReg_ok_elim hc1).2] at hgc
      sail_step hgc => rv, srv, hrv; rw [stateEq_rX_bits rs s rv srv hrv] at hgc
      have hrv_eq : rv = rs_val := by have := hrv.symm.trans hrs; cases this; rfl
      have hraw_eq : raw_va = Virtaddr (rv + offset) := (Prod.mk.inj (pure_ok_iff.mp hgc).1).2.symm
      rw [hraw_eq, bits_of_virtaddr, hrv_eq]
    | CapPtrMode =>
      dsimp only at hgc
      sail_step hgc => c1, sc1, hc1; rw [stateEq_rY_bits rs s c1 sc1 hc1] at hgc
      sail_step hgc => c2, sc2, hc2; rw [stateEq_rY_bits rs s c2 sc2 hc2] at hgc
      have hrv : raw_va = Virtaddr (c2.address + offset) := (Prod.mk.inj (pure_ok_iff.mp hgc).1).2.symm
      have hc2_addr : c2.address = rs_val := by
        unfold rX_bits rX at hrs
        cases rs with | Regidx bits =>
        unfold rY_bits rY at hc2
        dsimp only at hrs hc2
        sail_step hrs => c3, sc3, hc3
        have h1 : c3 = c2 := by
          have := hc2.symm.trans hc3; cases this; rfl
        have h2 := (pure_ok_iff.mp hrs).1
        rw [← h2, h1]; rfl
      rw [hrv, bits_of_virtaddr, hc2_addr]
  sail_step hrun => perm, sp, hperm
  have hsp : sp = s := by
    cases acc with
    | Read t =>
      cases t with
      | Data =>
        sail_step hperm => cr, scr, hcr; rw [(pureSail_canR auth_val).stateEq hcr] at hperm
        exact (pure_ok_iff.mp hperm).2.symm
      | Tagged => exact False.elim (internal_error_not_ok hperm)
    | Write t =>
      cases t with
      | Data =>
        sail_step hperm => cw, scw, hcw; rw [(pureSail_canW auth_val).stateEq hcw] at hperm
        exact (pure_ok_iff.mp hperm).2.symm
      | Tagged => exact False.elim (internal_error_not_ok hperm)
    | ReadWrite p =>
      rcases p with ⟨t1, t2⟩
      cases t1 <;> cases t2 <;> try exact False.elim (internal_error_not_ok hperm)
      sail_step hperm => cr, scr, hcr; rw [(pureSail_canR auth_val).stateEq hcr] at hperm
      sail_step hperm => cw, scw, hcw; rw [(pureSail_canW auth_val).stateEq hcw] at hperm
      exact (pure_ok_iff.mp hperm).2.symm
    | Cache c =>
      cases c with
      | Zero =>
        sail_step hperm => cw, scw, hcw; rw [(pureSail_canW auth_val).stateEq hcw] at hperm
        exact (pure_ok_iff.mp hperm).2.symm
      | CleanFlush =>
        sail_step hperm => cr, scr, hcr; rw [(pureSail_canR auth_val).stateEq hcr] at hperm
        sail_step hperm => cw, scw, hcw; rw [(pureSail_canW auth_val).stateEq hcw] at hperm
        exact (pure_ok_iff.mp hperm).2.symm
      | Inval =>
        sail_step hperm => cr, scr, hcr; rw [(pureSail_canR auth_val).stateEq hcr] at hperm
        sail_step hperm => cw, scw, hcw; rw [(pureSail_canW auth_val).stateEq hcw] at hperm
        exact (pure_ok_iff.mp hperm).2.symm
    | InstructionFetch _ => exact False.elim (internal_error_not_ok hperm)
  rw [hsp] at hrun
  dsimp only at hrun
  sail_step hrun => cond_ok, sc, hcond
  cases cond_ok with
  | false => cases (pure_ok_iff.mp hrun).1
  | true =>
    have hok := Ext_DataAddr_Check.Ext_DataAddr_OK.inj (pure_ok_iff.mp hrun).1
    rw [← hraw]; exact congrArg bits_of_virtaddr hok.symm

private theorem execute_ZICBOZ_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (rs1 : regidx) :
    RegionCtrlRel P SandboxPAddr (execute_ZICBOZ rs1) := by
  intro s res s' hPs hrun
  unfold execute_ZICBOZ at hrun
  sail_step hrun => p, sp, hp; rw [stateEq_cur_privilege s p sp hp] at hrun
  sail_step hrun => en, s0, hen; rw [stateEq_cbo_zero_enabled p s en s0 hen] at hrun
  cases en with
  | false => rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
  | true =>
    sail_step hrun => rs1_val, s1, hrs1
    have hs1 : s1 = s := stateEq_rX_bits rs1 s rs1_val s1 hrs1
    rw [hs1] at hrun
    sail_step hrun => eda, s2, heda
    have hs2 : s2 = s := stateEq_ext_data_get_addr rs1 _ _ _ s eda s2 heda
    rw [hs2] at hrun
    cases eda with
    | Ext_DataAddr_Error _ => rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
    | Ext_DataAddr_OK vaddr =>
      rcases vaddr with ⟨va⟩
      have heda64 :
          (ext_data_get_addr rs1
            ((rs1_val &&& Complement.complement (zero_extend (m := 64) (ones (n := Functions.plat_cache_block_size_exp)))) - rs1_val)
            (.Cache .Zero) 64).run s = .ok (.Ext_DataAddr_OK (.Virtaddr va)) s := by
        exact hs2 ▸ heda
      obtain ⟨_, auth_val, hauth_in, hauth_bytes⟩ :=
        ext_data_get_addr_write_spec rs1 _ 64 (.Cache .Zero) (Or.inr (Or.inr rfl)) s va s
          (ctx.hP_bdd s hPs) heda64
      have hva_in : ∀ k < 64, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
        fun k hk => ctx.hva_bound auth_val _ hauth_in (hauth_bytes k hk)
      have hva_eq := ext_data_get_addr_newAddr_eq rs1 _ (.Cache .Zero) 64 s rs1_val va s
        (hs1 ▸ hrs1) heda64
      have hdvd64 : 64 ∣ va.toNat := by
        rw [hva_eq]
        have hones : zero_extend (m := 64) (ones (n := Functions.plat_cache_block_size_exp)) = (0x3f#64 : BitVec 64) := by
          decide
        rw [hones]
        have hsimp : rs1_val + ((rs1_val &&& ~~~(0x3f#64)) - rs1_val) = rs1_val &&& ~~~(0x3f#64) := by
          rw [BitVec.add_comm, BitVec.sub_add_cancel]
        rw [hsimp]
        apply Nat.dvd_of_mod_eq_zero
        change (rs1_val &&& ~~~(0x3f#64)).toNat % 2 ^ 6 = 0
        rw [← Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_and, Nat.and_assoc]
        have hzero : (~~~(0x3f#64) : BitVec 64).toNat &&& (2 ^ 6 - 1) = 0 := by decide
        rw [hzero, Nat.and_zero]
      have hsub : va.toNat % 4096 + 64 ≤ 4096 :=
        subpage_of_aligned_dvd_4096 (by decide) hdvd64
      sail_step hrun => tr, s3, htr
      rw [stateEq_translateAddr_of_svade ctx.hdu _ _ s tr s3 htr] at hrun
      cases tr with
      | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
      | Ok tup =>
        rcases tup with ⟨pa, pbmt, ep⟩
        obtain ⟨hnowrap, hin⟩ := ctx.hP_trans s hPs va 64 (.Write .Data) (bits_of_physaddr pa) pbmt ep s
          (by decide) hsub hva_in (by cases pa; exact stateEq_translateAddr_of_svade ctx.hdu _ _ s _ s3 htr ▸ htr)
        sail_step hrun => ea, s4, hea
        rw [stateEq_mem_write_ea _ _ _ _ _ s ea s4 hea] at hrun
        cases ea with
        | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact RegionCtrlStep.refl SandboxPAddr s
        | Ok _ =>
          sail_step hrun => mval, s5, hmval; rw [(readReg_ok_elim hmval).2] at hrun
          sail_step hrun => cp2, s6, hcp2; rw [stateEq_cur_privilege s cp2 s6 hcp2] at hrun
          sail_step hrun => ep2, s7, hep2; rw [stateEq_effectivePrivilege _ _ _ s ep2 s7 hep2] at hrun
          sail_step hrun => mw, s8, hmw
          have hst := RegionCtrlRel.mem_write_value_priv_meta_region ctx.htag ctx.hplat ctx.hgran
            pbmt pa 64 _ (.Cache .Zero) ep2 false false false
            (by decide) (by decide) (fun _ _ => ⟨hnowrap, hin⟩)
            s mw s8 hPs hmw
          cases mw with
          | Err _ => rw [← (pure_ok_iff.mp hrun).2]; exact hst
          | Ok b =>
            cases b with
            | false => exact False.elim (internal_error_not_ok hrun)
            | true => rw [← (pure_ok_iff.mp hrun).2]; exact hst

-- Compressed stores (all 10 delegate directly to `execute_STORE` / `execute_STORE_FP`)
private theorem execute_C_SW_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 5) (rsc1 rsc2 : cregidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_SW uimm rsc1 rsc2) :=
  execute_STORE_regionCtrlRel ctx _ _ _ 4 (by unfold ValidMemWidth; decide)

private theorem execute_C_SD_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 5) (rsc1 rsc2 : cregidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_SD uimm rsc1 rsc2) :=
  execute_STORE_regionCtrlRel ctx _ _ _ 8 (by unfold ValidMemWidth; decide)

private theorem execute_C_SWSP_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 6) (rs2 : regidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_SWSP uimm rs2) :=
  execute_STORE_regionCtrlRel ctx _ _ _ 4 (by unfold ValidMemWidth; decide)

private theorem execute_C_SDSP_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 6) (rs2 : regidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_SDSP uimm rs2) :=
  execute_STORE_regionCtrlRel ctx _ _ _ 8 (by unfold ValidMemWidth; decide)

private theorem execute_C_SB_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 2) (rsc1 rsc2 : cregidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_SB uimm rsc1 rsc2) :=
  execute_STORE_regionCtrlRel ctx _ _ _ 1 (by unfold ValidMemWidth; decide)

private theorem execute_C_SH_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 2) (rsc1 rsc2 : cregidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_SH uimm rsc1 rsc2) :=
  execute_STORE_regionCtrlRel ctx _ _ _ 2 (by unfold ValidMemWidth; decide)

private theorem execute_C_FSW_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 5) (rsc1 : cregidx) (rsc2 : cfregidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_FSW uimm rsc1 rsc2) :=
  execute_STORE_FP_regionCtrlRel ctx _ _ _ 4 (by unfold ValidMemWidth; decide)

private theorem execute_C_FSD_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 5) (rsc1 : cregidx) (rsc2 : cfregidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_FSD uimm rsc1 rsc2) :=
  execute_STORE_FP_regionCtrlRel ctx _ _ _ 8 (by unfold ValidMemWidth; decide)

private theorem execute_C_FSWSP_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 6) (rs2 : fregidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_FSWSP uimm rs2) :=
  execute_STORE_FP_regionCtrlRel ctx _ _ _ 4 (by unfold ValidMemWidth; decide)

private theorem execute_C_FSDSP_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr) (uimm : BitVec 6) (rs2 : fregidx) :
    RegionCtrlRel P SandboxPAddr (execute_C_FSDSP uimm rs2) :=
  execute_STORE_FP_regionCtrlRel ctx _ _ _ 8 (by unfold ValidMemWidth; decide)

-- Vector stores (all 6 route every store through `vmem_write` with `ValidMemWidth` width)
private theorem process_vsseg_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : Nat) (vm : BitVec 1) (vs3 : vregidx) (load_width_bytes : Nat) (hw : ValidMemWidth load_width_bytes)
    (rs1 : regidx) (EMUL_pow : Int) (num_elem : Nat) :
    RegionCtrlRel P SandboxPAddr (process_vsseg nf vm vs3 load_width_bytes rs1 EMUL_pow num_elem) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold process_vsseg
  refine RegionCtrlRelME.run ?_
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun i _ => ?_)
    fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  dsimp only
  refine RegionCtrlRelME.ite ?_ (RegionCtrlRelME.pure _)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => RegionCtrlRelME.pure _
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun j _ => ?_)
    fun _ => RegionCtrlRelME.pure _
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun data => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.lift (vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
      ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ load_width_bytes hw _ false false false))
    fun r => by cases r with
      | Err _ => exact RegionCtrlRelME.throw _
      | Ok b => cases b
                · exact RegionCtrlRelME.internal_error _ _ _
                · exact RegionCtrlRelME.pure _

private theorem process_vssseg_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : Nat) (vm : BitVec 1) (vs3 : vregidx) (load_width_bytes : Nat) (hw : ValidMemWidth load_width_bytes)
    (rs1 rs2 : regidx) (EMUL_pow : Int) (num_elem : Nat) :
    RegionCtrlRel P SandboxPAddr (process_vssseg nf vm vs3 load_width_bytes rs1 rs2 EMUL_pow num_elem) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold process_vssseg
  refine RegionCtrlRelME.run ?_
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun i _ => ?_)
    fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  dsimp only
  refine RegionCtrlRelME.ite ?_ (RegionCtrlRelME.pure _)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => RegionCtrlRelME.pure _
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun j _ => ?_)
    fun _ => RegionCtrlRelME.pure _
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun data => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.lift (vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
      ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ load_width_bytes hw _ false false false))
    fun r => by cases r with
      | Err _ => exact RegionCtrlRelME.throw _
      | Ok b => cases b
                · exact RegionCtrlRelME.internal_error _ _ _
                · exact RegionCtrlRelME.pure _

private theorem process_vsxseg_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : Nat) (vm : BitVec 1) (vs3 : vregidx) (EEW_index_bytes EEW_data_bytes : Nat)
    (hw : ValidMemWidth EEW_data_bytes)
    (EMUL_index_pow EMUL_data_pow : Int) (rs1 : regidx) (vs2 : vregidx) (num_elem : Nat) (mop : Int) :
    RegionCtrlRel P SandboxPAddr
      (process_vsxseg nf vm vs3 EEW_index_bytes EEW_data_bytes EMUL_index_pow EMUL_data_pow rs1 vs2 num_elem mop) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold process_vsxseg
  refine RegionCtrlRelME.run ?_
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun i _ => ?_)
    fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  dsimp only
  refine RegionCtrlRelME.ite ?_ (RegionCtrlRelME.pure _)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => RegionCtrlRelME.pure _
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun j _ => ?_)
    fun _ => RegionCtrlRelME.pure _
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun data => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.lift (vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
      ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ EEW_data_bytes hw _ false false false))
    fun r => by cases r with
      | Err _ => exact RegionCtrlRelME.throw _
      | Ok b => cases b
                · exact RegionCtrlRelME.internal_error _ _ _
                · exact RegionCtrlRelME.pure _

private theorem process_vsre_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : Nat) (load_width_bytes : Nat) (hw : ValidMemWidth load_width_bytes)
    (rs1 : regidx) (vs3 : vregidx) (elem_per_reg : Nat) :
    RegionCtrlRel P SandboxPAddr (process_vsre nf load_width_bytes rs1 vs3 elem_per_reg) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold process_vsre
  refine RegionCtrlRelME.run ?_
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun start_elem => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  dsimp only
  refine RegionCtrlRelME.ite (RegionCtrlRelME.pure _) ?_
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun ⟨_, _⟩ => ?_
  · refine RegionCtrlRelME.ite ?_ (RegionCtrlRelME.pure _)
    refine RegionCtrlRelME.bind ctx.hP_step
      (RegionCtrlRelME.bind ctx.hP_step
        (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun i _ => ?_)
        fun _ => RegionCtrlRelME.pure _)
      fun _ => RegionCtrlRelME.pure _
    refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
    · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    refine RegionCtrlRelME.bind ctx.hP_step ?_ fun data => ?_
    · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    refine RegionCtrlRelME.bind ctx.hP_step
      (RegionCtrlRelME.bind ctx.hP_step
        (RegionCtrlRelME.lift (vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
          ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ load_width_bytes hw _ false false false))
        fun r => by cases r with
          | Err _ => exact RegionCtrlRelME.throw _
          | Ok b => cases b
                    · exact RegionCtrlRelME.internal_error _ _ _
                    · exact RegionCtrlRelME.pure _)
      fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  · refine RegionCtrlRelME.bind ctx.hP_step
      (RegionCtrlRelME.bind ctx.hP_step
        (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun j _ => ?_)
        fun _ => RegionCtrlRelME.pure _)
      fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    refine RegionCtrlRelME.bind ctx.hP_step ?_ fun vs3_val => ?_
    · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    refine RegionCtrlRelME.bind ctx.hP_step
      (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun i _ => ?_)
      fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
    · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    refine RegionCtrlRelME.bind ctx.hP_step
      (RegionCtrlRelME.bind ctx.hP_step
        (RegionCtrlRelME.lift (vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
          ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ load_width_bytes hw _ false false false))
        fun r => by cases r with
          | Err _ => exact RegionCtrlRelME.throw _
          | Ok b => cases b
                    · exact RegionCtrlRelME.internal_error _ _ _
                    · exact RegionCtrlRelME.pure _)
      fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)

private theorem process_vm_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (vd_or_vs3 : vregidx) (rs1 : regidx) (num_elem evl : Nat) (op : vmlsop) :
    RegionCtrlRel P SandboxPAddr (process_vm vd_or_vs3 rs1 num_elem evl op) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold process_vm
  refine RegionCtrlRelME.run ?_
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.bind ctx.hP_step ?_ fun vd_val => ?_
  · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  dsimp only
  refine RegionCtrlRelME.bind ctx.hP_step
    (RegionCtrlRelME.forIn_intRange ctx.hP_step _ _ _ fun i _ => ?_)
    fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
  refine RegionCtrlRelME.ite ?_ ?_
  · refine RegionCtrlRelME.bind ctx.hP_step ?_
      fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    refine RegionCtrlRelME.bind ctx.hP_step ?_ fun _ => ?_
    · exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    cases op with
    | VLM =>
      simp only [show (vmlsop.VLM == vmlsop.VLM) = true from rfl, ↓reduceIte]
      refine RegionCtrlRelME.bind ctx.hP_step
        (RegionCtrlRelME.lift (pureCtrlRel_vmem_read ctx.hdu ctx.hplat rs1 _ 1 (.Read .Data) false false false).toRegionCtrlRel)
        fun r => by cases r with
          | Err _ => exact RegionCtrlRelME.throw _
          | Ok elem => exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    | VSM =>
      simp only [show (vmlsop.VSM == vmlsop.VLM) = false from rfl,
                 show (vmlsop.VSM == vmlsop.VSM) = true from rfl,
                 Bool.false_eq_true, ↓reduceIte]
      refine RegionCtrlRelME.bind ctx.hP_step
        (RegionCtrlRelME.lift (vmem_write_regionCtrlRel ctx.hdu ctx.htag ctx.hplat ctx.hgran ctx.hP_step
          ctx.hP_bdd ctx.hP_trans ctx.hva_bound rs1 _ 1 (by unfold ValidMemWidth; decide)
          _ false false false))
        fun r => by cases r with
          | Err _ => exact RegionCtrlRelME.throw _
          | Ok b => cases b
                    · exact RegionCtrlRelME.internal_error _ _ _
                    · exact RegionCtrlRelME.pure _
  · refine RegionCtrlRelME.bind ctx.hP_step ?_
      fun _ => PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    cases op with
    | VLM =>
      simp only [show (vmlsop.VLM == vmlsop.VLM) = true from rfl, ↓reduceIte]
      exact PureCtrlRelME.toRegionCtrlRelME (by pure_ctrl_auto)
    | VSM =>
      simp only [show (vmlsop.VSM == vmlsop.VLM) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact RegionCtrlRelME.pure _

private theorem execute_VSSEGTYPE_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    RegionCtrlRel P SandboxPAddr (execute_VSSEGTYPE nf vm rs1 width vs3) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold execute_VSSEGTYPE
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.sail_assert _ _).toRegionCtrlRel fun _ => ?_
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun ill => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  cases ill
  · exact process_vsseg_regionCtrlRel ctx _ _ _ _ (vlewidth_bytesnumber_valid width) _ _ _
  · exact RegionCtrlRel.pure _

private theorem execute_VSSSEGTYPE_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : BitVec 3) (vm : BitVec 1) (rs2 rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    RegionCtrlRel P SandboxPAddr (execute_VSSSEGTYPE nf vm rs2 rs1 width vs3) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold execute_VSSSEGTYPE
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.sail_assert _ _).toRegionCtrlRel fun _ => ?_
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun ill => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  cases ill
  · exact process_vssseg_regionCtrlRel ctx _ _ _ _ (vlewidth_bytesnumber_valid width) _ _ _ _
  · exact RegionCtrlRel.pure _

private theorem execute_VSUXSEGTYPE_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    RegionCtrlRel P SandboxPAddr (execute_VSUXSEGTYPE nf vm vs2 rs1 width vs3) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  intro s res s' hPs hrun
  unfold execute_VSUXSEGTYPE at hrun
  sail_step hrun => dp, s1, hdp
  have hst1 : RegionCtrlStep SandboxPAddr s s1 :=
    (by pure_ctrl_auto : PureCtrlRel (get_sew_pow ())).toRegionCtrlRel s dp s1 hPs hdp
  have hP1 := ctx.hP_step s s1 hPs hst1
  sail_step hrun => db, s2, hdb
  obtain ⟨hs2, hvalid⟩ := get_sew_bytes_valid s1 db s2 hdb
  rw [hs2] at hrun
  refine hst1.trans ?_
  refine (RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)) fun _ =>
    RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)) fun _ =>
    RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.sail_assert _ _).toRegionCtrlRel fun _ =>
    RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)) fun ill =>
      by cases ill
         · exact process_vsxseg_regionCtrlRel ctx _ _ _ _ _ hvalid _ _ _ _ _ 1
         · exact RegionCtrlRel.pure _) s1 res s' hP1 hrun

private theorem execute_VSOXSEGTYPE_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    RegionCtrlRel P SandboxPAddr (execute_VSOXSEGTYPE nf vm vs2 rs1 width vs3) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  intro s res s' hPs hrun
  unfold execute_VSOXSEGTYPE at hrun
  sail_step hrun => dp, s1, hdp
  have hst1 : RegionCtrlStep SandboxPAddr s s1 :=
    (by pure_ctrl_auto : PureCtrlRel (get_sew_pow ())).toRegionCtrlRel s dp s1 hPs hdp
  have hP1 := ctx.hP_step s s1 hPs hst1
  sail_step hrun => db, s2, hdb
  obtain ⟨hs2, hvalid⟩ := get_sew_bytes_valid s1 db s2 hdb
  rw [hs2] at hrun
  refine hst1.trans ?_
  refine (RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)) fun _ =>
    RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)) fun _ =>
    RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.sail_assert _ _).toRegionCtrlRel fun _ =>
    RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)) fun ill =>
      by cases ill
         · exact process_vsxseg_regionCtrlRel ctx _ _ _ _ _ hvalid _ _ _ _ _ 3
         · exact RegionCtrlRel.pure _) s1 res s' hP1 hrun

private theorem execute_VSRETYPE_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (nf : BitVec 3) (rs1 : regidx) (vs3 : vregidx) :
    RegionCtrlRel P SandboxPAddr (execute_VSRETYPE nf rs1 vs3) := by
  unfold execute_VSRETYPE
  refine RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.sail_assert _ _).toRegionCtrlRel fun _ => ?_
  split
  · exact RegionCtrlRel.pure _
  · exact process_vsre_regionCtrlRel ctx _ 1 (by unfold ValidMemWidth; decide) _ _ _

private theorem execute_VMTYPE_regionCtrlRel {P Auth SandboxVAddr SandboxPAddr}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (rs1 : regidx) (vd_or_vs3 : vregidx) (op : vmlsop) :
    RegionCtrlRel P SandboxPAddr (execute_VMTYPE rs1 vd_or_vs3 op) := by
  have hdu := ctx.hdu; have htag := ctx.htag; have hplat := ctx.hplat
  unfold execute_VMTYPE
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun _ => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  refine RegionCtrlRel.bind ctx.hP_step ?_ fun ill => ?_
  · exact PureCtrlRel.toRegionCtrlRel (by pure_ctrl_auto)
  cases ill
  · refine RegionCtrlRel.bind ctx.hP_step (PureCtrlRel.sail_assert _ _).toRegionCtrlRel fun _ => ?_
    exact process_vm_regionCtrlRel ctx _ _ _ _ _
  · exact RegionCtrlRel.pure _

/-! ### 3c. O(1) Full-ISA `RegionCtrlRel` Dispatcher (346 Instructions) -/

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

/-- O(1) lookup table for all 21 store instructions proved in `CtrlAndMemSafety`.
    Maps `execute_<OP>` to `(thmName, needsValidWidth)`. -/
private def regionStoreTable : Std.HashMap Name (Name × Bool) :=
  Std.HashMap.ofList [
    (``LeanRV64D.Functions.execute_STORE, (``execute_STORE_regionCtrlRel, true)),
    (``LeanRV64D.Functions.execute_STORE_FP, (``execute_STORE_FP_regionCtrlRel, true)),
    (``LeanRV64D.Functions.execute_STORECON, (``execute_STORECON_regionCtrlRel, true)),
    (``LeanRV64D.Functions.execute_AMO, (``execute_AMO_regionCtrlRel, true)),
    (``LeanRV64D.Functions.execute_ZICBOZ, (``execute_ZICBOZ_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_SW, (``execute_C_SW_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_SD, (``execute_C_SD_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_SWSP, (``execute_C_SWSP_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_SDSP, (``execute_C_SDSP_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_SB, (``execute_C_SB_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_SH, (``execute_C_SH_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_FSW, (``execute_C_FSW_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_FSD, (``execute_C_FSD_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_FSWSP, (``execute_C_FSWSP_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_C_FSDSP, (``execute_C_FSDSP_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_VSSEGTYPE, (``execute_VSSEGTYPE_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_VSSSEGTYPE, (``execute_VSSSEGTYPE_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_VSUXSEGTYPE, (``execute_VSUXSEGTYPE_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_VSOXSEGTYPE, (``execute_VSOXSEGTYPE_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_VSRETYPE, (``execute_VSRETYPE_regionCtrlRel, false)),
    (``LeanRV64D.Functions.execute_VMTYPE, (``execute_VMTYPE_regionCtrlRel, false))
  ]

private def dispatchRegionCtrlImpl (ctxTerm validTerm : Syntax) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let tFn := target.getAppFn
    let tArgs := target.getAppArgs
    if !tFn.isConstOf ``RegionCtrlRel || tArgs.size < 4 then return
    let pExpr := tArgs[0]!
    let spExpr := tArgs[1]!
    let mExpr := tArgs[3]!.consumeMData
    let mFn := mExpr.getAppFn
    let mArgs := mExpr.getAppArgs
    if mFn.isConstOf ``Pure.pure || mFn.isConstOf ``EStateM.pure then
      let valExpr := mArgs[mArgs.size - 1]!
      let prf ← mkAppOptM ``RegionCtrlRel.pure #[some pExpr, some spExpr, none, some valExpr]
      goal.assign prf
      return
    let some c := mFn.constName? | return
    let env ← getEnv
    let ctxExpr ← Term.elabTerm ctxTerm none
    if let some thmName := (pureCtrlExt.getState env)[c]? then
      let hdu ← mkAppM ``RegionStoreCtx.hdu #[ctxExpr]
      let htag ← mkAppM ``RegionStoreCtx.htag #[ctxExpr]
      let hplat ← mkAppM ``RegionStoreCtx.hplat #[ctxExpr]
      let pcPrf ← mkAppM thmName (#[hdu, htag, hplat] ++ mArgs)
      let prf ← mkAppOptM ``PureCtrlRel.toRegionCtrlRel #[some pExpr, some spExpr, none, some mExpr, some pcPrf]
      goal.assign prf
      return
    if let some (thmName, needsValid) := regionStoreTable[c]? then
      let prf ←
        if needsValid then
          let hw ← Term.elabTerm validTerm none
          if c == ``LeanRV64D.Functions.execute_STORE then
            mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, hw]
          else if c == ``LeanRV64D.Functions.execute_STORE_FP then
            mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, hw]
          else if c == ``LeanRV64D.Functions.execute_STORECON then
            mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, mArgs[4]!, hw, mArgs[5]!]
          else -- execute_AMO
            mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, mArgs[4]!, mArgs[5]!, hw, mArgs[6]!]
        else
          mkAppM thmName (#[ctxExpr] ++ mArgs)
      goal.assign prf
      return

elab "dispatch_region_ctrl_o1 " ctxTerm:term ", " validTerm:term : tactic =>
  dispatchRegionCtrlImpl ctxTerm validTerm

end RegionCtrlDispatch

/-- Every instruction outside the 4 privileged instructions (`MRET`, `SRET`, `CSRReg`, `CSRImm`),
    the 2 TLB-flush instructions (`SFENCE_VMA`, `SINVAL_VMA`), and the 34 unprivileged CHERI
    capability instructions preserves `NonCapStep`, `CtrlRegsEq`, `TlbEq`, and
    `MemTagsEqOutside SandboxPAddr`. -/
theorem execute_all_non_priv_non_cap_non_sfence_regionCtrlRel
    {P : State → Prop} {Auth : AuthoritySet} {SandboxVAddr SandboxPAddr : BitVec 64 → Prop}
    (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
    (instr : instruction)
    (hnp : isPrivInstr instr = false)
    (hnf : isTlbFlushInstr instr = false)
    (hnc : isCheriUnprivInstr instr = false)
    (hvalid : ValidMemWidthInstr instr) :
    RegionCtrlRel P SandboxPAddr (execute instr) := by
  cases instr <;> (rename_i sub; cases sub)
  all_goals first
    | (simp [isPrivInstr] at hnp; done)
    | (simp [isTlbFlushInstr] at hnf; done)
    | (simp [isCheriUnprivInstr] at hnc; done)
    | (dsimp only [LeanRV64D.Functions.execute]; dispatch_region_ctrl_o1 ctx, hvalid)

/-! ### 4. TLB Flush Preservation -/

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
