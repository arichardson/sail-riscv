/-
  CheriProofs.SandboxConfidentiality
  ==================================
  Sandbox read confidentiality (non-interference across out-of-sandbox RAM
  bytes and capability tags) over Sail's RV64D+CHERI model under Svade
  (`Functions.plat_enable_dirty_update = false`).

  Builds cleanly as a leaf module on `CheriProofs.LowEqAuto` and
  `CheriProofs.Sandboxing` without modifying any existing proof file.

  Key headline theorems:
  - `translateAddr_lowEq`
  - `read_ram_nonInterf`
  - `fetch_nonInterf`
  - `execute_all_nonInterf`
  - `try_step_sandbox_confidentiality`
  - `user_sandbox_confidentiality_until_exit`
  - `supervisor_sandbox_confidentiality_until_exit`
  - `user_sandbox_confidentiality_with_handlers`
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
open Privilege PointerMode ExecutionResult Step
open virtaddr physaddr

/-! ### 0. Read/Fetch Authority, Confidentiality Context, and `SafeNonInterf` -/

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

/-- Physical address regions `P` and `Q` are disjoint. -/
def DisjointPAddr (P Q : BitVec 64 → Prop) : Prop :=
  ∀ pa, P pa → ¬ Q pa

/-- Bundled confidentiality context extending `SandboxCtx` with a disjoint
    secret physical region whose page-table tree is also protected. -/
structure ConfCtx (SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop)
    (Auth : AuthoritySet) (s0 : State) : Prop where
  sandbox : SandboxCtx SandboxVAddr SandboxPAddr Auth s0
  disjoint : DisjointPAddr SandboxPAddr SecretPAddr
  secretPtProtected : PtTreeProtected SecretPAddr s0
  readFetchBound : AuthReadFetchBoundedToVAddr Auth SandboxVAddr
  externNi : ExternNonInterf SecretPAddr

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

theorem SafeNonInterfP.pure {P : State → Prop} {S : BitVec 64 → Prop} {α : Type} (a : α) :
    SafeNonInterfP P S (Pure.pure a : SailM α) :=
  fun _ s2 _ _ hP hlow h => by
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h
    exact ⟨hP, s2, rfl, hlow⟩

theorem SafeNonInterfP.bind {P : State → Prop} {S : BitVec 64 → Prop} {α β : Type}
    {m : SailM α} {f : α → SailM β}
    (hm : SafeNonInterfP P S m) (hf : ∀ a, SafeNonInterfP P S (f a)) :
    SafeNonInterfP P S (m >>= f) :=
  fun s1 s2 b s1' hP hlow hrun => by
    sail_step hrun => a, sm1, h1
    obtain ⟨hPm, sm2, h2, hlow_m⟩ := hm s1 s2 a sm1 hP hlow h1
    obtain ⟨hP', s2', h3, hlow'⟩ := hf a sm1 sm2 b s1' hPm hlow_m hrun
    exact ⟨hP', s2', by rw [esm_bind_ok h2]; exact h3, hlow'⟩

theorem SafeNonInterfP.ite {P : State → Prop} {S : BitVec 64 → Prop} {α : Type}
    {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → SafeNonInterfP P S t) (he : ¬ c → SafeNonInterfP P S e) :
    SafeNonInterfP P S (if c then t else e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem SafeNonInterfP.of_pureCtrl_lowEq {P : State → Prop} {S : BitVec 64 → Prop} {α : Type}
    {SandboxPAddr : BitVec 64 → Prop} {m : SailM α}
    (hP_step : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    (hpc : PureCtrlRel m) (hle : LowEqRel S m) :
    SafeNonInterfP P S m :=
  fun s1 s2 a s1' hP hlow hrun =>
    ⟨hP_step s1 s1' hP ((hpc s1 a s1' hrun).toRegion SandboxPAddr),
     hle s1 s2 a s1' hlow hrun⟩

theorem SafeNonInterfP.of_regionCtrl_lowEq {P : State → Prop} {S : BitVec 64 → Prop} {α : Type}
    {SandboxPAddr : BitVec 64 → Prop} {m : SailM α}
    (hP_step : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    (hrc : RegionCtrlRel P SandboxPAddr m) (hle : LowEqRel S m) :
    SafeNonInterfP P S m :=
  fun s1 s2 a s1' hP hlow hrun =>
    ⟨hP_step s1 s1' hP (hrc s1 a s1' hP hrun),
     hle s1 s2 a s1' hlow hrun⟩

theorem SafeNonInterfP.weaken {P : State → Prop} {S : BitVec 64 → Prop} {α : Type}
    {m : SailM α} (h : SafeNonInterfP P S m) : SafeNonInterf P S m :=
  fun s1 s2 a s1' hP hlow hrun => (h s1 s2 a s1' hP hlow hrun).2

theorem SafeNonInterf.bind {P : State → Prop} {S : BitVec 64 → Prop} {α β : Type}
    {m : SailM α} {f : α → SailM β}
    (hm : SafeNonInterfP P S m) (hf : ∀ a, SafeNonInterf P S (f a)) :
    SafeNonInterf P S (m >>= f) :=
  fun s1 s2 b s1' hP hlow hrun => by
    sail_step hrun => a, sm1, h1
    obtain ⟨hPm, sm2, h2, hlow_m⟩ := hm s1 s2 a sm1 hP hlow h1
    obtain ⟨s2', h3, hlow'⟩ := hf a sm1 sm2 b s1' hPm hlow_m hrun
    exact ⟨s2', by rw [esm_bind_ok h2]; exact h3, hlow'⟩

theorem SafeNonInterfPME.pure {P : State → Prop} {S : BitVec 64 → Prop} {ε α : Type} (a : α) :
    SafeNonInterfPME P S (Pure.pure a : SailME ε α) :=
  SafeNonInterfP.pure (Except.ok a)

theorem SafeNonInterfPME.throw {P : State → Prop} {S : BitVec 64 → Prop} {ε α : Type} (e : ε) :
    SafeNonInterfPME P S (SailME.throw e : SailME ε α) :=
  SafeNonInterfP.pure (Except.error (Sum.inr e))

theorem SafeNonInterfPME.throw_bind {P : State → Prop} {S : BitVec 64 → Prop} {ε α β : Type}
    (e : ε) (f : α → SailME ε β) :
    SafeNonInterfPME P S ((SailME.throw e : SailME ε α) >>= f) :=
  fun s1 s2 r s1' hP hlow hrun => by
    change EStateM.run (Pure.pure (Except.error (Sum.inr e))) s1 = .ok r s1' at hrun
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun
    exact ⟨hP, s2, rfl, hlow⟩

theorem SafeNonInterfPME.internal_error {P : State → Prop} {S : BitVec 64 → Prop} {ε α : Type}
    (file : String) (line : Int) (s : String) :
    SafeNonInterfPME P S (LeanRV64D.Functions.internal_error file line s : SailME ε α) :=
  fun _ _ _ _ _ _ h => False.elim (internal_error_not_ok h)

theorem SafeNonInterfPME.lift {P : State → Prop} {S : BitVec 64 → Prop} {ε α : Type}
    {m : SailM α} (hm : SafeNonInterfP P S m) :
    SafeNonInterfPME P S (liftM m : SailME ε α) :=
  SafeNonInterfP.bind hm fun a => SafeNonInterfP.pure (Except.ok a)

theorem SafeNonInterfPME.bind {P : State → Prop} {S : BitVec 64 → Prop} {ε α β : Type}
    {m : SailME ε α} {f : α → SailME ε β}
    (hm : SafeNonInterfPME P S m) (hf : ∀ a, SafeNonInterfPME P S (f a)) :
    SafeNonInterfPME P S (m >>= f) :=
  SafeNonInterfP.bind hm fun r => by
    cases r with
    | error e => exact SafeNonInterfP.pure (Except.error e)
    | ok a => exact hf a

theorem SafeNonInterfPME.run {P : State → Prop} {S : BitVec 64 → Prop} {ε : Type}
    {m : SailME ε ε} (hm : SafeNonInterfPME P S m) :
    SafeNonInterfP P S (SailME.run m) :=
  SafeNonInterfP.bind hm fun r => by
    cases r with
    | error e =>
      cases e with
      | inl err => exact fun _ _ _ _ _ _ h => by cases h
      | inr v => exact SafeNonInterfP.pure v
    | ok a => exact SafeNonInterfP.pure a

theorem SafeNonInterfPME.ite {P : State → Prop} {S : BitVec 64 → Prop} {ε α : Type}
    {c : Prop} [Decidable c] {t e : SailME ε α}
    (ht : c → SafeNonInterfPME P S t) (he : ¬ c → SafeNonInterfPME P S e) :
    SafeNonInterfPME P S (if c then t else e) :=
  SafeNonInterfP.ite ht he

theorem SafeNonInterfPME.forIn'_intRange {P : State → Prop} {S : BitVec 64 → Prop} {ε β : Type}
    (r : _root_.IntRange) (init : β)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (hf : ∀ i hi b, SafeNonInterfPME P S (f i hi b)) :
    SafeNonInterfPME P S (ForIn'.forIn' r init f) := by
  intro s1 s2 res s1' hP hlow hrun
  have go : ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      ∀ s1 s2 out s1', P s1 → LowEq S s1 s2 →
        (ExceptT.run (_root_.IntRange.forIn'.loop r f b i hs)).run s1 = .ok out s1' →
        P s1' ∧ ∃ s2', (ExceptT.run (_root_.IntRange.forIn'.loop r f b i hs)).run s2 = .ok out s2' ∧ LowEq S s1' s2' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b i hs hk s1 s2 out s1' hP hlow hl
      unfold _root_.IntRange.forIn'.loop at hl ⊢
      by_cases hmem : i ∈ r
      · simp only [hmem, ↓reduceDIte] at hl ⊢
        sail_step hl => e1, sm1, hsm1
        obtain ⟨hPm, sm2, hsm2, hlow_m⟩ := hf i hmem b s1 s2 e1 sm1 hP hlow hsm1
        cases e1 with
        | error e =>
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
          refine ⟨hPm, sm2, ?_, hlow_m⟩
          dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
          rw [show (f i hmem b) s2 = .ok (Except.error e) sm2 from hsm2]; rfl
        | ok step =>
          cases step with
          | done b' =>
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
            refine ⟨hPm, sm2, ?_, hlow_m⟩
            dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
            rw [show (f i hmem b) s2 = .ok (Except.ok (ForInStep.done b')) sm2 from hsm2]; rfl
          | yield b' =>
            have hpos := r.step_pos
            have hlt : (if r.step > 0 then (r.stop - (i + r.step) + 1).toNat
                        else (i + r.step - r.stop + 1).toNat) < k := by
              by_cases hgt : r.step > 0
              · simp only [hgt, ↓reduceIte] at hk ⊢
                have hm : r.start ≤ i ∧ i ≤ r.stop := by simpa [Membership.mem, hgt] using hmem.1
                omega
              · simp only [hgt, ↓reduceIte] at hk ⊢
                have hm : r.stop ≤ i ∧ i ≤ r.start := by simpa [Membership.mem, hgt] using hmem.1
                omega
            obtain ⟨hP', s2', hrec, hlow'⟩ := ih _ hlt b' (i + r.step) _ rfl sm1 sm2 out s1' hPm hlow_m hl
            refine ⟨hP', s2', ?_, hlow'⟩
            dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
            rw [show (f i hmem b) s2 = .ok (Except.ok (ForInStep.yield b')) sm2 from hsm2]; exact hrec
      · simp only [hmem, ↓reduceDIte] at hl ⊢
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
        exact ⟨hP, s2, rfl, hlow⟩
  exact go _ init r.start (by simp) rfl s1 s2 res s1' hP hlow hrun

theorem SafeNonInterfPME.forIn_intRange {P : State → Prop} {S : BitVec 64 → Prop} {ε β : Type}
    (r : _root_.IntRange) (init : β) (f : Int → β → SailME ε (ForInStep β))
    (hf : ∀ i b, SafeNonInterfPME P S (f i b)) :
    SafeNonInterfPME P S (ForIn.forIn r init f) :=
  SafeNonInterfPME.forIn'_intRange r init (fun i _ b => f i b) (fun i _ b => hf i b)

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
      have hpchk2 := phys_access_check_congr hlow.ctrlRegsEq.symm _ _ _ _ _ _ hpchk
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
          have hmmio2 := within_mmio_readable_congr hlow.ctrlRegsEq.symm _ _ hmmio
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
  have hp2 := cur_privilege_ctrl_congr (s0 := s2) (s := s1) (by rw [hlow.regs]) (by rw [hlow.regs]) hp
  have hep2 := effectivePrivilege_congr hlow.ctrlRegsEq.symm typ (m0 := m) (m := m) p (hlow.regs ▸ hgm) hgm hep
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
  have hp2 := cur_privilege_ctrl_congr (s0 := s2) (s := s1) (by rw [hlow.regs]) (by rw [hlow.regs]) hp
  have hep2 := effectivePrivilege_congr hlow.ctrlRegsEq.symm typ (m0 := m) (m := m) p (hlow.regs ▸ hgm) hgm hep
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

/-! ### 2. Page-Table Protection Transfer & `translateAddr_lowEq` -/

private theorem pureSail_translationException' (ac : AccessType ext_access_type)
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

private theorem pbmt_enc_backwards_transfer' (b : BitVec 2) {s s0 : State} {pb : PBMT}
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

private theorem get_pte_pbmt_transfer' (ext : Option (BitVec 10)) {s s0 : State} {pb : PBMT}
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
    exact pbmt_enc_backwards_transfer' (_get_PTE_Ext_PBMT ext_pte) h

private theorem stateEq_get_pte_pbmt' (ext : Option (BitVec 10)) (s : State) (pb : PBMT) (s' : State)
    (h : (get_pte_pbmt ext).run s = .ok pb s') : s' = s := by
  unfold get_pte_pbmt at h
  cases ext with
  | none => exact (pure_ok_iff.mp h).2.symm
  | some ext_pte =>
    sail_step h => _, _, ha_p
    rw [(sail_assert_ok_elim ha_p).2] at h
    have hb : _get_PTE_Ext_PBMT ext_pte = 0#2 ∨ _get_PTE_Ext_PBMT ext_pte = 1#2 ∨
              _get_PTE_Ext_PBMT ext_pte = 2#2 ∨ _get_PTE_Ext_PBMT ext_pte = 3#2 := by
      have := (_get_PTE_Ext_PBMT ext_pte).isLt
      by_cases h0 : (_get_PTE_Ext_PBMT ext_pte).toNat = 0; · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      by_cases h1 : (_get_PTE_Ext_PBMT ext_pte).toNat = 1; · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by change _ = 1; omega)))
      by_cases h2 : (_get_PTE_Ext_PBMT ext_pte).toNat = 2; · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by change _ = 2; omega))))
      exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by change _ = 3; omega))))
    rcases hb with h0 | h1 | h2 | h3
    · rw [h0] at h; exact (pure_ok_iff.mp h).2.symm
    · rw [h1] at h; exact (pure_ok_iff.mp h).2.symm
    · rw [h2] at h; exact (pure_ok_iff.mp h).2.symm
    · rw [h3] at h
      simp [pbmt_enc_backwards, sail_assert, PreSail.sail_assert, Bind.bind, EStateM.run, EStateM.bind,
            EStateM.throw, throw, throwThe, MonadExceptOf.throw] at h

/-- Congruence for `read_pte` (which passes `read_meta = false`, so it only reads raw RAM bytes). -/
private theorem read_pte_congr' {SandboxPAddr : BitVec 64 → Prop} {s0 s : State}
    (hctrl : CtrlRegsEq s0 s)
    (hbytes_eq : ∀ addr : BitVec 64, ¬ SandboxPAddr addr → s.mem[addr.toNat]? = s0.mem[addr.toNat]?)
    (pa : physaddr) (pteSize : Nat)
    (hout : PteOutside SandboxPAddr s0 pa pteSize)
    {res : Result (BitVec (8 * pteSize)) ExceptionType}
    (hrun : (read_pte pa pteSize).run s = .ok res s) :
    (read_pte pa pteSize).run s0 = .ok res s0 := by
  cases pa with | Physaddr addr =>
  obtain ⟨hmmio0, hnowrap, houtside⟩ := hout
  unfold read_pte mem_read_priv mem_read_priv_meta at hrun ⊢
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure] at hrun ⊢
  sail_step hrun => inner, si, hinner
  have hsi : si = s := stateEq_checked_mem_read_no_meta _ _ _ _ _ _ _ _ s inner si hinner
  subst si
  have hinner0 : (checked_mem_read (.Read .Data) .Supervisor .PMA (Physaddr addr) pteSize false false false false).run s0 =
      .ok inner s0 := by
    unfold checked_mem_read at hinner ⊢
    simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hinner ⊢
    sail_step hinner => pac, spac, hpac
    have hspac : spac = s := stateEq_phys_access_check _ _ _ _ _ _ s pac spac hpac
    subst spac
    rw [esm_bind_ok (phys_access_check_congr hctrl _ _ _ _ _ _ hpac)]
    cases pac with
    | some e => exact (pure_ok_iff.mp hinner).1 ▸ rfl
    | none =>
      sail_step hinner => mr, smr, hmr
      have hsmr : smr = s := stateEq_within_mmio_readable _ _ s mr smr hmr
      subst smr
      have hmr_false : mr = false := by
        have hmr0 := within_mmio_readable_congr hctrl (Physaddr addr) pteSize hmr
        rw [hmmio0] at hmr0; cases hmr0; rfl
      subst hmr_false
      simp only [esm_bind_ok hmmio0, Bool.false_eq_true, ↓reduceIte] at hinner ⊢
      unfold ext_check_phys_mem_read phys_mem_read read_kind_of_flags read_ram
        LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hinner ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hinner ⊢
      sail_step hinner => rb, srb, hrb
      sail_step hrb => raw, sraw, hraw
      sail_step hraw => val, sval, hval
      have hsval : sval = s := readBytes_stateEq pteSize addr.toNat s val sval hval
      subst sval
      have hmem_range : ∀ i < pteSize, s.mem[addr.toNat + i]? = s0.mem[addr.toNat + i]? := by
        intro i hi
        have hlt : addr.toNat + i < 2 ^ 64 := by
          simp only [bits_of_physaddr] at hnowrap
          omega
        have htn : (BitVec.ofNat 64 (addr.toNat + i)).toNat = addr.toNat + i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        simpa [htn] using hbytes_eq (BitVec.ofNat 64 (addr.toNat + i)) (houtside i hi)
      have hval0 := (readBytes_congr pteSize addr.toNat s s0 hmem_range val).mp hval
      obtain ⟨hraw_val, hsraw_eq⟩ := pure_ok_iff.mp hraw
      subst hsraw_eq
      cases raw with
      | Err u => cases hrb
      | Ok vp =>
        rcases vp with ⟨v_p, m_p⟩
        obtain ⟨hraw_eq, hsrb_eq⟩ := pure_ok_iff.mp hrb
        subst hsrb_eq
        obtain ⟨hinner_eq, _⟩ := pure_ok_iff.mp hinner
        cases hraw_val
        have hread0 : (do let value ← PreSail.readBytes pteSize addr.toNat; Pure.pure (@Ok _ Arch.abort value) : SailM _).run s0 =
            .ok (Ok (v_p, m_p)) s0 := by
          rw [esm_bind_ok hval0]; rfl
        rw [← hinner_eq, ← hraw_eq, esm_bind_ok (by rw [esm_bind_ok hread0]; rfl)]
        rfl
  rw [esm_bind_ok hinner0]
  obtain ⟨hr, _⟩ := pure_ok_iff.mp hrun
  exact hr ▸ rfl

/-- If a page-table tree rooted at `(sv_width, pt_base, level)` in `s0` keeps every
    reachable PTE outside both `SandboxPAddr` and `SecretPAddr`, then after any
    transition preserving `CtrlRegsEq` and `MemTagsEqOutside SandboxPAddr`, every
    reachable PTE in `s1` remains outside `SecretPAddr`. -/
theorem ptTreeProtectedAt_transfer {SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {s0 s1 : State}
    (hctrl : CtrlRegsEq s0 s1)
    (hmem : MemTagsEqOutside SandboxPAddr s0 s1)
    (sv_width pt_base : Nat) :
    ∀ level,
      PtTreeProtectedAt SandboxPAddr s0 sv_width pt_base level →
      PtTreeProtectedAt SecretPAddr s0 sv_width pt_base level →
      PtTreeProtectedAt SecretPAddr s1 sv_width pt_base level := by
  have hout_tr : ∀ pa sz, PteOutside SecretPAddr s0 pa sz → PteOutside SecretPAddr s1 pa sz :=
    fun pa sz ⟨hm, hn, ho⟩ => ⟨within_mmio_readable_congr hctrl.symm pa sz hm, hn, ho⟩
  intro level
  induction level generalizing pt_base with
  | zero => exact fun _ hs idx hi => hout_tr _ _ (hs idx hi)
  | succ lvl ih =>
    intro hsb hsec idx hi
    obtain ⟨hsb_o, hsb_n⟩ := hsb idx hi
    obtain ⟨hsec_o, hsec_n⟩ := hsec idx hi
    refine ⟨hout_tr _ _ hsec_o, fun pte s' hpr hinv hptr => ?_⟩
    have hs' : s' = s1 := stateEq_read_pte _ _ _ _ _ hpr
    subst s'
    have hpr0 := read_pte_congr' hctrl (fun a ha => hmem.memEqOutside a ha) _ _ hsb_o hpr
    have hinv0 := pte_is_invalid_congr hctrl _ _ hinv
    exact ih _ (hsb_n pte s0 hpr0 hinv0 hptr) (hsec_n pte s0 hpr0 hinv0 hptr)

/-- Under Svade (`plat_enable_dirty_update = false`), if `s0`'s page-table trees stay
    outside both `SandboxPAddr` and `SecretPAddr`, `s1` agrees with `s0` on control
    registers and RAM outside `SandboxPAddr`, and `LowEq SecretPAddr s1 s2`, then
    `translateAddr` returns the exact same result without mutating either state. -/
theorem translateAddr_lowEq {SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {s0 s1 s2 : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (hdbg01 : s1.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active)
    (hpriv01 : s1.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege)
    (hctrl01 : CtrlRegsEq s0 s1)
    (hmem01 : MemTagsEqOutside SandboxPAddr s0 s1)
    (hprot_sb : PtTreeProtected SandboxPAddr s0)
    (hprot_sec : PtTreeProtected SecretPAddr s0)
    (hlow : LowEq SecretPAddr s1 s2)
    (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (res : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s1' : State)
    (hrun : (translateAddr vAddr ac).run s1 = .ok res s1') :
    s1' = s1 ∧ (translateAddr vAddr ac).run s2 = .ok res s2 := by
  have hs1' := stateEq_translateAddr_of_svade hSvade vAddr ac s1 res s1' hrun
  subst s1'
  refine ⟨rfl, ?_⟩
  have hregs := hlow.regs
  unfold translateAddr at hrun ⊢
  simp only [pure_bind] at hrun ⊢
  sail_step hrun => m, sm, hm; obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; subst sm
  have hm2 : (readReg Register.mstatus).run s2 = .ok m s2 := readReg_eval (hregs ▸ hgm)
  rw [esm_bind_ok hm2]
  sail_step hrun => p, sp, hp; have hsp := stateEq_cur_privilege s1 p sp hp; subst sp
  have hp2 := cur_privilege_ctrl_congr (s0 := s2) (s := s1) (by rw [hregs]) (by rw [hregs]) hp
  rw [esm_bind_ok hp2]
  sail_step hrun => ep, sep, hep; have hsep := stateEq_effectivePrivilege ac m p s1 ep sep hep; subst sep
  have hep2 := effectivePrivilege_congr hlow.ctrlRegsEq.symm ac (m0 := m) (m := m) p (hregs ▸ hgm) hgm hep
  rw [esm_bind_ok hep2]
  sail_step hrun => mode, smode, hmode_r; have hsmode := stateEq_translationMode ep s1 mode smode hmode_r; subst smode
  have hmode2 := translationMode_congr hlow.ctrlRegsEq.symm ep hmode_r
  rw [esm_bind_ok hmode2]
  by_cases hbare : mode = .Bare
  · subst hbare
    simp only [show (SATPMode.Bare == SATPMode.Bare) = true by decide, ↓reduceIte] at hrun ⊢
    exact (pure_ok_iff.mp hrun).1 ▸ rfl
  · have hbare_b : (mode == SATPMode.Bare) = false := by
      cases mode <;> first | exact absurd rfl hbare | rfl
    simp only [hbare_b, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    sail_step hrun => sv_w, ssv, hsv
    have hsv_spec := pureSail_satp_mode_width_forwards mode s1 sv_w ssv hsv
    have hsv2 := (pureSail_satp_mode_width_forwards mode).transfer hsv s2
    have hssv := hsv_spec.1; subst ssv
    rw [esm_bind_ok hsv2]
    have hsw : sv_w.toNat = 32 ∨ sv_w.toNat = 39 ∨ sv_w.toNat = 48 ∨ sv_w.toNat = 57 := by
      rcases hsv_spec.2.1 with rfl | rfl | rfl | rfl <;> simp
    sail_step hrun => satp_v, ssatp, hsatp
    have hssatp := stateEq_get_satp sv_w.toNat s1 satp_v ssatp hsatp; subst ssatp
    have hsatp2 := get_satp_congr hlow.ctrlRegsEq.symm sv_w.toNat hsatp
    rw [esm_bind_ok hsatp2]
    sail_step hrun => _, sa, ha
    obtain ⟨hca, hsa⟩ := sail_assert_ok_elim ha; subst sa
    have ha2 : (sail_assert (sv_w == 32 || Functions.xlen == 64) "riscv_vmem.sail:355.36-355.37").run s2 = .ok () s2 := by
      cases h : (sv_w == 32 || Functions.xlen == 64)
      · rw [h] at hca; cases hca
      · simp only [sail_assert, PreSail.sail_assert, ↓reduceIte]; rfl
    rw [esm_bind_ok ha2]
    by_cases hcan : (bits_of_virtaddr vAddr != sign_extend (m := 64) (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) ((fun x y => x - y) sv_w 1).toNat 0)) = true
    · simp only [hcan, ↓reduceIte] at hrun ⊢
      sail_step hrun => exc, sexc, hexc
      have ⟨hsexc, _, hexct⟩ := pureSail_translationException' ac _ _ s1 exc sexc hexc
      subst sexc
      rw [esm_bind_ok (hexct s2)]
      exact (pure_ok_iff.mp hrun).1 ▸ rfl
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
      sail_step hrun => m2, sm2, hm2'; obtain ⟨hgm2, hsm2⟩ := readReg_ok_elim hm2'; subst sm2
      rw [hgm] at hgm2; cases hgm2
      sail_step hrun => m3, sm3, hm3'; obtain ⟨hgm3, hsm3⟩ := readReg_ok_elim hm3'; subst sm3
      rw [hgm] at hgm3; cases hgm3
      rw [esm_bind_ok hm2, esm_bind_ok hm2]
      sail_step hrun => tres, str, htres
      have hstr : str = s1 := by
        unfold translate at htres
        sail_step htres => lkup, slk, hlk
        rw [stateEq_lookup_TLB _ _ _ s1 lkup slk hlk] at htres
        cases lkup with
        | some pair => exact stateEq_translate_TLB_hit_svade hSvade _ _ _ _ _ _ _ _ pair.1 pair.2 s1 tres str htres
        | none => exact stateEq_translate_TLB_miss_svade hSvade _ _ _ _ _ _ _ _ _ s1 tres str htres
      subst str
      let ppn_v := BitVec.setWidth (if decide (sv_w.toNat = 32) = true then 22 else 44) (satp_to_ppn satp_v)
      let vpn_v := BitVec.setWidth (sv_w.toNat - 12)
        (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (bits_of_virtaddr vAddr) ((fun x y => x - y) sv_w 1).toNat 0)
          ((fun x y => x - y) sv_w 1).toNat Functions.pagesize_bits)
      have htres_eq : (translate sv_w.toNat (zero_extend (m := 16) (satp_to_asid satp_v))
          ppn_v vpn_v ac ep (_get_Mstatus_MXR m == 1#1) (_get_Mstatus_SUM m == 1#1) init_ext_ptw).run s2 = .ok tres s2 := by
        unfold translate at htres ⊢
        sail_step htres => lkup, slk, hlk
        have hslk := stateEq_lookup_TLB _ _ _ s1 lkup slk hlk; subst slk
        have hlk2 : (lookup_TLB sv_w.toNat (zero_extend (m := 16) (satp_to_asid satp_v)) vpn_v).run s2 = .ok lkup s2 := by
          unfold lookup_TLB at hlk ⊢
          sail_step hlk => t, st, ht; obtain ⟨hgt, hst⟩ := readReg_ok_elim ht; subst st
          rw [esm_bind_ok (readReg_eval (hregs ▸ hgt))]
          dsimp only [vpn_v]
          split at hlk
          · exact (pure_ok_iff.mp hlk).1 ▸ rfl
          · split at hlk
            · rename_i hm; simp only [hm, ↓reduceIte]; exact (pure_ok_iff.mp hlk).1 ▸ rfl
            · rename_i hm; simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte]; exact (pure_ok_iff.mp hlk).1 ▸ rfl
        rw [esm_bind_ok hlk2]
        cases lkup with
        | some pair =>
          rcases pair with ⟨idx, ent⟩
          unfold translate_TLB_hit at htres ⊢
          dsimp only at htres ⊢
          sail_step htres => pbmt, spb, hpb
          have hspb := stateEq_get_pte_pbmt' _ s1 pbmt spb hpb; subst spb
          rw [esm_bind_ok (get_pte_pbmt_transfer' _ hpb)]
          sail_step htres => okp, sop, hop
          have hsop := stateEq_pte_permission_ok _ _ _ _ _ _ _ s1 okp sop hop; subst sop
          have hop2 := pte_permission_ok_congr hlow.ctrlRegsEq.symm _ _ _ _ _ _ _ hop
          rw [esm_bind_ok hop2]
          by_cases hok : okp.1 = true
          · simp only [hok, ↓reduceIte] at htres ⊢
            sail_step htres => upd, sup, hup
            obtain ⟨hsup, hne_some⟩ := update_pte_svade_stateEq hSvade _ _ _ _ _ s1 upd.1 upd.2 sup hup; subst sup
            have hup2 := update_pte_svade_congr hSvade hlow.ctrlRegsEq.symm _ _ _ _ _ hup
            rw [esm_bind_ok hup2]
            rcases upd with ⟨u_res, ep_u⟩
            dsimp only at htres ⊢
            cases u_res with
            | Err _ => exact (pure_ok_iff.mp htres).1 ▸ rfl
            | Ok opt =>
              cases opt with
              | none => exact (pure_ok_iff.mp htres).1 ▸ rfl
              | some _ => exact absurd rfl (hne_some _)
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at htres ⊢
            exact (pure_ok_iff.mp htres).1 ▸ rfl
        | none =>
          unfold translate_TLB_miss at htres ⊢
          dsimp only at htres ⊢
          sail_step htres => ptw, sptw, hptw
          have hsptw := stateEq_pt_walk _ _ _ _ _ _ _ _ _ _ s1 ptw sptw hptw
          subst sptw
          obtain ⟨m0, hgm0⟩ := mstatus_some_of_ctrl hctrl01 hgm
          have hp0 := cur_privilege_ctrl_congr hdbg01 hpriv01 hp
          have hep0 := effectivePrivilege_congr hctrl01 ac (m0 := m0) (m := m) p hgm0 hgm hep
          have hmode0 := translationMode_congr hctrl01 ep hmode_r
          have hsv_cast : (sv_w.toNat : Int) = sv_w := by
            rcases hsv_spec.2.1 with rfl | rfl | rfl | rfl <;> decide
          have hsv0 := (pureSail_satp_mode_width_forwards mode).transfer hsv s0
          have hsatp0 := get_satp_congr hctrl01 sv_w.toNat hsatp
          have hprot_sb_at := hprot_sb ac m0 p ep mode sv_w.toNat satp_v hgm0 hp0 hep0 hmode0 hbare (hsv_cast.symm ▸ hsv0) hsatp0
          have hprot_sec_at := hprot_sec ac m0 p ep mode sv_w.toNat satp_v hgm0 hp0 hep0 hmode0 hbare (hsv_cast.symm ▸ hsv0) hsatp0
          have hprot_sec_s1 := ptTreeProtectedAt_transfer hctrl01 hmem01 sv_w.toNat (satp_to_ppn satp_v).toNat
            (svInitialLevel sv_w.toNat) hprot_sb_at hprot_sec_at
          have hprot_sec_s2 := ptTreeProtectedAt_transfer hlow.ctrlRegsEq hlow.memTags
            sv_w.toNat (satp_to_ppn satp_v).toNat (svInitialLevel sv_w.toNat) hprot_sec_s1 hprot_sec_s1
          have hppn_satp : ppn_v.toNat = (satp_to_ppn satp_v).toNat := by
            dsimp only [ppn_v]
            rw [BitVec.toNat_setWidth]
            apply Nat.mod_eq_of_lt
            have hlt := (satp_to_ppn satp_v).isLt
            exact Nat.lt_of_lt_of_eq hlt (by by_cases h32 : sv_w.toNat = 32 <;> simp [h32])
          have hlvl_eq : (if (sv_w.toNat == 32 : Bool) then 1 else if (sv_w.toNat == 39 : Bool) then 2
              else if (sv_w.toNat == 48 : Bool) then 3 else 4) = svInitialLevel sv_w.toNat := by
            rcases hsw with h | h | h | h <;> simp [h, svInitialLevel]
          rw [hlvl_eq] at hptw ⊢
          have hptw2 := pt_walk_congr (SandboxPAddr := SecretPAddr) hlow.ctrlRegsEq.symm
            (fun a ha => (hlow.memTags.memEqOutside a ha).symm)
            sv_w.toNat hsw _ ac ep _ _ (svInitialLevel sv_w.toNat) ppn_v false _
            (hppn_satp ▸ hprot_sec_s2) hptw
          rw [esm_bind_ok hptw2]
          cases ptw with
          | Err _ => exact (pure_ok_iff.mp htres).1 ▸ rfl
          | Ok out =>
            rcases out with ⟨po, ep_out⟩
            sail_step htres => pbmt, spb, hpb
            have hspb := stateEq_get_pte_pbmt' _ s1 pbmt spb hpb; subst spb
            rw [esm_bind_ok (get_pte_pbmt_transfer' _ hpb)]
            sail_step htres => upd, sup, hup
            obtain ⟨hsup, hne_some⟩ := update_pte_svade_stateEq hSvade _ _ _ _ _ s1 upd.1 upd.2 sup hup; subst sup
            have hup2 := update_pte_svade_congr hSvade hlow.ctrlRegsEq.symm _ _ _ _ _ hup
            rw [esm_bind_ok hup2]
            rcases upd with ⟨u_res, ep_u⟩
            dsimp only at htres ⊢
            cases u_res with
            | Err _ => exact (pure_ok_iff.mp htres).1 ▸ rfl
            | Ok opt =>
              cases opt with
              | none => exact (pure_ok_iff.mp htres).1 ▸ rfl
              | some _ => exact absurd rfl (hne_some _)
      rw [esm_bind_ok htres_eq]
      cases tres with
      | Ok tup => exact (pure_ok_iff.mp hrun).1 ▸ rfl
      | Err pair =>
        rcases pair with ⟨f_e, ep_e⟩
        sail_step hrun => exc, sexc, hexc
        have ⟨hsexc, _, hexct⟩ := pureSail_translationException' ac f_e ep_e s1 exc sexc hexc
        subst sexc
        rw [esm_bind_ok (hexct s2)]
        exact (pure_ok_iff.mp hrun).1 ▸ rfl

/-- In Bare translation mode (`satp.MODE = 0`), `PtTreeProtected P s0` holds vacuously. -/
theorem ptTreeProtected_of_bare (P : BitVec 64 → Prop) (s0 : State)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0) :
    PtTreeProtected P s0 :=
  fun _ _ _ effPriv _ _ _ _ _ _ hm hne _ _ => by rw [hbare effPriv] at hm; cases hm; exact absurd rfl hne

/-- Construct a `ConfCtx` in Bare translation mode with no page-table obligations. -/
theorem ConfCtx.ofBare {R SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed R)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
    (hva_bound : AuthBoundedToVAddr Auth R)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth R)
    (hread_bound : AuthReadFetchBoundedToVAddr Auth R)
    (hdisj : DisjointPAddr R SecretPAddr)
    (heni : ExternNonInterf SecretPAddr) :
    ConfCtx R R SecretPAddr Auth s0 :=
  ⟨SandboxCtx.ofBare hSvade htag hplat hgran hbare hva_bound hwrite_bound,
   hdisj, ptTreeProtected_of_bare SecretPAddr s0 hbare, hread_bound, heni⟩

/-! ### 3. `ext_data_get_addr_read_spec`, `vmem_read`, `vmem_write`, and `fetch` -/

private theorem subpage_of_aligned_dvd_4096' {addr : BitVec 64} {bytes : Nat}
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

private theorem validWidth_pos {w : Nat} (hw : ValidMemWidth w) : 0 < w := by
  rcases hw with rfl | rfl | rfl | rfl <;> decide

private theorem validWidth_le_16 {w : Nat} (hw : ValidMemWidth w) : w ≤ 16 := by
  rcases hw with rfl | rfl | rfl | rfl <;> decide

private theorem validWidth_dvd_4096 {w : Nat} (hw : ValidMemWidth w) : w ∣ 4096 := by
  rcases hw with rfl | rfl | rfl | rfl <;> decide

private theorem subpage_of_aligned_validWidth' {addr : BitVec 64} {bytes : Nat}
    (hb : ValidMemWidth bytes) (hdvd : bytes ∣ addr.toNat) :
    addr.toNat % 4096 + bytes ≤ 4096 :=
  subpage_of_aligned_dvd_4096' (validWidth_dvd_4096 hb) hdvd

private theorem split_misaligned_subpage_spec' (va : BitVec 64) (width : Nat) (hw : ValidMemWidth width) :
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
    have hbpos := validWidth_pos hbv
    have hwle := validWidth_le_16 hw
    refine ⟨by omega, by omega, hprod, hbv, fun i hi => ?_⟩
    have hc_eq : (BitVec.addInt va ((i : Int) * (bytes : Int))).toNat =
        (va.toNat + i * bytes) % 2 ^ 64 := by
      unfold Sail.BitVec.addInt
      change (va.toNat + (BitVec.ofInt 64 ((i * bytes : Nat) : Int)).toNat) % 2 ^ 64 = _
      rw [BitVec.toNat_ofInt]
      have hlt : i * bytes < 2 ^ 64 := by
        have h1 : i * bytes < n * bytes := Nat.mul_lt_mul_of_pos_right hi hbpos
        omega
      have hof : (((i * bytes : Nat) : Int) % ((2 ^ 64 : Nat) : Int)).toNat = i * bytes := by omega
      rw [hof]
    have hdvd_264 : bytes ∣ 2 ^ 64 := by rcases hbv with rfl | rfl | rfl | rfl <;> decide
    have hdvd_c : bytes ∣ (BitVec.addInt va ((i : Int) * (bytes : Int))).toNat := by
      rw [hc_eq]
      exact (Nat.dvd_mod_iff hdvd_264).mpr (Nat.dvd_add hdvd ⟨i, Nat.mul_comm i bytes⟩)
    refine ⟨subpage_of_aligned_validWidth' hbv hdvd_c, fun k _ => ?_⟩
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
      exact hchunk width 1 (validWidth_pos hw) (by omega) (Or.inl rfl) (Nat.one_dvd _)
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
          rw [h0] at hmul; simp at hmul; have := validWidth_pos hw; omega
        omega
      have hres := hchunk (Int.tdiv (width : Int) (2 ^ ctz : Int)).toNat (2 ^ ctz) hn_pos hmul hbv hdvd_va
      have hpow_nat : (2 : Int) ^ ctz = ((2 ^ ctz : Nat) : Int) := by push_cast; rfl
      have hdiv_nn : (0 : Int) ≤ Int.tdiv (width : Int) (2 ^ ctz : Int) :=
        Int.tdiv_nonneg (Int.natCast_nonneg _) (hpow_nat ▸ Int.natCast_nonneg _)
      have hn_eq : ((Int.tdiv (width : Int) (2 ^ ctz : Int)).toNat : Int) = Int.tdiv (width : Int) (2 ^ ctz : Int) :=
        Int.toNat_of_nonneg hdiv_nn
      change (0 < Int.tdiv (width : Int) (2 ^ ctz : Int)) ∧ (0 < (2 : Int) ^ ctz) ∧
        (Int.tdiv (width : Int) (2 ^ ctz : Int)).toNat * ((2 : Int) ^ ctz).toNat = width ∧
        ValidMemWidth ((2 : Int) ^ ctz).toNat ∧
        ∀ i < (Int.tdiv (width : Int) (2 ^ ctz : Int)).toNat, _
      have hb_eq : ((2 : Int) ^ ctz).toNat = 2 ^ ctz := by rw [hpow_nat]; exact Int.toNat_natCast (2 ^ ctz)
      refine ⟨by rw [← hn_eq]; exact Int.natCast_pos.mpr hn_pos,
              by rw [hpow_nat]; exact Int.natCast_pos.mpr (Nat.two_pow_pos ctz),
              by rw [hb_eq]; exact hmul,
              by rw [hb_eq]; exact hbv,
              by intro i hi; rw [hctz_bv]
                 match ctz, hctz_lt, hres.2.2.2.2 i hi with
                 | 0, _, h | 1, _, h | 2, _, h => exact h⟩

/-- Strong-induction termination lemma for `Lean.Loop.forIn` under `SafeNonInterfPME`. -/
theorem SafeNonInterfPME.forIn_loop_terminating {P : State → Prop} {S : BitVec 64 → Prop}
    {ε β : Type}
    (Inv : β → Prop) (measure : β → Nat)
    (f : Unit → β → SailME ε (ForInStep β))
    (hf : ∀ b, Inv b → SafeNonInterfPME P S (f () b))
    (hdec : ∀ b s b' s', Inv b →
      (ExceptT.run (f () b)).run s = .ok (.ok (.yield b')) s' →
      Inv b' ∧ measure b' < measure b)
    (init : β) (hinit : Inv init) :
    SafeNonInterfPME P S (ForIn.forIn (Lean.Loop.mk) init f) := by
  have go : ∀ (k : Nat) (b : β), Inv b → measure b = k →
      ∀ s1 s2 out s1', P s1 → LowEq S s1 s2 →
        (ExceptT.run (Lean.Loop.forIn Lean.Loop.mk b f)).run s1 = .ok out s1' →
        P s1' ∧ ∃ s2', (ExceptT.run (Lean.Loop.forIn Lean.Loop.mk b f)).run s2 = .ok out s2' ∧ LowEq S s1' s2' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b hb hk s1 s2 out s1' hP hlow hl
      rw [Lean.Loop.forIn_eq_of_monadTail] at hl ⊢
      sail_step hl => e1, sm1, hsm1
      obtain ⟨hPm, sm2, hsm2, hlow_m⟩ := hf b hb s1 s2 e1 sm1 hP hlow hsm1
      cases e1 with
      | error e =>
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
        refine ⟨hPm, sm2, ?_, hlow_m⟩
        dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
        rw [show (f () b) s2 = .ok (Except.error e) sm2 from hsm2]; rfl
      | ok step =>
        cases step with
        | done b' =>
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hl
          refine ⟨hPm, sm2, ?_, hlow_m⟩
          dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
          rw [show (f () b) s2 = .ok (Except.ok (ForInStep.done b')) sm2 from hsm2]; rfl
        | yield b' =>
          obtain ⟨hb', hlt⟩ := hdec b s1 b' sm1 hb hsm1
          rw [hk] at hlt
          obtain ⟨hP', s2', hrec, hlow'⟩ := ih (measure b') hlt b' hb' rfl sm1 sm2 out s1' hPm hlow_m hl
          refine ⟨hP', s2', ?_, hlow'⟩
          dsimp only [ExceptT.run, ExceptT.bind, ExceptT.mk, Bind.bind, EStateM.run, EStateM.bind]
          rw [show (f () b) s2 = .ok (Except.ok (ForInStep.yield b')) sm2 from hsm2]; exact hrec
  intro s1 s2 out s1' hP hlow hrun
  exact go (measure init) init hinit rfl s1 s2 out s1' hP hlow hrun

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

/-- Non-interference helper for `translateAddr` under `ConfCtx` + `CoreSandboxInv`. -/
private theorem translateAddr_safeNonInterfP
    {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) :
    SafeNonInterfP (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (translateAddr vAddr ac) :=
  fun s1 s2 res s1' hinv hlow hrun => by
    obtain ⟨hs1', h2⟩ := translateAddr_lowEq ctx.sandbox.svade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
      ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow vAddr ac res s1' hrun
    subst s1'
    exact ⟨hinv, s2, h2, hlow⟩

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

private theorem SafeNonInterfPME.of_pureCtrl_lowEq {P : State → Prop} {S : BitVec 64 → Prop}
    {SandboxPAddr : BitVec 64 → Prop} {ε α : Type} {m : SailME ε α}
    (hP_step : ∀ s s', P s → RegionCtrlStep SandboxPAddr s s' → P s')
    (hpc : PureCtrlRelME m) (hle : LowEqRelME S m) :
    SafeNonInterfPME P S m :=
  SafeNonInterfP.of_pureCtrl_lowEq hP_step hpc hle

/-- Under `ConfCtx` and `CoreSandboxInv`, `vmem_read` preserves `CoreSandboxInv` on `s1`
    and respects `LowEq SecretPAddr`. -/
theorem vmem_read_safeNonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rs : regidx) (offset : BitVec 64) (width : Nat) (hw : ValidMemWidth width)
    (acc : AccessType ext_access_type) (hacc : acc = .Read .Data ∨ acc = .ReadWrite (.Data, .Data))
    (aq rl res : Bool) :
    SafeNonInterfP (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (vmem_read rs offset width acc aq rl res) := by
  have hSvade := ctx.sandbox.svade
  have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat
  have heni := ctx.externNi
  have hP_step : ∀ s s', CoreSandboxInv Auth SandboxPAddr s0 s →
      RegionCtrlStep SandboxPAddr s s' → CoreSandboxInv Auth SandboxPAddr s0 s' :=
    fun _ _ h hs => h.ofRegionCtrlStep hs
  have hload_res_pc : ∀ a, PureCtrlRel (load_reservation a) := fun a =>
    (hplat.load_reservation_capState a).toPureCtrlRel_of_tlbEq (hplat.load_reservation_tlbEq a)
  unfold vmem_read
  refine SafeNonInterfPME.run ?_
  rw [bind_assoc]
  refine SafeNonInterfPME.bind_lift_lowEq (m := ext_data_get_addr rs offset acc width)
    (stateEq_ext_data_get_addr rs offset acc width)
    (loweq_ext_data_get_addr SecretPAddr htag heni rs offset acc width) ?_
  intro s1 s2 eda out s1' hinv hlow heda hrun
  cases eda with
  | Ext_DataAddr_Error e =>
    exact SafeNonInterfPME.throw_bind _ _ s1 s2 out s1' hinv hlow hrun
  | Ext_DataAddr_OK vaddr =>
    simp only [pure_bind] at hrun ⊢
    rcases vaddr with ⟨va⟩
    obtain ⟨_, auth_val, hauth_in, hauth_bytes⟩ :=
      ext_data_get_addr_read_spec rs offset width acc hacc s1 va s1 hinv.bounded heda
    have hva_in : ∀ k < width, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
      fun k hk => ctx.readFetchBound.1 auth_val _ hauth_in (hauth_bytes k hk)
    refine SafeNonInterfPME.bind
      (SafeNonInterfPME.ite
        (fun _ => SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.throw _) (fun _ => SafeNonInterfPME.pure ()))
        (fun _ => SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.throw _) (fun _ => SafeNonInterfPME.pure ())))
      (fun _ => ?_) s1 s2 out s1' hinv hlow hrun
    refine SafeNonInterfPME.bind_lift_lowEq (m := split_misaligned (Virtaddr va) width)
      (fun s nb s' h => (split_misaligned_subpage_spec' va width hw s nb s' h).1)
      (loweq_split_misaligned SecretPAddr htag heni (Virtaddr va) width) ?_
    intro sa1 sa2 ⟨n, bytes⟩ outa sa1' hinva hlowa hnb hra
    obtain ⟨_, hn_pos, hb_pos, hprod, hbv, hchunks⟩ :=
      split_misaligned_subpage_spec' va width hw sa1 (n, bytes) sa1 hnb
    have hbody_ok : ∀ (i : Nat), i < n.toNat → ∀ (data : BitVec (8 * n * bytes).toNat),
        SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (do
          let vaddr_i := BitVec.addInt va ((i : Int) * bytes)
          match (← liftM (translateAddr (Virtaddr vaddr_i) acc)) with
          | Err (e, ext_ptw) =>
            SailME.throw ((Err (Translate_Exception (Virtaddr vaddr_i, e, ext_ptw))) : Result (BitVec (8 * width)) ExecutionResult)
          | Ok (paddr, pbmt, _) =>
            match (← liftM (mem_read acc pbmt paddr bytes aq rl res)) with
            | Err e =>
              SailME.throw ((Err (Memory_Exception (Virtaddr vaddr_i, e))) : Result (BitVec (8 * width)) ExecutionResult)
            | Ok v =>
              (do
                let _ ← ((if (res : Bool) then liftM (load_reservation (bits_of_physaddr paddr)) else Pure.pure ()) : SailME (Result (BitVec (8 * width)) ExecutionResult) Unit)
                Pure.pure (Sail.BitVec.updateSubrange (BitVec.setWidth (8 * n.toNat * bytes.toNat) data)
                  (((8 *i ((i : Int) +i 1)) *i bytes) -i 1) ((8 *i (i : Int)) *i bytes) v))) := by
      intro i hi data sb1 sb2 rb sb1' hib hlowb hrb
      obtain ⟨hsub_i, hbyte_eq⟩ := hchunks i hi
      have hcva_in : ∀ k' < bytes.toNat,
          SandboxVAddr (BitVec.ofNat 64 ((BitVec.addInt va ((i : Int) * bytes)).toNat + k')) := by
        intro k' hk'; rw [hbyte_eq k' hk']; apply hva_in
        have h1 : i * bytes.toNat + bytes.toNat ≤ n.toNat * bytes.toNat := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right bytes.toNat hi
        rw [hprod] at h1
        have hklt : k' < bytes.toNat := hk'
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hklt _) h1
      sail_step hrb => etr, str, htr_e
      sail_step htr_e => tr, str1, htr
      obtain ⟨hstr1, htr2⟩ := translateAddr_lowEq hSvade hib.dbgEq hib.privEq hib.ctrl hib.memOutside
        ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlowb _ acc tr str1 htr
      subst str1
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp htr_e
      cases tr with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrb
        exact ⟨hib, sb2, by rw [sailME_liftM_bind_ok htr2]; rfl, hlowb⟩
      | Ok tup =>
        rcases tup with ⟨paddr, pbmt, ep⟩
        have hsub_b := hib.subpageTranslate hSvade ctx.sandbox.vmemSafe
        obtain ⟨hnowrap, hin⟩ := hsub_b _ bytes.toNat acc (bits_of_physaddr paddr) pbmt ep sb1
          (validWidth_pos hbv) hsub_i hcva_in (by cases paddr; exact htr)
        have hout : ∀ k' < bytes.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + k')) :=
          fun k' hk' => ctx.disjoint _ (hin k' hk')
        sail_step hrb => emr, smr, hmr_e
        sail_step hmr_e => mr, smr1, hmr
        obtain ⟨hsmr1, hmr2⟩ := mem_read_nonInterf htag heni acc pbmt paddr bytes.toNat aq rl res
          (validWidth_pos hbv) hnowrap hout sb1 sb2 mr smr1 hlowb hmr
        subst smr1
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hmr_e
        cases mr with
        | Err err =>
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrb
          exact ⟨hib, sb2, by rw [sailME_liftM_bind_ok htr2, sailME_liftM_bind_ok hmr2]; rfl, hlowb⟩
        | Ok v =>
          have hlr_step : SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
              (if (res : Bool) = true then liftM (load_reservation (bits_of_physaddr paddr))
               else (Pure.pure () : SailME (Result (BitVec (8 * width)) ExecutionResult) Unit)) := by
            cases res
            · exact SafeNonInterfPME.pure ()
            · exact SafeNonInterfPME.lift (SafeNonInterfP.of_pureCtrl_lowEq hP_step (hload_res_pc _) (heni.load_reservation_ni _))
          have htail := SafeNonInterfPME.bind hlr_step
            (fun _ => SafeNonInterfPME.pure (ε := Result (BitVec (8 * width)) ExecutionResult)
              (Sail.BitVec.updateSubrange (BitVec.setWidth (8 * n.toNat * bytes.toNat) data)
                (((8 *i ((i : Int) +i 1)) *i bytes) -i 1) ((8 *i (i : Int)) *i bytes) v))
          dsimp only [ExceptT.bindCont] at hrb
          obtain ⟨hib', sb2', hr2', hlowb'⟩ := htail sb1 sb2 rb sb1' hib hlowb hrb
          exact ⟨hib', sb2', by rw [sailME_liftM_bind_ok htr2, sailME_liftM_bind_ok hmr2]; exact hr2', hlowb'⟩
    dsimp only at hra ⊢
    unfold misaligned_order at hra ⊢
    by_cases hmo : sys_misaligned_order_decreasing = true
    · simp only [hmo, ↓reduceIte] at hra ⊢
      rw [bind_assoc] at hra ⊢; simp only [pure_bind] at hra ⊢
      refine SafeNonInterfPME.bind ?_ (fun _ => SafeNonInterfPME.pure _) sa1 sa2 outa sa1' hinva hlowa hra
      refine SafeNonInterfPME.forIn_loop_terminating
        (Inv := fun (st : BitVec (8 * n * bytes).toNat × Bool × Nat) => st.2.2 < n.toNat)
        (measure := fun st => st.2.2) _ ?_ ?_ _ ?_
      · intro ⟨data, finished, i⟩ hi
        dsimp only at hi
        exact SafeNonInterfPME.bind (hbody_ok i hi data) fun _ =>
          SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.pure _) (fun _ => SafeNonInterfPME.pure _)
      · intro ⟨data, finished, i⟩ st ⟨d', f', i'⟩ st' hlt hstep
        sail_step hstep => ed, _, _
        cases ed with
        | error _ => cases (pure_ok_iff.mp hstep).1
        | ok _ =>
          by_cases hi0 : (i == (0 : Int).toNat) = true
          · simp only [hi0, ↓reduceIte] at hstep; cases (pure_ok_iff.mp hstep).1
          · have hbeq : (i == (0 : Int).toNat) = false := Bool.eq_false_iff.mpr hi0
            have hi_ne : i ≠ 0 := by simpa [beq_eq_false_iff_ne] using hbeq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
            cases finished
            · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              have heq := (pure_ok_iff.mp hstep).1
              injection heq with h1; injection h1 with h2; injection h2 with _ h3; injection h3 with _ hi'
              have hi_dec : ((i : Int) + (-1 : Int)).toNat = i - 1 := by omega
              dsimp only at hlt ⊢; exact ⟨by rw [← hi', hi_dec]; omega, by rw [← hi', hi_dec]; omega⟩
            · simp only [↓reduceIte] at hstep; cases (pure_ok_iff.mp hstep).1
      · dsimp only; omega
    · simp only [Bool.eq_false_iff.mpr hmo, Bool.false_eq_true, ↓reduceIte] at hra ⊢
      rw [bind_assoc] at hra ⊢; simp only [pure_bind] at hra ⊢
      refine SafeNonInterfPME.bind ?_ (fun _ => SafeNonInterfPME.pure _) sa1 sa2 outa sa1' hinva hlowa hra
      refine SafeNonInterfPME.forIn_loop_terminating
        (Inv := fun (st : BitVec (8 * n * bytes).toNat × Bool × Nat) => st.2.2 ≤ (n - 1).toNat)
        (measure := fun st => (n - 1).toNat - st.2.2) _ ?_ ?_ _ ?_
      · intro ⟨data, finished, i⟩ hle
        dsimp only at hle
        have hi : i < n.toNat := by omega
        exact SafeNonInterfPME.bind (hbody_ok i hi data) fun _ =>
          SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.pure _) (fun _ => SafeNonInterfPME.pure _)
      · intro ⟨data, finished, i⟩ st ⟨d', f', i'⟩ st' hle hstep
        sail_step hstep => ed, _, _
        cases ed with
        | error _ => cases (pure_ok_iff.mp hstep).1
        | ok _ =>
          by_cases hil : (i == (n - 1).toNat) = true
          · simp only [hil, ↓reduceIte] at hstep; cases (pure_ok_iff.mp hstep).1
          · have hbeq : (i == (n - 1).toNat) = false := Bool.eq_false_iff.mpr hil
            have hi_ne : i ≠ (n - 1).toNat := by simpa [beq_eq_false_iff_ne] using hbeq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
            cases finished
            · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              have heq := (pure_ok_iff.mp hstep).1
              injection heq with h1; injection h1 with h2; injection h2 with _ h3; injection h3 with _ hi'
              have hi_inc : ((i : Int) + (1 : Int)).toNat = i + 1 := by omega
              dsimp only at hle ⊢; exact ⟨by rw [← hi', hi_inc]; omega, by rw [← hi', hi_inc]; omega⟩
            · simp only [↓reduceIte] at hstep; cases (pure_ok_iff.mp hstep).1
      · exact Nat.zero_le _

/-- Write-side counterpart of `ext_data_get_addr_read_spec`. -/
theorem ext_data_get_addr_write_spec' {Auth : AuthoritySet}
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
  rw [hperm_props.1] at hrun
  sail_step hrun => condB, scond, hcond
  have hraw : raw_va = Virtaddr va := by
    rcases hacc with rfl | rfl | rfl <;> (
      dsimp only at hrun
      cases condB
      · simp at hrun
      · have he := (pure_ok_iff.mp hrun).1
        injection he with hv; try exact hv.symm)
  subst hraw
  have hcond_t : condB = true := by
    rcases hacc with rfl | rfl | rfl <;> (cases condB <;> simp at hrun ⊢)
  subst hcond_t
  rcases hacc with rfl | rfl | rfl <;> (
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
    rw [(pure_ok_iff.mp h5).2.symm] at h6
    obtain ⟨sa4, h7, h8⟩ := andM_ok_true h6
    have hwp_t : hwp = true := by have := (pure_ok_iff.mp h7).1; simpa using this
    have hcanW := hperm_props.2 hwp_t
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
    refine ⟨auth_val, hauth, fun k hk => ⟨htag, hnm, huns, hcanW, b, t, hbt, ?_⟩⟩
    rcases hrange with ⟨hlo, hhi⟩ | ⟨hb0, htbig⟩
    · left
      have hlt : va.toNat + k < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    · right; exact ⟨hb0, htbig⟩)

/-- Under `ConfCtx` and `CoreSandboxInv`, `vmem_write` preserves `CoreSandboxInv` on `s1`
    and respects `LowEq SecretPAddr`. -/
theorem vmem_write_safeNonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rs_addr : regidx) (offset : BitVec 64) (width : Nat) (hw : ValidMemWidth width)
    (data : BitVec (8 * width)) (aq rl res : Bool) :
    SafeNonInterfP (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (vmem_write rs_addr offset width data (.Write .Data) aq rl res) := by
  have hSvade := ctx.sandbox.svade
  have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat
  have hgran := ctx.sandbox.granuleClosed
  have heni := ctx.externNi
  have hP_step : ∀ s s', CoreSandboxInv Auth SandboxPAddr s0 s →
      RegionCtrlStep SandboxPAddr s s' → CoreSandboxInv Auth SandboxPAddr s0 s' :=
    fun _ _ h hs => h.ofRegionCtrlStep hs
  have hmw_reg : ∀ pbmt pa bw (hbv : ValidMemWidth bw) val aq rl res,
      (bits_of_physaddr pa).toNat + bw ≤ 2 ^ 64 →
      (∀ k < bw, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k))) →
      SafeNonInterfP (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
        (mem_write_value pbmt pa bw val aq rl res) := by
    intro pbmt pa bw hbv val aq rl res hnowrap hin s1 s2 out s1' hinv hlow hrun
    have hbw_le : bw ≤ 2 ^ 64 - 16 := by have := validWidth_le_16 hbv; omega
    have hnc := NonCapRel.mem_write_value_false htag hplat pbmt pa bw hbw_le val aq rl res s1 out s1' hrun
    have hreg := mem_write_value_region_safe htag hplat hgran pbmt pa bw val aq rl res
      (validWidth_pos hbv) hnowrap hin s1 out s1' hrun
    exact ⟨hinv.ofRegionCtrlStep ⟨hnc, hreg.1, hreg.2.1, hreg.2.2⟩,
           loweq_mem_write_value SecretPAddr htag heni pbmt pa bw val aq rl res s1 s2 out s1' hlow hrun⟩
  unfold vmem_write
  refine SafeNonInterfPME.run ?_
  simp only [bind_assoc]
  refine SafeNonInterfPME.bind_lift_lowEq (m := ext_data_get_addr rs_addr offset (.Write .Data) width)
    (stateEq_ext_data_get_addr rs_addr offset (.Write .Data) width)
    (loweq_ext_data_get_addr SecretPAddr htag heni rs_addr offset (.Write .Data) width) ?_
  intro s1 s2 eda out s1' hinv hlow heda hrun
  cases eda with
  | Ext_DataAddr_Error e =>
    exact SafeNonInterfPME.throw_bind _ _ s1 s2 out s1' hinv hlow hrun
  | Ext_DataAddr_OK vaddr =>
    simp only [pure_bind] at hrun ⊢
    rcases vaddr with ⟨va⟩
    obtain ⟨_, auth_val, hauth_in, hauth_bytes⟩ :=
      ext_data_get_addr_write_spec' rs_addr offset width (.Write .Data) (Or.inl rfl) s1 va s1 hinv.bounded heda
    have hva_in : ∀ k < width, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
      fun k hk => ctx.sandbox.writeBound auth_val _ hauth_in (hauth_bytes k hk)
    refine SafeNonInterfPME.ite
      (fun _ => SafeNonInterfPME.pure _)
      (fun _ => SafeNonInterfPME.lift ?_) s1 s2 out s1' hinv hlow hrun
    unfold vmem_write_addr
    refine SafeNonInterfPME.run ?_
    refine SafeNonInterfPME.bind_lift_lowEq (m := split_misaligned (Virtaddr va) width)
      (fun s nb s' h => (split_misaligned_subpage_spec' va width hw s nb s' h).1)
      (loweq_split_misaligned SecretPAddr htag heni (Virtaddr va) width) ?_
    intro sa1 sa2 ⟨n, bytes⟩ outa sa1' hinva hlowa hnb hra
    obtain ⟨_, hn_pos, hb_pos, hprod, hbv, hchunks⟩ :=
      split_misaligned_subpage_spec' va width hw sa1 (n, bytes) sa1 hnb
    have hbody_ok : ∀ (i : Nat), i < n.toNat → ∀ (ws : Bool),
        SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (do
          let vaddr_i := BitVec.addInt va ((i : Int) * bytes)
          match (← liftM (translateAddr (Virtaddr vaddr_i) (.Write .Data))) with
          | Err (e, ext_ptw) =>
            SailME.throw ((Err (Translate_Exception (Virtaddr vaddr_i, e, ext_ptw))) : Result Bool ExecutionResult)
          | Ok (paddr, pbmt, _) =>
            if ((res && Functions.not (match_reservation (bits_of_physaddr paddr))) : Bool) then
              (do
                let m ← liftM (readReg Register.mstatus)
                let p ← liftM (cur_privilege ())
                let effPriv ← liftM (effectivePrivilege (.Write .Data) m p)
                match (← liftM (phys_access_check (.Write .Data) effPriv pbmt paddr bytes true)) with
                | some e => SailME.throw ((Err (Memory_Exception (Virtaddr vaddr_i, e))) : Result Bool ExecutionResult)
                | none => Pure.pure false)
            else
              (do
                match (← liftM (mem_write_ea paddr bytes aq rl res)) with
                | Err e => SailME.throw ((Err (Memory_Exception (Virtaddr vaddr_i, e))) : Result Bool ExecutionResult)
                | Ok () =>
                  let write_value := Sail.BitVec.extractLsb data (((8 *i ((i : Int) +i 1)) *i bytes) -i 1) ((8 *i (i : Int)) *i bytes)
                  match (← liftM (mem_write_value pbmt paddr bytes write_value aq rl res)) with
                  | Err e => SailME.throw ((Err (Memory_Exception (Virtaddr vaddr_i, e))) : Result Bool ExecutionResult)
                  | Ok s => Pure.pure (ws && s))) := by
      intro i hi ws sb1 sb2 rb sb1' hib hlowb hrb
      obtain ⟨hsub_i, hbyte_eq⟩ := hchunks i hi
      have hcva_in : ∀ k' < bytes.toNat,
          SandboxVAddr (BitVec.ofNat 64 ((BitVec.addInt va ((i : Int) * bytes)).toNat + k')) := by
        intro k' hk'; rw [hbyte_eq k' hk']; apply hva_in
        have h1 : i * bytes.toNat + bytes.toNat ≤ n.toNat * bytes.toNat := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right bytes.toNat hi
        rw [hprod] at h1
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk' _) h1
      sail_step hrb => etr, str, htr_e
      sail_step htr_e => tr, str1, htr
      obtain ⟨hstr1, htr2⟩ := translateAddr_lowEq hSvade hib.dbgEq hib.privEq hib.ctrl hib.memOutside
        ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlowb _ (.Write .Data) tr str1 htr
      subst str1
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp htr_e
      cases tr with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrb
        exact ⟨hib, sb2, by rw [sailME_liftM_bind_ok htr2]; rfl, hlowb⟩
      | Ok tup =>
        rcases tup with ⟨paddr, pbmt, ep⟩
        have hsub_b := hib.subpageTranslate hSvade ctx.sandbox.vmemSafe
        obtain ⟨hnowrap, hin⟩ := hsub_b _ bytes.toNat (.Write .Data) (bits_of_physaddr paddr) pbmt ep sb1
          (validWidth_pos hbv) hsub_i hcva_in (by cases paddr; exact htr)
        have htail : SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
            (if ((res && Functions.not (match_reservation (bits_of_physaddr paddr))) : Bool) then
              (do
                let m ← liftM (readReg Register.mstatus)
                let p ← liftM (cur_privilege ())
                let effPriv ← liftM (effectivePrivilege (.Write .Data) m p)
                match (← liftM (phys_access_check (.Write .Data) effPriv pbmt paddr bytes true)) with
                | some e => SailME.throw ((Err (Memory_Exception (Virtaddr (BitVec.addInt va ((i : Int) * bytes)), e))) : Result Bool ExecutionResult)
                | none => Pure.pure false)
            else
              (do
                match (← liftM (mem_write_ea paddr bytes aq rl res)) with
                | Err e => SailME.throw ((Err (Memory_Exception (Virtaddr (BitVec.addInt va ((i : Int) * bytes)), e))) : Result Bool ExecutionResult)
                | Ok () =>
                  let write_value := Sail.BitVec.extractLsb data (((8 *i ((i : Int) +i 1)) *i bytes) -i 1) ((8 *i (i : Int)) *i bytes)
                  match (← liftM (mem_write_value pbmt paddr bytes write_value aq rl res)) with
                  | Err e => SailME.throw ((Err (Memory_Exception (Virtaddr (BitVec.addInt va ((i : Int) * bytes)), e))) : Result Bool ExecutionResult)
                  | Ok s => Pure.pure (ws && s))) := by
          refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => ?_)
          · refine SafeNonInterfPME.bind (SafeNonInterfPME.lift (SafeNonInterfP.of_pureCtrl_lowEq hP_step
              (PureCtrlRel.readReg Register.mstatus) (LowEqRel.readReg Register.mstatus))) fun m =>
              SafeNonInterfPME.bind (SafeNonInterfPME.lift (SafeNonInterfP.of_pureCtrl_lowEq hP_step
                stateEq_cur_privilege.toPureCtrlRel (loweq_cur_privilege SecretPAddr htag heni ()))) fun p =>
              SafeNonInterfPME.bind (SafeNonInterfPME.lift (SafeNonInterfP.of_pureCtrl_lowEq hP_step
                (stateEq_effectivePrivilege (.Write .Data) m p).toPureCtrlRel
                (loweq_effectivePrivilege SecretPAddr htag heni (.Write .Data) m p))) fun effPriv =>
              SafeNonInterfPME.bind (SafeNonInterfPME.lift (SafeNonInterfP.of_pureCtrl_lowEq hP_step
                (stateEq_phys_access_check (.Write .Data) effPriv pbmt paddr bytes true).toPureCtrlRel
                (loweq_phys_access_check SecretPAddr htag heni (.Write .Data) effPriv pbmt paddr bytes.toNat true))) fun pac =>
                by cases pac <;> first | exact SafeNonInterfPME.throw _ | exact SafeNonInterfPME.pure false
          · refine SafeNonInterfPME.bind (SafeNonInterfPME.lift (SafeNonInterfP.of_pureCtrl_lowEq hP_step
              (stateEq_mem_write_ea _ _ _ _ _).toPureCtrlRel (loweq_mem_write_ea SecretPAddr htag heni _ _ _ _ _))) fun ea => ?_
            cases ea with
            | Err _ => exact SafeNonInterfPME.throw _
            | Ok _ =>
              refine SafeNonInterfPME.bind (SafeNonInterfPME.lift (hmw_reg pbmt paddr bytes.toNat hbv _ aq rl res hnowrap hin)) fun mw =>
                by cases mw <;> first | exact SafeNonInterfPME.throw _ | exact SafeNonInterfPME.pure _
        obtain ⟨hib', sb2', hr2', hlowb'⟩ := htail sb1 sb2 rb sb1' hib hlowb hrb
        exact ⟨hib', sb2', by rw [sailME_liftM_bind_ok htr2]; exact hr2', hlowb'⟩
    dsimp only at hra ⊢
    unfold misaligned_order at hra ⊢
    by_cases hmo : sys_misaligned_order_decreasing = true
    · simp only [hmo, ↓reduceIte] at hra ⊢
      rw [bind_assoc] at hra ⊢; simp only [pure_bind] at hra ⊢
      refine SafeNonInterfPME.bind ?_ (fun _ => SafeNonInterfPME.pure _) sa1 sa2 outa sa1' hinva hlowa hra
      refine SafeNonInterfPME.forIn_loop_terminating
        (Inv := fun (st : Bool × Nat × Bool) => st.2.1 < n.toNat) (measure := fun st => st.2.1) _ ?_ ?_ _ ?_
      · intro ⟨finished, i, ws⟩ hi
        dsimp only at hi
        exact SafeNonInterfPME.bind (hbody_ok i hi ws) fun _ =>
          SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.pure _)
            (fun _ => SafeNonInterfPME.bind (SafeNonInterfPME.pure ()) (fun _ => SafeNonInterfPME.pure _))
      · intro ⟨finished, i, ws⟩ st ⟨f', i', ws'⟩ st' hlt hstep
        sail_step hstep => ew, _, _
        cases ew with
        | error _ => cases (pure_ok_iff.mp hstep).1
        | ok _ =>
          by_cases hi0 : (i == (0 : Int).toNat) = true
          · simp only [hi0, ↓reduceIte] at hstep; cases (pure_ok_iff.mp hstep).1
          · have hbeq : (i == (0 : Int).toNat) = false := Bool.eq_false_iff.mpr hi0
            have hi_ne : i ≠ 0 := by simpa [beq_eq_false_iff_ne] using hbeq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
            cases finished
            · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              have heq := (pure_ok_iff.mp hstep).1
              injection heq with h1; injection h1 with h2; injection h2 with _ h3; injection h3 with hi' _
              have hi_dec : ((i : Int) + (-1 : Int)).toNat = i - 1 := by omega
              dsimp only at hlt ⊢; exact ⟨by rw [← hi', hi_dec]; omega, by rw [← hi', hi_dec]; omega⟩
            · simp only [↓reduceIte] at hstep; cases (pure_ok_iff.mp hstep).1
      · dsimp only; omega
    · simp only [Bool.eq_false_iff.mpr hmo, Bool.false_eq_true, ↓reduceIte] at hra ⊢
      rw [bind_assoc] at hra ⊢; simp only [pure_bind] at hra ⊢
      refine SafeNonInterfPME.bind ?_ (fun _ => SafeNonInterfPME.pure _) sa1 sa2 outa sa1' hinva hlowa hra
      refine SafeNonInterfPME.forIn_loop_terminating
        (Inv := fun (st : Bool × Nat × Bool) => st.2.1 ≤ (n - 1).toNat) (measure := fun st => (n - 1).toNat - st.2.1) _ ?_ ?_ _ ?_
      · intro ⟨finished, i, ws⟩ hle
        dsimp only at hle
        have hi : i < n.toNat := by omega
        exact SafeNonInterfPME.bind (hbody_ok i hi ws) fun _ =>
          SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.pure _)
            (fun _ => SafeNonInterfPME.bind (SafeNonInterfPME.pure ()) (fun _ => SafeNonInterfPME.pure _))
      · intro ⟨finished, i, ws⟩ st ⟨f', i', ws'⟩ st' hle hstep
        sail_step hstep => ew, _, _
        cases ew with
        | error _ => cases (pure_ok_iff.mp hstep).1
        | ok _ =>
          by_cases hil : (i == (n - 1).toNat) = true
          · simp only [hil, ↓reduceIte] at hstep; cases (pure_ok_iff.mp hstep).1
          · have hbeq : (i == (n - 1).toNat) = false := Bool.eq_false_iff.mpr hil
            have hi_ne : i ≠ (n - 1).toNat := by simpa [beq_eq_false_iff_ne] using hbeq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
            cases finished
            · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              have heq := (pure_ok_iff.mp hstep).1
              injection heq with h1; injection h1 with h2; injection h2 with _ h3; injection h3 with hi' _
              have hi_inc : ((i : Int) + (1 : Int)).toNat = i + 1 := by omega
              dsimp only at hle ⊢; exact ⟨by rw [← hi', hi_inc]; omega, by rw [← hi', hi_inc]; omega⟩
            · simp only [↓reduceIte] at hstep; cases (pure_ok_iff.mp hstep).1
      · exact Nat.zero_le _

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

/-- `fetch` non-interference under `ConfCtx` and `CoreSandboxInv`. -/
theorem fetch_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (s1 s2 : State) (fr : FetchResult) (s1' : State)
    (hinv : CoreSandboxInv Auth SandboxPAddr s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : (fetch ()).run s1 = .ok fr s1') :
    s1' = s1 ∧ (fetch ()).run s2 = .ok fr s2 := by
  have hSvade := ctx.sandbox.svade
  have htag := ctx.sandbox.tagRam
  have heni := ctx.externNi
  have hregs := hlow.regs
  have hsub_tr := hinv.subpageTranslate hSvade ctx.sandbox.vmemSafe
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
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, rfl⟩
  | Ext_FetchAddr_Ext_Error e =>
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, rfl⟩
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
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, rfl⟩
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
      have hva_lo : ∀ k < 2, SandboxVAddr (BitVec.ofNat 64 (pc1.toNat + k)) := by
        obtain ⟨_, hrange_fn, _⟩ := pureSail_inCapBounds_spec pcc pc1 2 s1 true s1 hib_lo
        obtain ⟨b, t, hbt, hrange⟩ := hrange_fn rfl
        intro k hk
        refine ctx.readFetchBound.2 pcc _ hpcc_auth ⟨hpcc_tag, hpcc_nm, hpcc_uns, hpcc_x, b, t, hbt, ?_⟩
        rcases hrange with ⟨hlo, hhi⟩ | ⟨hb0, htbig⟩
        · left; have hlt : pc1.toNat + k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        · right; exact ⟨hb0, htbig⟩
      sail_step hrun => tr_lo, str_lo, htr_lo
      obtain ⟨hstr_lo, htr_lo2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
        ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow (Virtaddr pc1) (AccessType.InstructionFetch ()) tr_lo str_lo htr_lo
      rw [hstr_lo] at htr_lo hrun
      rw [esm_bind_ok htr_lo2]
      cases tr_lo with
      | Err _ =>
        sail_step hrun => pc3, spc3, hpc3; obtain ⟨hg3, hsp3⟩ := readReg_ok_elim hpc3; rw [hsp3] at hrun
        rw [hgpc1] at hg3; cases hg3; rw [esm_bind_ok (readReg_eval (hregs ▸ hgpc1))]
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, rfl⟩
      | Ok tup_lo =>
        rcases tup_lo with ⟨ppclo, pbmt_lo, ep_lo⟩
        obtain ⟨hnowrap_lo, hin_lo⟩ := hsub_tr pc1 2 (AccessType.InstructionFetch ()) (bits_of_physaddr ppclo) pbmt_lo ep_lo s1
          (by decide) hsub_lo hva_lo (by cases ppclo; exact htr_lo)
        sail_step hrun => rlo, srlo, hrlo
        unfold ext_fetch_mem_read_lo at hrlo ⊢
        obtain ⟨hsrlo, hrlo2⟩ := mem_read_nonInterf htag heni (AccessType.InstructionFetch ()) pbmt_lo ppclo 2 false false false
          (by decide) hnowrap_lo (fun k hk => ctx.disjoint _ (hin_lo k hk)) s1 s2 rlo srlo hlow hrlo
        rw [hsrlo] at hrun
        rw [esm_bind_ok hrlo2]
        cases rlo with
        | Err _ =>
          sail_step hrun => pc3, spc3, hpc3; obtain ⟨hg3, hsp3⟩ := readReg_ok_elim hpc3; rw [hsp3] at hrun
          rw [hgpc1] at hg3; cases hg3; rw [esm_bind_ok (readReg_eval (hregs ▸ hgpc1))]
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, rfl⟩
        | Ok ilo =>
          by_cases hrvc : isRVC ilo = true
          · simp only [hrvc, ↓reduceIte] at hrun ⊢
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, rfl⟩
          · simp only [hrvc, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
            sail_step hrun => pc3, spc3, hpc3; obtain ⟨hg3, hsp3⟩ := readReg_ok_elim hpc3; rw [hsp3] at hrun
            rw [hgpc1] at hg3; cases hg3; rw [esm_bind_ok (readReg_eval (hregs ▸ hgpc1))]
            sail_step hrun => pchi, spchi, hpchi; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hpchi
            rw [esm_bind_ok (rfl : (pure (BitVec.addInt pc1 2) : SailM _).run s2 = _)]
            sail_step hrun => pc4, spc4, hpc4; obtain ⟨hg4, hsp4⟩ := readReg_ok_elim hpc4; rw [hsp4] at hrun
            rw [hgpc1] at hg4; cases hg4; rw [esm_bind_ok (readReg_eval (hregs ▸ hgpc1))]
            sail_step hrun => fc2, sfc2, hfc2
            obtain ⟨hsfc2, hfc2_2⟩ := hfc_low pc1 (BitVec.addInt pc1 2) fc2 sfc2 hfc2; rw [hsfc2] at hrun
            rw [esm_bind_ok hfc2_2]
            cases fc2 with
            | Ext_FetchAddr_Error _ | Ext_FetchAddr_Ext_Error _ =>
              obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, rfl⟩
            | Ext_FetchAddr_OK use_hi =>
              have hhi_spec : use_hi = Virtaddr (BitVec.addInt pc1 2) ∧
                  (inCapBounds pcc (BitVec.addInt pc1 2) 2).run s1 = .ok true s1 := by
                unfold ext_fetch_check_pc at hfc2
                sail_step hfc2 => _, sa, ha; rw [(sail_assert_ok_elim ha).2] at hfc2
                sail_step hfc2 => pcc', spcc', hpcc'; obtain ⟨hgpcc', hspcc'⟩ := readReg_ok_elim hpcc'; rw [hspcc'] at hfc2
                rw [hsfc2] at hfc2
                have hpcc_eq : pcc' = pcc := by
                  rw [hgpcc] at hgpcc'; exact Option.some.inj hgpcc'.symm
                subst hpcc_eq
                by_cases hwrap : pc1 = BitVec.addInt pc1 2
                · rw [← hwrap] at hfc2
                  have hs := cheri_fetch_addr_check_ok_spec pc1 pcc' 2 s1 use_hi s1 hinv.noDebug hfc2
                  exact ⟨by rw [← hwrap]; exact hs.2.1, by rw [← hwrap]; exact hs.2.2.2.2.2⟩
                · have hs := cheri_fetch_addr_check_upper_parcel_spec pc1 (BitVec.addInt pc1 2) pcc' 2 s1 use_hi s1 hwrap hinv.noDebug hfc2
                  exact ⟨hs.2.1, hs.2.2.1⟩
              obtain ⟨huse_hi_eq, hib_hi⟩ := hhi_spec
              subst huse_hi_eq
              have halign_hi : 2 ∣ (BitVec.addInt pc1 2).toNat := by
                obtain ⟨q, hq⟩ := halign_lo
                have hadd : (BitVec.addInt pc1 2).toNat = (pc1.toNat + 2) % 2 ^ 64 := by
                  unfold Sail.BitVec.addInt
                  change (pc1.toNat + (BitVec.ofInt 64 2).toNat) % 2 ^ 64 = _
                  simp
                rw [hadd]
                exact (Nat.dvd_mod_iff (by decide : 2 ∣ 2 ^ 64)).mpr ⟨q + 1, by omega⟩
              have hsub_hi : (BitVec.addInt pc1 2).toNat % 4096 + 2 ≤ 4096 :=
                subpage_of_aligned_dvd_4096' (by decide) halign_hi
              have hva_hi : ∀ k < 2, SandboxVAddr (BitVec.ofNat 64 ((BitVec.addInt pc1 2).toNat + k)) := by
                obtain ⟨_, hrange_fn, _⟩ := pureSail_inCapBounds_spec pcc (BitVec.addInt pc1 2) 2 s1 true s1 hib_hi
                obtain ⟨b, t, hbt, hrange⟩ := hrange_fn rfl
                intro k hk
                refine ctx.readFetchBound.2 pcc _ hpcc_auth ⟨hpcc_tag, hpcc_nm, hpcc_uns, hpcc_x, b, t, hbt, ?_⟩
                rcases hrange with ⟨hlo, hhi⟩ | ⟨hb0, htbig⟩
                · left; have hlt : (BitVec.addInt pc1 2).toNat + k < 2 ^ 64 := by omega
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
                · right; exact ⟨hb0, htbig⟩
              sail_step hrun => tr_hi, str_hi, htr_hi
              obtain ⟨hstr_hi, htr_hi2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
                ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow (Virtaddr (BitVec.addInt pc1 2)) (AccessType.InstructionFetch ()) tr_hi str_hi htr_hi
              rw [hstr_hi] at htr_hi hrun
              rw [esm_bind_ok htr_hi2]
              cases tr_hi with
              | Err _ =>
                obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨rfl, rfl⟩
              | Ok tup_hi =>
                rcases tup_hi with ⟨ppchi, pbmt_hi, ep_hi⟩
                obtain ⟨hnowrap_hi, hin_hi⟩ := hsub_tr (BitVec.addInt pc1 2) 2 (AccessType.InstructionFetch ()) (bits_of_physaddr ppchi) pbmt_hi ep_hi s1
                  (by decide) hsub_hi hva_hi (by cases ppchi; exact htr_hi)
                sail_step hrun => rhi, srhi, hrhi
                unfold ext_fetch_mem_read_hi at hrhi ⊢
                obtain ⟨hsrhi, hrhi2⟩ := mem_read_nonInterf htag heni (AccessType.InstructionFetch ()) pbmt_hi ppchi 2 false false false
                  (by decide) hnowrap_hi (fun k hk => ctx.disjoint _ (hin_hi k hk)) s1 s2 rhi srhi hlow hrhi
                rw [hsrhi] at hrun
                rw [esm_bind_ok hrhi2]
                cases rhi <;> obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun <;> exact ⟨rfl, rfl⟩

/-! ### 4. `ValidLoadWidthInstr`, 51 Memory/Translate Instructions, and `execute_all_nonInterf` -/

/-! #### 4a. Local width helpers & `ValidLoadWidthInstr` decoder proofs -/

private theorem validMemWidth_1' : ValidMemWidth 1 := by unfold ValidMemWidth; decide
private theorem validMemWidth_2' : ValidMemWidth 2 := by unfold ValidMemWidth; decide
private theorem validMemWidth_4' : ValidMemWidth 4 := by unfold ValidMemWidth; decide
private theorem validMemWidth_8' : ValidMemWidth 8 := by unfold ValidMemWidth; decide

private theorem size_enc_backwards_valid' (b : BitVec 2) :
    ValidMemWidth (size_enc_backwards b).toNat := by
  have : b = 0b00#2 ∨ b = 0b01#2 ∨ b = 0b10#2 ∨ b = 0b11#2 := by revert b; decide
  rcases this with rfl | rfl | rfl | rfl <;> (unfold ValidMemWidth size_enc_backwards; decide)

private theorem vlewidth_bytesnumber_valid' (w : vlewidth) :
    ValidMemWidth (vlewidth_bytesnumber_forwards w).toNat := by
  cases w <;> (unfold ValidMemWidth vlewidth_bytesnumber_forwards; decide)

private theorem get_sew_bytes_valid' :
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

/-- Instruction predicate asserting that `LOAD`, `LOAD_FP`, and `LOADRES` have width in `{1, 2, 4, 8}`. -/
def ValidLoadWidthInstr : instruction → Prop
  | .Make_instruction_L (.LOAD (_, _, _, _, w)) => ValidMemWidth w
  | .Make_instruction_L (.LOAD_FP (_, _, _, w)) => ValidMemWidth w
  | .Make_instruction_L (.LOADRES (_, _, _, w, _)) => ValidMemWidth w
  | _ => True

private def OptValidLoadWidthInstr : Option instruction → Prop
  | none => True
  | some inst => ValidLoadWidthInstr inst

private theorem OptValidLoadWidthInstr.ite_intro {c : Prop} [Decidable c]
    {t e : Option instruction}
    (ht : c → OptValidLoadWidthInstr t) (he : ¬ c → OptValidLoadWidthInstr e) :
    OptValidLoadWidthInstr (if c then t else e) := by
  by_cases hc : c <;> simp [hc, ht, he]

private theorem OptValidLoadWidthInstr.dite_intro {c : Prop} [Decidable c]
    {t : c → Option instruction} {e : ¬ c → Option instruction}
    (ht : ∀ h : c, OptValidLoadWidthInstr (t h)) (he : ∀ h : ¬ c, OptValidLoadWidthInstr (e h)) :
    OptValidLoadWidthInstr (if h : c then t h else e h) := by
  by_cases hc : c <;> simp [hc, ht, he]

section LoadWidthAuto
open Lean Meta Elab Tactic

private partial def projTupleLoad (e : Expr) (idx total : Nat) : MetaM Expr := do
  let e' ← SailAuto.unwrapLetFVar e
  let e' := e'.consumeMData
  if idx == 0 then
    if total == 1 then return e'
    if e'.getAppFn.isConstOf ``Prod.mk && e'.getAppArgs.size == 4 then
      return e'.getAppArgs[2]!
    return e'
  else
    if e'.getAppFn.isConstOf ``Prod.mk && e'.getAppArgs.size == 4 then
      return ← projTupleLoad e'.getAppArgs[3]! (idx - 1) (total - 1)
    return e'

private def isValidLoadWidthExpr (w : Expr) : MetaM (Option Expr) := do
  let w' ← SailAuto.unwrapLetFVar w
  let w' := w'.consumeMData
  if w'.getAppFn.isConstOf ``Int.toNat && w'.getAppArgs.size == 1 then
    let inner ← SailAuto.unwrapLetFVar w'.getAppArgs[0]!
    let inner := inner.consumeMData
    if inner.getAppFn.isConstOf ``LeanRV64D.Functions.size_enc_backwards && inner.getAppArgs.size == 1 then
      return some (← mkAppM ``size_enc_backwards_valid' #[inner.getAppArgs[0]!])
  if w'.getAppFn.isConstOf ``LeanRV64D.Functions.size_enc_backwards && w'.getAppArgs.size == 1 then
    return some (← mkAppM ``size_enc_backwards_valid' #[w'.getAppArgs[0]!])
  let lctx ← getLCtx
  for d in lctx do
    if !d.isImplementationDetail then
      let ty := d.type.consumeMData
      if ty.getAppFn.isConstOf ``ValidMemWidth && ty.getAppArgs.size == 1 then
        if ← isDefEq ty.getAppArgs[0]! w then
          return some d.toExpr
  return none

private def proveInstValidLoad (inst : Expr) (instVars : Std.HashMap FVarId Expr) : MetaM Expr := do
  let inst ← SailAuto.unwrapLetFVar inst
  let inst := inst.consumeMData
  let args := inst.getAppArgs
  if inst.getAppFn.isConstOf ``instruction.Make_instruction_L && args.size == 1 then
    let sub := (← SailAuto.unwrapLetFVar args[0]!).consumeMData
    let sfn := sub.getAppFn
    let sargs := sub.getAppArgs
    if sfn.isConstOf ``instruction_L.LOAD && sargs.size == 1 then
      let w ← projTupleLoad sargs[0]! 4 5
      if let some p ← isValidLoadWidthExpr w then return p
    else if sfn.isConstOf ``instruction_L.LOAD_FP && sargs.size == 1 then
      let w ← projTupleLoad sargs[0]! 3 4
      if let some p ← isValidLoadWidthExpr w then return p
    else if sfn.isConstOf ``instruction_L.LOADRES && sargs.size == 1 then
      let w ← projTupleLoad sargs[0]! 3 5
      if let some p ← isValidLoadWidthExpr w then return p
    else
      return mkConst ``True.intro
  else if inst.getAppFn.isConstOf ``instruction.Make_instruction_L then
    throwError "decode_valid_load_width: unexpected LOAD constructor `{inst}`"
  else if inst.isFVar then
    if let some h := instVars[inst.fvarId!]? then
      return h
    throwError "decode_valid_load_width: untracked instruction variable `{inst}`"
  else
    return mkConst ``True.intro
  let goalTy ← mkAppM ``ValidLoadWidthInstr #[inst]
  let mvar ← mkFreshExprMVar goalTy
  let rem ← (Elab.Tactic.run mvar.mvarId! (Elab.Tactic.evalTactic
    (← `(tactic| dsimp only [ValidLoadWidthInstr, ValidMemWidth]; first | trivial | decide)))).run' {} {}
  if rem.isEmpty then instantiateMVars mvar
  else throwError "decode_valid_load_width: cannot prove `{goalTy}`"

private partial def proveOptValidLoad (e : Expr) (instVars : Std.HashMap FVarId Expr := {}) : MetaM Expr := do
  let e := e.consumeMData
  if let .letE n t v b _ := e then
    return ← withLetDecl n t v fun x => do
      let p ← proveOptValidLoad (b.instantiate1 x) instVars
      mkLetFVars #[x] p
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isLambda then
    return ← proveOptValidLoad e.headBeta instVars
  if let .letE n t v b _ := fn then
    return ← withLetDecl n t v fun x => do
      let p ← proveOptValidLoad (mkAppN (b.instantiate1 x) args) instVars
      mkLetFVars #[x] p
  if fn.isConstOf ``Option.none then return mkConst ``True.intro
  if fn.isConstOf ``Option.some && args.size == 2 then
    return ← proveInstValidLoad args[1]! instVars
  if fn.isConstOf ``ite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tBr := mkAppN args[3]! args[5:]
    let eBr := mkAppN args[4]! args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveOptValidLoad tBr instVars)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveOptValidLoad eBr instVars)
    return ← mkAppOptM ``OptValidLoadWidthInstr.ite_intro #[some condP, some decInst, some tBr, some eBr, some pt, some pe]
  if fn.isConstOf ``dite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tFn' := args[3]!
    let eFn' := args[4]!
    let extra := args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveOptValidLoad (mkAppN (mkApp tFn' hc).headBeta extra) instVars)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveOptValidLoad (mkAppN (mkApp eFn' hc).headBeta extra) instVars)
    return ← mkAppOptM ``OptValidLoadWidthInstr.dite_intro #[some condP, some decInst, some tFn', some eFn', some pt, some pe]
  let some c := fn.constName? | throwError "decode_valid_load_width: cannot prove pure Option `{e}`"
  if let some e' ← SailAuto.tryReduceProdCasesOn c args then
    return ← proveOptValidLoad e' instVars
  if let some e' ← SailAuto.tryUnfoldMatcher c fn args then
    return ← proveOptValidLoad e' instVars
  let env ← getEnv
  if isCasesOnRecursor env c then
    if let some (.inductInfo indVal) := env.find? c.getPrefix then
      if args.size ≥ indVal.numParams + 1 + indVal.numIndices + 1 + indVal.numCtors then
        return ← SailAuto.mkCasesOnProof "decode_valid_load_width" c fn.constLevels! indVal args false {}
          (fun target _ => mkAppM ``OptValidLoadWidthInstr #[target])
          (fun body _ _ => proveOptValidLoad body instVars)
          (fun _ _ _ => throwError "decode_valid_load_width: unexpected monadic extra arg in pure Option `{e}`")
  throwError "decode_valid_load_width: cannot prove pure Option `{e}`"

private partial def proveDecodeValidLoadWidth (e : Expr) (isOpt : Bool)
    (optVars : Std.HashMap FVarId Expr := {})
    (instVars : Std.HashMap FVarId Expr := {}) : MetaM Expr := do
  let e := e.consumeMData
  let predConst := if isOpt then ``OptValidLoadWidthInstr else ``ValidLoadWidthInstr
  let mkGoal (x : Expr) : MetaM Expr := mkAppM ``PostSail #[mkConst predConst, x]
  let proveElem (val : Expr) : MetaM Expr := do
    if isOpt then proveOptValidLoad val instVars else proveInstValidLoad val instVars
  if let .letE n t v b _ := e then
    return ← withLetDecl n t v fun x => do
      let p ← proveDecodeValidLoadWidth (b.instantiate1 x) isOpt optVars instVars
      mkLetFVars #[x] p
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isLambda then
    return ← proveDecodeValidLoadWidth e.headBeta isOpt optVars instVars
  if let .letE n t v b _ := fn then
    return ← withLetDecl n t v fun x => do
      let p ← proveDecodeValidLoadWidth (mkAppN (b.instantiate1 x) args) isOpt optVars instVars
      mkLetFVars #[x] p
  if fn.isFVar then
    if let some val ← fn.fvarId!.getValue? then
      return ← proveDecodeValidLoadWidth (mkAppN val args).headBeta isOpt optVars instVars
  let some c := fn.constName? | throwError "decode_valid_load_width: non-constant head in {e}"
  if c == ``id && args.size ≥ 2 then
    return ← proveDecodeValidLoadWidth (mkAppN args[1]! args[2:]) isOpt optVars instVars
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
      let pm ← proveDecodeValidLoadWidth m true optVars instVars
      let fTy ← inferType f
      let dom ← match ← whnfD fTy with | .forallE _ d _ _ => pure d | _ => throwError "expected fn"
      let pf ← withLocalDeclD `opt dom fun x => do
        let hoptTy ← mkAppM ``OptValidLoadWidthInstr #[x]
        withLocalDeclD `_hopt hoptTy fun hopt => do
          let pb ← proveDecodeValidLoadWidth (mkApp f x).headBeta isOpt (optVars.insert x.fvarId! hopt) instVars
          mkLambdaFVars #[x, hopt] pb
      return ← mkAppOptM ``PostSail.bind_spec #[none, none, some (mkConst ``OptValidLoadWidthInstr), some (mkConst predConst), some m, some f, some pm, some pf]
    let fTy ← inferType f
    let dom ← match ← whnfD fTy with | .forallE _ d _ _ => pure d | _ => throwError "expected fn"
    let pf ← withLocalDeclD `x dom fun x => do
      let pb ← proveDecodeValidLoadWidth (mkApp f x).headBeta isOpt optVars instVars
      mkLambdaFVars #[x] pb
    return ← mkAppOptM ``PostSail.bind #[none, none, some (mkConst predConst), some m, some f, some pf]
  if c == ``SeqRight.seqRight then
    let p2 ← proveDecodeValidLoadWidth args[args.size - 1]! isOpt optVars instVars
    return ← mkAppOptM ``PostSail.seqRight #[none, none, some (mkConst predConst), some args[args.size - 2]!, some args[args.size - 1]!, some p2]
  if c == ``ite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tBr := mkAppN args[3]! args[5:]
    let eBr := mkAppN args[4]! args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveDecodeValidLoadWidth tBr isOpt optVars instVars)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveDecodeValidLoadWidth eBr isOpt optVars instVars)
    return ← mkAppOptM ``PostSail.ite_ctx #[none, some (mkConst predConst), some condP, some decInst, some tBr, some eBr, some pt, some pe]
  if c == ``dite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tFn := args[3]!
    let eFn := args[4]!
    let extra := args[5:]
    let pt ← withLocalDeclD `_hc condP fun hc => do mkLambdaFVars #[hc] (← proveDecodeValidLoadWidth (mkAppN (mkApp tFn hc).headBeta extra) isOpt optVars instVars)
    let pe ← withLocalDeclD `_hc (mkNot condP) fun hc => do mkLambdaFVars #[hc] (← proveDecodeValidLoadWidth (mkAppN (mkApp eFn hc).headBeta extra) isOpt optVars instVars)
    return ← mkAppOptM ``PostSail.dite #[none, some (mkConst predConst), some condP, some decInst, some tFn, some eFn, some pt, some pe]
  if c == ``LeanRV64D.Functions.internal_error then
    return ← mkAppOptM ``PostSail.internal_error #[none, some (mkConst predConst), some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
  if c == ``LeanRV64D.sailThrow || c == ``PreSail.sailThrow then
    return ← mkAppOptM ``PostSail.sailThrow #[none, some (mkConst predConst), some args[args.size - 1]!]
  if c == ``MonadExcept.throw || c == ``throwThe || c == ``EStateM.throw then
    return ← mkAppOptM ``PostSail.throwThe_error #[none, some (mkConst predConst), some args[args.size - 1]!]
  if let some e' ← SailAuto.tryUnfoldMatcher c fn args then
    let prf ← proveDecodeValidLoadWidth e' isOpt optVars instVars
    return mkApp2 (mkConst ``id [Level.zero]) (← mkGoal e) prf
  let env ← getEnv
  if let some e' ← SailAuto.tryReduceProdCasesOn c args then
    let prf ← proveDecodeValidLoadWidth e' isOpt optVars instVars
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
        let major := args[majorIdx]!
        let optHyp? : Option Expr ←
          if indName == ``Option then
            let majTy := (← whnfR (← inferType major)).consumeMData
            if majTy.getAppFn.isConstOf ``Option && majTy.getAppArgs.size == 1 &&
               majTy.getAppArgs[0]!.consumeMData.isConstOf ``instruction then
              if major.consumeMData.isFVar then
                if let some h := optVars[major.consumeMData.fvarId!]? then pure (some h)
                else pure (some (← proveOptValidLoad major instVars))
              else pure (some (← proveOptValidLoad major instVars))
            else pure none
          else pure none
        if indName == ``Option && args.size == 5 then
          if let .lam _ _ mBody _ := args[motiveIdx]! then
            if !mBody.hasLooseBVars && mBody.getAppFn.isConstOf ``LeanRV64D.SailM then
              let dom := args[0]!
              let noneBr := args[3]!
              let someFn := args[4]!
              let hn ← proveDecodeValidLoadWidth noneBr isOpt optVars instVars
              if let some ho := optHyp? then
                let hs ← withLocalDeclD `a dom fun a => do
                  let hOptSomeTy ← mkAppM ``OptValidLoadWidthInstr #[← mkAppOptM ``Option.some #[some dom, some a]]
                  withLocalDeclD `_hopt hOptSomeTy fun hopt => do
                    let instVars' := if dom.consumeMData.isConstOf ``LeanRV64D.instruction
                                     then instVars.insert a.fvarId! hopt else instVars
                    let pb ← proveDecodeValidLoadWidth (mkApp someFn a).headBeta isOpt optVars instVars'
                    mkLambdaFVars #[a, hopt] pb
                return ← mkAppOptM ``PostSail.option_casesOn_spec
                  #[some dom, none, some (mkConst ``OptValidLoadWidthInstr), some (mkConst predConst),
                    some major, some noneBr, some someFn, some ho, some hn, some hs]
              else
                let hs ← withLocalDeclD `a dom fun a => do
                  let pb ← proveDecodeValidLoadWidth (mkApp someFn a).headBeta isOpt optVars instVars
                  mkLambdaFVars #[a] pb
                return ← mkAppOptM ``PostSail.option_casesOn
                  #[some dom, none, some (mkConst predConst),
                    some major, some noneBr, some someFn, some hn, some hs]
        if optHyp?.isNone then
          return ← SailAuto.mkCasesOnProof "decode_valid_load_width" c fn.constLevels! indVal args false {}
            (fun target _ => mkGoal target)
            (fun body _ _ => proveDecodeValidLoadWidth body isOpt optVars instVars)
            (fun _ _ _ => throwError "decode_valid_load_width: unexpected monadic extra arg in `{e}`")
        let lvls := fn.constLevels!
        let propLvls := Level.zero :: lvls.tail!
        let params := args[:numParams].toArray
        let oldMotive := args[motiveIdx]!
        let indices := args[numParams + 1 : majorIdx].toArray
        let minors := args[minorsStart : minorsStart + numCtors].toArray
        let extra := args[minorsStart + numCtors :].toArray
        let newMotive ← forallTelescope (← inferType oldMotive) fun mVars _ => do
          let eAbstract := mkAppN (mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ mVars ++ minors)) extra
          let g ← mkGoal eAbstract
          let hTy ← mkAppM ``OptValidLoadWidthInstr #[mVars.back!]
          mkLambdaFVars mVars (mkForall `_hopt .default hTy g)
        let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive] ++ indices ++ #[major])
        let mut newMinors : Array Expr := #[]
        let mut curType ← inferType headPrefix
        for i in [:numCtors] do
          curType ← whnfD curType
          let .forallE _ minorExpectedTy restTy _ := curType | throwError "unexpected casesOn"
          let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
            let fields := allVars[:allVars.size - 1].toArray
            let branchBody := (mkAppN (mkAppN minors[i]! fields) extra).headBeta
            let mut instVars' := instVars
            if fields.size == 1 then
              let fTy ← whnfR (← inferType fields[0]!)
              if fTy.isConstOf ``LeanRV64D.instruction then
                instVars' := instVars.insert fields[0]!.fvarId! allVars.back!
            let prf ← proveDecodeValidLoadWidth branchBody isOpt optVars instVars'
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
      let prf ← proveDecodeValidLoadWidth e' isOpt optVars instVars
      return mkApp2 (mkConst ``id [Level.zero]) (← mkGoal e) prf
  throwError "decode_valid_load_width: cannot discharge `{c}` in `{e}`"

elab "decode_valid_load_width_auto" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let args := target.consumeMData.getAppArgs
    if h : args.size ≥ 2 then
      let m := args[args.size - 1]
      let prf ← proveDecodeValidLoadWidth m false
      goal.assign prf
    else
      throwError "decode_valid_load_width_auto: expected `PostSail ValidLoadWidthInstr _`"

end LoadWidthAuto

set_option maxRecDepth 4096 in
private theorem postSail_encdec_backwards_validLoadWidth (bv : BitVec 32) :
    PostSail ValidLoadWidthInstr (encdec_backwards bv) := by
  decode_valid_load_width_auto

set_option maxRecDepth 4096 in
private theorem postSail_encdec_capmode_backwards_validLoadWidth (bv : BitVec 32) :
    PostSail ValidLoadWidthInstr (encdec_capmode_backwards bv) := by
  decode_valid_load_width_auto

set_option maxRecDepth 4096 in
private theorem postSail_encdec_compressed_backwards_validLoadWidth (bv : BitVec 16) :
    PostSail ValidLoadWidthInstr (encdec_compressed_backwards bv) := by
  decode_valid_load_width_auto

set_option maxRecDepth 4096 in
private theorem postSail_encdec_compressed_capmode_backwards_validLoadWidth (bv : BitVec 16) :
    PostSail ValidLoadWidthInstr (encdec_compressed_capmode_backwards bv) := by
  decode_valid_load_width_auto

theorem ext_decode_validLoadWidth (bv : BitVec 32) :
    PostSail ValidLoadWidthInstr (ext_decode bv) := by
  unfold ext_decode
  refine PostSail.bind (effective_cheri_mode ()) fun m => ?_
  cases m with
  | IntPtrMode => exact postSail_encdec_backwards_validLoadWidth bv
  | CapPtrMode =>
    refine PostSail.bind_spec (postSail_encdec_capmode_backwards_validLoadWidth bv) fun inst hinst => ?_
    cases inst with
    | Make_instruction_N n =>
      cases n with
      | NOT_CAPMODE _ => exact postSail_encdec_backwards_validLoadWidth bv
      | _ => exact PostSail.pure trivial
    | _ => exact PostSail.pure hinst

theorem ext_decode_compressed_validLoadWidth (bv : BitVec 16) :
    PostSail ValidLoadWidthInstr (ext_decode_compressed bv) := by
  unfold ext_decode_compressed
  refine PostSail.bind (effective_cheri_mode ()) fun m => ?_
  cases m with
  | IntPtrMode => exact postSail_encdec_compressed_backwards_validLoadWidth bv
  | CapPtrMode =>
    refine PostSail.bind_spec (postSail_encdec_compressed_capmode_backwards_validLoadWidth bv) fun inst hinst => ?_
    cases inst with
    | Make_instruction_N n =>
      cases n with
      | NOT_C_CAPMODE _ => exact postSail_encdec_compressed_backwards_validLoadWidth bv
      | _ => exact PostSail.pure trivial
    | _ => exact PostSail.pure hinst

/-! #### 4b. `SafeNonInterf` combinators & non-memory helper derivations -/

theorem SafeNonInterf.pure {P : State → Prop} {S : BitVec 64 → Prop} {α : Type} (a : α) :
    SafeNonInterf P S (Pure.pure a : SailM α) :=
  LowEqRel.toSafeNonInterf (LowEqRel.pure a)

theorem SafeNonInterf.ite {P : State → Prop} {S : BitVec 64 → Prop} {α : Type}
    {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → SafeNonInterf P S t) (he : ¬ c → SafeNonInterf P S e) :
    SafeNonInterf P S (if c then t else e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem SafeNonInterfP.internal_error {P : State → Prop} {S : BitVec 64 → Prop} {α : Type}
    (file : String) (line : Int) (msg : String) :
    SafeNonInterfP P S (LeanRV64D.Functions.internal_error file line msg : SailM α) :=
  fun _ _ _ _ _ _ h => False.elim (internal_error_not_ok h)

theorem SafeNonInterfP.sail_assert {P : State → Prop} {S : BitVec 64 → Prop}
    (c : Bool) (msg : String) :
    SafeNonInterfP P S (LeanRV64D.sail_assert c msg) :=
  fun s1 s2 a s1' hP hlow h => by
    obtain ⟨hc, hs1'⟩ := sail_assert_ok_elim h
    subst s1'
    have h2 : (LeanRV64D.sail_assert c msg).run s2 = .ok () s2 := by
      cases c <;> simp_all [LeanRV64D.sail_assert, PreSail.sail_assert]
    have ha : a = () := by cases a; rfl
    subst ha
    exact ⟨hP, s2, h2, hlow⟩

private theorem pureCtrlRel_toSafeNonInterfP_core
    {SandboxPAddr SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    {α : Type} {m : SailM α}
    (hpc : PureCtrlRel m) (hle : LowEqRel SecretPAddr m) :
    SafeNonInterfP (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr m :=
  SafeNonInterfP.of_pureCtrl_lowEq (fun _ _ h hs => h.ofRegionCtrlStep hs) hpc hle

private theorem pureCtrlRelME_toSafeNonInterfPME_core
    {SandboxPAddr SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    {ε α : Type} {m : SailME ε α}
    (hpc : PureCtrlRelME m) (hle : LowEqRelME SecretPAddr m) :
    SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr m :=
  SafeNonInterfPME.of_pureCtrl_lowEq (fun _ _ h hs => h.ofRegionCtrlStep hs) hpc hle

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

local macro "bind_pure_ni_me " : tactic =>
  `(tactic| (refine SafeNonInterfPME.bind ?_ fun _ => ?_;
             · exact pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)))

local macro "bind_pure_ni_me " " => " x:ident : tactic =>
  `(tactic| (refine SafeNonInterfPME.bind ?_ fun $x => ?_;
             · exact pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)))

/-! #### 4c. Scalar/FP/LR loads and Scalar/FP/SC stores (6 base ops) -/

private theorem execute_LOAD_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (imm : BitVec 12) (rs1 rd : regidx) (is_unsigned : Bool) (width : Nat) (hw : ValidMemWidth width) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_LOAD imm rs1 rd is_unsigned width) := by
  have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  unfold execute_LOAD
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  refine SafeNonInterf.bind (vmem_read_safeNonInterf ctx rs1 _ width hw (.Read .Data) (Or.inl rfl) false false false) fun r => ?_
  cases r with
  | Err _ => exact SafeNonInterf.pure _
  | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto)

private theorem execute_LOAD_FP_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (imm : BitVec 12) (rs1 : regidx) (rd : fregidx) (width : Nat) (hw : ValidMemWidth width) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_LOAD_FP imm rs1 rd width) := by
  have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  unfold execute_LOAD_FP
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  refine SafeNonInterf.bind (vmem_read_safeNonInterf ctx rs1 _ width hw (.Read .Data) (Or.inl rfl) false false false) fun r => ?_
  cases r with
  | Err _ => exact SafeNonInterf.pure _
  | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto)

private theorem execute_LOADRES_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (aq rl : Bool) (rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) (rd : regidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_LOADRES aq rl rs1 width rd) := by
  have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  unfold execute_LOADRES
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  refine SafeNonInterf.bind (vmem_read_safeNonInterf ctx rs1 _ width hw (.Read .Data) (Or.inl rfl) aq (aq && rl) true) fun r => ?_
  cases r with
  | Err _ => exact SafeNonInterf.pure _
  | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto)

private theorem execute_STORE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (imm : BitVec 12) (rs2 rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_STORE imm rs2 rs1 width) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_STORE
  dsimp only
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun raw => ?_
  simp only [pure_bind]
  refine SafeNonInterf.bind (vmem_write_safeNonInterf ctx rs1 _ width hw _ false false false) fun r => ?_
  cases r <;> exact SafeNonInterf.pure _

private theorem execute_STORE_FP_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (imm : BitVec 12) (rs2 : fregidx) (rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_STORE_FP imm rs2 rs1 width) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_STORE_FP
  dsimp only
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun raw => ?_
  simp only [pure_bind]
  refine SafeNonInterf.bind (vmem_write_safeNonInterf ctx rs1 _ width hw _ false false false) fun r => ?_
  cases r with
  | Err _ => exact SafeNonInterf.pure _
  | Ok b => cases b
            · exact (SafeNonInterfP.internal_error _ _ _).weaken
            · exact SafeNonInterf.pure _

private theorem execute_STORECON_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) (rd : regidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_STORECON aq rl rs2 rs1 width rd) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_STORECON
  dsimp only
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun raw => ?_
  simp only [pure_bind]
  refine SafeNonInterf.bind (vmem_write_safeNonInterf ctx rs1 _ width hw _ (aq && rl) rl true) fun r => ?_
  cases r with
  | Err _ => exact SafeNonInterf.pure _
  | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto)

/-! #### 4d. Capability memory ops, `AMO`, `ZICBOZ`, and `ZICBOM` -/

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

private theorem dvd_of_is_aligned_bits' {va : BitVec 64} {w : Nat}
    (hw : ValidMemWidth w) (h : is_aligned_bits va w = true) : w ∣ va.toNat := by
  rcases hw with rfl | rfl | rfl | rfl
  · exact Nat.one_dvd _
  all_goals
    simp only [is_aligned_bits, beq_iff_eq, Sail.BitVec.extractLsb, zeros] at h
    have hm := congrArg BitVec.toNat h
    simp [BitVec.extractLsb_toNat] at hm
    exact Nat.dvd_of_mod_eq_zero hm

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

private theorem stateEq_cap_mem_standard_errors (auth_val : Capability) (vaddr : virtaddr)
    (acc : CapAccessType) : StateEq (cap_mem_standard_errors auth_val vaddr acc) :=
  fun s r s' h => (pureSail_cap_mem_standard_errors auth_val vaddr acc s r s' h).1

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

private theorem execute_LoadCapImm_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rd rs1 : regidx) (imm : BitVec 12) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_LoadCapImm rd rs1 imm) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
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
      ((UnprivCapInv.fullUnprivOn SandboxPAddr Auth s1 htag).get_cheri_mode_cap_addr
        rs1 _ s1 (auth_val, Virtaddr va) s1 hinv.toFullUnprivSelf hp).2.1
    have hva_in : ∀ k < Functions.cap_size.toNat, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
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
    obtain ⟨hstr, htr2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
      ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow (Virtaddr va) (.Read typ) tr str htr
    subst str
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    | Ok tup =>
      rcases tup with ⟨pa, pbmt, ep⟩
      dsimp only at hrun ⊢
      have hsub_tr := hinv.subpageTranslate hSvade ctx.sandbox.vmemSafe
      obtain ⟨hnowrap, hin⟩ := hsub_tr va Functions.cap_size.toNat (.Read typ) (bits_of_physaddr pa) pbmt ep s1
        (by decide) hsub hva_in (by cases pa; exact htr)
      have hout : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
        fun k hk => ctx.disjoint _ (hin k hk)
      sail_step hrun => mr, smr, hmr
      obtain ⟨hsmr, hmr2⟩ := mem_read_cap_nonInterf htag heni (.Read .Data) pa pbmt false false false
        hnowrap hout s1 s2 mr smr hlow hmr
      subst smr
      simp only [Bool.false_and] at hrun ⊢
      rw [esm_bind_ok hmr2]
      cases mr with
      | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
      | Ok v => exact LowEqRel.toSafeNonInterf (by loweq_auto) s1 s2 res s1' hinv hlow hrun

private theorem execute_LoadResCap_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rd rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_LoadResCap rd rs1 aq rl) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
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
      ((UnprivCapInv.fullUnprivOn SandboxPAddr Auth s1 htag).get_cheri_mode_cap_addr
        rs1 _ s1 (auth_val, Virtaddr va) s1 hinv.toFullUnprivSelf hp).2.1
    have hva_in : ∀ k < Functions.cap_size.toNat, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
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
    obtain ⟨hstr, htr2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
      ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow (Virtaddr va) (.Read typ) tr str htr
    subst str
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    | Ok tup =>
      rcases tup with ⟨pa, pbmt, ep⟩
      have hsub_tr := hinv.subpageTranslate hSvade ctx.sandbox.vmemSafe
      obtain ⟨hnowrap, hin⟩ := hsub_tr va Functions.cap_size.toNat (.Read typ) (bits_of_physaddr pa) pbmt ep s1
        (by decide) hsub hva_in (by cases pa; exact htr)
      have hout : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
        fun k hk => ctx.disjoint _ (hin k hk)
      sail_step hrun => mr, smr, hmr
      obtain ⟨hsmr, hmr2⟩ := mem_read_cap_nonInterf htag heni (.Read .Data) pa pbmt aq (aq && rl) true
        hnowrap hout s1 s2 mr smr hlow hmr
      subst smr
      rw [esm_bind_ok hmr2]
      cases mr with
      | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
      | Ok v => exact LowEqRel.toSafeNonInterf (by loweq_auto) s1 s2 res s1' hinv hlow hrun

private theorem execute_StoreCapImm_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rs2 rs1 : regidx) (imm : BitVec 12) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_StoreCapImm rs2 rs1 imm) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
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
    obtain ⟨hstr, htr2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
      ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow vaddr _ tr str htr
    subst str
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto) s1 s2 res s1' hinv hlow hrun

private theorem execute_StoreCondCap_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_StoreCondCap rd rs2 rs1 aq rl) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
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
    obtain ⟨hstr, htr2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
      ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow vaddr _ tr str htr
    subst str
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto) s1 s2 res s1' hinv hlow hrun

private theorem execute_AMOSwapCap_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_AMOSwapCap rd rs2 rs1 aq rl) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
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
      ((UnprivCapInv.fullUnprivOn SandboxPAddr Auth s1 htag).get_cheri_mode_cap_addr
        rs1 _ s1 (auth_val, Virtaddr va) s1 hinv.toFullUnprivSelf hp).2.1
    have hva_in : ∀ k < Functions.cap_size.toNat, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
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
    obtain ⟨hstr, htr2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
      ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow (Virtaddr va)
      (.ReadWrite (typ, if c2.tag = true then ext_access_type.Tagged else ext_access_type.Data)) tr str htr
    subst str
    rw [esm_bind_ok htr2]
    cases tr with
    | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    | Ok tup =>
      rcases tup with ⟨pa, pbmt, ep⟩
      have hsub_tr := hinv.subpageTranslate hSvade ctx.sandbox.vmemSafe
      obtain ⟨hnowrap, hin⟩ := hsub_tr va Functions.cap_size.toNat
        (.ReadWrite (typ, if c2.tag = true then ext_access_type.Tagged else ext_access_type.Data))
        (bits_of_physaddr pa) pbmt ep s1
        (by decide) hsub hva_in (by cases pa; exact htr)
      have hout : ∀ k < Functions.cap_size.toNat, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
        fun k hk => ctx.disjoint _ (hin k hk)
      cases hwea : mem_write_ea_cap pa (aq && rl) rl false with
      | Err _ => simp only [hwea] at hrun ⊢; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
      | Ok _ =>
        simp only [hwea] at hrun ⊢
        sail_step hrun => mr, smr, hmr
        obtain ⟨hsmr, hmr2⟩ := mem_read_cap_nonInterf htag heni
          (.ReadWrite (typ, if c2.tag = true then ext_access_type.Tagged else ext_access_type.Data))
          pa pbmt aq (aq && rl) false
          hnowrap hout s1 s2 mr smr hlow hmr
        subst smr
        rw [esm_bind_ok hmr2]
        cases mr with
        | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
        | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto) s1 s2 res s1' hinv hlow hrun

private theorem execute_AMO_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (op : amoop) (aq rl : Bool) (rs2 rs1 : regidx) (width : Nat) (hw : ValidMemWidth width) (rd : regidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_AMO op aq rl rs2 rs1 width rd) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam; have heni := ctx.externNi
  unfold execute_AMO
  dsimp only
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  intro s1 s2 res s1' hinv hlow hrun
  sail_step hrun => eda, seda, heda
  have hseda := stateEq_ext_data_get_addr rs1 _ _ width s1 eda seda heda; subst seda
  obtain ⟨seda2, heda2, _⟩ := loweq_ext_data_get_addr SecretPAddr htag heni rs1 _ _ width s1 s2 eda s1 hlow heda
  have hseda2 := stateEq_ext_data_get_addr rs1 _ _ width s2 eda seda2 heda2; subst seda2
  rw [esm_bind_ok heda2]
  cases eda with
  | Ext_DataAddr_Error _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | Ext_DataAddr_OK vaddr =>
    rcases vaddr with ⟨va⟩
    obtain ⟨_, auth_val, hauth_in, hauth_bytes⟩ :=
      ext_data_get_addr_read_spec rs1 _ width _ (Or.inr rfl) s1 va s1 hinv.bounded heda
    have hva_in : ∀ k < width, SandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) :=
      fun k hk => ctx.readFetchBound.1 auth_val _ hauth_in (hauth_bytes k hk)
    dsimp only at hrun ⊢
    by_cases hna : (Functions.not (is_aligned_bits (bits_of_virtaddr (Virtaddr va)) width)) = true
    · simp only [hna, ↓reduceIte] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    · simp only [Bool.eq_false_iff.mpr hna, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
      have halign_t : is_aligned_bits (bits_of_virtaddr (Virtaddr va)) width = true := by
        simpa [Functions.not] using hna
      have hdvd : width ∣ va.toNat := dvd_of_is_aligned_bits' hw halign_t
      have hsub : va.toNat % 4096 + width ≤ 4096 :=
        subpage_of_aligned_dvd_4096' (by rcases hw with rfl | rfl | rfl | rfl <;> decide) hdvd
      sail_step hrun => tr, str, htr
      obtain ⟨hstr, htr2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
        ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow (Virtaddr va) (.ReadWrite (.Data, .Data)) tr str htr
      subst str
      rw [esm_bind_ok htr2]
      cases tr with
      | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
      | Ok tup =>
        rcases tup with ⟨pa, pbmt, ep⟩
        have hsub_tr := hinv.subpageTranslate hSvade ctx.sandbox.vmemSafe
        obtain ⟨hnowrap, hin⟩ := hsub_tr va width (.ReadWrite (.Data, .Data)) (bits_of_physaddr pa) pbmt ep s1
          (by rcases hw with rfl | rfl | rfl | rfl <;> decide) hsub hva_in (by cases pa; exact htr)
        have hout : ∀ k < width, ¬ SecretPAddr (BitVec.ofNat 64 ((bits_of_physaddr pa).toNat + k)) :=
          fun k hk => ctx.disjoint _ (hin k hk)
        sail_step hrun => rx, srx, hrx
        have hsrx := stateEq_rX_bits rs2 s1 rx srx hrx; subst srx
        obtain ⟨srx2, hrx2, _⟩ := loweq_rX_bits SecretPAddr htag heni rs2 s1 s2 rx s1 hlow hrx
        have hsrx2 := stateEq_rX_bits rs2 s2 rx srx2 hrx2; subst srx2
        rw [esm_bind_ok hrx2]
        sail_step hrun => rs2v, srs2v, hrs2v
        obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrs2v
        rw [esm_bind_ok (rfl : (Pure.pure _ : SailM _).run s2 = _)]
        sail_step hrun => ea, sea, hea
        have hsea := stateEq_mem_write_ea _ _ _ _ _ s1 ea sea hea; subst sea
        obtain ⟨sea2, hea2, _⟩ := loweq_mem_write_ea SecretPAddr htag heni _ _ _ _ _ s1 s2 ea s1 hlow hea
        have hsea2 := stateEq_mem_write_ea _ _ _ _ _ s2 ea sea2 hea2; subst sea2
        rw [esm_bind_ok hea2]
        cases ea with
        | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
        | Ok _ =>
          sail_step hrun => mr, smr, hmr
          obtain ⟨hsmr, hmr2⟩ := mem_read_nonInterf htag heni (.ReadWrite (.Data, .Data)) pbmt pa width aq (aq && rl) true
            (by rcases hw with rfl | rfl | rfl | rfl <;> decide) hnowrap hout s1 s2 mr smr hlow hmr
          subst smr
          rw [esm_bind_ok hmr2]
          cases mr with
          | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
          | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto) s1 s2 res s1' hinv hlow hrun

private theorem stateEq_cbo_zero_enabled' (p : Privilege) : StateEq (cbo_zero_enabled p) := by
  intro s r s' h
  unfold cbo_zero_enabled at h
  sail_step h => a, sa, ha; rw [(readReg_ok_elim ha).2] at h
  sail_step h => b, sb, hb; rw [(readReg_ok_elim hb).2] at h
  exact stateEq_feature_enabled_for_priv p _ _ s r s' h

private theorem execute_ZICBOZ_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rs1 : regidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (execute_ZICBOZ rs1) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  intro s1 s2 res s1' hinv hlow hrun
  unfold execute_ZICBOZ at hrun ⊢
  sail_step hrun => p, sp, hp; have hsp := stateEq_cur_privilege s1 p sp hp; subst sp
  obtain ⟨sp2, hp2, _⟩ := loweq_cur_privilege SecretPAddr htag heni () s1 s2 p s1 hlow hp
  have hsp2 := stateEq_cur_privilege s2 p sp2 hp2; subst sp2
  rw [esm_bind_ok hp2]
  sail_step hrun => en, sen, hen
  have hsen := stateEq_cbo_zero_enabled' p s1 en sen hen; subst sen
  obtain ⟨sen2, hen2, _⟩ := loweq_cbo_zero_enabled SecretPAddr htag heni p s1 s2 en s1 hlow hen
  have hsen2 := stateEq_cbo_zero_enabled' p s2 en sen2 hen2; subst sen2
  rw [esm_bind_ok hen2]
  cases en with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
  | true =>
    simp only [↓reduceIte] at hrun ⊢
    sail_step hrun => rx, srx, hrx
    have hsrx := stateEq_rX_bits rs1 s1 rx srx hrx; subst srx
    obtain ⟨srx2, hrx2, _⟩ := loweq_rX_bits SecretPAddr htag heni rs1 s1 s2 rx s1 hlow hrx
    have hsrx2 := stateEq_rX_bits rs1 s2 rx srx2 hrx2; subst srx2
    rw [esm_bind_ok hrx2]
    sail_step hrun => eda, seda, heda
    have hseda := stateEq_ext_data_get_addr rs1 _ _ _ s1 eda seda heda; subst seda
    obtain ⟨seda2, heda2, _⟩ := loweq_ext_data_get_addr SecretPAddr htag heni rs1 _ _ _ s1 s2 eda s1 hlow heda
    have hseda2 := stateEq_ext_data_get_addr rs1 _ _ _ s2 eda seda2 heda2; subst seda2
    rw [esm_bind_ok heda2]
    cases eda with
    | Ext_DataAddr_Error _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    | Ext_DataAddr_OK vaddr =>
      sail_step hrun => tr, str, htr
      obtain ⟨hstr, htr2⟩ := translateAddr_lowEq hSvade hinv.dbgEq hinv.privEq hinv.ctrl hinv.memOutside
        ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlow vaddr (.Write .Data) tr str htr
      subst str
      rw [esm_bind_ok htr2]
      cases tr with
      | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
      | Ok _ => exact LowEqRel.toSafeNonInterf (by loweq_auto) s1 s2 res s1' hinv hlow hrun

private theorem process_clean_inval_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rs1 : regidx) (cbop cbop_orig : cbop_zicbom) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_clean_inval rs1 cbop cbop_orig) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_clean_inval
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun rx => ?_
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun cond_b => ?_
  cases cond_b with
  | true =>
    simp only [↓reduceIte]
    exact SafeNonInterf.pure _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro s1 s2 res s1' hinv hlow hrun
    sail_step hrun => eda, seda, heda
    have hseda := stateEq_ext_data_get_addr rs1 _ _ _ s1 eda seda heda; subst seda
    obtain ⟨seda2, heda2, _⟩ := loweq_ext_data_get_addr SecretPAddr htag heni rs1 _ _ _ s1 s2 eda s1 hlow heda
    have hseda2 := stateEq_ext_data_get_addr rs1 _ _ _ s2 eda seda2 heda2; subst seda2
    rw [esm_bind_ok heda2]
    cases eda with
    | Ext_DataAddr_Error _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact ⟨s2, rfl, hlow⟩
    | Ext_DataAddr_OK vaddr =>
      have hres_ni : SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (do
          match ← translateAddr vaddr (.Read .Data) with
          | .Ok (paddr, pbmt, _) =>
            let ep ← effectivePrivilege (.Read .Data) (← readReg Register.mstatus) (← cur_privilege ())
            let exc_read ← phys_access_check (.Read .Data) ep pbmt paddr (2 ^i Functions.plat_cache_block_size_exp) false
            let exc_write ← phys_access_check (.Write .Data) ep pbmt paddr (2 ^i Functions.plat_cache_block_size_exp) false
            match (exc_read, exc_write) with
            | (none, none) => Pure.pure none
            | (.some _, none) => Pure.pure none
            | (none, .some _) => Pure.pure none
            | (.some _, .some e1) => Pure.pure (some e1)
          | .Err (e, _) => Pure.pure (some e)) := by
        intro sa sb oexc sa' ha hlab ho
        sail_step ho => tr, str, htr
        obtain ⟨hstr, htr2⟩ := translateAddr_lowEq hSvade ha.dbgEq ha.privEq ha.ctrl ha.memOutside
          ctx.sandbox.vmemSafe.1 ctx.secretPtProtected hlab vaddr (.Read .Data) tr str htr
        subst str
        rw [esm_bind_ok htr2]
        cases tr with
        | Err _ => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp ho; exact ⟨sb, rfl, hlab⟩
        | Ok _ => exact (by loweq_auto : LowEqRel SecretPAddr _) sa sb oexc sa' hlab ho
      refine SafeNonInterf.bind
        (fun sa sb oexc sa' ha hlab ho => by
          have hpres : CoreSandboxInv Auth SandboxPAddr s0 sa' := by
            sail_step ho => tr, str, htr
            have hstr := stateEq_translateAddr_of_svade hSvade vaddr (.Read .Data) sa tr str htr; subst str
            cases tr with
            | Err _ => exact (pure_ok_iff.mp ho).2 ▸ ha
            | Ok _ => exact ha.ofPureCtrlStep ((by pure_ctrl_auto : PureCtrlRel _) sa oexc sa' ho)
          exact ⟨hpres, hres_ni sa sb oexc sa' ha hlab ho⟩)
        (fun _ => LowEqRel.toSafeNonInterf (by loweq_auto))
        s1 s2 res s1' hinv hlow hrun

private theorem execute_ZICBOM_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (op : cbop_zicbom) (rs1 : regidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (execute_ZICBOM op rs1) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_ZICBOM
  cases op with
  | CBO_CLEAN =>
    dsimp only
    refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun p => ?_
    refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun b => ?_
    cases b with
    | false => exact SafeNonInterf.pure _
    | true => exact process_clean_inval_nonInterf ctx rs1 .CBO_CLEAN .CBO_CLEAN
  | CBO_FLUSH =>
    dsimp only
    refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun p => ?_
    refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun b => ?_
    cases b with
    | false => exact SafeNonInterf.pure _
    | true => exact process_clean_inval_nonInterf ctx rs1 .CBO_FLUSH .CBO_FLUSH
  | CBO_INVAL =>
    dsimp only
    refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun p => ?_
    refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun priv => ?_
    cases priv with
    | CBOP_ILLEGAL => exact SafeNonInterf.pure _
    | CBOP_ILLEGAL_VIRTUAL => exact (SafeNonInterfP.internal_error _ _ _).weaken
    | CBOP_INVAL_INVAL => exact process_clean_inval_nonInterf ctx rs1 .CBO_INVAL .CBO_INVAL
    | CBOP_INVAL_FLUSH => exact process_clean_inval_nonInterf ctx rs1 .CBO_FLUSH .CBO_INVAL

/-! #### 4e. Vector memory instructions (12 ops: 6 loads, 5 stores, 1 mask load/store) -/

private theorem safeNonInterfPME_vmem_read_ok {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    {ε α : Type} {rs : regidx} {off : BitVec 64} {w : Nat} (hw : ValidMemWidth w)
    {aq rl res : Bool} {k : Result (BitVec (8 * w)) ExecutionResult → SailME ε α}
    (hErr : ∀ e, SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (k (.Err e)))
    (hOk : ∀ v, SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (k (.Ok v))) :
    SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      ((liftM (vmem_read rs off w (.Read .Data) aq rl res) : SailME ε _) >>= k) := by
  refine SafeNonInterfPME.bind
    (SafeNonInterfPME.lift (vmem_read_safeNonInterf ctx rs off w hw (.Read .Data) (Or.inl rfl) aq rl res))
    fun r => by cases r with | Err e => exact hErr e | Ok v => exact hOk v

private theorem safeNonInterfPME_vmem_write_ok {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    {ε α : Type} {rs : regidx} {off : BitVec 64} {w : Nat} (hw : ValidMemWidth w)
    {data : BitVec (8 * w)} {aq rl res : Bool}
    {k : Result Bool ExecutionResult → SailME ε α}
    (hErr : ∀ e, SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (k (.Err e)))
    (hFail : SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (k (.Ok false)))
    (hOk : SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (k (.Ok true))) :
    SafeNonInterfPME (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      ((liftM (vmem_write rs off w data (.Write .Data) aq rl res) : SailME ε _) >>= k) := by
  refine SafeNonInterfPME.bind
    (SafeNonInterfPME.lift (vmem_write_safeNonInterf ctx rs off w hw data aq rl res))
    fun r => by cases r with
      | Err e => exact hErr e
      | Ok b => cases b <;> first | exact hFail | exact hOk

private theorem process_vlseg_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (vm : BitVec 1) (vd : vregidx) (w : Nat) (hw : ValidMemWidth w)
    (rs1 : regidx) (EMUL_pow : Int) (num_elem : Nat) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vlseg nf vm vd w rs1 EMUL_pow num_elem) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vlseg
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
    fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => ?_)
  · refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
    bind_pure_ni_me
    refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
      fun _ => SafeNonInterfPME.pure _
    exact safeNonInterfPME_vmem_read_ok ctx hw
      (fun _ => SafeNonInterfPME.throw_bind _ _)
      (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
  · refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
    refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ =>
      SafeNonInterfPME.bind (pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
        fun _ => SafeNonInterfPME.pure _)
      fun _ => SafeNonInterfPME.pure _

private theorem process_vlsegff_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (vm : BitVec 1) (vd : vregidx) (w : Nat) (hw : ValidMemWidth w)
    (rs1 : regidx) (EMUL_pow : Int) (num_elem : Nat) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vlsegff nf vm vd w rs1 EMUL_pow num_elem) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vlsegff
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me
  refine SafeNonInterfPME.bind
    (SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
      fun _ => SafeNonInterfPME.pure _)
    fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => ?_)
    (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
  refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
  refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => ?_)
  · refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
      fun _ => SafeNonInterfPME.pure _
    exact safeNonInterfPME_vmem_read_ok ctx hw
      (fun _ => SafeNonInterfPME.bind
        (SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.throw _)
          (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)))
        fun _ => SafeNonInterfPME.bind (SafeNonInterfPME.pure _) fun _ => SafeNonInterfPME.pure _)
      (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
  · refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ =>
      SafeNonInterfPME.bind (pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
        fun _ => SafeNonInterfPME.pure _)
      fun _ => SafeNonInterfPME.pure _

private theorem process_vlsseg_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (vm : BitVec 1) (vd : vregidx) (w : Nat) (hw : ValidMemWidth w)
    (rs1 rs2 : regidx) (EMUL_pow : Int) (num_elem : Nat) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vlsseg nf vm vd w rs1 rs2 EMUL_pow num_elem) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vlsseg
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
    fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => ?_)
  · refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
    bind_pure_ni_me
    refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
      fun _ => SafeNonInterfPME.pure _
    exact safeNonInterfPME_vmem_read_ok ctx hw
      (fun _ => SafeNonInterfPME.throw_bind _ _)
      (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
  · refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
    refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ =>
      SafeNonInterfPME.bind (pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
        fun _ => SafeNonInterfPME.pure _)
      fun _ => SafeNonInterfPME.pure _

private theorem process_vlxseg_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (vm : BitVec 1) (vd : vregidx) (idx_b data_b : Nat) (hw : ValidMemWidth data_b)
    (idx_p data_p : Int) (rs1 : regidx) (vs2 : vregidx) (num_elem : Nat) (mop : Int) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vlxseg nf vm vd idx_b data_b idx_p data_p rs1 vs2 num_elem mop) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vlxseg
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
    fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => ?_)
  · refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
    bind_pure_ni_me
    refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
      fun _ => SafeNonInterfPME.pure _
    exact safeNonInterfPME_vmem_read_ok ctx hw
      (fun _ => SafeNonInterfPME.throw_bind _ _)
      (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
  · refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
    refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ =>
      SafeNonInterfPME.bind (pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
        fun _ => SafeNonInterfPME.pure _)
      fun _ => SafeNonInterfPME.pure _

private theorem process_vlre_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (vd : vregidx) (w : Nat) (hw : ValidMemWidth w)
    (rs1 : regidx) (elem_per_reg : Nat) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vlre nf vd w rs1 elem_per_reg) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vlre
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.pure _) (fun _ => ?_)
  refine SafeNonInterfPME.bind ?_ fun ⟨_, _⟩ => ?_
  · refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => SafeNonInterfPME.pure _)
    refine SafeNonInterfPME.bind
      (SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
        fun _ => SafeNonInterfPME.pure _)
      fun _ => SafeNonInterfPME.pure _
    bind_pure_ni_me
    refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
    exact safeNonInterfPME_vmem_read_ok ctx hw
      (fun _ => SafeNonInterfPME.throw _)
      (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
  · refine SafeNonInterfPME.bind
      (SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
        fun _ => SafeNonInterfPME.pure _)
      fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
    refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
      fun _ => SafeNonInterfPME.pure _
    bind_pure_ni_me
    refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
    exact safeNonInterfPME_vmem_read_ok ctx hw
      (fun _ => SafeNonInterfPME.throw _)
      (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))

private theorem process_vsseg_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (vm : BitVec 1) (vs3 : vregidx) (w : Nat) (hw : ValidMemWidth w)
    (rs1 : regidx) (EMUL_pow : Int) (num_elem : Nat) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vsseg nf vm vs3 w rs1 EMUL_pow num_elem) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vsseg
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
    fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => SafeNonInterfPME.bind (SafeNonInterfPME.pure _) fun _ => SafeNonInterfPME.pure _)
  refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
  bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
    fun _ => SafeNonInterfPME.pure _
  bind_pure_ni_me
  exact safeNonInterfPME_vmem_write_ok ctx hw
    (fun _ => SafeNonInterfPME.throw_bind _ _)
    (SafeNonInterfPME.bind (SafeNonInterfPME.internal_error _ _ _) fun _ =>
      SafeNonInterfPME.bind (SafeNonInterfPME.pure _) fun _ => SafeNonInterfPME.pure _)
    (pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))

private theorem process_vssseg_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (vm : BitVec 1) (vs3 : vregidx) (w : Nat) (hw : ValidMemWidth w)
    (rs1 rs2 : regidx) (EMUL_pow : Int) (num_elem : Nat) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vssseg nf vm vs3 w rs1 rs2 EMUL_pow num_elem) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vssseg
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
    fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => SafeNonInterfPME.bind (SafeNonInterfPME.pure _) fun _ => SafeNonInterfPME.pure _)
  refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
  bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
    fun _ => SafeNonInterfPME.pure _
  bind_pure_ni_me
  exact safeNonInterfPME_vmem_write_ok ctx hw
    (fun _ => SafeNonInterfPME.throw_bind _ _)
    (SafeNonInterfPME.bind (SafeNonInterfPME.internal_error _ _ _) fun _ =>
      SafeNonInterfPME.bind (SafeNonInterfPME.pure _) fun _ => SafeNonInterfPME.pure _)
    (pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))

private theorem process_vsxseg_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (vm : BitVec 1) (vs3 : vregidx) (idx_b data_b : Nat) (hw : ValidMemWidth data_b)
    (idx_p data_p : Int) (rs1 : regidx) (vs2 : vregidx) (num_elem : Nat) (mop : Int) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vsxseg nf vm vs3 idx_b data_b idx_p data_p rs1 vs2 num_elem mop) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vsxseg
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me; bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
    fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => SafeNonInterfPME.bind (SafeNonInterfPME.pure _) fun _ => SafeNonInterfPME.pure _)
  refine SafeNonInterfPME.bind ?_ fun _ => SafeNonInterfPME.pure _
  bind_pure_ni_me
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
    fun _ => SafeNonInterfPME.pure _
  bind_pure_ni_me
  exact safeNonInterfPME_vmem_write_ok ctx hw
    (fun _ => SafeNonInterfPME.throw_bind _ _)
    (SafeNonInterfPME.bind (SafeNonInterfPME.internal_error _ _ _) fun _ =>
      SafeNonInterfPME.bind (SafeNonInterfPME.pure _) fun _ => SafeNonInterfPME.pure _)
    (pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))

private theorem process_vsre_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : Nat) (w : Nat) (hw : ValidMemWidth w)
    (rs1 : regidx) (vs3 : vregidx) (elem_per_reg : Nat) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vsre nf w rs1 vs3 elem_per_reg) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vsre
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me
  dsimp only
  refine SafeNonInterfPME.ite (fun _ => SafeNonInterfPME.pure _) (fun _ => ?_)
  refine SafeNonInterfPME.bind ?_ fun ⟨_, _⟩ => ?_
  · refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => SafeNonInterfPME.pure _)
    refine SafeNonInterfPME.bind
      (SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
        fun _ => SafeNonInterfPME.pure _)
      fun _ => SafeNonInterfPME.pure _
    bind_pure_ni_me; bind_pure_ni_me
    refine SafeNonInterfPME.bind ?_ fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
    exact safeNonInterfPME_vmem_write_ok ctx hw
      (fun _ => SafeNonInterfPME.throw _) (SafeNonInterfPME.internal_error _ _ _) (SafeNonInterfPME.pure _)
  · refine SafeNonInterfPME.bind
      (SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun j _ => ?_)
        fun _ => SafeNonInterfPME.pure _)
      fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
    bind_pure_ni_me
    refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
      fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
    bind_pure_ni_me
    refine SafeNonInterfPME.bind ?_ fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
    exact safeNonInterfPME_vmem_write_ok ctx hw
      (fun _ => SafeNonInterfPME.throw _) (SafeNonInterfPME.internal_error _ _ _) (SafeNonInterfPME.pure _)

private theorem process_vm_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (vd_or_vs3 : vregidx) (rs1 : regidx) (num_elem evl : Nat) (op : vmlsop) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (process_vm vd_or_vs3 rs1 num_elem evl op) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold process_vm
  refine (SafeNonInterfPME.run ?_).weaken
  bind_pure_ni_me; bind_pure_ni_me
  dsimp only
  refine SafeNonInterfPME.bind (SafeNonInterfPME.forIn_intRange _ _ _ fun i _ => ?_)
    fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
  refine SafeNonInterfPME.ite (fun _ => ?_) (fun _ => ?_)
  · refine SafeNonInterfPME.bind ?_ fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
    bind_pure_ni_me
    cases op with
    | VLM =>
      simp only [show (vmlsop.VLM == vmlsop.VLM) = true from rfl, ↓reduceIte]
      exact safeNonInterfPME_vmem_read_ok ctx validMemWidth_1'
        (fun _ => SafeNonInterfPME.throw _)
        (fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto))
    | VSM =>
      simp only [show (vmlsop.VSM == vmlsop.VLM) = false from rfl,
                 show (vmlsop.VSM == vmlsop.VSM) = true from rfl,
                 Bool.false_eq_true, ↓reduceIte]
      exact safeNonInterfPME_vmem_write_ok ctx validMemWidth_1'
        (fun _ => SafeNonInterfPME.throw _) (SafeNonInterfPME.internal_error _ _ _) (SafeNonInterfPME.pure _)
  · refine SafeNonInterfPME.bind ?_ fun _ => pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
    cases op with
    | VLM =>
      simp only [show (vmlsop.VLM == vmlsop.VLM) = true from rfl, ↓reduceIte]
      exact pureCtrlRelME_toSafeNonInterfPME_core (by pure_ctrl_auto) (by loweq_auto)
    | VSM =>
      simp only [show (vmlsop.VSM == vmlsop.VLM) = false from rfl,
                 Bool.false_eq_true, ↓reduceIte]
      exact SafeNonInterfPME.pure _

private theorem execute_VLSEGTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vd : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VLSEGTYPE nf vm rs1 width vd) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VLSEGTYPE
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill <;> first | exact SafeNonInterf.pure _ | exact process_vlseg_nonInterf ctx _ _ _ _ (vlewidth_bytesnumber_valid' width) _ _ _

private theorem execute_VLSEGFFTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vd : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VLSEGFFTYPE nf vm rs1 width vd) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VLSEGFFTYPE
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill <;> first | exact SafeNonInterf.pure _ | exact process_vlsegff_nonInterf ctx _ _ _ _ (vlewidth_bytesnumber_valid' width) _ _ _

private theorem execute_VLSSEGTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (rs2 rs1 : regidx) (width : vlewidth) (vd : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VLSSEGTYPE nf vm rs2 rs1 width vd) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VLSSEGTYPE
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill <;> first | exact SafeNonInterf.pure _ | exact process_vlsseg_nonInterf ctx _ _ _ _ (vlewidth_bytesnumber_valid' width) _ _ _ _

private theorem execute_VSSEGTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VSSEGTYPE nf vm rs1 width vs3) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VSSEGTYPE
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill <;> first | exact SafeNonInterf.pure _ | exact process_vsseg_nonInterf ctx _ _ _ _ (vlewidth_bytesnumber_valid' width) _ _ _

private theorem execute_VSSSEGTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (rs2 rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VSSSEGTYPE nf vm rs2 rs1 width vs3) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VSSSEGTYPE
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill <;> first | exact SafeNonInterf.pure _ | exact process_vssseg_nonInterf ctx _ _ _ _ (vlewidth_bytesnumber_valid' width) _ _ _ _

private theorem execute_vlxseg_dispatch {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vd : vregidx)
    (mop : Int) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (do
      let EEW_index_pow := vlewidth_pow_forwards width
      let EEW_index_bytes := vlewidth_bytesnumber_forwards width
      let EEW_data_pow ← get_sew_pow ()
      let EEW_data_bytes ← get_sew_bytes ()
      let EMUL_data_pow ← get_lmul_pow ()
      let EMUL_index_pow := (EEW_index_pow -i EEW_data_pow) +i EMUL_data_pow
      let num_elem ← get_num_elem EMUL_data_pow (EEW_data_bytes *i 8)
      let nf_int := nfields_int_forwards nf
      sail_assert (num_elem >b 0) "riscv_insts_vext_mem.sail:443.21-443.22"
      if (← illegal_indexed_load vd vm nf_int (EEW_index_bytes *i 8) EMUL_index_pow EMUL_data_pow) = true
      then Pure.pure (Illegal_Instruction ())
      else process_vlxseg nf_int vm vd EEW_index_bytes EEW_data_bytes EMUL_index_pow EMUL_data_pow rs1 vs2 num_elem mop) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  intro s1 s2 res s1' hinv hlow hrun
  sail_step hrun => dp, sdp, hdp
  have hpc1 := (by pure_ctrl_auto : PureCtrlRel (get_sew_pow ())) s1 dp sdp hdp
  have hinv1 := hinv.ofPureCtrlStep hpc1
  obtain ⟨sdp2, hdp2, hlow1⟩ := (by loweq_auto : LowEqRel SecretPAddr (get_sew_pow ())) s1 s2 dp sdp hlow hdp
  rw [esm_bind_ok hdp2]
  sail_step hrun => db, sdb, hdb
  obtain ⟨hsdb, hvalid⟩ := get_sew_bytes_valid' sdp db sdb hdb; subst sdb
  obtain ⟨sdb2, hdb2, _⟩ := (by loweq_auto : LowEqRel SecretPAddr (get_sew_bytes ())) sdp sdp2 db sdp hlow1 hdb
  have hsdb2 := (get_sew_bytes_valid' sdp2 db sdb2 hdb2).1; subst sdb2
  rw [esm_bind_ok hdb2]
  exact (SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill with
      | true => exact SafeNonInterf.pure _
      | false => exact process_vlxseg_nonInterf ctx _ _ _ _ _ hvalid _ _ _ _ _ mop)
    sdp sdp2 res s1' hinv1 hlow1 hrun

private theorem execute_VLUXSEGTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vd : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VLUXSEGTYPE nf vm vs2 rs1 width vd) := by
  unfold execute_VLUXSEGTYPE
  exact execute_vlxseg_dispatch ctx nf vm vs2 rs1 width vd 1

private theorem execute_VLOXSEGTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vd : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VLOXSEGTYPE nf vm vs2 rs1 width vd) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VLOXSEGTYPE
  intro s1 s2 res s1' hinv hlow hrun
  sail_step hrun => dp, sdp, hdp
  have hpc1 := (by pure_ctrl_auto : PureCtrlRel (get_sew_pow ())) s1 dp sdp hdp
  have hinv1 := hinv.ofPureCtrlStep hpc1
  obtain ⟨sdp2, hdp2, hlow1⟩ := (by loweq_auto : LowEqRel SecretPAddr (get_sew_pow ())) s1 s2 dp sdp hlow hdp
  rw [esm_bind_ok hdp2]
  sail_step hrun => db, sdb, hdb
  obtain ⟨hsdb, hvalid⟩ := get_sew_bytes_valid' sdp db sdb hdb; subst sdb
  obtain ⟨sdb2, hdb2, _⟩ := (by loweq_auto : LowEqRel SecretPAddr (get_sew_bytes ())) sdp sdp2 db sdp hlow1 hdb
  have hsdb2 := (get_sew_bytes_valid' sdp2 db sdb2 hdb2).1; subst sdb2
  rw [esm_bind_ok hdb2]
  exact (SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill with
      | true => exact SafeNonInterf.pure _
      | false => exact process_vlxseg_nonInterf ctx _ _ _ _ _ hvalid _ _ _ _ _ 3)
    sdp sdp2 res s1' hinv1 hlow1 hrun

private theorem execute_VSUXSEGTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VSUXSEGTYPE nf vm vs2 rs1 width vs3) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VSUXSEGTYPE
  intro s1 s2 res s1' hinv hlow hrun
  sail_step hrun => dp, sdp, hdp
  have hpc1 := (by pure_ctrl_auto : PureCtrlRel (get_sew_pow ())) s1 dp sdp hdp
  have hinv1 := hinv.ofPureCtrlStep hpc1
  obtain ⟨sdp2, hdp2, hlow1⟩ := (by loweq_auto : LowEqRel SecretPAddr (get_sew_pow ())) s1 s2 dp sdp hlow hdp
  rw [esm_bind_ok hdp2]
  sail_step hrun => db, sdb, hdb
  obtain ⟨hsdb, hvalid⟩ := get_sew_bytes_valid' sdp db sdb hdb; subst sdb
  obtain ⟨sdb2, hdb2, _⟩ := (by loweq_auto : LowEqRel SecretPAddr (get_sew_bytes ())) sdp sdp2 db sdp hlow1 hdb
  have hsdb2 := (get_sew_bytes_valid' sdp2 db sdb2 hdb2).1; subst sdb2
  rw [esm_bind_ok hdb2]
  exact (SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill with
      | true => exact SafeNonInterf.pure _
      | false => exact process_vsxseg_nonInterf ctx _ _ _ _ _ hvalid _ _ _ _ _ 1)
    sdp sdp2 res s1' hinv1 hlow1 hrun

private theorem execute_VSOXSEGTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (vm : BitVec 1) (vs2 : vregidx) (rs1 : regidx) (width : vlewidth) (vs3 : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VSOXSEGTYPE nf vm vs2 rs1 width vs3) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VSOXSEGTYPE
  intro s1 s2 res s1' hinv hlow hrun
  sail_step hrun => dp, sdp, hdp
  have hpc1 := (by pure_ctrl_auto : PureCtrlRel (get_sew_pow ())) s1 dp sdp hdp
  have hinv1 := hinv.ofPureCtrlStep hpc1
  obtain ⟨sdp2, hdp2, hlow1⟩ := (by loweq_auto : LowEqRel SecretPAddr (get_sew_pow ())) s1 s2 dp sdp hlow hdp
  rw [esm_bind_ok hdp2]
  sail_step hrun => db, sdb, hdb
  obtain ⟨hsdb, hvalid⟩ := get_sew_bytes_valid' sdp db sdb hdb; subst sdb
  obtain ⟨sdb2, hdb2, _⟩ := (by loweq_auto : LowEqRel SecretPAddr (get_sew_bytes ())) sdp sdp2 db sdp hlow1 hdb
  have hsdb2 := (get_sew_bytes_valid' sdp2 db sdb2 hdb2).1; subst sdb2
  rw [esm_bind_ok hdb2]
  exact (SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill with
      | true => exact SafeNonInterf.pure _
      | false => exact process_vsxseg_nonInterf ctx _ _ _ _ _ hvalid _ _ _ _ _ 3)
    sdp sdp2 res s1' hinv1 hlow1 hrun

private theorem execute_VLRETYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (rs1 : regidx) (width : vlewidth) (vd : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VLRETYPE nf rs1 width vd) := by
  unfold execute_VLRETYPE
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  split
  · exact SafeNonInterf.pure _
  · exact process_vlre_nonInterf ctx _ _ _ (vlewidth_bytesnumber_valid' width) _ _

private theorem execute_VSRETYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (nf : BitVec 3) (rs1 : regidx) (vs3 : vregidx) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VSRETYPE nf rs1 vs3) := by
  unfold execute_VSRETYPE
  refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ => ?_
  split
  · exact SafeNonInterf.pure _
  · exact process_vsre_nonInterf ctx _ 1 validMemWidth_1' _ _ _

private theorem execute_VMTYPE_nonInterf {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (rs1 : regidx) (vd_or_vs3 : vregidx) (op : vmlsop) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr
      (execute_VMTYPE rs1 vd_or_vs3 op) := by
  have hSvade := ctx.sandbox.svade; have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat; have heni := ctx.externNi
  unfold execute_VMTYPE
  refine SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun _ =>
    SafeNonInterf.bind (pureCtrlRel_toSafeNonInterfP_core (by pure_ctrl_auto) (by loweq_auto)) fun ill => by
      cases ill <;> first
        | exact SafeNonInterf.pure _
        | (refine SafeNonInterf.bind (SafeNonInterfP.sail_assert _ _) fun _ =>
             process_vm_nonInterf ctx _ _ _ _ _)

/-! #### 4f. O(1) Full-ISA `SafeNonInterf` Dispatcher (All 386 Instructions) -/

section LowEqDispatch
open Lean Meta Elab Tactic

/-- O(1) lookup table for direct memory/translate instructions:
    `(execute_fn, (thmName, widthSource))` where `widthSource` is:
    `0` = none, `1` = `hvalid : ValidMemWidthInstr`, `2` = `hload : ValidLoadWidthInstr`. -/
private def memLowEqTable : Std.HashMap Name (Name × Nat) :=
  Std.HashMap.ofList [
    (``LeanRV64D.Functions.execute_LOAD, (``execute_LOAD_nonInterf, 2)),
    (``LeanRV64D.Functions.execute_LOAD_FP, (``execute_LOAD_FP_nonInterf, 2)),
    (``LeanRV64D.Functions.execute_LOADRES, (``execute_LOADRES_nonInterf, 2)),
    (``LeanRV64D.Functions.execute_STORE, (``execute_STORE_nonInterf, 1)),
    (``LeanRV64D.Functions.execute_STORE_FP, (``execute_STORE_FP_nonInterf, 1)),
    (``LeanRV64D.Functions.execute_STORECON, (``execute_STORECON_nonInterf, 1)),
    (``LeanRV64D.Functions.execute_LoadCapImm, (``execute_LoadCapImm_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_LoadResCap, (``execute_LoadResCap_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_StoreCapImm, (``execute_StoreCapImm_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_StoreCondCap, (``execute_StoreCondCap_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_AMOSwapCap, (``execute_AMOSwapCap_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_AMO, (``execute_AMO_nonInterf, 1)),
    (``LeanRV64D.Functions.execute_ZICBOZ, (``execute_ZICBOZ_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_ZICBOM, (``execute_ZICBOM_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VLSEGTYPE, (``execute_VLSEGTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VLSEGFFTYPE, (``execute_VLSEGFFTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VLSSEGTYPE, (``execute_VLSSEGTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VLUXSEGTYPE, (``execute_VLUXSEGTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VLOXSEGTYPE, (``execute_VLOXSEGTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VLRETYPE, (``execute_VLRETYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VSSEGTYPE, (``execute_VSSEGTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VSSSEGTYPE, (``execute_VSSSEGTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VSUXSEGTYPE, (``execute_VSUXSEGTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VSOXSEGTYPE, (``execute_VSOXSEGTYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VSRETYPE, (``execute_VSRETYPE_nonInterf, 0)),
    (``LeanRV64D.Functions.execute_VMTYPE, (``execute_VMTYPE_nonInterf, 0))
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

private def mkValidMemWidthProof' (wExpr : Expr) : MetaM Expr := do
  let w ← whnf wExpr
  match w.rawNatLit? with
  | some 1 => return mkConst ``validMemWidth_1'
  | some 2 => return mkConst ``validMemWidth_2'
  | some 4 => return mkConst ``validMemWidth_4'
  | some 8 => return mkConst ``validMemWidth_8'
  | _ => throwError "dispatch_loweq_execute: unexpected compressed width {wExpr}"

private partial def stripLetsLowEq (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripLetsLowEq (b.instantiate1 v)
  | e' => e'

private def dispatchLowEqExecuteImpl (ctxTerm validTerm loadTerm : Syntax) : TacticM Unit := do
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
      let some (thmName, wSrc) := memLowEqTable[uName]?
        | throwError "dispatch_loweq_execute: unknown compressed target {uName}"
      let prf ←
        if wSrc == 0 then
          mkAppM thmName (#[ctxExpr] ++ uArgs)
        else if uName == ``LeanRV64D.Functions.execute_LOAD then
          let hw ← mkValidMemWidthProof' uArgs[4]!
          mkAppM thmName #[ctxExpr, uArgs[0]!, uArgs[1]!, uArgs[2]!, uArgs[3]!, uArgs[4]!, hw]
        else
          let hw ← mkValidMemWidthProof' uArgs[3]!
          mkAppM thmName #[ctxExpr, uArgs[0]!, uArgs[1]!, uArgs[2]!, uArgs[3]!, hw]
      goal.assign prf
      return
    if let some (thmName, wSrc) := memLowEqTable[c]? then
      let prf ←
        if wSrc == 0 then
          mkAppM thmName (#[ctxExpr] ++ mArgs)
        else if c == ``LeanRV64D.Functions.execute_LOAD then
          let hw ← Term.elabTerm loadTerm none
          mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, mArgs[4]!, hw]
        else if c == ``LeanRV64D.Functions.execute_LOAD_FP then
          let hw ← Term.elabTerm loadTerm none
          mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, hw]
        else if c == ``LeanRV64D.Functions.execute_LOADRES then
          let hw ← Term.elabTerm loadTerm none
          mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, hw, mArgs[4]!]
        else if c == ``LeanRV64D.Functions.execute_STORE || c == ``LeanRV64D.Functions.execute_STORE_FP then
          let hw ← Term.elabTerm validTerm none
          mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, hw]
        else if c == ``LeanRV64D.Functions.execute_STORECON then
          let hw ← Term.elabTerm validTerm none
          mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, mArgs[4]!, hw, mArgs[5]!]
        else -- execute_AMO
          let hw ← Term.elabTerm validTerm none
          mkAppM thmName #[ctxExpr, mArgs[0]!, mArgs[1]!, mArgs[2]!, mArgs[3]!, mArgs[4]!, mArgs[5]!, hw, mArgs[6]!]
      goal.assign prf
      return
    throwError "dispatch_loweq_execute: unhandled constructor `{c}` in `{mExpr}`"

elab "dispatch_loweq_execute " ctxTerm:term ", " validTerm:term ", " loadTerm:term : tactic =>
  dispatchLowEqExecuteImpl ctxTerm validTerm loadTerm

end LowEqDispatch

/-- **Full-ISA Instruction Read Non-Interference (All 386 Constructors)**:
    Under `ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0` and `CoreSandboxInv`,
    every RV64D+CHERI instruction preserves `LowEq SecretPAddr` and produces the exact
    same `ExecutionResult` across any two states differing only inside `SecretPAddr`. -/
theorem execute_all_nonInterf
    {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (inst : instruction)
    (hvalid : ValidMemWidthInstr inst)
    (hload : ValidLoadWidthInstr inst) :
    SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (execute inst) := by
  cases inst <;> (rename_i sub; cases sub)
  all_goals
    dsimp only [LeanRV64D.Functions.execute]
    dispatch_loweq_execute ctx, hvalid, hload

/-! ### 5. `try_step` and Multi-Step Sandbox Confidentiality -/

/-- `tryStepTail` preserves `LowEq SecretPAddr` and produces the exact same
    step-outcome boolean across any two low-equivalent states. -/
theorem loweq_tryStepTail {SecretPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (heni : ExternNonInterf SecretPAddr) (retired : Bool) :
    LowEqRel SecretPAddr (tryStepTail retired) := by
  unfold tryStepTail get_config_rvfi ext_post_step_hook
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  loweq_auto

/-- `tryStepDispatch` preserves `LowEq SecretPAddr` across every `Step`
    outcome (normal retirement, interrupts, fetch/data/CHERI/translate/illegal
    traps, wait entry, and post-step tail). -/
theorem loweq_tryStepDispatch {SecretPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (heni : ExternNonInterf SecretPAddr) (step_val : Step) :
    LowEqRel SecretPAddr (tryStepDispatch step_val) := by
  unfold tryStepDispatch get_config_print_instr
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine LowEqRel.bind ?_ (fun _ => loweq_tryStepTail htag heni _)
  cases step_val with
  | Step_Pending_Interrupt ip => exact loweq_handle_interrupt SecretPAddr htag heni ip.1 ip.2
  | Step_Ext_Fetch_Failure e => exact loweq_ext_handle_fetch_check_error SecretPAddr htag heni e
  | Step_Fetch_Failure ve => exact loweq_handle_mem_exception SecretPAddr htag heni ve.1 ve.2
  | Step_Waiting _ => loweq_auto
  | Step_Execute ex =>
    rcases ex with ⟨er, instbits⟩
    cases er with
    | Retire_Success _ => loweq_auto
    | Trap t =>
      rcases t with ⟨priv, ctl, pc⟩
      dsimp only
      refine LowEqRel.bind (loweq_exception_handler SecretPAddr htag heni priv ctl pc) fun npc => ?_
      loweq_auto
    | Memory_Exception ve => exact loweq_handle_mem_exception SecretPAddr htag heni ve.1 ve.2
    | Illegal_Instruction _ => exact loweq_handle_illegal SecretPAddr htag heni instbits
    | Translate_Exception te => exact loweq_handle_translate_exception SecretPAddr htag heni te.1 te.2.1
    | CHERI_Exception ce => exact loweq_handle_cheri_exception SecretPAddr htag heni ce.1 ce.2
    | Enter_Wait wr =>
      dsimp only
      cases wait_is_nop wr <;> (simp only [Bool.false_eq_true, ↓reduceIte]; loweq_auto)
    | Ext_DataAddr_Check_Failure e => exact loweq_ext_handle_data_check_error SecretPAddr htag heni e

private theorem SafeNonInterf.bind_lowEq {P : State → Prop} {S : BitVec 64 → Prop} {α β : Type}
    {m : SailM α} {f : α → SailM β}
    (hm : SafeNonInterf P S m) (hf : ∀ a, LowEqRel S (f a)) :
    SafeNonInterf P S (m >>= f) :=
  fun s1 s2 b s1' hP hlow hrun => by
    sail_step hrun => a, sm1, h1
    obtain ⟨sm2, h2, hlow_m⟩ := hm s1 s2 a sm1 hP hlow h1
    obtain ⟨s2', h3, hlow'⟩ := hf a sm1 sm2 b s1' hlow_m hrun
    exact ⟨s2', by rw [esm_bind_ok h2]; exact h3, hlow'⟩

/-- Single-step `try_step` confidentiality (read non-interference) under
    `ConfCtx` and `CoreSandboxInv`. Any succeeding step from `s1` is matched
    by an identical-outcome step from any `LowEq SecretPAddr`-equivalent `s2`,
    leaving the post-states `LowEq SecretPAddr`-equivalent. -/
theorem try_step_sandbox_confidentiality
    {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (step_no : Nat) (exit_wait : Bool) (s1 s2 : State) (b : Bool) (s1' : State)
    (hinv : CoreSandboxInv Auth SandboxPAddr s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : (try_step step_no exit_wait).run s1 = .ok b s1') :
    ∃ s2', (try_step step_no exit_wait).run s2 = .ok b s2' ∧ LowEq SecretPAddr s1' s2' := by
  have hSvade := ctx.sandbox.svade
  have htag := ctx.sandbox.tagRam
  have hplat := ctx.sandbox.plat
  have heni := ctx.externNi
  unfold try_step at hrun ⊢
  sail_step hrun => p0, s_p0, hp0
  have hsp0 := stateEq_cur_privilege s1 p0 s_p0 hp0; subst s_p0
  obtain ⟨sp0_2, hp0_2, _⟩ := loweq_cur_privilege SecretPAddr htag heni () s1 s2 p0 s1 hlow hp0
  have hsp0_2 := stateEq_cur_privilege s2 p0 sp0_2 hp0_2; subst sp0_2
  rw [esm_bind_ok hp0_2]
  sail_step hrun => inc, s_inc, hinc
  have hsinc := stateEq_should_inc_minstret p0 s1 inc s_inc hinc; subst s_inc
  obtain ⟨sinc_2, hinc_2, _⟩ := loweq_should_inc_minstret SecretPAddr htag heni p0 s1 s2 inc s1 hlow hinc
  have hsinc_2 := stateEq_should_inc_minstret p0 s2 inc sinc_2 hinc_2; subst sinc_2
  rw [esm_bind_ok hinc_2]
  sail_step hrun => _, s1a, hmi
  have hpc1 : PureCtrlStep s1 s1a := PureCtrlRel.writeReg_unprotected htag Register.minstret_increment rfl inc s1 () s1a hmi
  have hinv1 := hinv.ofPureCtrlStep hpc1
  obtain ⟨s2a, hmi2, hlow1⟩ := (by loweq_auto : LowEqRel SecretPAddr (writeReg Register.minstret_increment inc)) s1 s2 () s1a hlow hmi
  rw [esm_bind_ok hmi2]
  refine SafeNonInterf.bind_lowEq ?_ ?_ s1a s2a b s1' hinv1 hlow1 hrun
  · intro sa sb sv sa' ha hlab hs
    sail_step hs => hst, s_hst, hhst
    obtain ⟨hget_hs, hhst_eq⟩ := readReg_ok_elim hhst; subst s_hst
    have hhst2 : (readReg Register.hart_state).run sb = .ok hst sb := by
      have hget2 : sb.regs.get? Register.hart_state = some hst := hlab.regs ▸ hget_hs
      simp [PreSail.readReg, readReg, hget2]
    rw [esm_bind_ok hhst2]
    cases hst with
    | HART_WAITING w =>
      exact loweq_run_hart_waiting SecretPAddr htag heni step_no w.1 w.2 exit_wait sa sb sv sa' hlab hs
    | HART_ACTIVE _ =>
      unfold run_hart_active get_config_print_instr ext_fetch_hook at hs ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
      sail_step hs => priv, s_priv, hpriv
      have hspriv := stateEq_cur_privilege sa priv s_priv hpriv; subst s_priv
      obtain ⟨spriv2, hpriv2, _⟩ := loweq_cur_privilege SecretPAddr htag heni () sa sb priv sa hlab hpriv
      have hspriv2 := stateEq_cur_privilege sb priv spriv2 hpriv2; subst spriv2
      rw [esm_bind_ok hpriv2]
      sail_step hs => intr, s_intr, hintr
      have hsintr := stateEq_dispatchInterrupt priv sa intr s_intr hintr; subst s_intr
      obtain ⟨sintr2, hintr2, _⟩ := loweq_dispatchInterrupt SecretPAddr htag heni priv sa sb intr sa hlab hintr
      have hsintr2 := stateEq_dispatchInterrupt priv sb intr sintr2 hintr2; subst sintr2
      rw [esm_bind_ok hintr2]
      cases intr with
      | some ip => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hs; exact ⟨sb, rfl, hlab⟩
      | none =>
        sail_step hs => f, s_f, hf
        obtain ⟨hsf, hf2⟩ := fetch_nonInterf ctx sa sb f s_f ha hlab hf; subst s_f
        rw [esm_bind_ok hf2]
        cases f with
        | F_Ext_Error e => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hs; exact ⟨sb, rfl, hlab⟩
        | F_Error e => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hs; exact ⟨sb, rfl, hlab⟩
        | F_RVC h =>
          sail_step hs => inst, s_dec, hdec
          have hpc_d := pureCtrlRel_ext_decode_compressed hSvade htag hplat h sa inst s_dec hdec
          have hinv_d := ha.ofPureCtrlStep hpc_d
          have hvalid := ext_decode_compressed_validMemWidth h sa inst s_dec hdec
          have hload := ext_decode_compressed_validLoadWidth h sa inst s_dec hdec
          obtain ⟨s_dec2, hdec2, hlow_d⟩ := loweq_ext_decode_compressed SecretPAddr htag heni h sa sb inst s_dec hlab hdec
          rw [esm_bind_ok hdec2]
          sail_step hs => _, s_pu, hpu
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hpu
          rw [esm_bind_ok (rfl : (Pure.pure _ : SailM _).run s_dec2 = _)]
          sail_step hs => en, s_en, hen
          have hsen := stateEq_currentlyEnabled .Ext_Zca s_dec en s_en hen; subst s_en
          have hen2 : (currentlyEnabled .Ext_Zca).run s_dec2 = .ok en s_dec2 := by
            have hpc_en : ∀ (c : Bool) (sr : State), (currentlyEnabled .Ext_Zca).run s_dec = .ok c sr →
                ∃ sr2, (currentlyEnabled .Ext_Zca).run s_dec2 = .ok c sr2 ∧ LowEq SecretPAddr sr sr2 :=
              fun c sr hr => (by loweq_auto : LowEqRel SecretPAddr (currentlyEnabled .Ext_Zca)) s_dec s_dec2 c sr hlow_d hr
            obtain ⟨sr2, hsr2, _⟩ := hpc_en en s_dec hen
            exact (stateEq_currentlyEnabled .Ext_Zca s_dec2 en sr2 hsr2) ▸ hsr2
          rw [esm_bind_ok hen2]
          cases en with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hs; exact ⟨s_dec2, rfl, hlow_d⟩
          | true =>
            simp only [↓reduceIte] at hs ⊢
            sail_step hs => pc_val, s_pc, hpc_r
            obtain ⟨hpc_get, hs_pc⟩ := readReg_ok_elim hpc_r; subst s_pc
            have hpc_r2 : (readReg Register.PC).run s_dec2 = .ok pc_val s_dec2 := by
              have hget2 : s_dec2.regs.get? Register.PC = some pc_val := hlow_d.regs ▸ hpc_get
              simp [PreSail.readReg, readReg, hget2]
            rw [esm_bind_ok hpc_r2]
            sail_step hs => _, s_npc, hnpc
            have hpc_n := PureCtrlRel.writeReg_unprotected htag Register.nextPC rfl _ s_dec () s_npc hnpc
            have hinv_n := hinv_d.ofPureCtrlStep hpc_n
            obtain ⟨s_npc2, hnpc2, hlow_n⟩ :=
              (by loweq_auto : LowEqRel SecretPAddr (writeReg Register.nextPC (BitVec.addInt pc_val 2))) s_dec s_dec2 () s_npc hlow_d hnpc
            rw [esm_bind_ok hnpc2]
            sail_step hs => er, s_ex, hex
            obtain ⟨s_ex2, hex2, hlow_ex⟩ := execute_all_nonInterf ctx inst hvalid hload s_npc s_npc2 er s_ex hinv_n hlow_n hex
            rw [esm_bind_ok hex2]
            obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hs
            exact ⟨s_ex2, rfl, hlow_ex⟩
        | F_Base w =>
          sail_step hs => inst, s_dec, hdec
          have hpc_d := pureCtrlRel_ext_decode hSvade htag hplat w sa inst s_dec hdec
          have hinv_d := ha.ofPureCtrlStep hpc_d
          have hvalid := ext_decode_validMemWidth w sa inst s_dec hdec
          have hload := ext_decode_validLoadWidth w sa inst s_dec hdec
          obtain ⟨s_dec2, hdec2, hlow_d⟩ := loweq_ext_decode SecretPAddr htag heni w sa sb inst s_dec hlab hdec
          rw [esm_bind_ok hdec2]
          sail_step hs => _, s_pr, hpr
          have hspr := stateEq_ext_print_instr step_no inst w s_dec () s_pr hpr; subst s_pr
          have hpr2 : (ext_print_instr step_no inst w).run s_dec2 = .ok () s_dec2 := by
            unfold ext_print_instr get_config_print_instr; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          rw [esm_bind_ok hpr2]
          sail_step hs => pc_val, s_pc, hpc_r
          obtain ⟨hpc_get, hs_pc⟩ := readReg_ok_elim hpc_r; subst s_pc
          have hpc_r2 : (readReg Register.PC).run s_dec2 = .ok pc_val s_dec2 := by
            have hget2 : s_dec2.regs.get? Register.PC = some pc_val := hlow_d.regs ▸ hpc_get
            simp [PreSail.readReg, readReg, hget2]
          rw [esm_bind_ok hpc_r2]
          sail_step hs => _, s_npc, hnpc
          have hpc_n := PureCtrlRel.writeReg_unprotected htag Register.nextPC rfl _ s_dec () s_npc hnpc
          have hinv_n := hinv_d.ofPureCtrlStep hpc_n
          obtain ⟨s_npc2, hnpc2, hlow_n⟩ :=
            (by loweq_auto : LowEqRel SecretPAddr (writeReg Register.nextPC (BitVec.addInt pc_val 4))) s_dec s_dec2 () s_npc hlow_d hnpc
          rw [esm_bind_ok hnpc2]
          sail_step hs => er, s_ex, hex
          obtain ⟨s_ex2, hex2, hlow_ex⟩ := execute_all_nonInterf ctx inst hvalid hload s_npc s_npc2 er s_ex hinv_n hlow_n hex
          rw [esm_bind_ok hex2]
          obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hs
          exact ⟨s_ex2, rfl, hlow_ex⟩
  · intro step_val
    unfold get_config_print_instr get_config_rvfi ext_post_step_hook
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine LowEqRel.bind ?_ (fun _ => by loweq_auto)
    cases step_val with
    | Step_Pending_Interrupt ip => exact loweq_handle_interrupt SecretPAddr htag heni ip.1 ip.2
    | Step_Ext_Fetch_Failure e => exact loweq_ext_handle_fetch_check_error SecretPAddr htag heni e
    | Step_Fetch_Failure ve => exact loweq_handle_mem_exception SecretPAddr htag heni ve.1 ve.2
    | Step_Waiting _ => loweq_auto
    | Step_Execute ex =>
      rcases ex with ⟨er, instbits⟩
      cases er with
      | Retire_Success _ => loweq_auto
      | Trap t =>
        rcases t with ⟨priv, ctl, pc⟩
        dsimp only
        refine LowEqRel.bind (loweq_exception_handler SecretPAddr htag heni priv ctl pc) fun npc => ?_
        loweq_auto
      | Memory_Exception ve => exact loweq_handle_mem_exception SecretPAddr htag heni ve.1 ve.2
      | Illegal_Instruction _ => exact loweq_handle_illegal SecretPAddr htag heni instbits
      | Translate_Exception te => exact loweq_handle_translate_exception SecretPAddr htag heni te.1 te.2.1
      | CHERI_Exception ce => exact loweq_handle_cheri_exception SecretPAddr htag heni ce.1 ce.2
      | Enter_Wait wr =>
        dsimp only
        cases wait_is_nop wr <;> (simp only [Bool.false_eq_true, ↓reduceIte]; loweq_auto)
      | Ext_DataAddr_Check_Failure e => exact loweq_ext_handle_data_check_error SecretPAddr htag heni e

/-- A deterministic lockstep schedule of `try_step` transitions recording
    `(step_no, exit_wait, outcome)` at each step. -/
inductive TryStepRun : List (Nat × Bool × Bool) → State → State → Prop
  | nil (s : State) : TryStepRun [] s s
  | cons {step_no : Nat} {exit_wait b : Bool} {sched : List (Nat × Bool × Bool)}
      {s s_mid s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_mid →
      TryStepRun sched s_mid s' →
      TryStepRun ((step_no, exit_wait, b) :: sched) s s'

/-- **Multi-Step U-Mode Sandbox Read Confidentiality Until First Exit**:
    Starting from `UserSandboxInv Auth SandboxPAddr s0 s1` and `LowEq SecretPAddr s1 s2`,
    any `TryStepRun` from `s1` either stays inside `UserSandboxInv` with a matching
    lockstep `TryStepRun` from `s2` ending `LowEq SecretPAddr`-equivalent, or reaches
    the first sentry or trap exit in lockstep with `LowEq SecretPAddr`-equivalent states. -/
theorem user_sandbox_confidentiality_until_exit
    {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    {sched : List (Nat × Bool × Bool)} {s1 s2 s1' : State}
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : TryStepRun sched s1 s1') :
    (UserSandboxInv Auth SandboxPAddr s0 s1' ∧
      ∃ s2', TryStepRun sched s2 s2' ∧ LowEq SecretPAddr s1' s2') ∨
    ∃ sched1 sched2 s1_prev s1_exit s2_exit,
      sched = sched1 ++ sched2 ∧
      UserSandboxInv Auth SandboxPAddr s0 s1_prev ∧
      (SentryEntryStateOn SandboxPAddr Auth s1_prev s1_exit ∨
       TrapEntryStateOn SandboxPAddr Auth s0 s1_exit) ∧
      TryStepRun sched1 s1 s1_exit ∧
      TryStepRun sched1 s2 s2_exit ∧
      LowEq SecretPAddr s1_exit s2_exit ∧
      TryStepRun sched2 s1_exit s1' := by
  induction hrun generalizing s2 with
  | nil s => exact Or.inl ⟨hinv, s2, .nil s2, hlow⟩
  | @cons step_no exit_wait b rest s s_mid s_end hstep hrest ih =>
    obtain ⟨s2_mid, hstep2, hlow_mid⟩ :=
      try_step_sandbox_confidentiality ctx step_no exit_wait s s2 b s_mid hinv.core hlow hstep
    rcases try_step_user_sandbox_trichotomy ctx.sandbox step_no exit_wait s b s_mid hinv hstep with
      hinv_mid | hsentry | htrap
    · rcases ih hinv_mid hlow_mid with ⟨hinv_end, s2_end, hrest2, hlow_end⟩ |
        ⟨sc1, sc2, sp, se, se2, hsc, hsp, hexit, hr1, hr2, hle, htail⟩
      · exact Or.inl ⟨hinv_end, s2_end, .cons hstep2 hrest2, hlow_end⟩
      · exact Or.inr ⟨(step_no, exit_wait, b) :: sc1, sc2, sp, se, se2,
          by simp [hsc], hsp, hexit, .cons hstep hr1, .cons hstep2 hr2, hle, htail⟩
    · exact Or.inr ⟨[(step_no, exit_wait, b)], rest, s, s_mid, s2_mid,
        rfl, hinv, Or.inl hsentry, .cons hstep (.nil _), .cons hstep2 (.nil _), hlow_mid, hrest⟩
    · exact Or.inr ⟨[(step_no, exit_wait, b)], rest, s, s_mid, s2_mid,
        rfl, hinv, Or.inr htrap, .cons hstep (.nil _), .cons hstep2 (.nil _), hlow_mid, hrest⟩

/-- **Multi-Step S-Mode Without ASR Sandbox Read Confidentiality Until First Exit**:
    Supervisor-mode counterpart of `user_sandbox_confidentiality_until_exit` for
    execution without `PCC.ASR`, also carrying `utidc` preservation on trap exit. -/
theorem supervisor_sandbox_confidentiality_until_exit
    {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (hno_asr : AuthHasNoASR Auth)
    {sched : List (Nat × Bool × Bool)} {s1 s2 s1' : State}
    (hinv : SupervisorSandboxInv Auth SandboxPAddr s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : TryStepRun sched s1 s1') :
    (SupervisorSandboxInv Auth SandboxPAddr s0 s1' ∧
      ∃ s2', TryStepRun sched s2 s2' ∧ LowEq SecretPAddr s1' s2') ∨
    ∃ sched1 sched2 s1_prev s1_exit s2_exit,
      sched = sched1 ++ sched2 ∧
      SupervisorSandboxInv Auth SandboxPAddr s0 s1_prev ∧
      (SentryEntryStateOn SandboxPAddr Auth s1_prev s1_exit ∨
       (TrapEntryStateOn SandboxPAddr Auth s0 s1_exit ∧
        s1_exit.regs.get? Register.utidc = s1_prev.regs.get? Register.utidc)) ∧
      TryStepRun sched1 s1 s1_exit ∧
      TryStepRun sched1 s2 s2_exit ∧
      LowEq SecretPAddr s1_exit s2_exit ∧
      TryStepRun sched2 s1_exit s1' := by
  induction hrun generalizing s2 with
  | nil s => exact Or.inl ⟨hinv, s2, .nil s2, hlow⟩
  | @cons step_no exit_wait b rest s s_mid s_end hstep hrest ih =>
    obtain ⟨s2_mid, hstep2, hlow_mid⟩ :=
      try_step_sandbox_confidentiality ctx step_no exit_wait s s2 b s_mid hinv.core hlow hstep
    rcases try_step_supervisor_sandbox_trichotomy ctx.sandbox hno_asr step_no exit_wait s b s_mid hinv hstep with
      hinv_mid | hsentry | htrap
    · rcases ih hinv_mid hlow_mid with ⟨hinv_end, s2_end, hrest2, hlow_end⟩ |
        ⟨sc1, sc2, sp, se, se2, hsc, hsp, hexit, hr1, hr2, hle, htail⟩
      · exact Or.inl ⟨hinv_end, s2_end, .cons hstep2 hrest2, hlow_end⟩
      · exact Or.inr ⟨(step_no, exit_wait, b) :: sc1, sc2, sp, se, se2,
          by simp [hsc], hsp, hexit, .cons hstep hr1, .cons hstep2 hr2, hle, htail⟩
    · exact Or.inr ⟨[(step_no, exit_wait, b)], rest, s, s_mid, s2_mid,
        rfl, hinv, Or.inl hsentry, .cons hstep (.nil _), .cons hstep2 (.nil _), hlow_mid, hrest⟩
    · exact Or.inr ⟨[(step_no, exit_wait, b)], rest, s, s_mid, s2_mid,
        rfl, hinv, Or.inr htrap, .cons hstep (.nil _), .cons hstep2 (.nil _), hlow_mid, hrest⟩

/-- A state relation preserves `LowEq SecretPAddr` when every transition from
    `s1` can be matched from any `LowEq SecretPAddr`-equivalent `s2`. -/
def LowEqRelProp (SecretPAddr : BitVec 64 → Prop) (R : State → State → Prop) : Prop :=
  ∀ s1 s2 s1', LowEq SecretPAddr s1 s2 → R s1 s1' →
    ∃ s2', R s2 s2' ∧ LowEq SecretPAddr s1' s2'

/-- Observable event tag for compositional sandbox traces with handlers. -/
inductive HandlerEvent
  | hw (step_no : Nat) (exit_wait b : Bool)
  | sentry (step_no : Nat) (exit_wait b : Bool)
  | trap (step_no : Nat) (exit_wait b : Bool)

/-- Multi-step U-mode sandbox trace interleaving hardware `try_step` transitions,
    sentry callee invocations, and trap handler invocations. -/
inductive HandlerTrace (Auth : AuthoritySet) (SandboxPAddr : BitVec 64 → Prop)
    (s0 : State) (calleeRel trapRel : State → State → Prop) :
    List HandlerEvent → State → State → Prop
  | nil (s : State) : HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel [] s s
  | hw {step_no : Nat} {exit_wait b : Bool} {evs : List HandlerEvent} {s s_mid s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_mid →
      StayedInSandbox Auth s s_mid →
      HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel evs s_mid s' →
      HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel (.hw step_no exit_wait b :: evs) s s'
  | sentry {step_no : Nat} {exit_wait b : Bool} {evs : List HandlerEvent} {s s_entry s_ret s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_entry →
      SentryEntryStateOn SandboxPAddr Auth s s_entry →
      calleeRel s_entry s_ret →
      HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel evs s_ret s' →
      HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel (.sentry step_no exit_wait b :: evs) s s'
  | trap {step_no : Nat} {exit_wait b : Bool} {evs : List HandlerEvent} {s s_trap s_ret s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_trap →
      TrapEntryStateOn SandboxPAddr Auth s0 s_trap →
      trapRel s_trap s_ret →
      HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel evs s_ret s' →
      HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel (.trap step_no exit_wait b :: evs) s s'

/-- Lockstep execution trace matching `HandlerEvent` transitions across
    `try_step`, sentry callees, and trap handlers. -/
inductive HandlerRun (calleeRel trapRel : State → State → Prop) :
    List HandlerEvent → State → State → Prop
  | nil (s : State) : HandlerRun calleeRel trapRel [] s s
  | hw {step_no : Nat} {exit_wait b : Bool} {evs : List HandlerEvent} {s s_mid s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_mid →
      HandlerRun calleeRel trapRel evs s_mid s' →
      HandlerRun calleeRel trapRel (.hw step_no exit_wait b :: evs) s s'
  | sentry {step_no : Nat} {exit_wait b : Bool} {evs : List HandlerEvent} {s s_entry s_ret s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_entry →
      calleeRel s_entry s_ret →
      HandlerRun calleeRel trapRel evs s_ret s' →
      HandlerRun calleeRel trapRel (.sentry step_no exit_wait b :: evs) s s'
  | trap {step_no : Nat} {exit_wait b : Bool} {evs : List HandlerEvent} {s s_trap s_ret s' : State} :
      (try_step step_no exit_wait).run s = .ok b s_trap →
      trapRel s_trap s_ret →
      HandlerRun calleeRel trapRel evs s_ret s' →
      HandlerRun calleeRel trapRel (.trap step_no exit_wait b :: evs) s s'

/-- **Compositional U-Mode Sandbox Confidentiality With Handlers**:
    If sentry callees and trap handlers re-establish `UserSandboxInv` and respect
    `LowEq SecretPAddr`, then every `HandlerTrace` preserves `UserSandboxInv`
    and is matched by a lockstep `HandlerRun` from any `LowEq SecretPAddr`-equivalent
    state ending `LowEq SecretPAddr`-equivalent. -/
theorem user_sandbox_confidentiality_with_handlers
    {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (calleeRel trapRel : State → State → Prop)
    (hcallee_inv : UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap_inv : UserTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    (hcallee_ni : LowEqRelProp SecretPAddr calleeRel)
    (htrap_ni : LowEqRelProp SecretPAddr trapRel)
    {evs : List HandlerEvent} {s1 s2 s1' : State}
    (hinv : UserSandboxInv Auth SandboxPAddr s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (htrace : HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel evs s1 s1') :
    UserSandboxInv Auth SandboxPAddr s0 s1' ∧
    ∃ s2', HandlerRun calleeRel trapRel evs s2 s2' ∧
      LowEq SecretPAddr s1' s2' := by
  induction htrace generalizing s2 with
  | nil s => exact ⟨hinv, s2, .nil s2, hlow⟩
  | @hw step_no exit_wait b evs s s_mid s_end hstep hstay hrest ih =>
    obtain ⟨s2_mid, hstep2, hlow_mid⟩ :=
      try_step_sandbox_confidentiality ctx step_no exit_wait s s2 b s_mid hinv.core hlow hstep
    have hinv_mid : UserSandboxInv Auth SandboxPAddr s0 s_mid := by
      rcases try_step_user_sandbox_trichotomy ctx.sandbox step_no exit_wait s b s_mid hinv hstep with
        h | h | h
      · exact h
      · exact h.toUserSandboxInv_of_inAuth hinv hstay.pcc hstay.nextPcc
      · exact h.toUserSandboxInv_of_stayed hinv hstay
    obtain ⟨hinv_end, s2_end, hrest2, hlow_end⟩ := ih hinv_mid hlow_mid
    exact ⟨hinv_end, s2_end, .hw hstep2 hrest2, hlow_end⟩
  | @sentry step_no exit_wait b evs s s_entry s_ret s_end hstep hsentry hcall hrest ih =>
    obtain ⟨s2_entry, hstep2, hlow_entry⟩ :=
      try_step_sandbox_confidentiality ctx step_no exit_wait s s2 b s_entry hinv.core hlow hstep
    obtain ⟨s2_ret, hcall2, hlow_ret⟩ := hcallee_ni s_entry s2_entry s_ret hlow_entry hcall
    have hinv_ret := hcallee_inv s s_entry s_ret hinv hsentry hcall
    obtain ⟨hinv_end, s2_end, hrest2, hlow_end⟩ := ih hinv_ret hlow_ret
    exact ⟨hinv_end, s2_end, .sentry hstep2 hcall2 hrest2, hlow_end⟩
  | @trap step_no exit_wait b evs s s_trap s_ret s_end hstep htrap hrel hrest ih =>
    obtain ⟨s2_trap, hstep2, hlow_trap⟩ :=
      try_step_sandbox_confidentiality ctx step_no exit_wait s s2 b s_trap hinv.core hlow hstep
    obtain ⟨s2_ret, hrel2, hlow_ret⟩ := htrap_ni s_trap s2_trap s_ret hlow_trap hrel
    have hinv_ret := htrap_inv s s_trap s_ret hinv htrap hrel
    obtain ⟨hinv_end, s2_end, hrest2, hlow_end⟩ := ih hinv_ret hlow_ret
    exact ⟨hinv_end, s2_end, .trap hstep2 hrel2 hrest2, hlow_end⟩

/-- **Bare-Mode U-Mode Sandbox Read Confidentiality Corollary**:
    Specialization of `user_sandbox_confidentiality_until_exit` for Bare
    translation mode (`satp.MODE = 0`), discharging all page-table obligations
    via `ConfCtx.ofBare`. -/
theorem user_sandbox_bare_confidentiality
    {R SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed R)
    (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
    (hva_bound : AuthBoundedToVAddr Auth R)
    (hwrite_bound : AuthWriteBoundedToVAddr Auth R)
    (hread_bound : AuthReadFetchBoundedToVAddr Auth R)
    (hdisj : DisjointPAddr R SecretPAddr)
    (heni : ExternNonInterf SecretPAddr)
    {sched : List (Nat × Bool × Bool)} {s1 s2 s1' : State}
    (hinv : UserSandboxInv Auth R s0 s1)
    (hlow : LowEq SecretPAddr s1 s2)
    (hrun : TryStepRun sched s1 s1') :
    (UserSandboxInv Auth R s0 s1' ∧
      ∃ s2', TryStepRun sched s2 s2' ∧ LowEq SecretPAddr s1' s2') ∨
    ∃ sched1 sched2 s1_prev s1_exit s2_exit,
      sched = sched1 ++ sched2 ∧
      UserSandboxInv Auth R s0 s1_prev ∧
      (SentryEntryStateOn R Auth s1_prev s1_exit ∨
       TrapEntryStateOn R Auth s0 s1_exit) ∧
      TryStepRun sched1 s1 s1_exit ∧
      TryStepRun sched1 s2 s2_exit ∧
      LowEq SecretPAddr s1_exit s2_exit ∧
      TryStepRun sched2 s1_exit s1' :=
  user_sandbox_confidentiality_until_exit
    (ConfCtx.ofBare hSvade htag hplat hgran hbare hva_bound hwrite_bound hread_bound hdisj heni)
    hinv hlow hrun

end CheriProofs
