/-
  CheriProofs.MemorySubsystem
  ===========================
  Closed-loop RAM capability invariants, `mem_read_cap`/`mem_write_cap`,
  mode-independent (`Svade` + `Svadu`) `translateAddr` preservation, `mmio_write`
  `TlbEq`, Svade `StateEq` translation proofs, and region-safe RAM writes.
-/

import CheriProofs.RamAndContracts

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open physaddr

/-! ### 6. Generic Closed-Loop RAM Invariant (`RamCapsPred`) & RAM Read/Write Proofs -/

/-- Every 16-byte naturally aligned RAM slot inside `Region` whose hardware tag
    bit is `true` decodes via `bitsToCap true` to a capability satisfying `P`. -/
def RamCapsPredOn (Region : BitVec 64 → Prop) (P : Capability → Prop) (s : State) : Prop :=
  ∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
    Region addr →
    Sail.BitVec.extractLsb addr 3 0 = 0#4 →
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s →
    (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s →
    P (bitsToCap true v)

/-- Every 16-byte naturally aligned RAM slot whose hardware tag bit is `true`
    decodes via `bitsToCap true` to a capability satisfying `P`. -/
abbrev RamCapsPred (P : Capability → Prop) : State → Prop :=
  RamCapsPredOn (fun _ => True) P

/-- Every tagged 16-byte RAM slot decodes to a well-formed capability. -/
abbrev RamCapsWellFormed : State → Prop := RamCapsPred capWellFormed

/-- Every tagged 16-byte RAM slot decodes to a capability bounded by `Auth`. -/
abbrev RamCapsBounded (Auth : AuthoritySet) : State → Prop := RamCapsPred Auth.holds

/-- Every tagged 16-byte RAM slot inside `Region` decodes to a capability bounded by `Auth`. -/
abbrev RamCapsBoundedOn (Region : BitVec 64 → Prop) (Auth : AuthoritySet) : State → Prop :=
  RamCapsPredOn Region Auth.holds

/-- Closed-loop full-machine well-formedness invariant: every capability register
    AND every tagged 16-byte RAM slot is well-formed. -/
structure FullWellFormed (s : State) : Prop where
  state : StateWellFormed s
  ram : RamCapsWellFormed s

/-- Region-scoped closed-loop unprivileged authority invariant: `UnprivInv Auth s0`
    on registers AND `RamCapsBoundedOn Region Auth` on tagged 16-byte RAM slots in `Region`. -/
structure FullUnprivInvOn (Region : BitVec 64 → Prop) (Auth : AuthoritySet) (s0 s : State) : Prop where
  unpriv : UnprivInv Auth s0 s
  ram : RamCapsBoundedOn Region Auth s

/-- Closed-loop unprivileged authority invariant: `UnprivInv Auth s0` on registers
    AND `RamCapsBounded Auth` on every tagged 16-byte RAM slot. -/
abbrev FullUnprivInv (Auth : AuthoritySet) (s0 s : State) : Prop :=
  FullUnprivInvOn (fun _ => True) Auth s0 s

theorem fullWellFormed_iff (s : State) :
    FullWellFormed s ↔ StateWellFormed s ∧ RamCapsWellFormed s :=
  ⟨fun h => ⟨h.state, h.ram⟩, fun h => ⟨h.1, h.2⟩⟩

theorem fullUnprivInvOn_iff (Region : BitVec 64 → Prop) (Auth : AuthoritySet) (s0 s : State) :
    FullUnprivInvOn Region Auth s0 s ↔ UnprivInv Auth s0 s ∧ RamCapsBoundedOn Region Auth s :=
  ⟨fun h => ⟨h.unpriv, h.ram⟩, fun h => ⟨h.1, h.2⟩⟩

theorem ramCapsPredOn_of_regs_update {Region : BitVec 64 → Prop} {P : Capability → Prop}
    (htag : TagRamContract) (s : State) (regs : _)
    (hram : RamCapsPredOn Region P s) :
    RamCapsPredOn Region P { s with regs := regs } := by
  intro addr v o hreg halign hrt hrb
  have hrt' : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s :=
    (htag.read_indep_regs_mem _ s regs s.mem true).mp hrt
  have hrb' : (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s :=
    (readBytes_congr 16 addr.toNat { s with regs := regs } s (fun _ _ => rfl) (v, o)).mp hrb
  exact hram addr v o hreg halign hrt' hrb'

private theorem ramCapsPred_of_regs_update {P : Capability → Prop} (htag : TagRamContract) (s : State) (regs : _)
    (hram : RamCapsPred P s) :
    RamCapsPred P { s with regs := regs } :=
  ramCapsPredOn_of_regs_update htag s regs hram

theorem PreservesCapState.toPreservesInvOn {Region : BitVec 64 → Prop} {R : State → Prop}
    {P : Capability → Prop} {α : Type} {m : SailM α}
    (hR : CapModeRegOnlyInv R) (hm : PreservesCapState m) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) m := fun s a s' ⟨hRs, hram⟩ hrun => by
  obtain ⟨hcap, _, hmode, _, hmem, htags⟩ := hm s a s' hrun
  refine ⟨⟨hR s s' hcap hmode hRs, fun addr v o hreg halign hrt' hrb' => ?_⟩, trivial⟩
  have hrt := (htags _ true).mp hrt'
  have hrb := (readBytes_congr 16 addr.toNat s' s (fun i _ => by rw [hmem]) (v, o)).mp hrb'
  exact hram addr v o hreg halign hrt hrb

theorem PreservesCapState.toPreservesInv {R : State → Prop}
    {P : Capability → Prop} {α : Type} {m : SailM α}
    (hR : CapModeRegOnlyInv R) (hm : PreservesCapState m) :
    PreservesInv (fun s => R s ∧ RamCapsPred P s) m :=
  hm.toPreservesInvOn hR

theorem fullWellFormed_writeReg (htag : TagRamContract) (r : Register) (v : RegisterType r)
    (hv : RegValWellFormed r v) :
    PreservesInv FullWellFormed (LeanRV64D.writeReg r v) := by
  intro s u s' ⟨hwf, hram⟩ hrun
  have hs' := writeReg_ok_elim hrun
  refine ⟨⟨(PreservesWellFormed.writeReg r v hv s u s' hwf hrun).1, ?_⟩, trivial⟩
  rw [hs']
  exact ramCapsPred_of_regs_update htag s _ hram

theorem fullUnprivInvOn_writeReg (Region : BitVec 64 → Prop) (Auth : AuthoritySet) (s0 : State)
    (htag : TagRamContract) (r : Register) (hnotpriv : isPrivOrModeReg r = false) (v : RegisterType r)
    (hv : RegBoundedBy Auth r v) (hcan : RegCapProp CapCanonical CapCanonical r v) :
    PreservesInv (FullUnprivInvOn Region Auth s0) (LeanRV64D.writeReg r v) := by
  intro s u s' ⟨hu, hram⟩ hrun
  have hs' := writeReg_ok_elim hrun
  refine ⟨⟨(PreservesInv.writeReg_unpriv Auth s0 r hnotpriv v hv hcan s u s' hu hrun).1, ?_⟩, trivial⟩
  rw [hs']
  exact ramCapsPredOn_of_regs_update htag s _ hram

/-- Under a fault-free tag RAM, `read_ram rk paddr 16 true` on an address in `Region`
    is `StateEq` and returns a capability `bitsToCap res.2 res.1` satisfying `P`. -/
private theorem read_ram_cap_predOn {Region : BitVec 64 → Prop} {R : State → Prop} {P : Capability → Prop}
    (hP_untagged : ∀ c, c.tag = false → P c)
    (htag : TagRamContract) (rk : read_kind) (paddr : physaddr)
    (hreg : Region (bits_of_physaddr paddr)) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) (read_ram rk paddr 16 true)
      (fun res => P (bitsToCap res.2 res.1)) := by
  cases paddr with | Physaddr addr =>
  intro s res s' hfull hrun
  unfold read_ram at hrun
  dsimp only at hrun
  sail_step hrun => meta', s1, hm
  have hs1 : s1 = s := by
    unfold __ReadRAM_Meta at hm
    sail_step hm => t, sm1, ht
    have hsm1 := htag.read_stateEq _ s t sm1 ht
    rw [hsm1] at hm
    exact (StateEq.andM (StateEq.pure _)
      (StateEq.bind (stateEq_is_taggable (Physaddr addr) 16) fun _ => StateEq.pure _)) s meta' s1 hm
  rw [hs1] at hm hrun
  sail_step hrun => smr, s2, hsmr
  unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read at hsmr
  dsimp only at hsmr
  sail_step hsmr => rb, s3, hrb
  have hs3 := readBytes_stateEq 16 addr.toNat s rb s3 hrb
  rw [hs3] at hrb hsmr
  obtain ⟨hsmr_val, hs2⟩ := pure_ok_iff.mp hsmr
  rw [← hsmr_val, ← hs2] at hrun
  rcases rb with ⟨val, ob⟩
  dsimp only at hrun
  obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']; refine ⟨hfull, ?_⟩
  rw [← hres]
  cases meta' with
  | false => exact hP_untagged _ rfl
  | true =>
    obtain ⟨_, halign, hrt, _⟩ := ReadRAM_Meta_true_iff addr 16 s s hm
    exact hfull.2 addr val ob hreg halign hrt hrb

theorem writeTagRange_false_spec (htag : TagRamContract) (base : BitVec 60)
    (start stop : Int) (s s' : State)
    (hrun : (writeTagRange base false start stop).run s = .ok () s') :
    s'.regs = s.regs ∧ s'.mem = s.mem ∧
    (∀ ta : BitVec 64,
      (read_tag_bool ta).run s' = .ok true s' →
      (read_tag_bool ta).run s = .ok true s ∧
      ∀ j : Int, start ≤ j → j ≤ stop →
        ta ≠ zero_extend (m := 64) (Sail.BitVec.addInt base j)) := by
  have go : ∀ (k : Nat) (st : Int) (s0 s1 : State),
      (stop - st + 1).toNat = k →
      (writeTagRange base false st stop).run s0 = .ok () s1 →
      s1.regs = s0.regs ∧ s1.mem = s0.mem ∧
      (∀ ta : BitVec 64,
        (read_tag_bool ta).run s1 = .ok true s1 →
        (read_tag_bool ta).run s0 = .ok true s0 ∧
        ∀ j : Int, st ≤ j → j ≤ stop →
          ta ≠ zero_extend (m := 64) (Sail.BitVec.addInt base j)) := by
    intro k
    induction k with
    | zero =>
      intro st s0 s1 hk hr
      unfold writeTagRange at hr
      have hgt : ¬ (st ≤ stop) := by omega
      simp only [hgt, ↓reduceDIte] at hr
      obtain ⟨_, hs1⟩ := pure_ok_iff.mp hr
      rw [← hs1]
      exact ⟨rfl, rfl, fun ta hrt => ⟨hrt, fun j h1 h2 => by omega⟩⟩
    | succ k ih =>
      intro st s0 s1 hk hr
      unfold writeTagRange at hr
      have hle : st ≤ stop := by omega
      simp only [hle, ↓reduceDIte] at hr
      sail_step hr => u, sm, hwm
      obtain ⟨hregs1, hmem1⟩ := htag.write_regs_mem _ false s0 u sm hwm
      obtain ⟨hregs2, hmem2, htags⟩ := ih (st + 1) sm s1 (by omega) hr
      refine ⟨hregs2.trans hregs1, hmem2.trans hmem1, fun ta hrt1 => ?_⟩
      obtain ⟨hrtm, hne_tail⟩ := htags ta hrt1
      have hne_st : ta ≠ zero_extend (m := 64) (Sail.BitVec.addInt base st) := by
        intro heq; subst heq
        have hfalse := htag.write_read_same _ false s0 u sm hwm
        rw [hfalse] at hrtm; cases hrtm
      have hrt0 := (htag.write_read_other _ ta false s0 u sm hne_st hwm true).mp hrtm
      refine ⟨hrt0, fun j hj1 hj2 => ?_⟩
      by_cases hjeq : j = st
      · subst hjeq; exact hne_st
      · exact hne_tail j (by omega) hj2
  exact go (stop - start + 1).toNat start s s' rfl hrun

theorem aligned_toNat_mod16 (a : BitVec 64) (h : Sail.BitVec.extractLsb a 3 0 = 0#4) :
    a.toNat % 16 = 0 := by
  have h0 : BitVec.extractLsb' 0 4 a = 0#4 := h
  have h1 := congrArg BitVec.toNat h0
  simpa [BitVec.extractLsb'_toNat] using h1

private theorem addr_to_tag_addr_toNat (a : BitVec 64) :
    (addr_to_tag_addr a).toNat = a.toNat / 16 := by
  show (BitVec.extractLsb' 4 60 a).toNat = a.toNat / 16
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt : a.toNat / 2 ^ 4 < 2 ^ 60 := by have := a.isLt; omega
  exact Nat.mod_eq_of_lt hlt

private theorem overlapping_aligned_slot_in_tag_range (waddr a : BitVec 64) (width : Nat)
    (hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16)
    (halign : Sail.BitVec.extractLsb a 3 0 = 0#4)
    (hoverlap : ∃ k, a.toNat ≤ k ∧ k < a.toNat + 16 ∧ waddr.toNat ≤ k ∧ k < waddr.toNat + width) :
    ∃ j : Int, 0 ≤ j ∧
      j ≤ Sail.BitVec.toNatInt
            (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt waddr width) 1) -
             addr_to_tag_addr waddr) ∧
      addr_to_tag_addr a = Sail.BitVec.addInt (addr_to_tag_addr waddr) j := by
  obtain ⟨k, hka1, hka2, hkw1, hkw2⟩ := hoverlap
  have ha_mod := aligned_toNat_mod16 a halign
  have ha_lt : a.toNat < 2 ^ 64 := a.isLt
  have hw_lt : waddr.toNat < 2 ^ 64 := waddr.isLt
  have ha_div : a.toNat / 16 = k / 16 := by omega
  have ha_ge_w : waddr.toNat / 16 ≤ a.toNat / 16 := by omega
  have hend_val :
      (Sail.BitVec.subInt (Sail.BitVec.addInt waddr width) 1).toNat =
        (waddr.toNat + width - 1) % 2 ^ 64 := by
    unfold Sail.BitVec.subInt Sail.BitVec.addInt
    have h2 : (BitVec.ofInt 64 (width : Int)).toNat = width % 2 ^ 64 := by simp
    have h3 : (BitVec.ofInt 64 (1 : Int)).toNat = 1 := by decide
    simp only [BitVec.toNat_sub, BitVec.toNat_add, h2, h3]
    omega
  have ht0 : (addr_to_tag_addr waddr).toNat = waddr.toNat / 16 := addr_to_tag_addr_toNat waddr
  have ht1 : (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt waddr width) 1)).toNat =
      ((waddr.toNat + width - 1) % 2 ^ 64) / 16 := by
    rw [addr_to_tag_addr_toNat, hend_val]
  have ha_slot : (addr_to_tag_addr a).toNat = a.toNat / 16 := addr_to_tag_addr_toNat a
  let jNat : Nat := a.toNat / 16 - waddr.toNat / 16
  refine ⟨(jNat : Int), by omega, ?_, ?_⟩
  · have hstop :
        Sail.BitVec.toNatInt
          (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt waddr width) 1) -
           addr_to_tag_addr waddr) =
        (((addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt waddr width) 1)).toNat +
          (2 ^ 60 - (addr_to_tag_addr waddr).toNat)) % 2 ^ 60 : Nat) := by
      apply congrArg Int.ofNat
      rw [BitVec.toNat_sub, Nat.add_comm]; rfl
    rw [hstop, ht0, ht1]
    have hle : jNat ≤ (((waddr.toNat + width - 1) % 2 ^ 64) / 16 + (2 ^ 60 - waddr.toNat / 16)) % 2 ^ 60 := by
      by_cases hwrap : waddr.toNat + width - 1 < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hwrap]
        have h1 : waddr.toNat / 16 ≤ (waddr.toNat + width - 1) / 16 := by omega
        have h2 : (waddr.toNat + width - 1) / 16 - waddr.toNat / 16 < 2 ^ 60 := by omega
        have h3 : ((waddr.toNat + width - 1) / 16 + (2 ^ 60 - waddr.toNat / 16)) % 2 ^ 60 =
            (waddr.toNat + width - 1) / 16 - waddr.toNat / 16 := by omega
        rw [h3]; omega
      · have hmod : (waddr.toNat + width - 1) % 2 ^ 64 = waddr.toNat + width - 1 - 2 ^ 64 := by omega
        rw [hmod]
        have h1 : (waddr.toNat + width - 1 - 2 ^ 64) / 16 < waddr.toNat / 16 := by omega
        have h2 : (waddr.toNat + width - 1 - 2 ^ 64) / 16 + (2 ^ 60 - waddr.toNat / 16) < 2 ^ 60 := by omega
        rw [Nat.mod_eq_of_lt h2]; omega
    exact Int.ofNat_le.mpr hle
  · apply BitVec.eq_of_toNat_eq
    unfold Sail.BitVec.addInt
    have hj_lt : jNat < 2 ^ 60 := by omega
    have hofInt : (BitVec.ofInt 60 (jNat : Int)).toNat = jNat := by
      simp [Nat.mod_eq_of_lt hj_lt]
    rw [ha_slot, BitVec.toNat_add, ht0]
    change a.toNat / 16 = (waddr.toNat / 16 + (BitVec.ofInt 60 (jNat : Int)).toNat) % 2 ^ 60
    rw [hofInt, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Effect of any non-capability RAM write (`meta = false`, `width ≤ 2^64 - 16`):
    leaves all CPU registers unchanged, and any aligned 16-byte RAM slot whose tag
    remains `true` in `s'` was already tagged in `s` with identical bytes. -/
theorem write_ram_tag_false_effect
    (htag : TagRamContract) (wk : write_kind) (paddr : physaddr) (width : Nat)
    (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width)) :
    ∀ s res s',
      (write_ram wk paddr width data false).run s = .ok res s' →
      s'.regs = s.regs ∧
      (∀ (a : BitVec 64) (v : BitVec 128) (o : Option Bool),
        Sail.BitVec.extractLsb a 3 0 = 0#4 →
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr a))).run s' = .ok true s' →
        (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' →
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr a))).run s = .ok true s ∧
        (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s) := by
  cases paddr with | Physaddr waddr =>
  intro s res s' hrun
  unfold write_ram at hrun
  dsimp only at hrun
  sail_step hrun => smw, s1, hsmw
  unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write at hsmw
  dsimp only at hsmw
  obtain ⟨mem', hwb, hkeep, _⟩ := writeBytes_spec waddr.toNat data s
  rw [esm_bind_ok hwb] at hsmw
  obtain ⟨hsmw_val, hs1⟩ := pure_ok_iff.mp hsmw
  rw [← hsmw_val, ← hs1] at hrun
  dsimp only at hrun
  sail_step hrun => u, sm, hmeta
  rw [WriteRAM_Meta_tag_false_eval] at hmeta
  obtain ⟨hregs, hmem_eq, htags⟩ := writeTagRange_false_spec htag _ _ _ _ sm hmeta
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']
  refine ⟨hregs, fun a v o halign hrt_sm hrb_sm => ?_⟩
  obtain ⟨hrt_mid, hne_j⟩ := htags _ hrt_sm
  have hrt_s : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr a))).run s = .ok true s :=
    (htag.read_indep_regs_mem _ s s.regs mem' true).mp hrt_mid
  have hdisj : ∀ i < 16, a.toNat + i < waddr.toNat ∨ waddr.toNat + width ≤ a.toNat + i := by
    intro i hi
    rcases Nat.eq_zero_or_pos width with rfl | hw_pos
    · omega
    · apply Classical.byContradiction
      intro hnot
      have hoverlap : ∃ k, a.toNat ≤ k ∧ k < a.toNat + 16 ∧ waddr.toNat ≤ k ∧ k < waddr.toNat + width :=
        ⟨a.toNat + i, by omega, by omega, by omega, by omega⟩
      obtain ⟨j, hj0, hjstop, heq_tag⟩ :=
        overlapping_aligned_slot_in_tag_range waddr a width hw_pos hw_bound halign hoverlap
      exact hne_j j hj0 hjstop (congrArg (zero_extend (m := 64)) heq_tag)
  have hmem_agree : ∀ i < 16, sm.mem[a.toNat + i]? = s.mem[a.toNat + i]? := by
    intro i hi
    rw [hmem_eq]
    exact hkeep (a.toNat + i) (hdisj i hi)
  have hrb_s : (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s :=
    (readBytes_congr 16 a.toNat sm s hmem_agree (v, o)).mp hrb_sm
  exact ⟨hrt_s, hrb_s⟩

/-- Any non-capability RAM write (`meta = false`, `0 < width ≤ 2^64 - 16`)
    preserves `R ∧ RamCapsPredOn Region P` by clearing every overlapping 16-byte tag slot. -/
private theorem write_ram_tag_false_preserves_ramCapsPredOn {Region : BitVec 64 → Prop} {R : State → Prop}
    {P : Capability → Prop}
    (hR : RegOnlyInv R) (htag : TagRamContract) (wk : write_kind) (paddr : physaddr) (width : Nat)
    (_hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width)) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) (write_ram wk paddr width data false) := by
  intro s res s' ⟨hRs, hram⟩ hrun
  obtain ⟨hregs, hslots⟩ := write_ram_tag_false_effect htag wk paddr width hw_bound data s res s' hrun
  refine ⟨⟨hR s s' hregs.symm hRs, fun a v o hreg halign hrt hrb => ?_⟩, trivial⟩
  obtain ⟨hrt_s, hrb_s⟩ := hslots a v o halign hrt hrb
  exact hram a v o hreg halign hrt_s hrb_s

/-- Any non-capability RAM write (`meta = false`, `0 < width ≤ 2^64 - 16`)
    preserves `R ∧ RamCapsPred P` by clearing every overlapping 16-byte tag slot. -/
private theorem write_ram_tag_false_preserves_ramCapsPred {R : State → Prop} {P : Capability → Prop}
    (hR : RegOnlyInv R) (htag : TagRamContract) (wk : write_kind) (paddr : physaddr) (width : Nat)
    (hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width)) :
    PreservesInv (fun s => R s ∧ RamCapsPred P s) (write_ram wk paddr width data false) :=
  write_ram_tag_false_preserves_ramCapsPredOn hR htag wk paddr width hw_pos hw_bound data

private theorem aligned_distinct_tag_ne (a b : BitVec 64)
    (ha : Sail.BitVec.extractLsb a 3 0 = 0#4)
    (hb : Sail.BitVec.extractLsb b 3 0 = 0#4)
    (hne : a ≠ b) :
    zero_extend (m := 64) (addr_to_tag_addr a) ≠ zero_extend (m := 64) (addr_to_tag_addr b) := by
  intro heq
  have ha0 := aligned_toNat_mod16 a ha
  have hb0 := aligned_toNat_mod16 b hb
  have htoNat := congrArg BitVec.toNat heq
  have hze : ∀ x : BitVec 60, (zero_extend (m := 64) x).toNat = x.toNat := fun x => by
    unfold zero_extend Sail.BitVec.zeroExtend
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  rw [hze, hze, addr_to_tag_addr_toNat, addr_to_tag_addr_toNat] at htoNat
  exact hne (BitVec.eq_of_toNat_eq (by omega))

/-- Writing a 16-byte capability via `write_ram wk paddr 16 data true` preserves
    `R ∧ RamCapsPredOn Region P` whenever `Region paddr → P (bitsToCap true data)`. -/
private theorem write_ram_cap_preserves_ramCapsPredOn {Region : BitVec 64 → Prop} {R : State → Prop}
    {P : Capability → Prop}
    (hR : RegOnlyInv R) (htag : TagRamContract) (wk : write_kind) (paddr : physaddr)
    (data : BitVec 128) (hdata : Region (bits_of_physaddr paddr) → P (bitsToCap true data)) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) (write_ram wk paddr 16 data true) := by
  cases paddr with | Physaddr waddr =>
  intro s res s' ⟨hRs, hram⟩ hrun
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
    obtain ⟨hregs, hmem_eq⟩ := htag.write_regs_mem _ tgb _ () sm hmeta
    refine ⟨⟨hR s sm hregs.symm hRs, ?_⟩, trivial⟩
    intro a v o hreg_a halign_a hrt_sm hrb_sm
    by_cases heq : a = waddr
    · subst heq
      have hrb_exact : (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run sm = .ok (data, none) sm :=
        readBytes_of_mem_bytes (by omega) a.toNat data sm fun i => by
          rw [hmem_eq]; exact hwritten i
      rw [hrb_exact] at hrb_sm
      cases hrb_sm
      exact hdata hreg_a
    · have hne_tag := aligned_distinct_tag_ne a waddr halign_a halign_w heq
      have hrt_mid := (htag.write_read_other _ _ tgb _ () sm hne_tag hmeta true).mp hrt_sm
      have hrt_s : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr a))).run s = .ok true s :=
        (htag.read_indep_regs_mem _ s s.regs mem' true).mp hrt_mid
      have ha_mod := aligned_toNat_mod16 a halign_a
      have hw_mod := aligned_toNat_mod16 waddr halign_w
      have hne_nat : a.toNat ≠ waddr.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hmem_agree : ∀ i < 16, sm.mem[a.toNat + i]? = s.mem[a.toNat + i]? := by
        intro i hi
        rw [hmem_eq]
        exact hkeep (a.toNat + i) (by omega)
      have hrb_s : (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s :=
        (readBytes_congr 16 a.toNat sm s hmem_agree (v, o)).mp hrb_sm
      exact hram a v o hreg_a halign_a hrt_s hrb_s
  · exfalso
    exact WriteRAM_Meta_tag_true_fails_unaligned waddr 16 _ sm (Or.inr halign_w) hmeta

/-- Writing a 16-byte capability whose `bitsToCap true data` satisfies `P` via
    `write_ram wk paddr 16 data true` preserves `R ∧ RamCapsPred P`. -/
private theorem write_ram_cap_preserves_ramCapsPred {R : State → Prop} {P : Capability → Prop}
    (hR : RegOnlyInv R) (htag : TagRamContract) (wk : write_kind) (paddr : physaddr)
    (data : BitVec 128) (hdata : P (bitsToCap true data)) :
    PreservesInv (fun s => R s ∧ RamCapsPred P s) (write_ram wk paddr 16 data true) :=
  write_ram_cap_preserves_ramCapsPredOn hR htag wk paddr data (fun _ => hdata)

/-! ### 7. Closed-Loop `mem_read_cap` & `mem_write_cap` -/

private theorem cap_eq_of_beq {c1 c2 : Capability} (h : (c1 == c2) = true) : c1 = c2 := by
  cases c1 with | mk t1 sd1 ap1 g1 s1 ie1 e1 b1 top1 r01 r11 a1 =>
  cases c2 with | mk t2 sd2 ap2 g2 s2 ie2 e2 b2 top2 r02 r12 a2 =>
  cases t1 <;> cases t2 <;> simp_all [BEq.beq, instBEqCapability.beq]

private theorem phys_mem_read_cap_predOn {Region : BitVec 64 → Prop} {R : State → Prop} {P : Capability → Prop}
    (hP_untagged : ∀ c, c.tag = false → P c) (htag : TagRamContract)
    (typ : AccessType ext_access_type) (paddr : physaddr) (aq rl res : Bool)
    (hreg : Region (bits_of_physaddr paddr)) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) (phys_mem_read typ paddr 16 aq rl res true)
      (fun r => match r with | .Ok (v, tag) => P (bitsToCap tag v) | .Err _ => True) := by
  unfold phys_mem_read; simp only [pure_bind]
  cases read_kind_of_flags aq rl res with
  | none =>
    dsimp only
    cases hrvfi : (get_config_rvfi () && out_of_rvfi_dii_range paddr 16) <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases typ with
      | InstructionFetch _ => exact PreservesInv.pure trivial
      | Read rt => cases rt <;> exact PreservesInv.pure trivial
      | _ => exact PreservesInv.pure trivial)
  | some rk =>
    dsimp only
    refine PreservesInv.bind (read_ram_cap_predOn hP_untagged htag rk paddr hreg) fun p hp => ?_
    cases hrvfi : (get_config_rvfi () && out_of_rvfi_dii_range paddr 16)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases typ with
      | InstructionFetch _ => exact PreservesInv.pure hp
      | Read rt => cases rt <;> exact PreservesInv.pure hp
      | _ => exact PreservesInv.pure hp
    · simp only [↓reduceIte]
      cases typ with
      | InstructionFetch _ => exact PreservesInv.pure trivial
      | Read rt => cases rt <;> exact PreservesInv.pure trivial
      | _ => exact PreservesInv.pure trivial

private theorem checked_mem_read_cap_predOn {Region : BitVec 64 → Prop} {R : State → Prop} {P : Capability → Prop}
    (hP_untagged : ∀ c, c.tag = false → P c) (htag : TagRamContract)
    (typ : AccessType ext_access_type) (ep : Privilege) (pbmt : PBMT)
    (paddr : physaddr) (aq rl res : Bool)
    (hreg : Region (bits_of_physaddr paddr)) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) (checked_mem_read typ ep pbmt paddr 16 aq rl res true)
      (fun r => match r with | .Ok (v, tag) => P (bitsToCap tag v) | .Err _ => True) := by
  unfold checked_mem_read
  split
  · exact PreservesInv.pure trivial
  · have hbody :
        PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s)
          (do
            match (← phys_access_check typ ep pbmt paddr 16 res) with
            | .some e => pure (Err e)
            | none =>
              if (← within_mmio_readable paddr 16) then
                pure (MemoryOpResult_add_meta (← mmio_read typ paddr 16) default_meta)
              else
                match ext_check_phys_mem_read typ paddr 16 aq rl res true with
                | .Ext_PhysAddr_OK () => phys_mem_read typ paddr 16 aq rl res true
                | .Ext_PhysAddr_Error e => pure (Err e))
          (fun r => match r with | .Ok (v, tag) => P (bitsToCap tag v) | .Err _ => True) := by
      refine PreservesInv.bind (stateEq_phys_access_check typ ep pbmt paddr 16 res).toPreservesInv fun pac _ => ?_
      cases pac with
      | some _ => exact PreservesInv.pure trivial
      | none =>
        refine PreservesInv.bind (stateEq_within_mmio_readable paddr 16).toPreservesInv fun mmio _ => ?_
        cases mmio with
        | true =>
          simp only [↓reduceIte]
          refine PreservesInv.bind (stateEq_mmio_read typ paddr 16).toPreservesInv fun mr _ =>
            PreservesInv.pure ?_
          cases mr with
          | Err _ => trivial
          | Ok _ => exact hP_untagged _ rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ext_check_phys_mem_read typ paddr 16 aq rl res true with
          | Ext_PhysAddr_Error _ => exact PreservesInv.pure trivial
          | Ext_PhysAddr_OK _ => exact phys_mem_read_cap_predOn hP_untagged htag typ paddr aq rl res hreg
    cases aq <;> cases rl <;> cases res <;>
      first | (intro _ _ _ _ h; cases h) | exact hbody

/-- **Region-Scoped Closed-Loop `mem_read_cap`**: Under `TagRamContract` alone,
    `mem_read_cap` at an address in `Region` preserves `R ∧ RamCapsPredOn Region P`
    and every `.Ok c` it returns is `bitsToCap tag v` satisfying `P c`. -/
theorem mem_read_cap_predOn {Region : BitVec 64 → Prop} {R : State → Prop} {P : Capability → Prop}
    (hP_untagged : ∀ c, c.tag = false → P c) (htag : TagRamContract)
    (typ : AccessType ext_access_type) (paddr : physaddr) (pbmt : PBMT) (aq rl res : Bool)
    (hreg : Region (bits_of_physaddr paddr)) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) (mem_read_cap typ paddr pbmt aq rl res)
      (fun r => match r with | .Ok c => P c ∧ ∃ t b, c = bitsToCap t b | .Err _ => True) := by
  unfold mem_read_cap
  refine PreservesInv.bind
    (P := fun r => match r with | .Ok (v, tag) => P (bitsToCap tag v) | .Err _ => True)
    ?_ fun r hr => ?_
  · unfold mem_read_meta mem_read_priv_meta
    refine PreservesInv.bind (StateEq.readReg Register.mstatus).toPreservesInv fun m _ =>
      PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun priv _ =>
      PreservesInv.bind (stateEq_effectivePrivilege typ m priv).toPreservesInv fun ep _ =>
      PreservesInv.bind ?_ fun res' hres' => PreservesInv.pure hres'
    split
    · exact PreservesInv.pure trivial
    · cases aq <;> cases rl <;> cases res <;>
        first | (intro _ _ _ _ h; cases h) | exact checked_mem_read_cap_predOn hP_untagged htag typ ep pbmt paddr _ _ _ hreg
  · cases r with
    | Err _ => exact PreservesInv.pure trivial
    | Ok p => exact PreservesInv.pure ⟨hr, p.2, p.1, rfl⟩

/-- **Closed-Loop `mem_read_cap`**: Under `TagRamContract` alone (all PMP/PMA/MMIO
    checks are proved `StateEq`), `mem_read_cap` preserves `R ∧ RamCapsPred P` and
    every `.Ok c` it returns is `bitsToCap tag v` satisfying `P c`. -/
theorem mem_read_cap_pred {R : State → Prop} {P : Capability → Prop}
    (hP_untagged : ∀ c, c.tag = false → P c) (htag : TagRamContract)
    (typ : AccessType ext_access_type) (paddr : physaddr) (pbmt : PBMT) (aq rl res : Bool) :
    PreservesInv (fun s => R s ∧ RamCapsPred P s) (mem_read_cap typ paddr pbmt aq rl res)
      (fun r => match r with | .Ok c => P c ∧ ∃ t b, c = bitsToCap t b | .Err _ => True) :=
  mem_read_cap_predOn (Region := fun _ => True) hP_untagged htag typ paddr pbmt aq rl res trivial

private theorem checked_mem_write_cap_predOn {Region : BitVec 64 → Prop} {R : State → Prop} {P : Capability → Prop}
    (hR_cap : CapModeRegOnlyInv R) (htag : TagRamContract) (hplat : PlatformExterns)
    (pbmt : PBMT) (paddr : physaddr) {width : Nat} (hw : width = 16) (data : BitVec (8 * width))
    (typ : AccessType ext_access_type) (ep : Privilege) (aq rl con tag : Bool)
    (htag_P : Region (bits_of_physaddr paddr) → tag = true →
      P (bitsToCap true (BitVec.cast (by rw [hw]; rfl) data))) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) (checked_mem_write pbmt paddr width data typ ep aq rl con tag) := by
  subst hw
  have hR_reg : RegOnlyInv R := fun s1 s2 hregs => hR_cap s1 s2 (fun r _ => by rw [hregs]) (ModeRegsEq.of_regs_eq hregs)
  unfold checked_mem_write
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind (stateEq_phys_access_check typ ep pbmt paddr 16 con).toPreservesInv fun pac _ => ?_
    cases pac with
    | some _ => exact PreservesInv.pure trivial
    | none =>
      refine PreservesInv.bind (stateEq_within_mmio_writable paddr 16).toPreservesInv fun mmio _ => ?_
      cases mmio with
      | true =>
        simp only [↓reduceIte]
        exact (capState_mmio_write htag hplat paddr 16 data).toPreservesInvOn hR_cap
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine PreservesInv.bind (stateEq_write_kind_of_flags aq rl con).toPreservesInv fun wk _ => ?_
        simp only [ext_check_phys_mem_write]
        unfold phys_mem_write
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
          cases tag with
          | false => exact write_ram_tag_false_preserves_ramCapsPredOn hR_reg htag wk paddr 16 (by omega) (by omega) data
          | true => exact write_ram_cap_preserves_ramCapsPredOn hR_reg htag wk paddr data (fun hreg => htag_P hreg rfl)

/-- **Region-Scoped Closed-Loop `mem_write_cap`**: Writing a capability `cap` such that
    `Region paddr → cap.tag = true → P cap` preserves `R ∧ RamCapsPredOn Region P`. -/
theorem mem_write_cap_predOn {Region : BitVec 64 → Prop} {R : State → Prop} {P : Capability → Prop}
    (hR_cap : CapModeRegOnlyInv R) (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (hcap_P : Region (bits_of_physaddr paddr) → cap.tag = true → P cap) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) (mem_write_cap paddr pbmt cap aq rl con) := by
  unfold mem_write_cap
  dsimp only
  generalize (capToMetadataBits cap +++ cap.address) = cb
  refine PreservesInv.bind (PreservesInv.assertAny _ _) fun _ hrt => ?_
  have hbits_eq : bitsToCap cap.tag cb = cap := cap_eq_of_beq hrt
  unfold mem_write_value_meta mem_write_value_priv_meta
  refine PreservesInv.bind (StateEq.readReg Register.mstatus).toPreservesInv fun m _ =>
    PreservesInv.bind stateEq_cur_privilege.toPreservesInv fun priv _ =>
    PreservesInv.bind (stateEq_effectivePrivilege _ m priv).toPreservesInv fun ep _ => ?_
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
    exact checked_mem_write_cap_predOn hR_cap htag hplat pbmt paddr rfl cb
      _ ep aq rl con cap.tag fun hreg ht => by
        have hcast : BitVec.cast (by rfl) cb = cb := rfl
        rw [hcast]
        rw [ht] at hbits_eq
        exact hbits_eq ▸ hcap_P hreg ht

/-- **Closed-Loop `mem_write_cap`**: Writing any capability `cap` satisfying `P cap`
    preserves `R ∧ RamCapsPred P` under `TagRamContract` and `PlatformExterns`. -/
theorem mem_write_cap_pred {R : State → Prop} {P : Capability → Prop}
    (hR_cap : CapModeRegOnlyInv R) (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (hcap_P : P cap) :
    PreservesInv (fun s => R s ∧ RamCapsPred P s) (mem_write_cap paddr pbmt cap aq rl con) :=
  mem_write_cap_predOn hR_cap htag hplat paddr pbmt cap aq rl con (fun _ _ => hcap_P)

theorem mem_read_cap_fullWF (htag : TagRamContract)
    (typ : AccessType ext_access_type) (paddr : physaddr) (pbmt : PBMT) (aq rl res : Bool) :
    PreservesInv FullWellFormed (mem_read_cap typ paddr pbmt aq rl res)
      (fun r => match r with | .Ok c => capWellFormed c | .Err _ => True) :=
  fun s r s' hwf hrun =>
    let ⟨⟨hs', hr'⟩, hq⟩ := mem_read_cap_pred (R := StateWellFormed) (fun _ => capWellFormed_of_tag_false)
      htag typ paddr pbmt aq rl res s r s' ⟨hwf.state, hwf.ram⟩ hrun
    ⟨⟨hs', hr'⟩, by cases r with | Ok _ => exact hq.1 | Err _ => exact trivial⟩

theorem mem_write_cap_fullWF (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (hcap_wf : capWellFormed cap) :
    PreservesInv FullWellFormed (mem_write_cap paddr pbmt cap aq rl con) :=
  fun s a s' hwf hrun =>
    let ⟨⟨hs', hr'⟩, hq⟩ := mem_write_cap_pred capRegOnly_stateWellFormed.toCapMode
      htag hplat paddr pbmt cap aq rl con hcap_wf s a s' ⟨hwf.state, hwf.ram⟩ hrun
    ⟨⟨hs', hr'⟩, hq⟩

theorem write_ram_tag_false_preserves_fullWF (htag : TagRamContract) (wk : write_kind)
    (paddr : physaddr) (width : Nat) (hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16)
    (data : BitVec (8 * width)) :
    PreservesInv FullWellFormed (write_ram wk paddr width data false) :=
  fun s a s' hwf hrun =>
    let ⟨⟨hs', hr'⟩, hq⟩ := write_ram_tag_false_preserves_ramCapsPred regOnly_stateWellFormed
      htag wk paddr width hw_pos hw_bound data s a s' ⟨hwf.state, hwf.ram⟩ hrun
    ⟨⟨hs', hr'⟩, hq⟩

theorem write_ram_cap_preserves_fullWF (htag : TagRamContract) (wk : write_kind)
    (paddr : physaddr) (data : BitVec 128) (hdata_wf : capWellFormed (bitsToCap true data)) :
    PreservesInv FullWellFormed (write_ram wk paddr 16 data true) :=
  fun s a s' hwf hrun =>
    let ⟨⟨hs', hr'⟩, hq⟩ := write_ram_cap_preserves_ramCapsPred regOnly_stateWellFormed
      htag wk paddr data hdata_wf s a s' ⟨hwf.state, hwf.ram⟩ hrun
    ⟨⟨hs', hr'⟩, hq⟩

/-! ### 8. Mode-Independent (`Svade` + `Svadu`) VMEM Translation Proofs (`translateAddr`) -/

/-- Relational effect of non-capability memory/TLB updates (e.g. `write_pte`,
    `write_TLB`, `add_to_TLB`, `update_pte`, and `translateAddr` under BOTH Svade
    and Svadu): preserves all 43 capability registers plus `PC` and
    `debug_mode_active`, and guarantees every tagged 16-byte aligned RAM slot in
    `s'` was already tagged in `s` with identical bytes (so `RamCapsPred P` holds
    for every `P`). -/
def PreservesCapRegsAndRam {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m.run s = .ok a s' →
    CapRegsEq s s' ∧
    s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
    ModeRegsEq s s' ∧
    (∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
      Sail.BitVec.extractLsb addr 3 0 = 0#4 →
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' →
      (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' →
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s ∧
      (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s)

theorem PreservesCapState.toPreservesCapRegsAndRam {α : Type} {m : SailM α}
    (h : PreservesCapState m) : PreservesCapRegsAndRam m := fun s a s' hrun => by
  obtain ⟨hcap, hpc, hmode, _, hmem, htags⟩ := h s a s' hrun
  refine ⟨hcap, hpc, hmode, fun addr v o _ hrt' hrb' => ?_⟩
  exact ⟨(htags _ true).mp hrt', (readBytes_congr 16 addr.toNat s' s (fun _ _ => by rw [hmem]) (v, o)).mp hrb'⟩

theorem StateEq.toPreservesCapRegsAndRam {α : Type} {m : SailM α}
    (h : StateEq m) : PreservesCapRegsAndRam m :=
  h.toPreservesCapState.toPreservesCapRegsAndRam

theorem PreservesCapRegsAndRam.pure {α : Type} (a : α) :
    PreservesCapRegsAndRam (Pure.pure a : SailM α) :=
  (StateEq.pure a).toPreservesCapRegsAndRam

theorem PreservesCapRegsAndRam.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : PreservesCapRegsAndRam m) (hf : ∀ a, PreservesCapRegsAndRam (f a)) :
    PreservesCapRegsAndRam (m >>= f) := fun s b s' hrun => by
  sail_step hrun => a, s1, h1
  obtain ⟨hc1, hpc1, hmode1, hram1⟩ := hm s a s1 h1
  obtain ⟨hc2, hpc2, hmode2, hram2⟩ := hf a s1 b s' hrun
  refine ⟨fun r hr => (hc1 r hr).trans (hc2 r hr), hpc2.trans hpc1, hmode1.trans hmode2,
          fun addr v o halign hrt' hrb' => ?_⟩
  obtain ⟨hrt1, hrb1⟩ := hram2 addr v o halign hrt' hrb'
  exact hram1 addr v o halign hrt1 hrb1

theorem PreservesCapRegsAndRam.ite {α : Type} {c : Bool}
    {t e : SailM α} (ht : PreservesCapRegsAndRam t) (he : PreservesCapRegsAndRam e) :
    PreservesCapRegsAndRam (if c then t else e) := by
  cases c; exact he; exact ht

theorem PreservesCapRegsAndRam.toPreservesInvOn {Region : BitVec 64 → Prop} {R : State → Prop}
    {P : Capability → Prop} {α : Type} {m : SailM α}
    (hR : CapModeRegOnlyInv R) (hm : PreservesCapRegsAndRam m) :
    PreservesInv (fun s => R s ∧ RamCapsPredOn Region P s) m := fun s a s' ⟨hRs, hram⟩ hrun => by
  obtain ⟨hcap, _, hmode, hslots⟩ := hm s a s' hrun
  refine ⟨⟨hR s s' hcap hmode hRs, fun addr v o hreg halign hrt' hrb' => ?_⟩, trivial⟩
  obtain ⟨hrt, hrb⟩ := hslots addr v o halign hrt' hrb'
  exact hram addr v o hreg halign hrt hrb

theorem PreservesCapRegsAndRam.toPreservesInv {R : State → Prop} {P : Capability → Prop}
    {α : Type} {m : SailM α} (hR : CapModeRegOnlyInv R) (hm : PreservesCapRegsAndRam m) :
    PreservesInv (fun s => R s ∧ RamCapsPred P s) m :=
  hm.toPreservesInvOn hR

private def PreservesCapRegsAndRamME {α β : Type} (m : SailME α β) : Prop :=
  PreservesCapRegsAndRam (ExceptT.run m)

private theorem PreservesCapRegsAndRamME.pure {α β : Type} (b : β) :
    PreservesCapRegsAndRamME (Pure.pure b : SailME α β) :=
  PreservesCapRegsAndRam.pure _

private theorem PreservesCapRegsAndRamME.throw {α β : Type} (a : α) :
    PreservesCapRegsAndRamME (SailME.throw a : SailME α β) :=
  PreservesCapRegsAndRam.pure _

private theorem PreservesCapRegsAndRamME.lift {α β : Type} {m : SailM β}
    (hm : PreservesCapRegsAndRam m) : PreservesCapRegsAndRamME (liftM m : SailME α β) :=
  PreservesCapRegsAndRam.bind hm fun _ => PreservesCapRegsAndRam.pure _

private theorem PreservesCapRegsAndRamME.bind {α β γ : Type}
    {m : SailME α β} {f : β → SailME α γ}
    (hm : PreservesCapRegsAndRamME m) (hf : ∀ b, PreservesCapRegsAndRamME (f b)) :
    PreservesCapRegsAndRamME (m >>= f) :=
  PreservesCapRegsAndRam.bind hm fun e => by
    cases e with
    | error _ => exact PreservesCapRegsAndRam.pure _
    | ok b => exact hf b

private theorem PreservesCapRegsAndRamME.ite {α β : Type} {c : Bool}
    {t e : SailME α β} (ht : PreservesCapRegsAndRamME t) (he : PreservesCapRegsAndRamME e) :
    PreservesCapRegsAndRamME (if c then t else e) := by
  cases c; exact he; exact ht

private theorem PreservesCapRegsAndRamME.run {α : Type} {m : SailME α α}
    (hm : PreservesCapRegsAndRamME m) : PreservesCapRegsAndRam (SailME.run m) :=
  PreservesCapRegsAndRam.bind hm fun e => by
    cases e with
    | ok _ => exact PreservesCapRegsAndRam.pure _
    | error e' =>
      cases e' with
      | inr _ => exact PreservesCapRegsAndRam.pure _
      | inl _ => exact fun _ _ _ h => by cases h

private theorem preservesCapRegsAndRam_write_ram_false
    (htag : TagRamContract) (wk : write_kind) (paddr : physaddr) (width : Nat)
    (hw_bound : width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width)) :
    PreservesCapRegsAndRam (write_ram wk paddr width data false) := fun s res s' hrun => by
  obtain ⟨hregs, hslots⟩ := write_ram_tag_false_effect htag wk paddr width hw_bound data s res s' hrun
  exact ⟨fun r _ => by rw [hregs], by rw [hregs], ModeRegsEq.of_regs_eq hregs.symm, hslots⟩

private theorem preservesCapRegsAndRam_write_pte
    (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pte_size : Nat) (hw_bound : pte_size ≤ 2 ^ 64 - 16)
    (pte : BitVec (pte_size * 8)) :
    PreservesCapRegsAndRam (write_pte paddr pte_size pte) := by
  unfold write_pte mem_write_value_priv mem_write_value_priv_meta
  refine PreservesCapRegsAndRam.ite (PreservesCapRegsAndRam.pure _) ?_
  refine PreservesCapRegsAndRam.bind ?_ fun _ => PreservesCapRegsAndRam.pure _
  unfold checked_mem_write
  refine PreservesCapRegsAndRam.ite (PreservesCapRegsAndRam.pure _) ?_
  refine PreservesCapRegsAndRam.bind (stateEq_phys_access_check _ _ _ _ _ _).toPreservesCapRegsAndRam fun pac => ?_
  cases pac with
  | some _ => exact PreservesCapRegsAndRam.pure _
  | none =>
    refine PreservesCapRegsAndRam.bind (stateEq_within_mmio_writable paddr pte_size).toPreservesCapRegsAndRam fun mmio => ?_
    cases mmio with
    | true =>
      simp only [↓reduceIte]
      exact (capState_mmio_write htag hplat paddr pte_size _).toPreservesCapRegsAndRam
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine PreservesCapRegsAndRam.bind (stateEq_write_kind_of_flags false false false).toPreservesCapRegsAndRam fun wk => ?_
      simp only [ext_check_phys_mem_write]
      unfold phys_mem_write
      refine PreservesCapRegsAndRam.ite (PreservesCapRegsAndRam.pure _) ?_
      refine PreservesCapRegsAndRam.bind ?_ fun _ => PreservesCapRegsAndRam.pure _
      exact preservesCapRegsAndRam_write_ram_false htag wk paddr pte_size hw_bound _

private theorem capState_write_TLB (htag : TagRamContract) (idx : Nat) (ent : TLB_Entry) :
    PreservesCapState (write_TLB idx ent) := by
  unfold write_TLB
  exact PreservesCapState.bind (StateEq.readReg Register.tlb).toPreservesCapState fun _ =>
    PreservesCapState.writeNonCapReg htag Register.tlb rfl _

private theorem capState_add_to_TLB (htag : TagRamContract) (sv_width : Nat)
    (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
    (ppn : BitVec (if (sv_width = 32 : Bool) then 22 else 44))
    (pte : BitVec (if (sv_width = 32 : Bool) then 32 else 64))
    (pteAddr : physaddr) (level : Nat) (global : Bool) :
    PreservesCapState (add_to_TLB sv_width asid vpn ppn pte pteAddr level global) := by
  unfold add_to_TLB
  exact PreservesCapState.bind (StateEq.readReg Register.tlb).toPreservesCapState fun _ =>
    PreservesCapState.writeNonCapReg htag Register.tlb rfl _

/-- **`update_pte` Preserves Capability Registers and Tagged RAM (BOTH Svade AND Svadu)**:
    Splits directly on `Functions.not plat_enable_dirty_update` WITHOUT unfolding
    `plat_enable_dirty_update`, proving BOTH the Svade (`PTW_PTE_Update`) branch
    and the Svadu (`write_pte` → `write_ram ... false`, clearing overlapping tags)
    branch simultaneously. -/
private theorem preservesCapRegsAndRam_update_pte (htag : TagRamContract) (hplat : PlatformExterns)
    (pte_width : Nat) (hw_bound : pte_width ≤ 2 ^ 64 - 16) (pteAddr : physaddr)
    (pte : BitVec (pte_width * 8)) (ac : AccessType ext_access_type) (ep : ext_ptw) :
    PreservesCapRegsAndRam (update_pte pte_width pteAddr pte ac ep) := by
  unfold update_pte
  refine PreservesCapRegsAndRamME.run ?_
  refine PreservesCapRegsAndRamME.bind ?_ fun ⟨pte', fault_cause⟩ => ?_
  · refine PreservesCapRegsAndRamME.bind
      (PreservesCapRegsAndRamME.lift (stateEq_updated_pte_bits pte ac).toPreservesCapRegsAndRam) fun u1 => ?_
    cases u1 with
    | some pte1 =>
      refine PreservesCapRegsAndRamME.bind
        (PreservesCapRegsAndRamME.lift (stateEq_updated_cheri_pte_bits pte1 ac).toPreservesCapRegsAndRam) fun u2 => ?_
      cases u2 <;> exact PreservesCapRegsAndRamME.pure _
    | none =>
      refine PreservesCapRegsAndRamME.bind
        (PreservesCapRegsAndRamME.lift (stateEq_updated_cheri_pte_bits pte ac).toPreservesCapRegsAndRam) fun u2 => ?_
      cases u2 with
      | some _ => exact PreservesCapRegsAndRamME.pure _
      | none => exact PreservesCapRegsAndRamME.throw _
  · refine PreservesCapRegsAndRamME.ite (PreservesCapRegsAndRamME.pure _) ?_
    refine PreservesCapRegsAndRamME.bind
      (PreservesCapRegsAndRamME.lift (preservesCapRegsAndRam_write_pte htag hplat pteAddr pte_width hw_bound pte'))
      fun wr => ?_
    cases wr <;> exact PreservesCapRegsAndRamME.pure _

private theorem preservesCapRegsAndRam_translate_TLB_hit
    (htag : TagRamContract) (hplat : PlatformExterns)
    (sv_width : Nat) (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege)
    (mxr do_sum : Bool) (ep : ext_ptw) (idx : Nat) (ent : TLB_Entry) :
    PreservesCapRegsAndRam (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ep idx ent) := by
  unfold translate_TLB_hit
  have hpw : (if (sv_width == 32) = true then 4 else 8) ≤ 2 ^ 64 - 16 := by split <;> omega
  refine PreservesCapRegsAndRam.bind (stateEq_get_pte_pbmt _).toPreservesCapRegsAndRam fun _ =>
    PreservesCapRegsAndRam.bind (stateEq_pte_permission_ok ac priv mxr do_sum _ _ ep).toPreservesCapRegsAndRam fun ⟨ok, ep1⟩ => ?_
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact PreservesCapRegsAndRam.pure _
  | true =>
    simp only [↓reduceIte]
    refine PreservesCapRegsAndRam.bind
      (preservesCapRegsAndRam_update_pte htag hplat _ hpw ent.pteAddr _ ac ep1) fun ⟨u, ep2⟩ => ?_
    cases u with
    | Err _ => exact PreservesCapRegsAndRam.pure _
    | Ok opt =>
      cases opt with
      | none => exact PreservesCapRegsAndRam.pure _
      | some pte' =>
        exact PreservesCapRegsAndRam.bind
          (capState_write_TLB htag idx (tlb_set_pte ent pte')).toPreservesCapRegsAndRam fun _ =>
          PreservesCapRegsAndRam.pure _

private theorem preservesCapRegsAndRam_translate_TLB_miss
    (htag : TagRamContract) (hplat : PlatformExterns)
    (sv_width : Nat) (asid : BitVec 16)
    (base_ppn : BitVec (if (sv_width = 32 : Bool) then 22 else 44)) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool) (ep : ext_ptw) :
    PreservesCapRegsAndRam (translate_TLB_miss sv_width asid base_ppn vpn ac priv mxr do_sum ep) := by
  unfold translate_TLB_miss
  have hpw : (if (sv_width == 32) = true then 4 else 8) ≤ 2 ^ 64 - 16 := by split <;> omega
  refine PreservesCapRegsAndRam.bind (stateEq_pt_walk sv_width vpn ac priv mxr do_sum base_ppn _ false ep).toPreservesCapRegsAndRam fun r => ?_
  cases r with
  | Err _ => exact PreservesCapRegsAndRam.pure _
  | Ok p =>
    rcases p with ⟨⟨ppn, pte, pteAddr, level, global⟩, ep1⟩
    dsimp only
    refine PreservesCapRegsAndRam.bind (stateEq_get_pte_pbmt _).toPreservesCapRegsAndRam fun _ =>
      PreservesCapRegsAndRam.bind
        (preservesCapRegsAndRam_update_pte htag hplat _ hpw pteAddr pte ac ep1) fun ⟨u, ep2⟩ => ?_
    cases u with
    | Err _ => exact PreservesCapRegsAndRam.pure _
    | Ok opt =>
      cases opt with
      | none => exact PreservesCapRegsAndRam.pure _
      | some pte' =>
        exact PreservesCapRegsAndRam.bind
          (capState_add_to_TLB htag sv_width asid vpn ppn pte' pteAddr level global).toPreservesCapRegsAndRam fun _ =>
          PreservesCapRegsAndRam.pure _

/-- **`translateAddr` Preserves Capability Registers, Fetch State, and Tagged RAM
    for BOTH Svade AND Svadu**:
    Proved directly against `LeanRV64D` without unfolding `plat_enable_dirty_update`:
    handles PMP, PMA, MMIO read/write, byte-RAM PTE reads, PTW, Svade `PTW_PTE_Update`,
    and Svadu `write_pte` (`write_ram ... false`, clearing overlapping tags) +
    `write_TLB`/`add_to_TLB`. -/
theorem preservesCapRegsAndRam_translateAddr (htag : TagRamContract) (hplat : PlatformExterns)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) :
    PreservesCapRegsAndRam (translateAddr vAddr ac) := by
  unfold translateAddr; simp only [pure_bind]
  refine PreservesCapRegsAndRam.bind (StateEq.readReg _).toPreservesCapRegsAndRam fun m =>
    PreservesCapRegsAndRam.bind stateEq_cur_privilege.toPreservesCapRegsAndRam fun p =>
    PreservesCapRegsAndRam.bind (stateEq_effectivePrivilege ac m p).toPreservesCapRegsAndRam fun effPriv =>
    PreservesCapRegsAndRam.bind (stateEq_translationMode effPriv).toPreservesCapRegsAndRam fun mode => ?_
  refine PreservesCapRegsAndRam.ite (PreservesCapRegsAndRam.pure _) ?_
  refine PreservesCapRegsAndRam.bind (stateEq_satp_mode_width_forwards mode).toPreservesCapRegsAndRam fun sv_width =>
    PreservesCapRegsAndRam.bind (stateEq_get_satp sv_width.toNat).toPreservesCapRegsAndRam fun satp_sxlen =>
    PreservesCapRegsAndRam.bind (StateEq.sail_assert _ _).toPreservesCapRegsAndRam fun _ => ?_
  refine PreservesCapRegsAndRam.ite
    (PreservesCapRegsAndRam.bind (stateEq_translationException ac _ _).toPreservesCapRegsAndRam fun _ => PreservesCapRegsAndRam.pure _) ?_
  refine PreservesCapRegsAndRam.bind (StateEq.readReg _).toPreservesCapRegsAndRam fun _ =>
    PreservesCapRegsAndRam.bind (StateEq.readReg _).toPreservesCapRegsAndRam fun _ =>
    PreservesCapRegsAndRam.bind ?_ fun res => ?_
  · unfold translate
    refine PreservesCapRegsAndRam.bind (stateEq_lookup_TLB sv_width.toNat _ _).toPreservesCapRegsAndRam fun hit => ?_
    cases hit with
    | some p => dsimp only; exact preservesCapRegsAndRam_translate_TLB_hit htag hplat sv_width.toNat _ _ ac effPriv _ _ _ p.1 p.2
    | none => dsimp only; exact preservesCapRegsAndRam_translate_TLB_miss htag hplat sv_width.toNat _ _ _ ac effPriv _ _ _
  · cases res with
    | Ok _ => exact PreservesCapRegsAndRam.pure _
    | Err _ => exact PreservesCapRegsAndRam.bind (stateEq_translationException ac _ _).toPreservesCapRegsAndRam fun _ => PreservesCapRegsAndRam.pure _

theorem translateAddr_preserves_fullWF (htag : TagRamContract) (hplat : PlatformExterns)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) :
    PreservesInv FullWellFormed (translateAddr vAddr ac) :=
  fun s a s' hwf hrun =>
    let ⟨⟨hs', hr'⟩, hq⟩ := (preservesCapRegsAndRam_translateAddr htag hplat vAddr ac).toPreservesInv
      capRegOnly_stateWellFormed.toCapMode s a s' ⟨hwf.state, hwf.ram⟩ hrun
    ⟨⟨hs', hr'⟩, hq⟩

/-! ### 9. `TlbEq` for `mmio_write` -/

private def TlbEqRel {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m.run s = .ok a s' → TlbEq s s'

private theorem TlbEqRel.ofStateEq {α : Type} {m : SailM α} (h : StateEq m) : TlbEqRel m :=
  fun s a s' hr => by rw [h s a s' hr]; exact TlbEq.refl s

private theorem TlbEqRel.pure {α : Type} (a : α) : TlbEqRel (Pure.pure a : SailM α) :=
  TlbEqRel.ofStateEq (StateEq.pure a)

private theorem TlbEqRel.bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : TlbEqRel m) (hf : ∀ a, TlbEqRel (f a)) : TlbEqRel (m >>= f) :=
  fun s b s' h => by
    sail_step h => a, s1, h1
    exact (hm s a s1 h1).trans (hf a s1 b s' h)

private theorem TlbEqRel.ite {α : Type} {c : Bool} {t e : SailM α}
    (ht : TlbEqRel t) (he : TlbEqRel e) : TlbEqRel (if c then t else e) := by
  cases c; exact he; exact ht

private theorem TlbEqRel.writeReg (r : Register) (hne : (r == Register.tlb) = false) (v : RegisterType r) :
    TlbEqRel (LeanRV64D.writeReg r v) :=
  fun s _ s' h => by
    rw [writeReg_ok_elim h]; unfold TlbEq; dsimp only
    rw [Std.ExtDHashMap.get?_insert]; simp [hne]

private theorem tlbEq_clint_dispatch : TlbEqRel (clint_dispatch ()) := by
  unfold clint_dispatch
  refine TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.mip)) fun _ =>
    TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.mtimecmp)) fun _ =>
    TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.mtime)) fun _ =>
    TlbEqRel.bind (TlbEqRel.writeReg Register.mip rfl _) fun _ =>
    TlbEqRel.bind ?_ fun _ => ?_
  · refine TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.andM (stateEq_currentlyEnabled .Ext_Sstc)
      (StateEq.bind (StateEq.readReg Register.menvcfg) fun _ => StateEq.pure _))) fun b => ?_
    cases b with
    | false => exact TlbEqRel.pure ()
    | true =>
      exact TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.mip)) fun _ =>
        TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.stimecmp)) fun _ =>
        TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.mtime)) fun _ =>
        TlbEqRel.writeReg Register.mip rfl _
  · refine TlbEqRel.ite ?_ (TlbEqRel.pure ())
    exact TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.mtime)) fun _ =>
      TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.mip)) fun _ =>
      TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.bind (stateEq_currentlyEnabled .Ext_Sstc) fun _ =>
        StateEq.ite (StateEq.bind (StateEq.readReg Register.mip) fun _ => StateEq.pure _) (StateEq.pure _)))
        fun _ => TlbEqRel.pure ()

private theorem tlbEq_clint_store (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) :
    TlbEqRel (clint_store paddr width data) := by
  cases paddr; unfold clint_store; simp only [pure_bind]
  refine TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.plat_clint_base)) fun _ => ?_
  repeat
    first
    | exact TlbEqRel.pure _
    | (apply TlbEqRel.ite)
    | (apply TlbEqRel.bind;
       first
       | exact TlbEqRel.ofStateEq (StateEq.readReg _)
       | exact TlbEqRel.writeReg _ rfl _
       | exact tlbEq_clint_dispatch;
       intro _)

private theorem tlbEq_reset_htif : TlbEqRel (reset_htif ()) := by
  unfold reset_htif
  exact TlbEqRel.bind (TlbEqRel.writeReg Register.htif_cmd_write rfl _) fun _ =>
    TlbEqRel.bind (TlbEqRel.writeReg Register.htif_payload_writes rfl _) fun _ =>
      TlbEqRel.writeReg Register.htif_tohost rfl _

private theorem tlbEq_htif_store (hplat : PlatformExterns) (paddr : physaddr)
    (width : Nat) (data : BitVec (8 * width)) :
    TlbEqRel (htif_store paddr width data) := by
  cases paddr; unfold htif_store; dsimp only
  refine TlbEqRel.bind ?_ fun _ => TlbEqRel.bind ?_ fun _ => TlbEqRel.pure _
  · repeat
      first
      | exact TlbEqRel.pure _
      | exact TlbEqRel.writeReg _ rfl _
      | (apply TlbEqRel.ite)
      | (apply TlbEqRel.bind;
         first
         | exact TlbEqRel.ofStateEq (StateEq.readReg _)
         | exact TlbEqRel.writeReg _ rfl _
         | (apply TlbEqRel.bind; exact TlbEqRel.ofStateEq (StateEq.readReg _); intro _
            apply TlbEqRel.ite
            · apply TlbEqRel.bind; exact TlbEqRel.ofStateEq (StateEq.readReg _); intro _
              exact TlbEqRel.writeReg _ rfl _
            · exact TlbEqRel.writeReg _ rfl _);
         intro _)
  · refine TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.htif_cmd_write)) fun _ =>
      TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.orM
        (StateEq.andM (StateEq.pure _) (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _))
        (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _))) fun fire => ?_
    cases fire with
    | false => exact TlbEqRel.pure ()
    | true =>
      simp only [pure_bind]
      refine TlbEqRel.bind (TlbEqRel.ofStateEq (StateEq.readReg Register.htif_tohost)) fun _ => ?_
      split
      · refine TlbEqRel.ite ?_ (TlbEqRel.pure ())
        exact TlbEqRel.bind (TlbEqRel.writeReg Register.htif_done rfl _) fun _ =>
          TlbEqRel.writeReg Register.htif_exit_code rfl _
      · refine TlbEqRel.bind ?_ fun _ => tlbEq_reset_htif
        split
        · exact TlbEqRel.pure ()
        · exact hplat.plat_term_write_tlbEq _
        · exact TlbEqRel.pure ()
      · exact TlbEqRel.pure ()

/-- `mmio_write` leaves the hardware TLB register unchanged. -/
theorem tlbEq_mmio_write (hplat : PlatformExterns)
    (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) :
    ∀ s a s', (mmio_write paddr width data).run s = .ok a s' → TlbEq s s' := by
  have h : TlbEqRel (mmio_write paddr width data) := by
    unfold mmio_write
    refine TlbEqRel.bind (TlbEqRel.ofStateEq (stateEq_within_clint paddr width)) fun inC => ?_
    cases inC with
    | true => simp only [↓reduceIte]; exact tlbEq_clint_store paddr width data
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact TlbEqRel.ite (tlbEq_htif_store hplat paddr width data) (TlbEqRel.pure _)
  exact h

/-! ### 10. Svade `StateEq` Translation Proofs & Bare-Mode Spec -/

/-- Under Svade (`plat_enable_dirty_update = false`), `update_pte` is strictly read-only
    (`StateEq`) and never returns `Ok (some p)` (so neither `write_TLB` nor `add_to_TLB` runs). -/
theorem update_pte_svade_stateEq (hSvade : Functions.plat_enable_dirty_update = false)
    (pte_width : Nat) (pteAddr : physaddr) (pte : BitVec (pte_width * 8))
    (ac : AccessType ext_access_type) (ep : ext_ptw)
    (s : State) (r : Result (Option (BitVec (pte_width * 8))) PTW_Error) (ep' : ext_ptw) (s' : State)
    (hrun : (update_pte pte_width pteAddr pte ac ep).run s = .ok (r, ep') s') :
    s' = s ∧ ∀ p, r ≠ .Ok (some p) := by
  unfold update_pte at hrun
  sail_step hrun => e1, s1, h1
  sail_step h1 => u1, sa, hu1
  have hinner : sa = s ∧ (∀ val, u1 = .error (.inr val) → val = (.Ok none, ep)) := by
    sail_step hu1 => opt1, sa1, hopt1
    sail_step hopt1 => raw1, sa0, hraw1
    have hsa0 : sa0 = s := stateEq_updated_pte_bits pte ac s raw1 sa0 hraw1
    obtain ⟨hopt1_eq, hsa1⟩ := pure_ok_iff.mp hopt1
    subst hopt1_eq; subst hsa1; rw [hsa0] at hu1
    cases raw1 with
    | some pte1 =>
      dsimp only [ExceptT.bindCont] at hu1
      sail_step hu1 => opt2, sb1, hopt2
      sail_step hopt2 => raw2, sb0, hraw2
      have hsb0 : sb0 = s := stateEq_updated_cheri_pte_bits pte1 ac s raw2 sb0 hraw2
      obtain ⟨hopt2_eq, hsb1⟩ := pure_ok_iff.mp hopt2
      subst hopt2_eq; subst hsb1; rw [hsb0] at hu1
      cases raw2 <;> (
        obtain ⟨hu1_eq, hsa⟩ := pure_ok_iff.mp hu1
        exact ⟨hsa.symm, fun _ h => by rw [← hu1_eq] at h; cases h⟩)
    | none =>
      dsimp only [ExceptT.bindCont] at hu1
      sail_step hu1 => opt2, sb1, hopt2
      sail_step hopt2 => raw2, sb0, hraw2
      have hsb0 : sb0 = s := stateEq_updated_cheri_pte_bits pte ac s raw2 sb0 hraw2
      obtain ⟨hopt2_eq, hsb1⟩ := pure_ok_iff.mp hopt2
      subst hopt2_eq; subst hsb1; rw [hsb0] at hu1
      cases raw2 with
      | some _ =>
        obtain ⟨hu1_eq, hsa⟩ := pure_ok_iff.mp hu1
        exact ⟨hsa.symm, fun _ h => by rw [← hu1_eq] at h; cases h⟩
      | none =>
        obtain ⟨hu1_eq, hsa⟩ := pure_ok_iff.mp hu1
        exact ⟨hsa.symm, fun val h => by rw [← hu1_eq] at h; exact (Sum.inr.inj (Except.error.inj h)).symm⟩
  obtain ⟨hsa, hthrow⟩ := hinner
  rw [hsa] at h1
  cases u1 with
  | error e =>
    obtain ⟨he1, hs1⟩ := pure_ok_iff.mp h1
    rw [← he1] at hrun; rw [← hs1] at hrun
    cases e with
    | inl _ => cases hrun
    | inr val =>
      have hval := hthrow val rfl
      subst hval
      obtain ⟨hpair, hs'⟩ := pure_ok_iff.mp hrun
      have hr : r = .Ok none := (Prod.mk.inj hpair).1.symm
      exact ⟨hs'.symm, fun p hp => by rw [hr] at hp; cases hp⟩
  | ok pair =>
    rcases pair with ⟨pte', fc⟩
    dsimp only [ExceptT.bindCont] at h1
    rw [hSvade] at h1
    obtain ⟨he1, hs1⟩ := pure_ok_iff.mp h1
    rw [← he1] at hrun; rw [← hs1] at hrun
    obtain ⟨hpair, hs'⟩ := pure_ok_iff.mp hrun
    have hr : r = .Err (PTW_Error.PTW_PTE_Update ()) := (Prod.mk.inj hpair).1.symm
    exact ⟨hs'.symm, fun p hp => by rw [hr] at hp; cases hp⟩

theorem stateEq_translate_TLB_hit_svade (hSvade : Functions.plat_enable_dirty_update = false)
    (sv_width : Nat) (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege)
    (mxr do_sum : Bool) (ep : ext_ptw) (idx : Nat) (ent : TLB_Entry) :
    StateEq (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ep idx ent) := by
  intro s res s' hrun
  unfold translate_TLB_hit at hrun
  sail_step hrun => pbmt, s1, h1
  rw [stateEq_get_pte_pbmt _ s pbmt s1 h1] at hrun
  sail_step hrun => pok, s2, h2
  rw [stateEq_pte_permission_ok ac priv mxr do_sum _ _ ep s pok s2 h2] at hrun
  rcases pok with ⟨ok, ep1⟩
  cases ok with
  | false => exact (pure_ok_iff.mp hrun).2.symm
  | true =>
    dsimp only at hrun
    sail_step hrun => up, s3, h3
    rcases up with ⟨u, ep2⟩
    obtain ⟨hs3, hne_some⟩ := update_pte_svade_stateEq hSvade _ ent.pteAddr _ ac ep1 s u ep2 s3 h3
    rw [hs3] at hrun
    cases u with
    | Err _ => exact (pure_ok_iff.mp hrun).2.symm
    | Ok opt =>
      cases opt with
      | none => exact (pure_ok_iff.mp hrun).2.symm
      | some p => exact absurd rfl (hne_some p)

theorem stateEq_translate_TLB_miss_svade (hSvade : Functions.plat_enable_dirty_update = false)
    (sv_width : Nat) (asid : BitVec 16)
    (base_ppn : BitVec (if (sv_width = 32 : Bool) then 22 else 44)) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool) (ep : ext_ptw) :
    StateEq (translate_TLB_miss sv_width asid base_ppn vpn ac priv mxr do_sum ep) := by
  intro s res s' hrun
  unfold translate_TLB_miss at hrun
  sail_step hrun => ptwr, s1, h1
  rw [stateEq_pt_walk sv_width vpn ac priv mxr do_sum base_ppn _ false ep s ptwr s1 h1] at hrun
  cases ptwr with
  | Err _ => exact (pure_ok_iff.mp hrun).2.symm
  | Ok p =>
    rcases p with ⟨⟨ppn, pte, pteAddr, level, global⟩, ep1⟩
    dsimp only at hrun
    sail_step hrun => pbmt, s2, h2
    rw [stateEq_get_pte_pbmt _ s pbmt s2 h2] at hrun
    sail_step hrun => up, s3, h3
    rcases up with ⟨u, ep2⟩
    obtain ⟨hs3, hne_some⟩ := update_pte_svade_stateEq hSvade _ pteAddr pte ac ep1 s u ep2 s3 h3
    rw [hs3] at hrun
    cases u with
    | Err _ => exact (pure_ok_iff.mp hrun).2.symm
    | Ok opt =>
      cases opt with
      | none => exact (pure_ok_iff.mp hrun).2.symm
      | some p' => exact absurd rfl (hne_some p')

/-- Under Svade (`plat_enable_dirty_update = false`), `translateAddr` never mutates
    RAM, TLB, or any register (`StateEq`). -/
theorem stateEq_translateAddr_of_svade (hSvade : Functions.plat_enable_dirty_update = false)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) :
    StateEq (translateAddr vAddr ac) := by
  unfold translateAddr; simp only [pure_bind]
  refine StateEq.bind (StateEq.readReg _) fun m =>
    StateEq.bind stateEq_cur_privilege fun p =>
    StateEq.bind (stateEq_effectivePrivilege ac m p) fun effPriv =>
    StateEq.bind (stateEq_translationMode effPriv) fun mode => ?_
  refine StateEq.ite (StateEq.pure _) ?_
  refine StateEq.bind (stateEq_satp_mode_width_forwards mode) fun sv_width =>
    StateEq.bind (stateEq_get_satp sv_width.toNat) fun _ =>
    StateEq.bind (StateEq.sail_assert _ _) fun _ => ?_
  refine StateEq.ite
    (StateEq.bind (stateEq_translationException ac _ _) fun _ => StateEq.pure _) ?_
  refine StateEq.bind (StateEq.readReg _) fun _ =>
    StateEq.bind (StateEq.readReg _) fun _ =>
    StateEq.bind ?_ fun res => ?_
  · unfold translate
    refine StateEq.bind (stateEq_lookup_TLB sv_width.toNat _ _) fun hit => ?_
    cases hit with
    | some p => exact stateEq_translate_TLB_hit_svade hSvade sv_width.toNat _ _ ac effPriv _ _ _ p.1 p.2
    | none => exact stateEq_translate_TLB_miss_svade hSvade sv_width.toNat _ _ _ ac effPriv _ _ _
  · cases res with
    | Ok _ => exact StateEq.pure _
    | Err _ => exact StateEq.bind (stateEq_translationException ac _ _) fun _ => StateEq.pure _

/-! ### 11. Region-Safe Byte & Capability-Tag RAM Writes -/

/-- Writing `width` bytes starting at `pa` (without 64-bit wraparound) inside
    `SandboxPAddr` leaves every byte outside `SandboxPAddr` unchanged. -/
private theorem writeBytes_preserves_mem_outside {SandboxPAddr : BitVec 64 → Prop}
    (pa : BitVec 64) {width : Nat} (data : BitVec (8 * width)) (s : State)
    (hnowrap : pa.toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 (pa.toNat + i))) :
    ∃ mem',
      (PreSail.writeBytes pa.toNat data : SailM Bool).run s = .ok true { s with mem := mem' } ∧
      ∀ addr : BitVec 64, ¬ SandboxPAddr addr → mem'[addr.toNat]? = s.mem[addr.toNat]? := by
  obtain ⟨mem', hwb, hkeep, _⟩ := writeBytes_spec pa.toNat data s
  refine ⟨mem', hwb, fun addr hout => hkeep addr.toNat ?_⟩
  by_cases hlt : addr.toNat < pa.toNat
  · exact Or.inl hlt
  · right
    apply Classical.byContradiction
    intro hnot
    have hi_lt : addr.toNat - pa.toNat < width := by omega
    have hbv : BitVec.ofNat 64 (pa.toNat + (addr.toNat - pa.toNat)) = addr := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    exact hout (hbv ▸ hin (addr.toNat - pa.toNat) hi_lt)

private theorem tag_range_hits_write_byte {SandboxPAddr : BitVec 64 → Prop}
    (hgran : GranuleClosed SandboxPAddr)
    (pa addr : BitVec 64) (width : Nat)
    (hw_pos : 0 < width) (hnowrap : pa.toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 (pa.toNat + i)))
    (hout : ¬ SandboxPAddr addr)
    (j : Int) (hj0 : 0 ≤ j)
    (hjstop : j ≤ Sail.BitVec.toNatInt
      (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt pa width) 1) -
       addr_to_tag_addr pa)) :
    zero_extend (m := 64) (addr_to_tag_addr addr) ≠
      zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr pa) j) := by
  intro heq
  have hend_val : (Sail.BitVec.subInt (Sail.BitVec.addInt pa width) 1).toNat = pa.toNat + width - 1 := by
    unfold Sail.BitVec.subInt Sail.BitVec.addInt
    have h2 : (BitVec.ofInt 64 (width : Int)).toNat = width % 2 ^ 64 := by simp
    have h3 : (BitVec.ofInt 64 (1 : Int)).toNat = 1 := by decide
    simp only [BitVec.toNat_sub, BitVec.toNat_add, h2, h3]
    omega
  have ht0 : (addr_to_tag_addr pa).toNat = pa.toNat / 16 := addr_to_tag_addr_toNat pa
  have ht1 : (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt pa width) 1)).toNat =
      (pa.toNat + width - 1) / 16 := by
    rw [addr_to_tag_addr_toNat, hend_val]
  have hstop_eq :
      Sail.BitVec.toNatInt
        (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt pa width) 1) -
         addr_to_tag_addr pa) =
      ((pa.toNat + width - 1) / 16 - pa.toNat / 16 : Nat) := by
    change ((((addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt pa width) 1) -
      addr_to_tag_addr pa).toNat : Nat) : Int)) = _
    apply congrArg Int.ofNat
    rw [BitVec.toNat_sub, ht0, ht1]
    have hle1 : pa.toNat / 16 ≤ (pa.toNat + width - 1) / 16 := by omega
    have hpow : (2 ^ ((if decide (64 = 32) = true then 34 else 64) - if decide (64 = 32) = true then 3 else 4)) = 2 ^ 60 := by
      decide
    have hlt2 : (pa.toNat + width - 1) / 16 < 2 ^ 60 := by omega
    rw [hpow]; omega
  have hj_nat_le : j.toNat ≤ (pa.toNat + width - 1) / 16 - pa.toNat / 16 := by omega
  have hze : ∀ x : BitVec 60, (zero_extend (m := 64) x).toNat = x.toNat := fun x => by
    unfold zero_extend Sail.BitVec.zeroExtend
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  have hsum_nat : (Sail.BitVec.addInt (addr_to_tag_addr pa) j).toNat = pa.toNat / 16 + j.toNat := by
    unfold Sail.BitVec.addInt
    have hj_eq : ∃ n : Nat, j = (n : Int) := ⟨j.toNat, by omega⟩
    obtain ⟨n, rfl⟩ := hj_eq
    have hofInt : (BitVec.ofInt 60 (n : Int)).toNat = n := by
      rw [BitVec.toNat_ofInt]
      omega
    change ((addr_to_tag_addr pa).toNat + (BitVec.ofInt 60 (n : Int)).toNat) % 2 ^ 60 = _
    rw [ht0, hofInt, Nat.mod_eq_of_lt (by omega)]
    omega
  have hslot_eq : addr.toNat / 16 = pa.toNat / 16 + j.toNat := by
    have hnat := congrArg BitVec.toNat heq
    rw [hze, hze, addr_to_tag_addr_toNat, hsum_nat] at hnat
    exact hnat
  let i : Nat := if j.toNat = 0 then 0 else (pa.toNat / 16 + j.toNat) * 16 - pa.toNat
  have hi_lt : i < width := by
    dsimp only [i]
    split <;> omega
  have hi_div : (pa.toNat + i) / 16 = pa.toNat / 16 + j.toNat := by
    dsimp only [i]
    split <;> omega
  have htag_eq : addr_to_tag_addr (BitVec.ofNat 64 (pa.toNat + i)) = addr_to_tag_addr addr := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_to_tag_addr_toNat, addr_to_tag_addr_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pa.toNat + i < 2 ^ 64), hi_div, hslot_eq]
  exact hout (hgran _ _ htag_eq (hin i hi_lt))

private theorem writeTagRange_preserves_tags_outside (htag : TagRamContract)
    (base : BitVec 60) (t : Bool) (start stop : Int) (s s' : State)
    (hrun : (writeTagRange base t start stop).run s = .ok () s') :
    s'.regs = s.regs ∧ s'.mem = s.mem ∧
    ∀ ta : BitVec 64,
      (∀ j : Int, start ≤ j → j ≤ stop → ta ≠ zero_extend (m := 64) (Sail.BitVec.addInt base j)) →
      ∀ b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s := by
  have go : ∀ (k : Nat) (st : Int) (s0 s1 : State),
      (stop - st + 1).toNat = k →
      (writeTagRange base t st stop).run s0 = .ok () s1 →
      s1.regs = s0.regs ∧ s1.mem = s0.mem ∧
      ∀ ta : BitVec 64,
        (∀ j : Int, st ≤ j → j ≤ stop → ta ≠ zero_extend (m := 64) (Sail.BitVec.addInt base j)) →
        ∀ b, (read_tag_bool ta).run s1 = .ok b s1 ↔ (read_tag_bool ta).run s0 = .ok b s0 := by
    intro k
    induction k with
    | zero =>
      intro st s0 s1 hk hr
      unfold writeTagRange at hr
      have hgt : ¬ (st ≤ stop) := by omega
      simp only [hgt, ↓reduceDIte] at hr
      rw [← (pure_ok_iff.mp hr).2]
      exact ⟨rfl, rfl, fun _ _ _ => Iff.rfl⟩
    | succ k ih =>
      intro st s0 s1 hk hr
      unfold writeTagRange at hr
      have hle : st ≤ stop := by omega
      simp only [hle, ↓reduceDIte] at hr
      sail_step hr => u, sm, hwm
      obtain ⟨hregs1, hmem1⟩ := htag.write_regs_mem _ t s0 u sm hwm
      obtain ⟨hregs2, hmem2, htags⟩ := ih (st + 1) sm s1 (by omega) hr
      refine ⟨hregs2.trans hregs1, hmem2.trans hmem1, fun ta hne b => ?_⟩
      have hrest := htags ta (fun j hj1 hj2 => hne j (by omega) hj2) b
      have hhead := htag.write_read_other _ ta t s0 u sm (hne st (Int.le_refl _) hle) hwm b
      exact hrest.trans hhead
  exact go (stop - start + 1).toNat start s s' rfl hrun

/-- `__WriteRAM_Meta pa width meta'` for a write completely inside a granule-closed
    `SandboxPAddr` leaves registers, byte RAM, and every tag outside `SandboxPAddr` unchanged. -/
private theorem WriteRAM_Meta_preserves_tags_outside {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hgran : GranuleClosed SandboxPAddr)
    (pa : BitVec 64) (width : Nat) (meta' : Bool)
    (hw_pos : 0 < width) (hnowrap : pa.toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 (pa.toNat + i)))
    (s s' : State) (hrun : (__WriteRAM_Meta pa width meta').run s = .ok () s') :
    s'.regs = s.regs ∧ s'.mem = s.mem ∧
    ∀ addr : BitVec 64, ¬ SandboxPAddr addr → ∀ b : Bool,
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok b s' ↔
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok b s := by
  cases meta' with
  | false =>
    rw [WriteRAM_Meta_tag_false_eval] at hrun
    obtain ⟨hregs, hmem, htags⟩ := writeTagRange_preserves_tags_outside htag _ false _ _ s s' hrun
    refine ⟨hregs, hmem, fun addr hout b => htags _ ?_ b⟩
    exact fun j hj0 hjstop => tag_range_hits_write_byte hgran pa addr width hw_pos hnowrap hin hout j hj0 hjstop
  | true =>
    by_cases hca : is_cap_sized_aligned_access pa width = true
    · obtain ⟨rfl, halign⟩ := (is_cap_sized_aligned_access_iff pa width).mp hca
      rw [WriteRAM_Meta_tag_true_aligned_eval pa s halign] at hrun
      sail_step hrun => tgb, s1, htgb
      rw [stateEq_is_taggable (Physaddr pa) 16 s tgb s1 htgb] at hrun
      obtain ⟨hregs, hmem⟩ := htag.write_regs_mem _ tgb s () s' hrun
      refine ⟨hregs, hmem, fun addr hout b => ?_⟩
      have hne : zero_extend (m := 64) (addr_to_tag_addr addr) ≠
          zero_extend (m := 64) (addr_to_tag_addr pa) := by
        intro heq
        have hze : ∀ x : BitVec 60, (zero_extend (m := 64) x).toNat = x.toNat := fun x => by
          unfold zero_extend Sail.BitVec.zeroExtend
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
        have hteq : addr_to_tag_addr pa = addr_to_tag_addr addr :=
          BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat heq; rw [hze, hze] at this; exact this.symm)
        have h0 : BitVec.ofNat 64 (pa.toNat + 0) = pa := by
          apply BitVec.eq_of_toNat_eq; simp
        exact hout (hgran pa addr hteq (h0 ▸ hin 0 (by omega)))
      exact htag.write_read_other _ _ tgb s () s' hne hrun b
    · exfalso
      have hbad : width ≠ 16 ∨ Sail.BitVec.extractLsb pa 3 0 ≠ 0#4 := by
        by_cases hw : width = 16
        · right; intro ha; exact hca ((is_cap_sized_aligned_access_iff pa width).mpr ⟨hw, ha⟩)
        · exact Or.inl hw
      exact WriteRAM_Meta_tag_true_fails_unaligned pa width s s' hbad hrun

/-- Any RAM write (`meta' = false` or `true`) completely inside a granule-closed
    `SandboxPAddr` leaves all registers and all bytes/tags outside `SandboxPAddr` unchanged. -/
private theorem write_ram_region_safe {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hgran : GranuleClosed SandboxPAddr)
    (wk : write_kind) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) (meta' : Bool)
    (hw_pos : 0 < width) (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i)))
    (s : State) (res : Bool) (s' : State)
    (hrun : (write_ram wk paddr width data meta').run s = .ok res s') :
    s'.regs = s.regs ∧ MemTagsEqOutside SandboxPAddr s s' := by
  cases paddr with | Physaddr pa =>
  dsimp only [bits_of_physaddr] at hnowrap hin
  unfold write_ram at hrun
  dsimp only at hrun
  sail_step hrun => smw, s1, hsmw
  unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write at hsmw
  dsimp only at hsmw
  obtain ⟨mem', hwb, hmem_out⟩ := writeBytes_preserves_mem_outside pa data s hnowrap hin
  rw [esm_bind_ok hwb] at hsmw
  obtain ⟨hsmw_val, hs1⟩ := pure_ok_iff.mp hsmw
  rw [← hsmw_val, ← hs1] at hrun
  dsimp only at hrun
  sail_step hrun => u, sm, hmeta
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']
  obtain ⟨hregs, hmem_eq, htags_out⟩ :=
    WriteRAM_Meta_preserves_tags_outside htag hgran pa width meta' hw_pos hnowrap hin _ sm hmeta
  refine ⟨hregs, fun addr hout => by rw [hmem_eq]; exact hmem_out addr hout, fun addr hout b => ?_⟩
  have h1 := htags_out addr hout b
  have h2 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr addr)) s s.regs mem' b
  exact h1.trans h2

/-- Region-safe preservation of `CtrlRegsEq`, `TlbEq`, and `MemTagsEqOutside SandboxPAddr`
    for `phys_mem_write`, `checked_mem_write`, `mem_write_value*`, and `mem_write_cap`. -/
private theorem phys_mem_write_region_safe {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hgran : GranuleClosed SandboxPAddr)
    (wk : write_kind) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) (meta' : Bool)
    (hw_pos : 0 < width) (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i)))
    (s : State) (res : Result Bool ExceptionType) (s' : State)
    (hrun : (phys_mem_write wk paddr width data meta').run s = .ok res s') :
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s' := by
  unfold phys_mem_write at hrun
  split at hrun
  · rw [← (pure_ok_iff.mp hrun).2]
    exact ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩
  · sail_step hrun => b, s1, hb
    rw [← (pure_ok_iff.mp hrun).2]
    obtain ⟨hregs, hmt⟩ := write_ram_region_safe htag hgran wk paddr width data meta' hw_pos hnowrap hin s b s1 hb
    exact ⟨CtrlRegsEq.of_regs_eq hregs, TlbEq.of_regs_eq hregs, hmt⟩

private theorem checked_mem_write_region_safe {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width))
    (typ : AccessType ext_access_type) (priv : Privilege) (aq rl con meta' : Bool)
    (hw_pos : 0 < width) (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i)))
    (s : State) (res : Result Bool ExceptionType) (s' : State)
    (hrun : (checked_mem_write pbmt paddr width data typ priv aq rl con meta').run s = .ok res s') :
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s' := by
  unfold checked_mem_write at hrun
  split at hrun
  · rw [← (pure_ok_iff.mp hrun).2]
    exact ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩
  · sail_step hrun => pac, s1, hpac
    rw [stateEq_phys_access_check typ priv pbmt paddr width con s pac s1 hpac] at hrun
    cases pac with
    | some _ =>
      rw [← (pure_ok_iff.mp hrun).2]
      exact ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩
    | none =>
      sail_step hrun => mmio, s2, hmmio
      rw [stateEq_within_mmio_writable paddr width s mmio s2 hmmio] at hrun
      cases mmio with
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨_, _, _, hctrl, hmem, htags⟩ := capState_mmio_write htag hplat paddr width data s res s' hrun
        exact ⟨hctrl, tlbEq_mmio_write hplat paddr width data s res s' hrun,
               MemTagsEq.toOutside SandboxPAddr ⟨hmem, htags⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        sail_step hrun => wk, s3, hwk
        rw [stateEq_write_kind_of_flags aq rl con s wk s3 hwk] at hrun
        split at hrun
        · exact phys_mem_write_region_safe htag hgran wk paddr width data meta' hw_pos hnowrap hin s res s' hrun
        · rw [← (pure_ok_iff.mp hrun).2]
          exact ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩

theorem mem_write_value_priv_meta_region_safe {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width))
    (typ : AccessType ext_access_type) (priv : Privilege) (meta' aq rl con : Bool)
    (hw_pos : 0 < width) (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i)))
    (s : State) (res : Result Bool ExceptionType) (s' : State)
    (hrun : (mem_write_value_priv_meta pbmt paddr width data typ priv meta' aq rl con).run s = .ok res s') :
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s' := by
  unfold mem_write_value_priv_meta at hrun
  split at hrun
  · rw [← (pure_ok_iff.mp hrun).2]
    exact ⟨CtrlRegsEq.refl s, TlbEq.refl s, MemTagsEqOutside.refl SandboxPAddr s⟩
  · sail_step hrun => cmw, s1, hcmw
    rw [← (pure_ok_iff.mp hrun).2]
    exact checked_mem_write_region_safe htag hplat hgran pbmt paddr width data typ priv aq rl con meta'
      hw_pos hnowrap hin s cmw s1 hcmw

private theorem mem_write_value_meta_region_safe {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width))
    (ext_acc : ext_access_type) (meta' aq rl con : Bool)
    (hw_pos : 0 < width) (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i)))
    (s : State) (res : Result Bool ExceptionType) (s' : State)
    (hrun : (mem_write_value_meta pbmt paddr width data ext_acc meta' aq rl con).run s = .ok res s') :
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s' := by
  unfold mem_write_value_meta at hrun
  sail_step hrun => m, s1, hm; rw [(readReg_ok_elim hm).2] at hrun
  sail_step hrun => p, s2, hp; rw [stateEq_cur_privilege s p s2 hp] at hrun
  sail_step hrun => ep, s3, hep; rw [stateEq_effectivePrivilege _ m p s ep s3 hep] at hrun
  exact mem_write_value_priv_meta_region_safe htag hplat hgran pbmt paddr width data _ ep meta' aq rl con
    hw_pos hnowrap hin s res s' hrun

theorem mem_write_value_region_safe {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width))
    (aq rl con : Bool)
    (hw_pos : 0 < width) (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i)))
    (s : State) (res : Result Bool ExceptionType) (s' : State)
    (hrun : (mem_write_value pbmt paddr width data aq rl con).run s = .ok res s') :
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s' :=
  mem_write_value_meta_region_safe htag hplat hgran pbmt paddr width data _ _ aq rl con hw_pos hnowrap hin s res s' hrun

theorem mem_write_value_amo_region_safe {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (data : BitVec (8 * width))
    (aq rl con : Bool)
    (hw_pos : 0 < width) (hnowrap : (bits_of_physaddr paddr).toNat + width ≤ 2 ^ 64)
    (hin : ∀ i < width, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i)))
    (s : State) (res : Result Bool ExceptionType) (s' : State)
    (hrun : (mem_write_value_amo pbmt paddr width data aq rl con).run s = .ok res s') :
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s' := by
  unfold mem_write_value_amo at hrun
  sail_step hrun => m, s1, hm; rw [(readReg_ok_elim hm).2] at hrun
  sail_step hrun => p, s2, hp; rw [stateEq_cur_privilege s p s2 hp] at hrun
  sail_step hrun => ep, s3, hep; rw [stateEq_effectivePrivilege _ m p s ep s3 hep] at hrun
  exact mem_write_value_priv_meta_region_safe htag hplat hgran pbmt paddr width data _ ep _ aq rl con
    hw_pos hnowrap hin s res s' hrun

theorem mem_write_cap_region_safe {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns) (hgran : GranuleClosed SandboxPAddr)
    (paddr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (hnowrap : (bits_of_physaddr paddr).toNat + 16 ≤ 2 ^ 64)
    (hin : ∀ i < 16, SandboxPAddr (BitVec.ofNat 64 ((bits_of_physaddr paddr).toNat + i)))
    (s : State) (res : Result Bool ExceptionType) (s' : State)
    (hrun : (mem_write_cap paddr pbmt cap aq rl con).run s = .ok res s') :
    CtrlRegsEq s s' ∧ TlbEq s s' ∧ MemTagsEqOutside SandboxPAddr s s' := by
  unfold mem_write_cap at hrun
  dsimp only at hrun
  sail_step hrun => _, s1, ha
  rw [(sail_assert_ok_elim ha).2] at hrun
  exact mem_write_value_meta_region_safe htag hplat hgran pbmt paddr Functions.cap_size.toNat _ _ cap.tag aq rl con
    (by decide) hnowrap hin s res s' hrun

end CheriProofs
