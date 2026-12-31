/-
  CheriProofs.Memory.RamAndContracts
  ==========================
  Direct proofs against the Sail-generated RV64D memory subsystem, discharging
  all Sail-defined memory-subsystem functions instead of assuming them:

  1. Concrete byte RAM (`PreSail.readBytes` / `PreSail.writeBytes`).
  2. Tag metadata semantics (`__ReadRAM_Meta` / `__WriteRAM_Meta`).
  3. Minimal hardware contracts for the external hooks in `RiscvExtras.lean`:
     - `TagRamContract` (`read_tag_bool` / `write_tag_bool`), and
     - `PlatformExterns` (`load_reservation` / `cancel_reservation` /
       `plat_term_write` / `get_16_random_bits`).
  4. `StateEq` proofs for PMP (`pmpCheck`), PMA (`pmaCheck`), MMIO reads
     (`within_clint`, `clint_load`, `htif_load`, `mmio_read`), and Svade
     (`plat_enable_dirty_update = false`) `StateEq` helpers (`MemorySubsystem.lean`
     proves non-tagged RAM reads, `mem_read_priv`, `read_pte`, and mode-independent
     `update_pte` / `translateAddr` preservation under both Svade and Svadu).
  5. `PreservesCapState` proof for `mmio_write` (`clint_store` / `htif_store`).
  6. Region-scoped closed-loop RAM invariant `RamCapsPredOn` (and global
     `RamCapsPred`, instantiated as `RamCapsWellFormed` and `RamCapsBounded`);
     preservation across `read_ram`, `write_ram`, `mem_read_cap`, and
     `mem_write_cap` is proved in `MemorySubsystem.lean`.
-/

import CheriProofs.Core.StateTransitions
import LeanRV64D.RiscvInstsEnd

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open physaddr

/-! ### 1. Concrete Byte-RAM Lemmas (`readByte`, `readBytes`, `writeByte`, `writeBytes`) -/

private theorem readByte_ok_iff (addr : Nat) (s s' : State) (b : BitVec 8) :
    (PreSail.readByte addr : SailM (BitVec 8)).run s = .ok b s' ↔
      s.mem[addr]? = some b ∧ s' = s := by
  unfold PreSail.readByte
  have hget : (get : SailM State).run s = .ok s s := rfl
  rw [esm_bind_ok hget, Std.ExtHashMap.get?_eq_getElem?]
  cases h : s.mem[addr]? with
  | none =>
    simp [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw]
  | some v =>
    simp [eq_comm]

private theorem readBytes_one (addr : Nat) :
    (PreSail.readBytes 1 addr : SailM (BitVec (8 * 1) × Option Bool)) =
      (do let b ← PreSail.readByte addr; pure (b, none)) := rfl

private theorem readBytes_succ_succ (k addr : Nat) :
    (PreSail.readBytes (k + 2) addr : SailM (BitVec (8 * (k + 2)) × Option Bool)) =
      (do
        let b ← PreSail.readByte addr
        let (bytes, bool) ← PreSail.readBytes (k + 1) (addr + 1)
        have h : 8 * (k + 1) + 8 = 8 * (k + 2) := by omega
        pure (h ▸ bytes.append b, bool)) := rfl

theorem readBytes_stateEq (size addr : Nat) :
    StateEq (PreSail.readBytes size addr : SailM (BitVec (8 * size) × Option Bool)) := by
  induction size generalizing addr with
  | zero => exact StateEq.pure _
  | succ n ih =>
    cases n with
    | zero =>
      intro s r s' h
      rw [readBytes_one] at h
      sail_step h => b, s1, hb
      rw [(readByte_ok_iff addr s s1 b).mp hb |>.2] at h
      exact (pure_ok_iff.mp h).2.symm
    | succ k =>
      intro s r s' h
      rw [readBytes_succ_succ] at h
      sail_step h => b, s1, hb
      rw [(readByte_ok_iff addr s s1 b).mp hb |>.2] at h
      sail_step h => rest, s2, hr
      rw [ih (addr + 1) s rest s2 hr] at h
      exact (pure_ok_iff.mp h).2.symm

theorem readBytes_congr (size addr : Nat) (s1 s2 : State)
    (hmem : ∀ i < size, s1.mem[addr + i]? = s2.mem[addr + i]?)
    (r : BitVec (8 * size) × Option Bool) :
    (PreSail.readBytes size addr : SailM (BitVec (8 * size) × Option Bool)).run s1 = .ok r s1 ↔
    (PreSail.readBytes size addr : SailM (BitVec (8 * size) × Option Bool)).run s2 = .ok r s2 := by
  induction size generalizing addr with
  | zero => simp [PreSail.readBytes]
  | succ n ih =>
    cases n with
    | zero =>
      have h0 : s1.mem[addr]? = s2.mem[addr]? := by simpa using hmem 0 (by omega)
      rw [readBytes_one]
      constructor <;> intro h
      · sail_step h => b, sm, hb
        obtain ⟨hg, hsm⟩ := (readByte_ok_iff addr s1 sm b).mp hb
        rw [hsm] at h
        obtain ⟨hr, _⟩ := pure_ok_iff.mp h
        have hb2 : (PreSail.readByte addr : SailM (BitVec 8)).run s2 = .ok b s2 :=
          (readByte_ok_iff addr s2 s2 b).mpr ⟨h0 ▸ hg, rfl⟩
        rw [esm_bind_ok hb2, hr]; rfl
      · sail_step h => b, sm, hb
        obtain ⟨hg, hsm⟩ := (readByte_ok_iff addr s2 sm b).mp hb
        rw [hsm] at h
        obtain ⟨hr, _⟩ := pure_ok_iff.mp h
        have hb1 : (PreSail.readByte addr : SailM (BitVec 8)).run s1 = .ok b s1 :=
          (readByte_ok_iff addr s1 s1 b).mpr ⟨h0.symm ▸ hg, rfl⟩
        rw [esm_bind_ok hb1, hr]; rfl
    | succ k =>
      have h0 : s1.mem[addr]? = s2.mem[addr]? := by simpa using hmem 0 (by omega)
      have hrest : ∀ i < k + 1, s1.mem[addr + 1 + i]? = s2.mem[addr + 1 + i]? := by
        intro i hi
        have := hmem (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      rw [readBytes_succ_succ]
      constructor <;> intro h
      · sail_step h => b, sm1, hb
        obtain ⟨hg, hsm1⟩ := (readByte_ok_iff addr s1 sm1 b).mp hb
        rw [hsm1] at h
        sail_step h => rest, sm2, hr
        have hsm2 := readBytes_stateEq (k + 1) (addr + 1) s1 rest sm2 hr
        rw [hsm2] at hr h
        rcases rest with ⟨bytes, bool⟩
        dsimp only at h
        obtain ⟨hres, _⟩ := pure_ok_iff.mp h
        have hb2 : (PreSail.readByte addr : SailM (BitVec 8)).run s2 = .ok b s2 :=
          (readByte_ok_iff addr s2 s2 b).mpr ⟨h0 ▸ hg, rfl⟩
        have hr2 := (ih (addr + 1) hrest (bytes, bool)).mp hr
        rw [esm_bind_ok hb2, esm_bind_ok hr2]
        dsimp only; rw [hres]; rfl
      · sail_step h => b, sm1, hb
        obtain ⟨hg, hsm1⟩ := (readByte_ok_iff addr s2 sm1 b).mp hb
        rw [hsm1] at h
        sail_step h => rest, sm2, hr
        have hsm2 := readBytes_stateEq (k + 1) (addr + 1) s2 rest sm2 hr
        rw [hsm2] at hr h
        rcases rest with ⟨bytes, bool⟩
        dsimp only at h
        obtain ⟨hres, _⟩ := pure_ok_iff.mp h
        have hb1 : (PreSail.readByte addr : SailM (BitVec 8)).run s1 = .ok b s1 :=
          (readByte_ok_iff addr s1 s1 b).mpr ⟨h0.symm ▸ hg, rfl⟩
        have hr1 := (ih (addr + 1) hrest (bytes, bool)).mpr hr
        rw [esm_bind_ok hb1, esm_bind_ok hr1]
        dsimp only; rw [hres]; rfl

private theorem cast_append_extractLsb' (m : Nat) (v : BitVec (8 * (m + 1)))
    (h : 8 * m + 8 = 8 * (m + 1)) :
    (h ▸ (v.extractLsb' 8 (8 * m)).append (v.extractLsb' 0 8)) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (h ▸ (v.extractLsb' 8 (8 * m)).append (v.extractLsb' 0 8) : BitVec (8 * (m + 1))) =
      BitVec.cast h ((v.extractLsb' 8 (8 * m)) ++ (v.extractLsb' 0 8)) from by cases h; rfl]
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt8 : i < 8
  · simp [hlt8]
  · simp only [hlt8, ↓reduceIte, BitVec.getLsbD_extractLsb']
    have hlt : i - 8 < 8 * m := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [hlt, hadd]

theorem readBytes_of_mem_bytes {n : Nat} (hn : 0 < n) (addr : Nat) (v : BitVec (8 * n)) (s : State)
    (hmem : ∀ i : Fin n, s.mem[addr + i.val]? = some (v.extractLsb' (8 * i.val) 8)) :
    (PreSail.readBytes n addr : SailM (BitVec (8 * n) × Option Bool)).run s = .ok (v, none) s := by
  induction n generalizing addr with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [readBytes_one]
      have hb : (PreSail.readByte addr : SailM (BitVec 8)).run s = .ok (v.extractLsb' 0 8) s :=
        (readByte_ok_iff addr s s _).mpr ⟨by simpa using hmem ⟨0, by omega⟩, rfl⟩
      rw [esm_bind_ok hb]
      have hv : v.extractLsb' 0 8 = v := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [show i < 8 by omega]
      simp [hv, EStateM.run_pure]
    | succ m =>
      rw [readBytes_succ_succ]
      have hb : (PreSail.readByte addr : SailM (BitVec 8)).run s = .ok (v.extractLsb' 0 8) s :=
        (readByte_ok_iff addr s s _).mpr ⟨by simpa using hmem ⟨0, by omega⟩, rfl⟩
      let v_hi : BitVec (8 * (m + 1)) := v.extractLsb' 8 (8 * (m + 1))
      have hrest : (PreSail.readBytes (m + 1) (addr + 1) : SailM (BitVec (8 * (m + 1)) × Option Bool)).run s =
          .ok (v_hi, none) s := by
        refine ih (by omega) (addr + 1) v_hi fun j => ?_
        have hj := hmem ⟨j.val + 1, by omega⟩
        have haddr : addr + 1 + j.val = addr + (j.val + 1) := by omega
        have hext : v_hi.extractLsb' (8 * j.val) 8 = v.extractLsb' (8 * (j.val + 1)) 8 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [v_hi, BitVec.getLsbD_extractLsb']
          have h1 : i < 8 := by omega
          have h2 : 8 * j.val + i < 8 * (m + 1) := by omega
          have h3 : 8 + (8 * j.val + i) = 8 * (j.val + 1) + i := by omega
          simp [h1, h2, h3]
        rw [haddr, hext]; exact hj
      rw [esm_bind_ok hb, esm_bind_ok hrest]
      simp only [EStateM.run_pure, EStateM.Result.ok.injEq, Prod.mk.injEq, and_true]
      exact cast_append_extractLsb' (m + 1) v (by omega)

private theorem forM_writeByte_run (l : List (Nat × BitVec 8)) (s : State) :
    (List.forM l (fun (a, v) => (PreSail.writeByte a v : SailM PUnit))).run s =
      .ok () { s with mem := l.foldl (fun m (a, v) => m.insert a v) s.mem } := by
  induction l generalizing s with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, v⟩
    change (do (PreSail.writeByte a v : SailM PUnit); List.forM rest (fun (a, v) => PreSail.writeByte a v)).run s = _
    have hw : (PreSail.writeByte a v : SailM PUnit).run s = .ok () { s with mem := s.mem.insert a v } := rfl
    rw [esm_bind_ok hw]
    exact ih { s with mem := s.mem.insert a v }

private theorem foldl_insert_get?_of_ne (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8))
    (k : Nat) (hne : ∀ p ∈ l, p.1 ≠ k) :
    (l.foldl (fun acc (a, v) => acc.insert a v) m)[k]? = m[k]? := by
  induction l generalizing m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, v⟩
    dsimp only [List.foldl]
    rw [ih (m.insert a v) (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
    have hneq : (a == k) = false := beq_false_of_ne (hne (a, v) (List.mem_cons_self ..))
    rw [Std.ExtHashMap.getElem?_insert]; simp [hneq]

private theorem foldl_insert_get?_keep (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8))
    (k : Nat) (v : BitVec 8) (hm : m[k]? = some v) (hkeep : ∀ p ∈ l, p.1 = k → p.2 = v) :
    (l.foldl (fun acc (a, w) => acc.insert a w) m)[k]? = some v := by
  induction l generalizing m with
  | nil => exact hm
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    dsimp only [List.foldl]
    refine ih (m.insert a w) ?_ (fun q hq => hkeep q (List.mem_cons_of_mem _ hq))
    by_cases h : a = k
    · subst h
      have hw : w = v := hkeep (a, w) (List.mem_cons_self ..) rfl
      subst hw; exact Std.ExtHashMap.getElem?_insert_self
    · have hneq : (a == k) = false := beq_false_of_ne h
      rw [Std.ExtHashMap.getElem?_insert]; simp [hneq, hm]

private theorem foldl_insert_get?_of_mem (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8))
    (k : Nat) (v : BitVec 8) (hmem : (k, v) ∈ l) (huniq : ∀ p ∈ l, p.1 = k → p.2 = v) :
    (l.foldl (fun acc (a, w) => acc.insert a w) m)[k]? = some v := by
  induction l generalizing m with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    dsimp only [List.foldl]
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      exact foldl_insert_get?_keep rest (m.insert k v) k v Std.ExtHashMap.getElem?_insert_self
        (fun q hq => huniq q (List.mem_cons_of_mem _ hq))
    · exact ih (m.insert a w) htail (fun q hq => huniq q (List.mem_cons_of_mem _ hq))

theorem writeBytes_spec {n : Nat} (addr : Nat) (value : BitVec (8 * n)) (s : State) :
    ∃ mem',
      (PreSail.writeBytes addr value : SailM Bool).run s = .ok true { s with mem := mem' } ∧
      (∀ k, (k < addr ∨ addr + n ≤ k) → mem'[k]? = s.mem[k]?) ∧
      (∀ i : Fin n, mem'[addr + i.val]? = some (value.extractLsb' (8 * i.val) 8)) := by
  let l := List.ofFn (fun i : Fin n => (addr + i.val, value.extractLsb' (8 * i.val) 8))
  refine ⟨l.foldl (fun m (a, v) => m.insert a v) s.mem, ?_, ?_, ?_⟩
  · unfold PreSail.writeBytes
    rw [esm_bind_ok (forM_writeByte_run l s)]; rfl
  · intro k hk
    refine foldl_insert_get?_of_ne l s.mem k fun p hp => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    dsimp only; omega
  · intro i
    refine foldl_insert_get?_of_mem l s.mem (addr + i.val) (value.extractLsb' (8 * i.val) 8)
      (List.mem_ofFn.mpr ⟨i, rfl⟩) fun p hp haddr => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    have hij : j = i := Fin.ext (by dsimp only at haddr; omega)
    subst hij; rfl

/-! ### 2. RAM Tag-Clearing & Unforgeability (`__ReadRAM_Meta`, `__WriteRAM_Meta`) -/

/-- An access at `addr` of size `width` is capability-sized and naturally aligned
    iff `width = 16` and the low 4 bits of `addr` are `0#4`. -/
theorem is_cap_sized_aligned_access_iff (addr : BitVec 64) (width : Nat) :
    is_cap_sized_aligned_access addr width = true ↔
      width = 16 ∧ Sail.BitVec.extractLsb addr 3 0 = 0#4 := by
  unfold is_cap_sized_aligned_access
  change ((width == 16) && (Sail.BitVec.extractLsb addr 3 0 == 0#4)) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq]

/-- An aligned 16-byte capability access spans exactly one tag slot, even at the
    top of the 64-bit address space (`0xffff...fff0`). -/
private theorem aligned_cap_tag_range_singleton (addr : BitVec 64)
    (haligned : Sail.BitVec.extractLsb addr 3 0 = 0#4) :
    addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr 16) 1) = addr_to_tag_addr addr := by
  have h0 : BitVec.extractLsb' 0 4 addr = 0#4 := haligned
  change BitVec.extractLsb' 4 60 (addr + 16#64 - 1#64) = BitVec.extractLsb' 4 60 addr
  bv_decide

theorem stateEq_is_taggable (paddr : physaddr) (width : Nat) :
    StateEq (is_taggable paddr width) := by
  intro s b s' h
  unfold is_taggable at h
  sail_step h => pmas, s1, hpmas; obtain ⟨_, hs1⟩ := readReg_ok_elim hpmas; rw [hs1] at h
  split at h
  · unfold internal_error at h; cases h
  · exact (pure_ok_iff.mp h).2.symm

/-- `__ReadRAM_Meta` returns `true` ONLY for 16-byte aligned taggable reads whose
    stored hardware tag bit is `true`. -/
theorem ReadRAM_Meta_true_iff (addr : BitVec 64) (width : Nat) (s s' : State)
    (hrun : (__ReadRAM_Meta addr width).run s = .ok true s') :
    width = 16 ∧
    Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s' ∧
    (is_taggable (Physaddr addr) width).run s' = .ok true s' := by
  unfold __ReadRAM_Meta at hrun
  sail_step hrun => tag, s1, hrt
  obtain ⟨htag, hrest⟩ := andM_pure_ok_true hrun
  subst htag
  sail_step hrest => tgb, s2, htgb
  have hs2 := stateEq_is_taggable (Physaddr addr) width s1 tgb s2 htgb
  rw [hs2] at htgb hrest
  obtain ⟨hand, hs'⟩ := pure_ok_iff.mp hrest
  rw [hs'] at hrt htgb
  simp only [Bool.and_eq_true] at hand
  obtain ⟨rfl, halign⟩ := hand
  obtain ⟨hw, ha⟩ := (is_cap_sized_aligned_access_iff addr width).mp halign
  exact ⟨hw, ha, hrt, htgb⟩

/-- Attempting `__WriteRAM_Meta addr width true` with `width ≠ 16` or unaligned
    `addr` always fails the Sail assertion. -/
theorem WriteRAM_Meta_tag_true_fails_unaligned (addr : BitVec 64) (width : Nat) (s s' : State)
    (hbad : width ≠ 16 ∨ Sail.BitVec.extractLsb addr 3 0 ≠ 0#4)
    (hrun : (__WriteRAM_Meta addr width true).run s = .ok () s') : False := by
  unfold __WriteRAM_Meta at hrun
  sail_step hrun => _, _, hass
  have hcond := (sail_assert_ok_elim hass).1
  simp only [Functions.not, Bool.not_true, Bool.false_or] at hcond
  obtain ⟨hw, ha⟩ := (is_cap_sized_aligned_access_iff addr width).mp hcond
  rcases hbad with h | h
  · exact h hw
  · exact h ha

/-- Explicit recursive specification of writing `tag` to every tag slot `base + i`
    for `i ∈ [start .. stop]` inclusive. -/
noncomputable def writeTagRange (base : BitVec 60) (tag : Bool) (start stop : Int) : SailM Unit :=
  if h : start ≤ stop then
    do
      write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt base start)) tag
      writeTagRange base tag (start + 1) stop
  else
    pure ()
termination_by (stop - start + 1).toNat
decreasing_by omega

private theorem forIn'_loop_writeTagRange (base : BitVec 60) (tag : Bool) (stop : Int)
    (r : IntRange) (hr_start : r.start = 0) (hr_stop : r.stop = stop) (hr_step : r.step = 1)
    (body : (j : Int) → j ∈ r → Unit → SailM (ForInStep Unit))
    (hbody : ∀ j hj s, (body j hj ()).run s =
      (do let u ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt base j)) tag; pure (ForInStep.yield u)).run s)
    (i : Int) (hs : (i - r.start) % r.step = 0) (s : State) (hi : 0 ≤ i) :
    (IntRange.forIn'.loop r body () i hs).run s = (writeTagRange base tag i stop).run s := by
  unfold IntRange.forIn'.loop writeTagRange
  by_cases hle : i ≤ stop
  · have hmem : i ∈ r := by
      simp [Membership.mem, hr_start, hr_stop, hr_step, hi, hle]
    simp only [hmem, hle, ↓reduceDIte]
    have hb := hbody i hmem s
    cases hw : (write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt base i)) tag).run s with
    | error e s1 =>
      simp only [EStateM.run_bind, hw] at hb ⊢
      rw [hb]
    | ok u s1 =>
      simp only [EStateM.run_bind, hw, EStateM.run_pure] at hb ⊢
      rw [hb]
      have hstep : i + r.step = i + 1 := by rw [hr_step]
      have hih := forIn'_loop_writeTagRange base tag stop r hr_start hr_stop hr_step body hbody
        (i + r.step) (by rw [hr_start, hr_step]; omega) s1 (by rw [hr_step]; omega)
      simpa [hstep] using hih
  · have hmem : ¬ (i ∈ r) := by
      simp [Membership.mem, hr_start, hr_stop, hr_step, hle]
    simp only [hmem, hle, ↓reduceDIte]
termination_by (stop - i + 1).toNat
decreasing_by omega

/-- When `addr[3:0] = 0#4`, `__WriteRAM_Meta addr 16 true` checks `is_taggable`
    and writes exactly one tag slot with that boolean. -/
theorem WriteRAM_Meta_tag_true_aligned_eval (addr : BitVec 64) (s : State)
    (haligned : Sail.BitVec.extractLsb addr 3 0 = 0#4) :
    (__WriteRAM_Meta addr 16 true).run s =
      (do
        let taggable ← is_taggable (Physaddr addr) 16
        write_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr)) taggable).run s := by
  have hca : is_cap_sized_aligned_access addr 16 = true :=
    (is_cap_sized_aligned_access_iff addr 16).mpr ⟨rfl, haligned⟩
  have hsing : addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr 16) 1) = addr_to_tag_addr addr :=
    aligned_cap_tag_range_singleton addr haligned
  have hsub : Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr 16) 1) - addr_to_tag_addr addr) = 0 := by
    rw [hsing, BitVec.sub_self]; rfl
  unfold __WriteRAM_Meta
  rw [show (Functions.not true || is_cap_sized_aligned_access addr 16) = true by simp [hca]]
  rw [esm_bind_ok (sail_assert_true_ok _ s)]
  rw [show ((Pure.pure true : SailM Bool) <&&> is_taggable (Physaddr addr) 16) = is_taggable (Physaddr addr) 16 from funext fun _ => andM_pure_true]
  cases htgb : (is_taggable (Physaddr addr) 16).run s with
  | error e s1 =>
    simp only [EStateM.run_bind, htgb]
  | ok taggable s1 =>
    simp only [EStateM.run_bind, htgb]
    have hloop := forIn'_loop_writeTagRange (addr_to_tag_addr addr) taggable 0
      { start := 0
        stop := Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr (16 : Nat)) 1) - addr_to_tag_addr addr)
        step := 1 }
      rfl hsub rfl
      (fun i _ _ => do
        let y ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) i)) taggable
        pure PUnit.unit
        pure (ForInStep.yield y))
      (fun j _ st => by
        cases hw : (write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) j)) taggable).run st <;>
          simp only [EStateM.run_bind, hw, EStateM.run_pure])
      0 (by simp) s1 (by omega)
    have hwt : (writeTagRange (addr_to_tag_addr addr) taggable 0 0).run s1 =
        (write_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr)) taggable).run s1 := by
      unfold writeTagRange
      simp only [Int.le_refl, ↓reduceDIte]
      have hadd0 : Sail.BitVec.addInt (addr_to_tag_addr addr) 0 = addr_to_tag_addr addr := by
        simp [Sail.BitVec.addInt]
      rw [hadd0]
      cases hw : (write_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr)) taggable).run s1 with
      | error e s2 => simp only [EStateM.run_bind, hw]
      | ok u s2 =>
        simp only [EStateM.run_bind, hw]
        unfold writeTagRange
        have hgt : ¬ ((0 + 1 : Int) ≤ 0) := by omega
        simp only [hgt, ↓reduceDIte, EStateM.run_pure]
    have hloop_run : EStateM.run (forIn
        ({ start := 0
           stop := Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr (16 : Nat)) 1) - addr_to_tag_addr addr)
           step := 1 } : IntRange) ()
        (fun i _ => do
          let y ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) i)) taggable
          pure (ForInStep.yield y))) s1 =
        (writeTagRange (addr_to_tag_addr addr) taggable 0 0).run s1 := hloop
    simp only [pure_bind]
    rw [hloop_run, hwt]
    cases (write_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr)) taggable).run s1 <;> rfl

/-- For any `addr` and `width`, `__WriteRAM_Meta addr width false` writes `false`
    to every tag slot covering `[addr, addr + width - 1]`. -/
theorem WriteRAM_Meta_tag_false_eval (addr : BitVec 64) (width : Nat) (s : State) :
    (__WriteRAM_Meta addr width false).run s =
      (writeTagRange (addr_to_tag_addr addr) false 0
        (Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) -
                          addr_to_tag_addr addr))).run s := by
  unfold __WriteRAM_Meta
  rw [show (Functions.not false || is_cap_sized_aligned_access addr width) = true by simp [Functions.not]]
  rw [esm_bind_ok (sail_assert_true_ok _ s)]
  rw [show ((Pure.pure false : SailM Bool) <&&> is_taggable (Physaddr addr) width) = Pure.pure false from funext fun _ => andM_pure_false]
  simp only [pure_bind]
  have hloop := forIn'_loop_writeTagRange (addr_to_tag_addr addr) false
    (Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) - addr_to_tag_addr addr))
    { start := 0
      stop := Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) - addr_to_tag_addr addr)
      step := 1 }
    rfl rfl rfl
    (fun i _ _ => do
      let y ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) i)) false
      pure (ForInStep.yield y))
    (fun j _ st => rfl)
    0 (by simp) s (by omega)
  have hloop_run : EStateM.run (forIn
      ({ start := 0
         stop := Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) - addr_to_tag_addr addr)
         step := 1 } : IntRange) ()
      (fun i _ => do
        let y ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) i)) false
        pure (ForInStep.yield y))) s =
      (writeTagRange (addr_to_tag_addr addr) false 0
        (Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) -
                          addr_to_tag_addr addr))).run s := hloop
  rw [EStateM.run_bind, hloop_run]
  cases (writeTagRange (addr_to_tag_addr addr) false 0
      (Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) -
                        addr_to_tag_addr addr))).run s <;> rfl

/-! ### 3. Control-Register, TLB, & Byte/Tag-RAM Predicates + Hardware Contracts -/

/-- Architectural control, translation, PMP/PMA, delegation, and CLINT-base registers
    that must stay pinned for sandboxing and virtual-memory integrity. -/
def isCtrlReg : Register → Bool
  | .satp | .menvcfg | .senvcfg | .misa | .pmpcfg_n | .pmpaddr_n
  | .pma_regions | .medeleg | .mideleg | .plat_clint_base | .plat_clint_size => true
  | _ => false

/-- Masks every `mstatus` bit except `FS` (14:13), `VS` (10:9), and `SD` (63),
    pinning `MPRV`, `MXR`, `SUM`, `TVM`, `TW`, `TSR`, `MPP`, `SPP`, `SXL`, `UXL`,
    `YRGE`, `UYRG`, `SYRG`, `MBE`, `SBE`, `UBE`, `MIE`, `SIE`, `MPIE`, `SPIE`, `XS`. -/
def mstatusCtrlMask : BitVec 64 :=
  ~~~((0x3#64 <<< 13) ||| (0x3#64 <<< 9) ||| (1#64 <<< 63))

/-- All control bits of `mstatus` (outside `FS`/`VS`/`SD`) agree between `s1` and `s2`. -/
def MstatusCtrlEq (s1 s2 : State) : Prop :=
  Option.map (· &&& mstatusCtrlMask) (s1.regs.get? Register.mstatus) =
  Option.map (· &&& mstatusCtrlMask) (s2.regs.get? Register.mstatus)

theorem MstatusCtrlEq.refl (s : State) : MstatusCtrlEq s s := rfl
theorem MstatusCtrlEq.symm {s1 s2 : State} (h : MstatusCtrlEq s1 s2) : MstatusCtrlEq s2 s1 := Eq.symm h
theorem MstatusCtrlEq.trans {s1 s2 s3 : State} (h12 : MstatusCtrlEq s1 s2) (h23 : MstatusCtrlEq s2 s3) :
    MstatusCtrlEq s1 s3 := Eq.trans h12 h23

/-- All control registers in `isCtrlReg` and all non-`FS`/`VS`/`SD` bits of `mstatus` agree. -/
structure CtrlRegsEq (s1 s2 : State) : Prop where
  regs : ∀ r, isCtrlReg r = true → s2.regs.get? r = s1.regs.get? r
  mstatus : MstatusCtrlEq s1 s2

theorem CtrlRegsEq.refl (s : State) : CtrlRegsEq s s := ⟨fun _ _ => rfl, MstatusCtrlEq.refl s⟩
theorem CtrlRegsEq.symm {s1 s2 : State} (h : CtrlRegsEq s1 s2) : CtrlRegsEq s2 s1 :=
  ⟨fun r hr => (h.regs r hr).symm, h.mstatus.symm⟩
theorem CtrlRegsEq.trans {s1 s2 s3 : State} (h12 : CtrlRegsEq s1 s2) (h23 : CtrlRegsEq s2 s3) :
    CtrlRegsEq s1 s3 :=
  ⟨fun r hr => (h23.regs r hr).trans (h12.regs r hr), h12.mstatus.trans h23.mstatus⟩
theorem CtrlRegsEq.of_regs_eq {s1 s2 : State} (h : s2.regs = s1.regs) : CtrlRegsEq s1 s2 :=
  ⟨fun r _ => by rw [h], by unfold MstatusCtrlEq; rw [h]⟩

/-- The hardware TLB register is identical in `s1` and `s2`. -/
def TlbEq (s1 s2 : State) : Prop :=
  s2.regs.get? Register.tlb = s1.regs.get? Register.tlb

theorem TlbEq.refl (s : State) : TlbEq s s := rfl
theorem TlbEq.symm {s1 s2 : State} (h : TlbEq s1 s2) : TlbEq s2 s1 := Eq.symm h
theorem TlbEq.trans {s1 s2 s3 : State} (h12 : TlbEq s1 s2) (h23 : TlbEq s2 s3) : TlbEq s1 s3 :=
  Eq.trans h23 h12
theorem TlbEq.of_regs_eq {s1 s2 : State} (h : s2.regs = s1.regs) : TlbEq s1 s2 := by
  unfold TlbEq; rw [h]

/-- Every populated TLB entry in `s` is identical to the entry at the same index in `s0`
    (preserved by `SFENCE.VMA`/`SINVAL.VMA` flushes as well as TLB-preserving steps). -/
def TlbSubset (s0 s : State) : Prop :=
  ∀ (i : Nat) (hi : i < 64) (ent : TLB_Entry),
    (∃ t, s.regs.get? Register.tlb = some t ∧ t[i]'hi = some ent) →
    (∃ t0, s0.regs.get? Register.tlb = some t0 ∧ t0[i]'hi = some ent)

theorem TlbSubset.refl (s : State) : TlbSubset s s :=
  fun _ _ _ h => h

theorem TlbSubset.trans {s0 s1 s2 : State}
    (h01 : TlbSubset s0 s1) (h12 : TlbSubset s1 s2) : TlbSubset s0 s2 :=
  fun i hi ent h => h01 i hi ent (h12 i hi ent h)

theorem TlbEq.toSubset {s1 s2 : State} (h : TlbEq s1 s2) : TlbSubset s1 s2 :=
  fun _ _ _ ⟨t, ht, hent⟩ => ⟨t, h ▸ ht, hent⟩

/-- 16-byte capability-granule closure (implied by 4KB page alignment and any
    union of 16-byte-aligned capability bounds). -/
def GranuleClosed (P : BitVec 64 → Prop) : Prop :=
  ∀ a b : BitVec 64, addr_to_tag_addr a = addr_to_tag_addr b → P a → P b

/-- Whole byte RAM and every tag-RAM read agree between `s1` and `s2`. -/
structure MemTagsEq (s1 s2 : State) : Prop where
  memEq : s2.mem = s1.mem
  tagsEq : ∀ ta b, (read_tag_bool ta).run s2 = .ok b s2 ↔ (read_tag_bool ta).run s1 = .ok b s1

theorem MemTagsEq.refl (s : State) : MemTagsEq s s := ⟨rfl, fun _ _ => Iff.rfl⟩
theorem MemTagsEq.symm {s1 s2 : State} (h : MemTagsEq s1 s2) : MemTagsEq s2 s1 :=
  ⟨h.memEq.symm, fun ta b => (h.tagsEq ta b).symm⟩
theorem MemTagsEq.trans {s1 s2 s3 : State} (h12 : MemTagsEq s1 s2) (h23 : MemTagsEq s2 s3) :
    MemTagsEq s1 s3 :=
  ⟨h23.memEq.trans h12.memEq, fun ta b => (h23.tagsEq ta b).trans (h12.tagsEq ta b)⟩

/-- Every raw byte and capability-tag slot outside `SandboxPAddr` agrees between `s1` and `s2`. -/
structure MemTagsEqOutside (SandboxPAddr : BitVec 64 → Prop) (s1 s2 : State) : Prop where
  memEqOutside : ∀ addr : BitVec 64, ¬ SandboxPAddr addr → s2.mem[addr.toNat]? = s1.mem[addr.toNat]?
  tagsEqOutside : ∀ addr : BitVec 64, ¬ SandboxPAddr addr → ∀ b : Bool,
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s2 = .ok b s2 ↔
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s1 = .ok b s1

theorem MemTagsEq.toOutside {s1 s2 : State} (SandboxPAddr : BitVec 64 → Prop)
    (h : MemTagsEq s1 s2) : MemTagsEqOutside SandboxPAddr s1 s2 :=
  ⟨fun addr _ => by rw [h.memEq], fun addr _ b => h.tagsEq _ b⟩

theorem MemTagsEqOutside.refl (SandboxPAddr : BitVec 64 → Prop) (s : State) :
    MemTagsEqOutside SandboxPAddr s s :=
  ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem MemTagsEqOutside.symm {SandboxPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : MemTagsEqOutside SandboxPAddr s1 s2) : MemTagsEqOutside SandboxPAddr s2 s1 :=
  ⟨fun a ha => (h.memEqOutside a ha).symm, fun a ha b => (h.tagsEqOutside a ha b).symm⟩

theorem MemTagsEqOutside.trans {SandboxPAddr : BitVec 64 → Prop} {s1 s2 s3 : State}
    (h12 : MemTagsEqOutside SandboxPAddr s1 s2) (h23 : MemTagsEqOutside SandboxPAddr s2 s3) :
    MemTagsEqOutside SandboxPAddr s1 s3 :=
  ⟨fun a ha => (h23.memEqOutside a ha).trans (h12.memEqOutside a ha),
   fun a ha b => (h23.tagsEqOutside a ha b).trans (h12.tagsEqOutside a ha b)⟩

/-- Minimal fault-free hardware contract for the abstract tag RAM primitives
    (`read_tag_bool` / `write_tag_bool` in `RiscvExtras.lean`):
    1. Reading a tag never mutates state (`read_stateEq`).
    2. Writing a tag leaves registers and byte RAM unchanged (`write_regs_mem`).
    3. Reading back the tag just written returns that tag (`write_read_same`).
    4. Writing tag slot `ta` does not alter any other tag slot `ta' ≠ ta` (`write_read_other`).
    5. Tag reads are independent of registers and byte RAM (`read_indep_regs_mem`).

    Note: Sail's Lean backend leaves `SequentialState.tags : Unit` abstract and
    declares `read_tag_bool`/`write_tag_bool` as uninterpreted external functions
    in `RiscvExtras.lean`. `TestNoMalformedTag.tagRamContract_consistent` proves these
    5 laws are mutually consistent via a concrete functional tag-store witness. -/
structure TagRamContract : Prop where
  read_stateEq : ∀ ta, StateEq (read_tag_bool ta)
  write_regs_mem : ∀ ta t s u s', (write_tag_bool ta t).run s = .ok u s' →
    s'.regs = s.regs ∧ s'.mem = s.mem
  write_read_same : ∀ ta t s u s', (write_tag_bool ta t).run s = .ok u s' →
    (read_tag_bool ta).run s' = .ok t s'
  write_read_other : ∀ ta ta' t s u s', ta' ≠ ta →
    (write_tag_bool ta t).run s = .ok u s' →
    ∀ b, (read_tag_bool ta').run s' = .ok b s' ↔ (read_tag_bool ta').run s = .ok b s
  read_indep_regs_mem : ∀ ta s regs mem b,
    (read_tag_bool ta).run { s with regs := regs, mem := mem } =
      .ok b { s with regs := regs, mem := mem } ↔
    (read_tag_bool ta).run s = .ok b s

/-- Registers that must remain untouched by platform externs and non-capability
    MMIO/TLB writes: all 43 architectural capability registers, `PC`, the 3 mode
    registers (`debug_mode_active`, `true_cur_privilege`, `hart_state`), all control
    registers (`isCtrlReg`), and `mstatus`. -/
private def isCapOrFetchReg (r : Register) : Bool :=
  isCapReg r || (r == Register.PC) || (r == Register.debug_mode_active) ||
    (r == Register.true_cur_privilege) || (r == Register.hart_state) ||
    isCtrlReg r || (r == Register.mstatus)

/-- A computation preserves capability- and control-relevant state when it leaves
    all 43 capability registers, `PC`, `debug_mode_active`, `true_cur_privilege`,
    `hart_state`, all control registers (`isCtrlReg`), `mstatus` control bits,
    byte RAM, and observable tag-RAM bits unchanged. Other non-capability registers
    (e.g. `mip`, `mtime`, `mtimecmp`, `htif_*`, `tlb`) may be modified freely. -/
def PreservesCapState {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' →
    CapRegsEq s s' ∧
    s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
    ModeRegsEq s s' ∧
    CtrlRegsEq s s' ∧
    s'.mem = s.mem ∧
    ∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s

/-- Minimal contract on the ONLY 4 non-tag monadic external functions in `RiscvExtras.lean`
    reachable during full-ISA execution (`execute`): LR/SC reservation tracking
    (`load_reservation`, `cancel_reservation`), HTIF terminal output (`plat_term_write`),
    and the Zkr entropy source (`get_16_random_bits`). All Sail-defined memory-subsystem
    functions (`pmpCheck`, `pmaCheck`, `within_clint`, `mmio_read`, `mmio_write`,
    `translateAddr`, `pt_walk`, `read_pte`, `write_pte`, `update_pte`, `read_ram`,
    `write_ram`, `mem_read_cap`, `mem_write_cap`) are proved directly below rather than
    assumed — for BOTH Svade (`plat_enable_dirty_update = false`) and Svadu
    (`plat_enable_dirty_update = true`). -/
structure PlatformExterns : Prop where
  load_reservation_capState : ∀ addr, PreservesCapState (load_reservation addr)
  load_reservation_tlbEq : ∀ addr s a s', (load_reservation addr).run s = .ok a s' → TlbEq s s'
  cancel_reservation_capState : PreservesCapState (cancel_reservation ())
  cancel_reservation_tlbEq : ∀ s a s', (cancel_reservation ()).run s = .ok a s' → TlbEq s s'
  plat_term_write_capState : ∀ (byte : BitVec 8), PreservesCapState (plat_term_write byte)
  plat_term_write_tlbEq : ∀ (byte : BitVec 8) s a s', (plat_term_write byte).run s = .ok a s' → TlbEq s s'
  get_16_random_bits_capState : PreservesCapState (get_16_random_bits ())
  get_16_random_bits_tlbEq : ∀ s a s', (get_16_random_bits ()).run s = .ok a s' → TlbEq s s'

theorem StateEq.toPreservesCapState {α : Type} {m : SailM α}
    (h : StateEq m) : PreservesCapState m :=
  fun s a s' hrun => by
    rw [h s a s' hrun]
    exact ⟨fun _ _ => rfl, rfl, ModeRegsEq.refl s, CtrlRegsEq.refl s, rfl, fun _ _ => Iff.rfl⟩

theorem PreservesCapState.pure {α : Type} (a : α) :
    PreservesCapState (Pure.pure a : SailM α) :=
  (StateEq.pure a).toPreservesCapState

theorem PreservesCapState.bind {α β : Type}
    {m : SailM α} {f : α → SailM β}
    (hm : PreservesCapState m) (hf : ∀ a, PreservesCapState (f a)) :
    PreservesCapState (m >>= f) := fun s b s' hrun => by
  sail_step hrun => a, s1, h1
  obtain ⟨hc1, hpc1, hm1_mode, hctrl1, hm1, ht1⟩ := hm s a s1 h1
  obtain ⟨hc2, hpc2, hm2_mode, hctrl2, hm2, ht2⟩ := hf a s1 b s' hrun
  exact ⟨fun r hr => (hc1 r hr).trans (hc2 r hr), hpc2.trans hpc1, hm1_mode.trans hm2_mode,
         hctrl1.trans hctrl2, hm2.trans hm1, fun ta v => (ht2 ta v).trans (ht1 ta v)⟩

theorem PreservesCapState.ite {α : Type} {c : Bool}
    {t e : SailM α} (ht : PreservesCapState t) (he : PreservesCapState e) :
    PreservesCapState (if c then t else e) := by
  cases c; exact he; exact ht

theorem PreservesCapState.writeNonCapReg (htag : TagRamContract) (r : Register)
    (hnc : isCapOrFetchReg r = false) (v : RegisterType r) :
    PreservesCapState (LeanRV64D.writeReg r v) := fun s u s' hrun => by
  rw [writeReg_ok_elim hrun]
  have hne_of : ∀ r', isCapOrFetchReg r' = true → (r == r') = false := fun r' hr' => by
    cases h : (r == r')
    · rfl
    · exfalso; have heq := eq_of_beq h; subst heq; rw [hnc] at hr'; cases hr'
  refine ⟨fun r' hr' => ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨fun r' hr' => ?_, ?_⟩, rfl,
    fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩
  · dsimp only
    rw [Std.ExtDHashMap.get?_insert]; simp [hne_of r' (by simp [isCapOrFetchReg, hr'])]
  · dsimp only
    rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.PC (by decide)]
  · dsimp only
    rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.debug_mode_active (by decide)]
  · dsimp only
    rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.true_cur_privilege (by decide)]
  · dsimp only
    rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.hart_state (by decide)]
  · dsimp only
    rw [Std.ExtDHashMap.get?_insert]; simp [hne_of r' (by simp [isCapOrFetchReg, hr'])]
  · unfold MstatusCtrlEq
    dsimp only
    rw [Std.ExtDHashMap.get?_insert]; simp [hne_of Register.mstatus (by decide)]

/-! ### 4. Zero-Assumption `StateEq` Proofs for PMP, PMA, MMIO Read, & VMEM (`translateAddr`) -/

private def StateEqME {α β : Type} (m : SailME α β) : Prop :=
  StateEq (ExceptT.run m)

theorem StateEqME.pure {α β : Type} (b : β) : StateEqME (Pure.pure b : SailME α β) :=
  StateEq.pure _

private theorem StateEqME.throw {α β : Type} (e : α) : StateEqME (SailME.throw e : SailME α β) :=
  StateEq.pure _

private theorem StateEqME.lift {α β : Type} {m : SailM β} (h : StateEq m) :
    StateEqME (liftM m : SailME α β) :=
  StateEq.bind h fun _ => StateEq.pure _

private theorem StateEqME.bind {α β γ : Type} {m : SailME α β} {f : β → SailME α γ}
    (hm : StateEqME m) (hf : ∀ b, StateEqME (f b)) : StateEqME (m >>= f) :=
  StateEq.bind hm fun r => by
    cases r with
    | error _ => exact StateEq.pure _
    | ok b => exact hf b

private theorem StateEqME.ite {α β : Type} {c : Bool} {t e : SailME α β}
    (ht : StateEqME t) (he : StateEqME e) : StateEqME (if c then t else e) := by
  cases c; exact he; exact ht

private theorem StateEqME.run {α : Type} {m : SailME α α} (h : StateEqME m) :
    StateEq (SailME.run m) :=
  StateEq.bind h fun r => by
    cases r with
    | ok _ => exact StateEq.pure _
    | error e =>
      cases e with
      | inr _ => exact StateEq.pure _
      | inl _ => intro _ _ _ hr; cases hr

private theorem StateEqME.forIn'_loop {α β : Type} (r : IntRange)
    (f : (i : Int) → i ∈ r → β → SailME α (ForInStep β))
    (hf : ∀ i hi b, StateEqME (f i hi b))
    (b : β) (i : Int) (hs : (i - r.start) % r.step = 0) :
    StateEqME (IntRange.forIn'.loop r f b i hs) := by
  unfold IntRange.forIn'.loop
  by_cases hmem : i ∈ r
  · simp only [hmem, ↓reduceDIte]
    refine StateEqME.bind (hf i hmem b) fun step => ?_
    cases step with
    | done b' => exact StateEqME.pure b'
    | yield b' =>
      exact StateEqME.forIn'_loop r f hf b' (i + r.step)
        (by have := r.step_pos; rw [Int.add_comm, Int.add_sub_assoc]; simp_all)
  · simp only [hmem, ↓reduceDIte]
    exact StateEqME.pure b
termination_by if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat
decreasing_by
  split
  · rw [IntRange.toNat_lt_toNat]
    · omega
    · simp_all [Membership.mem]; omega
  · have := r.step_pos
    simp_all only [Membership.mem, gt_iff_lt, ite_false, and_true]
    rw [IntRange.toNat_lt_toNat] <;> omega

theorem stateEq_within_clint (paddr : physaddr) (width : Nat) :
    StateEq (within_clint paddr width) := by
  cases paddr; unfold within_clint; simp only [pure_bind]
  exact StateEq.bind (StateEq.readReg _) fun _ =>
    StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _

theorem stateEq_within_mmio_readable (paddr : physaddr) (width : Nat) :
    StateEq (within_mmio_readable paddr width) := by
  unfold within_mmio_readable
  exact StateEq.ite (StateEq.pure _)
    (StateEq.bind (stateEq_within_clint paddr width) fun _ => StateEq.pure _)

theorem stateEq_within_mmio_writable (paddr : physaddr) (width : Nat) :
    StateEq (within_mmio_writable paddr width) := by
  unfold within_mmio_writable
  exact StateEq.ite (StateEq.pure _)
    (StateEq.bind (stateEq_within_clint paddr width) fun _ => StateEq.pure _)

private theorem stateEq_clint_load (t : AccessType ext_access_type) (paddr : physaddr) (width : Nat) :
    StateEq (clint_load t paddr width) := by
  cases paddr; unfold clint_load; simp only [pure_bind]
  refine StateEq.bind (StateEq.readReg _) fun _ => ?_
  repeat
    first
    | exact StateEq.pure _
    | (apply StateEq.ite)
    | (apply StateEq.bind;
       first
       | exact StateEq.readReg _
       | exact StateEq.ite (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _) (StateEq.pure _)
       intro _)
  cases t with
  | Read rt => cases rt <;> exact StateEq.pure _
  | _ => exact StateEq.pure _

private theorem stateEq_htif_load (t : AccessType ext_access_type) (paddr : physaddr) (width : Nat) :
    StateEq (htif_load t paddr width) := by
  cases paddr; unfold htif_load; dsimp only
  refine StateEq.bind (StateEq.ite (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _) (StateEq.pure _)) fun _ => ?_
  repeat
    first
    | exact StateEq.pure _
    | (apply StateEq.ite)
    | (apply StateEq.bind; exact StateEq.readReg _; intro _)
  cases t with
  | Read rt => cases rt <;> exact StateEq.pure _
  | _ => exact StateEq.pure _

theorem stateEq_mmio_read (t : AccessType ext_access_type) (paddr : physaddr) (width : Nat) :
    StateEq (mmio_read t paddr width) := by
  unfold mmio_read
  refine StateEq.bind (stateEq_within_clint paddr width) fun inC => ?_
  cases inC
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine StateEq.ite (stateEq_htif_load t paddr width) ?_
    cases t with
    | Read rt => cases rt <;> exact StateEq.pure _
    | _ => exact StateEq.pure _
  · simp only [↓reduceIte]; exact stateEq_clint_load t paddr width

theorem stateEq_pmpReadAddrReg (n : Nat) : StateEq (pmpReadAddrReg n) := by
  unfold pmpReadAddrReg; simp only [pure_bind]
  refine StateEq.bind (StateEq.readReg _) fun _ =>
    StateEq.bind (StateEq.readReg _) fun _ => ?_
  split <;> first | exact StateEq.pure _ | exact StateEq.ite (StateEq.pure _) (StateEq.pure _)

private theorem stateEq_pmpMatchAddr (paddr : physaddr) (width : BitVec 64)
    (ent : BitVec 8) (pmpaddr prev : BitVec 64) :
    StateEq (pmpMatchAddr paddr width ent pmpaddr prev) := by
  cases paddr; unfold pmpMatchAddr; dsimp only
  cases pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A ent) with
  | OFF | NAPOT => exact StateEq.pure _
  | TOR => exact StateEq.ite (StateEq.pure _) (StateEq.pure _)
  | NA4 => exact StateEq.bind (StateEq.sail_assert _ _) fun _ => StateEq.pure _

private theorem stateEq_accessToFault (acc : AccessType ext_access_type) :
    StateEq (accessToFault acc) := by
  unfold accessToFault
  cases acc with
  | Cache ct => cases ct <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  | _ => exact StateEq.pure _

private theorem stateEq_pmpCheckRWX (ent : BitVec 8) (acc : AccessType ext_access_type) :
    StateEq (pmpCheckRWX ent acc) := by
  unfold pmpCheckRWX
  cases acc with
  | Cache ct => cases ct <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  | _ => exact StateEq.pure _

theorem stateEq_pmpCheck (addr : physaddr) (width : Nat) (acc : AccessType ext_access_type)
    (priv : Privilege) : StateEq (pmpCheck addr width acc priv) := by
  unfold pmpCheck
  refine StateEqME.run ?_
  refine StateEqME.bind (StateEqME.forIn'_loop _ _ (fun i _ _ => ?_) () 0 (by simp)) fun _ =>
    StateEqME.ite (StateEqME.pure _)
      (StateEqME.bind (StateEqME.lift (stateEq_accessToFault acc)) fun _ => StateEqME.pure _)
  dsimp only
  simp only [pure_bind, bind_assoc]
  refine StateEqME.ite
    (StateEqME.bind (StateEqME.lift (stateEq_pmpReadAddrReg _)) fun prev => ?_)
    ?_ <;>
  (refine StateEqME.bind (StateEqME.lift (StateEq.readReg _)) fun cfgs =>
    StateEqME.bind (StateEqME.lift (stateEq_pmpReadAddrReg _)) fun pmpa =>
    StateEqME.bind (StateEqME.lift (stateEq_pmpMatchAddr addr _ cfgs[i]! pmpa _)) fun m => ?_
   cases m with
   | PMP_NoMatch => exact StateEqME.pure _
   | PMP_PartialMatch =>
     exact StateEqME.bind (StateEqME.lift (stateEq_accessToFault acc)) fun e =>
       StateEqME.bind (StateEqME.throw (some e)) fun _ => StateEqME.pure _
   | PMP_Match =>
     exact StateEqME.bind (StateEqME.lift (stateEq_pmpCheckRWX cfgs[i]! acc)) fun rwx =>
       StateEqME.bind
         (StateEqME.ite (StateEqME.pure _)
           (StateEqME.bind (StateEqME.lift (stateEq_accessToFault acc)) fun _ => StateEqME.pure _))
         fun e => StateEqME.bind (StateEqME.throw e) fun _ => StateEqME.pure _)

theorem stateEq_effectivePrivilege (t : AccessType ext_access_type) (m : BitVec 64)
    (priv : Privilege) : StateEq (effectivePrivilege t m priv) := by
  unfold effectivePrivilege
  split
  · unfold privLevel_of_bits privLevel_bits_backwards
    split <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  · exact StateEq.pure _

theorem stateEq_pmaCheck (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (accTy : AccessType ext_access_type) (res_or_con : Bool) :
    StateEq (pmaCheck pbmt paddr width accTy res_or_con) := by
  unfold pmaCheck
  refine StateEq.bind (StateEq.readReg Register.pma_regions) fun pmas => ?_
  cases matching_pma pmas paddr width with
  | none => exact StateEq.pure _
  | some _ =>
    dsimp only
    split
    · exact StateEq.pure _
    · split
      · exact StateEq.pure _
      · refine StateEq.bind ?_ fun _ => StateEq.ite (StateEq.pure _) (StateEq.pure _)
        cases accTy with
        | Cache ct => cases ct <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
        | _ => exact StateEq.pure _

private theorem stateEq_alignmentOrAccessFaultPriority (e : ExceptionType) :
    StateEq (alignmentOrAccessFaultPriority e) := by
  unfold alignmentOrAccessFaultPriority
  cases e <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _

theorem stateEq_phys_access_check (typ : AccessType ext_access_type) (priv : Privilege)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (res_or_con : Bool) :
    StateEq (phys_access_check typ priv pbmt paddr width res_or_con) := by
  unfold phys_access_check
  refine StateEq.bind (StateEq.ite (StateEq.pure _) (stateEq_pmpCheck paddr width typ priv)) fun pmpErr =>
    StateEq.bind (stateEq_pmaCheck pbmt paddr width typ res_or_con) fun pmaErr => ?_
  cases pmpErr <;> cases pmaErr
  · exact StateEq.pure _
  · exact StateEq.pure _
  · exact StateEq.pure _
  · exact StateEq.bind
      (StateEq.bind (stateEq_alignmentOrAccessFaultPriority _) fun _ =>
        StateEq.bind (stateEq_alignmentOrAccessFaultPriority _) fun _ =>
          StateEq.ite (StateEq.pure _) (StateEq.pure _))
      fun _ => StateEq.pure _

theorem stateEq_write_kind_of_flags (aq rl con : Bool) :
    StateEq (write_kind_of_flags aq rl con) := by
  unfold write_kind_of_flags
  cases aq <;> cases rl <;> cases con <;>
    first | exact StateEq.pure _ | (intro _ _ _ h; cases h)

private theorem stateEq_read_ram_no_meta (rk : read_kind) (paddr : physaddr) (width : Nat) :
    StateEq (read_ram rk paddr width false) := by
  cases paddr with | Physaddr addr =>
  unfold read_ram; dsimp only
  refine StateEq.bind (StateEq.pure _) fun _ => ?_
  unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read; dsimp only
  refine StateEq.bind (StateEq.bind (readBytes_stateEq width addr.toNat) fun _ => StateEq.pure _) fun r => ?_
  cases r with
  | Ok _ => exact StateEq.pure _
  | Err _ => intro _ _ _ h; cases h

private theorem stateEq_phys_mem_read_no_meta (t : AccessType ext_access_type) (paddr : physaddr)
    (width : Nat) (aq rl res : Bool) :
    StateEq (phys_mem_read t paddr width aq rl res false) := by
  unfold phys_mem_read; simp only [pure_bind]
  have htail : ∀ r : Option (BitVec (8 * width) × Bool), StateEq (
      match (t, if (get_config_rvfi () && out_of_rvfi_dii_range paddr width) = true then none else r) with
      | (AccessType.InstructionFetch PUnit.unit, none) => pure (Err (ExceptionType.E_Fetch_Access_Fault ()))
      | (AccessType.Read ext_access_type.Data, none) => pure (Err (ExceptionType.E_Load_Access_Fault ()))
      | (_, none) => pure (Err (ExceptionType.E_SAMO_Access_Fault ()))
      | (_, some (v, m)) => pure (Ok (v, m))) := fun r => by
    cases (if (get_config_rvfi () && out_of_rvfi_dii_range paddr width) = true then none else r) with
    | some _ =>
      cases t with
      | InstructionFetch _ => exact StateEq.pure _
      | Read rt => cases rt <;> exact StateEq.pure _
      | _ => exact StateEq.pure _
    | none =>
      cases t with
      | InstructionFetch _ => exact StateEq.pure _
      | Read rt => cases rt <;> exact StateEq.pure _
      | _ => exact StateEq.pure _
  cases read_kind_of_flags aq rl res with
  | none => dsimp only; exact htail none
  | some rk => dsimp only; exact StateEq.bind (stateEq_read_ram_no_meta rk paddr width) fun p => htail (some p)

theorem stateEq_checked_mem_read_no_meta (typ : AccessType ext_access_type) (priv : Privilege)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (aq rl res : Bool) :
    StateEq (checked_mem_read typ priv pbmt paddr width aq rl res false) := by
  unfold checked_mem_read
  refine StateEq.ite (StateEq.pure _) ?_
  have hbody : StateEq (do
      match (← phys_access_check typ priv pbmt paddr width res) with
      | .some e => pure (Err e)
      | none =>
        if (← within_mmio_readable paddr width) then
          pure (MemoryOpResult_add_meta (← mmio_read typ paddr width) default_meta)
        else
          match ext_check_phys_mem_read typ paddr width aq rl res false with
          | .Ext_PhysAddr_OK () => phys_mem_read typ paddr width aq rl res false
          | .Ext_PhysAddr_Error e => pure (Err e)) := by
    refine StateEq.bind (stateEq_phys_access_check typ priv pbmt paddr width res) fun pac => ?_
    cases pac with
    | some _ => exact StateEq.pure _
    | none =>
      refine StateEq.bind (stateEq_within_mmio_readable paddr width) fun inM => ?_
      cases inM with
      | true =>
        simp only [↓reduceIte]
        exact StateEq.bind (stateEq_mmio_read typ paddr width) fun _ => StateEq.pure _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ext_check_phys_mem_read typ paddr width aq rl res false with
        | Ext_PhysAddr_Error _ => exact StateEq.pure _
        | Ext_PhysAddr_OK _ => exact stateEq_phys_mem_read_no_meta typ paddr width aq rl res
  cases aq <;> cases rl <;> cases res <;>
    first | (intro _ _ _ h; cases h) | exact hbody

private theorem stateEq_mem_read_priv_meta_no_meta (typ : AccessType ext_access_type) (priv : Privilege)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (aq rl res : Bool) :
    StateEq (mem_read_priv_meta typ priv pbmt paddr width aq rl res false) := by
  unfold mem_read_priv_meta
  refine StateEq.bind ?_ fun _ => StateEq.pure _
  refine StateEq.ite (StateEq.pure _) ?_
  cases aq <;> cases rl <;> cases res <;>
    first | (intro _ _ _ h; cases h) | exact stateEq_checked_mem_read_no_meta typ priv pbmt paddr width _ _ _

theorem stateEq_mem_read_priv (typ : AccessType ext_access_type) (priv : Privilege)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat) (aq rl res : Bool) :
    StateEq (mem_read_priv typ priv pbmt paddr width aq rl res) := by
  unfold mem_read_priv
  exact StateEq.bind (stateEq_mem_read_priv_meta_no_meta typ priv pbmt paddr width aq rl res) fun _ =>
    StateEq.pure _

theorem stateEq_mem_read (typ : AccessType ext_access_type) (pbmt : PBMT) (paddr : physaddr)
    (width : Nat) (aq rel res : Bool) :
    StateEq (mem_read typ pbmt paddr width aq rel res) := by
  unfold mem_read
  exact StateEq.bind (StateEq.readReg _) fun _ =>
    StateEq.bind stateEq_cur_privilege fun _ =>
      StateEq.bind (stateEq_effectivePrivilege _ _ _) fun ep =>
        stateEq_mem_read_priv typ ep pbmt paddr width aq rel res

theorem stateEq_read_pte (paddr : physaddr) (pte_size : Nat) :
    StateEq (read_pte paddr pte_size) :=
  stateEq_mem_read_priv _ _ _ paddr pte_size false false false

private theorem stateEq_ext_pte_is_invalid (f : BitVec 8) (e : Option (BitVec 10)) :
    StateEq (ext_pte_is_invalid f e) := by
  unfold ext_pte_is_invalid
  cases e with
  | none => exact StateEq.pure _
  | some _ => exact StateEq.orM (StateEq.pure _) (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)

theorem stateEq_pte_is_invalid (f : BitVec 8) (e : Option (BitVec 10)) :
    StateEq (pte_is_invalid f e) := by
  unfold pte_is_invalid
  repeat (apply StateEq.orM; exact StateEq.pure _)
  refine StateEq.orM ?_ (stateEq_ext_pte_is_invalid f e)
  cases e with
  | none => exact StateEq.pure _
  | some _ =>
    exact StateEq.orM
      (StateEq.andM (StateEq.pure _) (StateEq.bind (stateEq_currentlyEnabled .Ext_Svnapot) fun _ => StateEq.pure _))
      (StateEq.bind
        (StateEq.andM (StateEq.pure _) (StateEq.bind (stateEq_currentlyEnabled .Ext_Svpbmt) fun _ => StateEq.pure _))
        fun _ => StateEq.pure _)

theorem stateEq_pte_rwxu_permission_ok (ac : AccessType ext_access_type) (priv : Privilege)
    (mxr do_sum : Bool) (pte : BitVec 8) :
    StateEq (pte_rwxu_permission_ok ac priv mxr do_sum pte) := by
  unfold pte_rwxu_permission_ok
  cases ac with
  | Cache ct =>
    cases ct <;> cases priv <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  | _ =>
    cases priv <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _

theorem stateEq_pte_permission_ok (ac : AccessType ext_access_type) (priv : Privilege)
    (mxr do_sum : Bool) (pte : BitVec 8) (ext : Option (BitVec 10)) (ep : ext_ptw) :
    StateEq (pte_permission_ok ac priv mxr do_sum pte ext ep) := by
  unfold pte_permission_ok; simp only [pure_bind, bind_assoc]
  refine StateEq.bind (stateEq_pte_rwxu_permission_ok ac priv mxr do_sum pte) fun _ =>
    StateEq.bind ?_ fun _ =>
    StateEq.bind ?_ fun _ => StateEq.pure _
  · cases priv with
    | Machine => exact StateEq.internal_error _ _ _
    | User => exact StateEq.pure _
    | Supervisor => cases ac <;> exact StateEq.pure _
  · cases ext with
    | none => exact StateEq.pure _
    | some _ =>
      refine StateEq.bind (StateEq.readReg _) fun _ =>
        StateEq.bind (StateEq.ite (StateEq.pure _) ?_) fun _ => StateEq.pure _
      refine StateEq.bind ?_ fun _ => StateEq.pure _
      refine StateEq.ite ?_ (StateEq.pure _)
      split
      · exact StateEq.pure _
      · exact StateEq.pure _
      · refine StateEq.ite ?_ ?_
        · exact StateEq.bind (StateEq.readReg _) fun _ => StateEq.ite (StateEq.pure _) (StateEq.pure _)
        · exact StateEq.bind (StateEq.readReg _) fun _ => StateEq.ite (StateEq.pure _) (StateEq.pure _)

theorem stateEq_pt_walk (sv_width : Nat) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pt_base : BitVec (if (sv_width = 32 : Bool) then 22 else 44)) (level : Nat)
    (global : Bool) (ep : ext_ptw) :
    StateEq (pt_walk sv_width vpn ac priv mxr do_sum pt_base level global ep) := by
  induction level generalizing pt_base global ep with
  | zero =>
    rw [pt_walk.eq_def]
    refine StateEqME.run ?_
    refine StateEqME.bind (StateEqME.lift (StateEq.sail_assert _ _)) fun _ =>
      StateEqME.bind (StateEqME.lift (stateEq_read_pte _ _)) fun r => ?_
    cases r with
    | Err _ => exact StateEqME.pure _
    | Ok pte =>
      refine StateEqME.bind (StateEqME.lift (stateEq_pte_is_invalid _ _)) fun inv => ?_
      cases inv with
      | true => simp only [↓reduceIte]; exact StateEqME.pure _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine StateEqME.ite (StateEqME.pure _) ?_
        refine StateEqME.bind (StateEqME.pure _) fun _ =>
          StateEqME.bind (StateEqME.lift (stateEq_pte_permission_ok ac priv mxr do_sum _ _ ep)) fun ok =>
            StateEqME.ite (StateEqME.pure _) (StateEqME.pure _)
  | succ k ih =>
    rw [pt_walk.eq_def]
    refine StateEqME.run ?_
    refine StateEqME.bind (StateEqME.lift (StateEq.sail_assert _ _)) fun _ =>
      StateEqME.bind (StateEqME.lift (stateEq_read_pte _ _)) fun r => ?_
    cases r with
    | Err _ => exact StateEqME.pure _
    | Ok pte =>
      refine StateEqME.bind (StateEqME.lift (stateEq_pte_is_invalid _ _)) fun inv => ?_
      cases inv with
      | true => simp only [↓reduceIte]; exact StateEqME.pure _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine StateEqME.ite ?_ ?_
        · refine StateEqME.ite ?_ (StateEqME.pure _)
          have hk : ((↑(k + 1) : Int) - 1).toNat = k := by omega
          rw [hk]
          exact StateEqME.lift (ih _ _ _)
        · refine StateEqME.bind
            (StateEqME.ite (StateEqME.ite (StateEqME.throw _) (StateEqME.pure _)) (StateEqME.pure _)) fun _ =>
            StateEqME.bind (StateEqME.lift (stateEq_pte_permission_ok ac priv mxr do_sum _ _ ep)) fun ok =>
              StateEqME.ite (StateEqME.pure _) (StateEqME.pure _)

theorem stateEq_updated_pte_bits {k : Nat} (pte : BitVec k) (ac : AccessType ext_access_type) :
    StateEq (updated_pte_bits pte ac) := by
  unfold updated_pte_bits
  refine StateEq.bind ?_ fun _ => StateEq.ite (StateEq.pure _) (StateEq.pure _)
  cases ac with
  | Cache ct => cases ct <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  | _ => exact StateEq.pure _

theorem stateEq_updated_cheri_pte_bits {k : Nat} (pte : BitVec k)
    (ac : AccessType ext_access_type) :
    StateEq (updated_cheri_pte_bits pte ac) := by
  unfold updated_cheri_pte_bits
  cases ext_bits_of_PTE pte with
  | none => exact StateEq.pure _
  | some _ =>
    refine StateEq.bind
      (StateEq.andM (StateEq.pure _) (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)) fun _ =>
      StateEq.ite (StateEq.bind (StateEq.sail_assert _ _) fun _ => StateEq.pure _) (StateEq.pure _)

private theorem stateEq_architecture_backwards (b : BitVec 2) :
    StateEq (architecture_backwards b) := by
  unfold architecture_backwards
  split <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _

theorem stateEq_translationMode (priv : Privilege) : StateEq (translationMode priv) := by
  unfold translationMode
  refine StateEq.ite (StateEq.pure _) ?_
  refine StateEq.bind (StateEq.readReg _) fun _ =>
    StateEq.bind (stateEq_architecture_backwards _) fun arch =>
    StateEq.bind ?_ fun mbits => ?_
  · cases arch with
    | RV64 => exact StateEq.bind (StateEq.sail_assert _ _) fun _ =>
        StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _
    | RV32 => exact StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _
    | _ => exact StateEq.internal_error _ _ _
  · cases satpMode_of_bits arch mbits with
    | some _ => exact StateEq.pure _
    | none => exact StateEq.internal_error _ _ _

private theorem stateEq_pbmt_enc_backwards (b : BitVec 2) : StateEq (pbmt_enc_backwards b) := by
  unfold pbmt_enc_backwards
  split <;> first | exact StateEq.pure _ | (intro _ _ _ h; sail_step h => _, _, ha; exact absurd (sail_assert_ok_elim ha).1 (by decide))

theorem stateEq_get_pte_pbmt (e : Option (BitVec 10)) : StateEq (get_pte_pbmt e) := by
  unfold get_pte_pbmt
  cases e with
  | none => exact StateEq.pure _
  | some _ => exact StateEq.bind (StateEq.sail_assert _ _) fun _ => stateEq_pbmt_enc_backwards _

theorem stateEq_lookup_TLB (sv_width : Nat) (asid : BitVec 16) (vpn : BitVec (sv_width - 12)) :
    StateEq (lookup_TLB sv_width asid vpn) := by
  unfold lookup_TLB
  refine StateEq.bind (StateEq.readReg _) fun t => ?_
  cases GetElem?.getElem! t (tlb_hash sv_width vpn) with
  | none => exact StateEq.pure _
  | some _ => exact StateEq.ite (StateEq.pure _) (StateEq.pure _)

theorem stateEq_satp_mode_width_forwards (m : SATPMode) :
    StateEq (satp_mode_width_forwards m) := by
  unfold satp_mode_width_forwards
  cases m <;> first | exact StateEq.pure _ | (intro _ _ _ h; sail_step h => _, _, ha; exact absurd (sail_assert_ok_elim ha).1 (by decide))

theorem stateEq_get_satp (sv_width : Nat) : StateEq (get_satp sv_width) := by
  unfold get_satp
  exact StateEq.bind (StateEq.sail_assert _ _) fun _ =>
    StateEq.ite
      (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)
      (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)

theorem stateEq_translationException (a : AccessType ext_access_type) (f : PTW_Error)
    (ep : ext_ptw) : StateEq (translationException a f ep) := by
  unfold translationException
  cases a with
  | Cache ct => cases ct <;> cases f <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  | Read _ | Write _ | ReadWrite _ | InstructionFetch _ =>
    cases f <;> cases ep.cheri_page_fault <;> exact StateEq.pure _

/-! ### 5. Proved `mmio_write` Capability-State Preservation -/

private theorem capState_clint_dispatch (htag : TagRamContract) :
    PreservesCapState (clint_dispatch ()) := by
  unfold clint_dispatch
  refine PreservesCapState.bind (StateEq.readReg Register.mip).toPreservesCapState fun _ =>
    PreservesCapState.bind (StateEq.readReg Register.mtimecmp).toPreservesCapState fun _ =>
    PreservesCapState.bind (StateEq.readReg Register.mtime).toPreservesCapState fun _ =>
    PreservesCapState.bind (PreservesCapState.writeNonCapReg htag Register.mip rfl _) fun _ =>
    PreservesCapState.bind ?_ fun _ => ?_
  · refine PreservesCapState.bind
      (StateEq.andM (stateEq_currentlyEnabled .Ext_Sstc)
        (StateEq.bind (StateEq.readReg Register.menvcfg) fun _ => StateEq.pure _)).toPreservesCapState fun b => ?_
    cases b with
    | false => exact PreservesCapState.pure ()
    | true =>
      exact PreservesCapState.bind (StateEq.readReg Register.mip).toPreservesCapState fun _ =>
        PreservesCapState.bind (StateEq.readReg Register.stimecmp).toPreservesCapState fun _ =>
        PreservesCapState.bind (StateEq.readReg Register.mtime).toPreservesCapState fun _ =>
        PreservesCapState.writeNonCapReg htag Register.mip rfl _
  · refine PreservesCapState.ite ?_ (PreservesCapState.pure ())
    exact PreservesCapState.bind (StateEq.readReg Register.mtime).toPreservesCapState fun _ =>
      PreservesCapState.bind (StateEq.readReg Register.mip).toPreservesCapState fun _ =>
      PreservesCapState.bind
        (StateEq.bind (stateEq_currentlyEnabled .Ext_Sstc) fun b =>
          StateEq.ite (StateEq.bind (StateEq.readReg Register.mip) fun _ => StateEq.pure _) (StateEq.pure _)).toPreservesCapState
        fun _ => PreservesCapState.pure ()

private theorem capState_clint_store (htag : TagRamContract) (paddr : physaddr)
    (width : Nat) (data : BitVec (8 * width)) :
    PreservesCapState (clint_store paddr width data) := by
  cases paddr; unfold clint_store; simp only [pure_bind]
  refine PreservesCapState.bind (StateEq.readReg Register.plat_clint_base).toPreservesCapState fun _ => ?_
  repeat
    first
    | exact PreservesCapState.pure _
    | (apply PreservesCapState.ite)
    | (apply PreservesCapState.bind;
       first
       | exact (StateEq.readReg _).toPreservesCapState
       | exact PreservesCapState.writeNonCapReg htag _ rfl _
       | exact capState_clint_dispatch htag;
       intro _)

private theorem capState_reset_htif (htag : TagRamContract) :
    PreservesCapState (reset_htif ()) := by
  unfold reset_htif
  exact PreservesCapState.bind (PreservesCapState.writeNonCapReg htag Register.htif_cmd_write rfl _) fun _ =>
    PreservesCapState.bind (PreservesCapState.writeNonCapReg htag Register.htif_payload_writes rfl _) fun _ =>
      PreservesCapState.writeNonCapReg htag Register.htif_tohost rfl _

private theorem capState_htif_store (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) :
    PreservesCapState (htif_store paddr width data) := by
  cases paddr; unfold htif_store; dsimp only
  refine PreservesCapState.bind ?_ fun _ => PreservesCapState.bind ?_ fun _ => PreservesCapState.pure _
  · repeat
      first
      | exact PreservesCapState.pure _
      | exact PreservesCapState.writeNonCapReg htag _ rfl _
      | (apply PreservesCapState.ite)
      | (apply PreservesCapState.bind;
         first
         | exact (StateEq.readReg _).toPreservesCapState
         | exact PreservesCapState.writeNonCapReg htag _ rfl _
         | (apply PreservesCapState.bind; exact (StateEq.readReg _).toPreservesCapState; intro _
            apply PreservesCapState.ite
            · apply PreservesCapState.bind; exact (StateEq.readReg _).toPreservesCapState; intro _
              exact PreservesCapState.writeNonCapReg htag _ rfl _
            · exact PreservesCapState.writeNonCapReg htag _ rfl _);
         intro _)
  · refine PreservesCapState.bind (StateEq.readReg Register.htif_cmd_write).toPreservesCapState fun _ =>
      PreservesCapState.bind
        (StateEq.orM
          (StateEq.andM (StateEq.pure _) (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _))
          (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)).toPreservesCapState fun fire => ?_
    cases fire with
    | false => exact PreservesCapState.pure ()
    | true =>
      simp only [pure_bind]
      refine PreservesCapState.bind (StateEq.readReg Register.htif_tohost).toPreservesCapState fun _ => ?_
      split
      · refine PreservesCapState.ite ?_ (PreservesCapState.pure ())
        exact PreservesCapState.bind (PreservesCapState.writeNonCapReg htag Register.htif_done rfl _) fun _ =>
          PreservesCapState.writeNonCapReg htag Register.htif_exit_code rfl _
      · refine PreservesCapState.bind ?_ fun _ => capState_reset_htif htag
        split
        · exact PreservesCapState.pure ()
        · exact hplat.plat_term_write_capState _
        · exact PreservesCapState.pure ()
      · exact PreservesCapState.pure ()

/-- **`mmio_write` Preserves All Capability Registers, Byte RAM, & Tag RAM**
    (proved directly against `clint_store` and `htif_store`, assuming only
    `PlatformExterns.plat_term_write_capState`). -/
theorem capState_mmio_write (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (width : Nat) (data : BitVec (8 * width)) :
    PreservesCapState (mmio_write paddr width data) := by
  unfold mmio_write
  refine PreservesCapState.bind (stateEq_within_clint paddr width).toPreservesCapState fun inC => ?_
  cases inC with
  | true => simp only [↓reduceIte]; exact capState_clint_store htag paddr width data
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact PreservesCapState.ite (capState_htif_store htag hplat paddr width data) (PreservesCapState.pure _)

end CheriProofs
