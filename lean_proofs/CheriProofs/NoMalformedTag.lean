/-
  CheriProofs.NoMalformedTag
  ==========================
  Closed-loop proof of the RISC-V CHERI (RVY64D) architectural invariant:

    "It is impossible to observe a tagged capability with malformed permissions,
     malformed bounds, or non-zero reserved bits (`reserved_0 ≠ 0#15` or
     `reserved_1 ≠ 0#7`) in ANY register or ANY RAM slot, unless there was a
     fault in the memory subsystem."

  Unlike the register-only well-formedness theorem in `MainTheorems.lean` (which
  assumes `mem_read_cap_wf`), this module **closes the memory loop**:
  1. Models concrete byte RAM (`ConcurrencyInterfaceV1.PreSail.readBytes` /
     `writeBytes`) paired with a minimal fault-free hardware contract
     (`TagRamContract`) on the abstract tag-RAM primitives
     (`read_tag_bool` / `write_tag_bool`).
  2. Proves the combined register + RAM invariant
     `FullWellFormed s := StateWellFormed s ∧ RamCapsWellFormed s`
     is preserved by:
     - `read_ram` & `mem_read_cap` (discharging `mem_read_cap_wf`!),
     - arbitrary non-capability RAM data writes `write_ram ... false` (clearing
       every overlapping 16-byte tag slot),
     - tagged capability RAM writes `write_ram ... true` and `mem_write_cap`,
     - all 45 unprivileged CHERI instructions (including all 9 capability memory
       instructions via `UnprivMemInv` / `cheri_unpriv_step_inv`),
     - `AUIPC_capmode`, `wX_bits`, `force_pc`,
     - all 10 YLEN CSR writes (`write_ylen_csr`, `write_ylen_csr_with_xlen`), and
     - trap / NMI / xRET transitions (`prepare_trap_vector`, `handle_trap_extension`,
       `handle_nmi_extension`, `prepare_xret_target`).
  3. States both the forward theorem
     `cheri_no_tagged_malformed_or_reserved_without_mem_fault` and its
     contrapositive `cheri_malformed_or_reserved_tag_implies_mem_fault`.
-/

import CheriProofs.MainTheorems
import CheriProofs.TrapAndXret
import CheriProofs.MemAndFetchSafety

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

/-! ### 2. Fault-Free Hardware Tag-RAM Contract & Closed-Loop Invariant -/

/-- Minimal fault-free hardware contract for the abstract tag RAM
    (`read_tag_bool` / `write_tag_bool` in `RiscvExtras.lean`):
    1. Reading a tag never mutates state (`read_stateEq`).
    2. Writing a tag leaves registers and byte RAM unchanged (`write_regs_mem`).
    3. Reading back the tag just written returns that tag (`write_read_same`).
    4. Writing tag slot `ta` does not alter any other tag slot `ta' ≠ ta` (`write_read_other`).
    5. Tag reads are independent of registers and byte RAM (`read_indep_regs_mem`). -/
structure TagRamContract : Prop where
  read_stateEq : ∀ ta, StateEq (read_tag_bool ta)
  write_regs_mem : ∀ ta t s u s', (write_tag_bool ta t).run s = .ok u s' →
    s'.regs = s.regs ∧ s'.mem = s.mem
  write_read_same : ∀ ta t s u s', (write_tag_bool ta t).run s = .ok u s' →
    (read_tag_bool ta).run s' = .ok t s'
  write_read_other : ∀ ta ta' t s u s', ta' ≠ ta →
    (write_tag_bool ta t).run s = .ok u s' →
    ∀ b, (read_tag_bool ta').run s' = .ok b s' → (read_tag_bool ta').run s = .ok b s
  read_indep_regs_mem : ∀ ta s regs mem b,
    (read_tag_bool ta).run { s with regs := regs, mem := mem } =
      .ok b { s with regs := regs, mem := mem } →
    (read_tag_bool ta).run s = .ok b s

/-- Every 16-byte naturally aligned RAM slot whose hardware tag bit is `true`
    decodes via `bitsToCap true` to a well-formed capability (zero `reserved_0`,
    zero `reserved_1`, non-malformed permissions, non-malformed bounds). -/
def RamCapsWellFormed (s : State) : Prop :=
  ∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
    Sail.BitVec.extractLsb addr 3 0 = 0#4 →
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s →
    (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s →
    capWellFormed (bitsToCap true v)

/-- Closed-loop full-machine invariant: every capability register AND every tagged
    16-byte capability slot in RAM is well-formed. -/
def FullWellFormed (s : State) : Prop :=
  StateWellFormed s ∧ RamCapsWellFormed s

theorem ramCapsWellFormed_of_regs_update (htag : TagRamContract) (s : State) (regs : _)
    (hram : RamCapsWellFormed s) :
    RamCapsWellFormed { s with regs := regs } := by
  intro addr v o halign hrt hrb
  have hrt' : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s :=
    htag.read_indep_regs_mem _ s regs s.mem true hrt
  have hrb' : (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s :=
    (readBytes_congr 16 addr.toNat { s with regs := regs } s (fun _ _ => rfl) (v, o)).mp hrb
  exact hram addr v o halign hrt' hrb'

theorem fullWellFormed_writeReg (htag : TagRamContract) (r : Register) (v : RegisterType r)
    (hv : RegValWellFormed r v) :
    PreservesInv FullWellFormed (LeanRV64D.writeReg r v) := by
  intro s u s' ⟨hwf, hram⟩ hrun
  have hs' := writeReg_ok_elim hrun
  refine ⟨⟨(PreservesWF.writeReg r v hv s u s' hwf hrun).1, ?_⟩, trivial⟩
  rw [hs']
  exact ramCapsWellFormed_of_regs_update htag s _ hram

/-! ### 3. Closed-Loop RAM Read/Write Proofs (`read_ram`, `write_ram`, `mem_read_cap`, `mem_write_cap`) -/

/-- Under a fault-free tag RAM, reading a 16-byte capability from RAM via `read_ram`
    leaves state unchanged and ALWAYS returns a well-formed `bitsToCap tag v`. -/
theorem read_ram_cap_wf (htag : TagRamContract) (rk : read_kind) (paddr : physaddr) :
    PreservesInv FullWellFormed (read_ram rk paddr 16 true)
      (fun res => capWellFormed (bitsToCap res.2 res.1)) := by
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
  | false => exact capWellFormed_of_tag_false rfl
  | true =>
    obtain ⟨_, halign, hrt, _⟩ := ReadRAM_Meta_true_iff addr 16 s s hm
    exact hfull.2 addr val ob halign hrt hrb

private theorem writeTagRange_false_spec (htag : TagRamContract) (base : BitVec 60)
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
      have hrt0 := htag.write_read_other _ ta false s0 u sm hne_st hwm true hrtm
      refine ⟨hrt0, fun j hj1 hj2 => ?_⟩
      by_cases hjeq : j = st
      · subst hjeq; exact hne_st
      · exact hne_tail j (by omega) hj2
  exact go (stop - start + 1).toNat start s s' rfl hrun

private theorem aligned_toNat_mod16 (a : BitVec 64) (h : Sail.BitVec.extractLsb a 3 0 = 0#4) :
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
    have hle_nat : jNat ≤ (((waddr.toNat + width - 1) % 2 ^ 64) / 16 + (2 ^ 60 - waddr.toNat / 16)) % 2 ^ 60 := by
      by_cases hwrap : waddr.toNat + width - 1 < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hwrap]
        have h1 : waddr.toNat / 16 ≤ (waddr.toNat + width - 1) / 16 := by omega
        have h2 : a.toNat / 16 ≤ (waddr.toNat + width - 1) / 16 := by omega
        have h3 : (waddr.toNat + width - 1) / 16 < 2 ^ 60 := by omega
        omega
      · have hmod : (waddr.toNat + width - 1) % 2 ^ 64 = waddr.toNat + width - 1 - 2 ^ 64 := by omega
        rw [hmod]
        have hlt_wrap : (waddr.toNat + width - 1 - 2 ^ 64) / 16 < waddr.toNat / 16 := by omega
        omega
    exact Int.ofNat_le.mpr hle_nat
  · apply BitVec.eq_of_toNat_eq
    change (addr_to_tag_addr a).toNat = (addr_to_tag_addr waddr + BitVec.ofInt 60 (jNat : Int)).toNat
    have hj_ofInt : (BitVec.ofInt 60 (jNat : Int)).toNat = jNat % 2 ^ 60 := by simp
    have hj_lt : jNat < 2 ^ 60 := by dsimp only [jNat]; omega
    rw [BitVec.toNat_add, hj_ofInt, Nat.mod_eq_of_lt hj_lt, ha_slot, ht0]
    change a.toNat / 16 = (waddr.toNat / 16 + jNat) % 2 ^ 60
    have hsum_lt : waddr.toNat / 16 + jNat < 2 ^ 60 := by dsimp only [jNat]; omega
    rw [Nat.mod_eq_of_lt hsum_lt]
    dsimp only [jNat]; omega

/-- **Arbitrary Non-Capability RAM Data Writes Preserve `FullWellFormed`**:
    Any RAM write with `meta' = false` (`0 < width ≤ 2^64 - 16`) clears every
    overlapping 16-byte tag slot via `__WriteRAM_Meta`, so no tagged RAM slot
    can ever have its payload corrupted. -/
theorem write_ram_tag_false_preserves_fullWF (htag : TagRamContract) (wk : write_kind)
    (paddr : physaddr) (width : Nat) (hw_pos : 0 < width) (hw_bound : width ≤ 2 ^ 64 - 16)
    (data : BitVec (8 * width)) :
    PreservesInv FullWellFormed (write_ram wk paddr width data false) := by
  cases paddr with | Physaddr waddr =>
  intro s res s' ⟨hwf, hram⟩ hrun
  unfold write_ram at hrun
  dsimp only at hrun
  sail_step hrun => smw_res, s1, hsmw
  obtain ⟨mem', hwb, hkeep, _⟩ := writeBytes_spec waddr.toNat data s
  unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write at hsmw
  dsimp only at hsmw
  rw [esm_bind_ok hwb] at hsmw
  obtain ⟨hsmw_val, hs1⟩ := pure_ok_iff.mp hsmw
  rw [← hsmw_val, ← hs1] at hrun
  sail_step hrun => u, sm, hmeta
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']
  rw [WriteRAM_Meta_tag_false_eval] at hmeta
  obtain ⟨hregs, hmem_eq, htags⟩ := writeTagRange_false_spec htag _ _ _ _ sm hmeta
  refine ⟨⟨regOnly_stateWellFormed s sm hregs.symm hwf, ?_⟩, trivial⟩
  intro a v o halign hrt_sm hrb_sm
  obtain ⟨hrt_mid, hne_range⟩ := htags _ hrt_sm
  have hrt_s : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr a))).run s = .ok true s :=
    htag.read_indep_regs_mem _ s s.regs mem' true hrt_mid
  have hdisj : ∀ i < 16, a.toNat + i < waddr.toNat ∨ waddr.toNat + width ≤ a.toNat + i := by
    intro i hi
    apply Classical.byContradiction
    intro hnot
    have hoverlap : ∃ k, a.toNat ≤ k ∧ k < a.toNat + 16 ∧ waddr.toNat ≤ k ∧ k < waddr.toNat + width :=
      ⟨a.toNat + i, by omega, by omega, by omega, by omega⟩
    obtain ⟨j, hj0, hj1, hjeq⟩ :=
      overlapping_aligned_slot_in_tag_range waddr a width hw_pos hw_bound halign hoverlap
    exact hne_range j hj0 hj1 (by rw [hjeq])
  have hmem_agree : ∀ i < 16, sm.mem[a.toNat + i]? = s.mem[a.toNat + i]? := by
    intro i hi
    rw [hmem_eq]
    exact hkeep (a.toNat + i) (hdisj i hi)
  have hrb_s : (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s :=
    (readBytes_congr 16 a.toNat sm s hmem_agree (v, o)).mp hrb_sm
  exact hram a v o halign hrt_s hrb_s

private theorem aligned_distinct_tag_ne (a b : BitVec 64)
    (ha : Sail.BitVec.extractLsb a 3 0 = 0#4)
    (hb : Sail.BitVec.extractLsb b 3 0 = 0#4)
    (hne : a ≠ b) :
    zero_extend (m := 64) (addr_to_tag_addr a) ≠ zero_extend (m := 64) (addr_to_tag_addr b) := by
  have ha0 : BitVec.extractLsb' 0 4 a = 0#4 := ha
  have hb0 : BitVec.extractLsb' 0 4 b = 0#4 := hb
  change BitVec.setWidth 64 (BitVec.extractLsb' 4 60 a) ≠
         BitVec.setWidth 64 (BitVec.extractLsb' 4 60 b)
  bv_decide

/-- **Well-Formed Capability RAM Write (`write_ram ... 16 data true`) Preserves `FullWellFormed`**:
    Writing 16 bytes `data` with `meta' = true` either fails the alignment assertion
    (if `addr[3:0] ≠ 0#4`), or atomically updates the single aligned slot with `data`
    and its tag bit (`is_taggable`), leaving every other aligned slot untouched. -/
theorem write_ram_cap_preserves_fullWF (htag : TagRamContract) (wk : write_kind)
    (paddr : physaddr) (data : BitVec 128)
    (hdata_wf : capWellFormed (bitsToCap true data)) :
    PreservesInv FullWellFormed (write_ram wk paddr 16 data true) := by
  cases paddr with | Physaddr waddr =>
  intro s res s' ⟨hwf, hram⟩ hrun
  unfold write_ram at hrun
  dsimp only at hrun
  sail_step hrun => smw_res, s1, hsmw
  obtain ⟨mem', hwb, hkeep, hwritten⟩ := writeBytes_spec (n := 16) waddr.toNat data s
  unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write at hsmw
  dsimp only at hsmw
  rw [esm_bind_ok hwb] at hsmw
  obtain ⟨hsmw_val, hs1⟩ := pure_ok_iff.mp hsmw
  rw [← hsmw_val, ← hs1] at hrun
  sail_step hrun => u, sm, hmeta
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  rw [← hs']
  by_cases halign_w : Sail.BitVec.extractLsb waddr 3 0 = 0#4
  · rw [WriteRAM_Meta_tag_true_aligned_eval waddr _ halign_w] at hmeta
    sail_step hmeta => tgb, sm1, htgb
    have hsm1 := stateEq_is_taggable (Physaddr waddr) 16 _ tgb sm1 htgb
    rw [hsm1] at hmeta
    obtain ⟨hregs, hmem_eq⟩ := htag.write_regs_mem _ tgb _ () sm hmeta
    refine ⟨⟨regOnly_stateWellFormed s sm hregs.symm hwf, ?_⟩, trivial⟩
    intro a v o halign_a hrt_sm hrb_sm
    by_cases heq : a = waddr
    · subst heq
      have hrb_exact : (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run sm = .ok (data, none) sm :=
        readBytes_of_mem_bytes (by omega) a.toNat data sm fun i => by
          rw [hmem_eq]; exact hwritten i
      rw [hrb_exact] at hrb_sm
      cases hrb_sm
      exact hdata_wf
    · have hne_tag := aligned_distinct_tag_ne a waddr halign_a halign_w heq
      have hrt_mid := htag.write_read_other _ _ tgb _ () sm hne_tag hmeta true hrt_sm
      have hrt_s : (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr a))).run s = .ok true s :=
        htag.read_indep_regs_mem _ s s.regs mem' true hrt_mid
      have ha_mod := aligned_toNat_mod16 a halign_a
      have hw_mod := aligned_toNat_mod16 waddr halign_w
      have hne_nat : a.toNat ≠ waddr.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hmem_agree : ∀ i < 16, sm.mem[a.toNat + i]? = s.mem[a.toNat + i]? := by
        intro i hi
        rw [hmem_eq]
        exact hkeep (a.toNat + i) (by omega)
      have hrb_s : (PreSail.readBytes 16 a.toNat : SailM (BitVec 128 × Option Bool)).run s = .ok (v, o) s :=
        (readBytes_congr 16 a.toNat sm s hmem_agree (v, o)).mp hrb_sm
      exact hram a v o halign_a hrt_s hrb_s
  · exfalso
    exact WriteRAM_Meta_tag_true_fails_unaligned waddr 16 _ sm (Or.inr halign_w) hmeta

/-! ### 4. Closed-Loop `mem_read_cap` & `mem_write_cap` (Discharging `mem_read_cap_wf`) -/

/-- Minimal non-RAM subsystem obligations for `FullWellFormed`:
    MMU page-table walks (`translateAddr`), MMIO devices (`mmio_read` / `mmio_write`,
    `within_clint`), PMP checks (`pmpCheck`), and LR/SC reservation state
    (`load_reservation` / `cancel_reservation`) preserve `FullWellFormed`.
    RAM reads (`read_ram` / `mem_read_cap`) and RAM writes (`write_ram` /
    `mem_write_cap`) are NOT assumed — they are proved directly against concrete
    byte RAM + `TagRamContract`. -/
structure MemSubsysFullWF : Prop where
  translateAddr_wf : ∀ vaddr typ, PreservesInv FullWellFormed (translateAddr vaddr typ)
  mmio_read_wf : ∀ typ paddr width, PreservesInv FullWellFormed (mmio_read typ paddr width)
  mmio_write_wf : ∀ paddr width data, PreservesInv FullWellFormed (mmio_write paddr width data)
  pmpCheck_stateEq : ∀ paddr width typ priv, StateEq (pmpCheck paddr width typ priv)
  within_clint_stateEq : ∀ paddr width, StateEq (within_clint paddr width)
  load_reservation_wf : ∀ addr, PreservesInv FullWellFormed (load_reservation addr)
  cancel_reservation_wf : PreservesInv FullWellFormed (cancel_reservation ())

private theorem cap_eq_of_beq {c1 c2 : Capability} (h : (c1 == c2) = true) : c1 = c2 := by
  cases c1 with | mk t1 sd1 ap1 g1 s1 ie1 e1 b1 top1 r01 r11 a1 =>
  cases c2 with | mk t2 sd2 ap2 g2 s2 ie2 e2 b2 top2 r02 r12 a2 =>
  cases t1 <;> cases t2 <;> simp_all [BEq.beq, instBEqCapability.beq]

private theorem stateEq_effectivePrivilege (t : AccessType ext_access_type) (m : BitVec 64)
    (priv : Privilege) : StateEq (effectivePrivilege t m priv) := by
  unfold effectivePrivilege
  split
  · unfold privLevel_of_bits privLevel_bits_backwards
    split <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _
  · exact StateEq.pure _

private theorem stateEq_pmaCheck (pbmt : PBMT) (paddr : physaddr) (width : Nat)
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

private theorem stateEq_phys_access_check (hsub : MemSubsysFullWF)
    (typ : AccessType ext_access_type) (priv : Privilege) (pbmt : PBMT)
    (paddr : physaddr) (width : Nat) (res_or_con : Bool) :
    StateEq (phys_access_check typ priv pbmt paddr width res_or_con) := by
  unfold phys_access_check
  refine StateEq.bind (StateEq.ite (StateEq.pure _) (hsub.pmpCheck_stateEq paddr width typ priv)) fun pmpErr =>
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

private theorem stateEq_within_mmio_readable (hsub : MemSubsysFullWF) (paddr : physaddr) (width : Nat) :
    StateEq (within_mmio_readable paddr width) := by
  unfold within_mmio_readable
  exact StateEq.ite (StateEq.pure _)
    (StateEq.bind (hsub.within_clint_stateEq paddr width) fun _ => StateEq.pure _)

private theorem stateEq_within_mmio_writable (hsub : MemSubsysFullWF) (paddr : physaddr) (width : Nat) :
    StateEq (within_mmio_writable paddr width) := by
  unfold within_mmio_writable
  exact StateEq.ite (StateEq.pure _)
    (StateEq.bind (hsub.within_clint_stateEq paddr width) fun _ => StateEq.pure _)

private theorem stateEq_write_kind_of_flags (aq rl con : Bool) :
    StateEq (write_kind_of_flags aq rl con) := by
  unfold write_kind_of_flags
  cases aq <;> cases rl <;> cases con <;>
    first | exact StateEq.pure _ | (intro _ _ _ h; cases h)

private theorem phys_mem_read_cap_fullWF (htag : TagRamContract)
    (typ : AccessType ext_access_type) (paddr : physaddr) (aq rl res : Bool) :
    PreservesInv FullWellFormed (phys_mem_read typ paddr 16 aq rl res true)
      (fun r => match r with | .Ok (v, tag) => capWellFormed (bitsToCap tag v) | .Err _ => True) := by
  intro s r s' hfull hrun
  unfold phys_mem_read at hrun
  cases hrk : read_kind_of_flags aq rl res with
  | none =>
    simp only [hrk, pure_bind] at hrun
    by_cases hrvfi : (get_config_rvfi () && out_of_rvfi_dii_range paddr 16) = true
    · simp only [hrvfi, ↓reduceIte] at hrun
      cases typ with
      | Read rt => cases rt <;> (obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun; rw [← hr, ← hs']; exact ⟨hfull, trivial⟩)
      | _ => obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun; rw [← hr, ← hs']; exact ⟨hfull, trivial⟩
    · simp only [hrvfi, Bool.false_eq_true, ↓reduceIte] at hrun
      cases typ with
      | Read rt => cases rt <;> (obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun; rw [← hr, ← hs']; exact ⟨hfull, trivial⟩)
      | _ => obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun; rw [← hr, ← hs']; exact ⟨hfull, trivial⟩
  | some rk =>
    simp only [hrk] at hrun
    sail_step hrun => p, sm, hp
    obtain ⟨hfull_m, hcap_m⟩ := read_ram_cap_wf htag rk paddr s p sm hfull hp
    simp only [pure_bind] at hrun
    by_cases hrvfi : (get_config_rvfi () && out_of_rvfi_dii_range paddr 16) = true
    · simp only [hrvfi, ↓reduceIte] at hrun
      cases typ with
      | Read rt => cases rt <;> (obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun; rw [← hr, ← hs']; exact ⟨hfull_m, trivial⟩)
      | _ => obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun; rw [← hr, ← hs']; exact ⟨hfull_m, trivial⟩
    · simp only [hrvfi, Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨hr, hs'⟩ := pure_ok_iff.mp hrun
      rw [← hr, ← hs']; exact ⟨hfull_m, hcap_m⟩

private theorem checked_mem_read_cap_fullWF (htag : TagRamContract) (hsub : MemSubsysFullWF)
    (typ : AccessType ext_access_type) (ep : Privilege) (pbmt : PBMT)
    (paddr : physaddr) (aq rl res : Bool) :
    PreservesInv FullWellFormed (checked_mem_read typ ep pbmt paddr 16 aq rl res true)
      (fun r => match r with | .Ok (v, tag) => capWellFormed (bitsToCap tag v) | .Err _ => True) := by
  unfold checked_mem_read
  split
  · exact PreservesInv.pure trivial
  · have hbody :
        PreservesInv FullWellFormed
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
          (fun r => match r with | .Ok (v, tag) => capWellFormed (bitsToCap tag v) | .Err _ => True) := by
      refine PreservesInv.bind ((stateEq_phys_access_check hsub typ ep pbmt paddr 16 res).toPreservesInv) fun pac _ => ?_
      cases pac with
      | some _ => exact PreservesInv.pure trivial
      | none =>
        refine PreservesInv.bind ((stateEq_within_mmio_readable hsub paddr 16).toPreservesInv) fun mmio _ => ?_
        cases mmio with
        | true =>
          simp only [↓reduceIte]
          refine PreservesInv.bind (hsub.mmio_read_wf typ paddr 16) fun mr _ =>
            PreservesInv.pure ?_
          cases mr with
          | Err _ => trivial
          | Ok _ => exact capWellFormed_of_tag_false rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ext_check_phys_mem_read typ paddr 16 aq rl res true with
          | Ext_PhysAddr_Error _ => exact PreservesInv.pure trivial
          | Ext_PhysAddr_OK _ => exact phys_mem_read_cap_fullWF htag typ paddr aq rl res
    cases aq <;> cases rl <;> cases res <;>
      first | (intro _ _ _ _ h; cases h) | exact hbody

/-- **Closed-Loop `mem_read_cap` Well-Formedness** (discharging `mem_read_cap_wf`):
    Under `TagRamContract` and `MemSubsysFullWF`, `mem_read_cap` preserves
    `FullWellFormed` AND every `.Ok c` capability it returns satisfies `capWellFormed c`
    (MMIO returns `default_meta = false`, while RAM goes through `read_ram_cap_wf`). -/
theorem mem_read_cap_fullWF (htag : TagRamContract) (hsub : MemSubsysFullWF)
    (typ : AccessType ext_access_type) (paddr : physaddr) (pbmt : PBMT) (aq rl res : Bool) :
    PreservesInv FullWellFormed (mem_read_cap typ paddr pbmt aq rl res)
      (fun r => match r with | .Ok c => capWellFormed c | .Err _ => True) := by
  unfold mem_read_cap
  refine PreservesInv.bind
    (P := fun r => match r with | .Ok (v, tag) => capWellFormed (bitsToCap tag v) | .Err _ => True)
    ?_ fun r hr => ?_
  · unfold mem_read_meta mem_read_priv_meta
    refine PreservesInv.bind (StateEq.readReg Register.mstatus |>.toPreservesInv) fun m _ =>
      PreservesInv.bind (stateEq_cur_privilege.toPreservesInv) fun priv _ =>
      PreservesInv.bind ((stateEq_effectivePrivilege typ m priv).toPreservesInv) fun ep _ =>
      PreservesInv.bind ?_ fun res' hres' => PreservesInv.pure hres'
    split
    · exact PreservesInv.pure trivial
    · cases aq <;> cases rl <;> cases res <;>
        first | (intro _ _ _ _ h; cases h) | exact checked_mem_read_cap_fullWF htag hsub typ ep pbmt paddr _ _ _
  · cases r with
    | Err _ => exact PreservesInv.pure trivial
    | Ok _ => exact PreservesInv.pure hr

private theorem checked_mem_write_cap_fullWF (htag : TagRamContract) (hsub : MemSubsysFullWF)
    (pbmt : PBMT) (paddr : physaddr) {width : Nat} (hw : width = 16) (data : BitVec (8 * width))
    (typ : AccessType ext_access_type) (ep : Privilege) (aq rl con tag : Bool)
    (htag_wf : tag = true → capWellFormed (bitsToCap true (BitVec.cast (by rw [hw]; rfl) data))) :
    PreservesInv FullWellFormed (checked_mem_write pbmt paddr width data typ ep aq rl con tag) := by
  subst hw
  unfold checked_mem_write
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind ((stateEq_phys_access_check hsub typ ep pbmt paddr 16 con).toPreservesInv) fun pac _ => ?_
    cases pac with
    | some _ => exact PreservesInv.pure trivial
    | none =>
      refine PreservesInv.bind ((stateEq_within_mmio_writable hsub paddr 16).toPreservesInv) fun mmio _ => ?_
      cases mmio with
      | true =>
        simp only [↓reduceIte]
        exact hsub.mmio_write_wf paddr 16 data
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine PreservesInv.bind ((stateEq_write_kind_of_flags aq rl con).toPreservesInv) fun wk _ => ?_
        simp only [ext_check_phys_mem_write]
        unfold phys_mem_write
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
          cases tag with
          | false => exact write_ram_tag_false_preserves_fullWF htag wk paddr 16 (by omega) (by omega) data
          | true => exact write_ram_cap_preserves_fullWF htag wk paddr data (htag_wf rfl)

/-- **Closed-Loop `mem_write_cap` Well-Formedness**:
    Writing any well-formed capability `cap` via `mem_write_cap` preserves
    `FullWellFormed` (for `cap.tag = false`, `write_ram_tag_false_preserves_fullWF`
    clears the slot's tag; for `cap.tag = true`, the Sail roundtrip assertion
    guarantees `bitsToCap true cap_bits = cap`, feeding `write_ram_cap_preserves_fullWF`). -/
theorem mem_write_cap_fullWF (htag : TagRamContract) (hsub : MemSubsysFullWF)
    (paddr : physaddr) (pbmt : PBMT) (cap : Capability) (aq rl con : Bool)
    (hcap_wf : capWellFormed cap) :
    PreservesInv FullWellFormed (mem_write_cap paddr pbmt cap aq rl con) := by
  unfold mem_write_cap
  dsimp only
  generalize (capToMetadataBits cap +++ cap.address) = cb
  refine PreservesInv.bind (PreservesInv.assertAny _ _) fun _ hrt => ?_
  have hbits_eq : bitsToCap cap.tag cb = cap := cap_eq_of_beq hrt
  unfold mem_write_value_meta mem_write_value_priv_meta
  refine PreservesInv.bind (StateEq.readReg Register.mstatus |>.toPreservesInv) fun m _ =>
    PreservesInv.bind (stateEq_cur_privilege.toPreservesInv) fun priv _ =>
    PreservesInv.bind ((stateEq_effectivePrivilege _ m priv).toPreservesInv) fun ep _ => ?_
  split
  · exact PreservesInv.pure trivial
  · refine PreservesInv.bind (P := fun _ => True) ?_ fun _ _ => PreservesInv.pure trivial
    exact checked_mem_write_cap_fullWF htag hsub pbmt paddr rfl cb
      _ ep aq rl con cap.tag fun ht => by
        have hcast : BitVec.cast (by rfl) cb = cb := rfl
        rw [hcast]
        rw [ht] at hbits_eq
        exact hbits_eq ▸ hcap_wf

/-! ### 5. Instantiating `UnprivCapInv`, `UnprivMemInv`, & `AllCapInv` for `FullWellFormed` -/

def UnprivCapInv.fullWF (htag : TagRamContract) : UnprivCapInv where
  inv := FullWellFormed
  cap := capWellFormed
  pcc_cap := capWellFormed
  pcc_to_cap h := h
  untagged _ h _ := capWellFormed_of_tag_false h
  downwardOf _ _ hc2 h := h.1 hc2
  downward_pair _ _ _ _ _ hwf _ _ := hwf
  downward_pcc _ _ hpcc hwf _ _ := hwf hpcc
  rX_full r := fun s c s' hfull hrun => by
    have ⟨_, hwf_c⟩ := UnprivCapInv.wf.rX_full r s c s' hfull.1 hrun
    rw [stateEq_rX_full r s c s' hrun]
    exact ⟨hfull, hwf_c⟩
  wX_full r {v} hv := by
    cases r; unfold LeanRV64D.Functions.wX_full; dsimp only; split
    · exact PreservesInv.pure trivial
    all_goals exact (by apply fullWellFormed_writeReg htag; exact hv)
  readPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.1 Register.PCC c hget⟩
  readNextPCC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.1 Register.nextPCC c hget⟩
  readDDC := fun s c s' hfull hrun => by
    obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun
    exact ⟨hfull, hfull.1 Register.ddc c hget⟩
  writePC pc := fullWellFormed_writeReg htag Register.PC pc trivial
  writeNextPC pc := fullWellFormed_writeReg htag Register.nextPC pc trivial
  writePCC {c} hc _ := fullWellFormed_writeReg htag Register.PCC c hc
  writeNextPCC {c} hc := fullWellFormed_writeReg htag Register.nextPCC c hc

theorem UnprivMemInv.fullWF (htag : TagRamContract) (hsub : MemSubsysFullWF) :
    UnprivMemInv (UnprivCapInv.fullWF htag) where
  translateAddr_inv := hsub.translateAddr_wf
  mem_write_cap_inv addr pbmt cap aq rl con hc :=
    mem_write_cap_fullWF htag hsub addr pbmt cap aq rl con hc
  mem_read_cap_inv := mem_read_cap_fullWF htag hsub
  load_reservation_inv := hsub.load_reservation_wf
  cancel_reservation_inv := hsub.cancel_reservation_wf

def AllCapInv.fullWF (htag : TagRamContract) : AllCapInv where
  inv := FullWellFormed
  cap := capWellFormed
  untagged _ := capWellFormed_of_tag_false
  readY r := by
    cases r
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.mtvec_y c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.stvec_y c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.mepc_y c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.sepc_y c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.mscratch_y c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.sscratch_y c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.ddc c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.mtidc c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.stidc c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.utidc c hget⟩
    · exact fun s c s' hfull hrun => by obtain ⟨hget, rfl⟩ := readReg_ok_elim hrun; exact ⟨hfull, hfull.1 Register.nextPCC c hget⟩
  writeY r v hv := by
    cases r
    · exact fullWellFormed_writeReg htag Register.mtvec_y v hv
    · exact fullWellFormed_writeReg htag Register.stvec_y v hv
    · exact fullWellFormed_writeReg htag Register.mepc_y v hv
    · exact fullWellFormed_writeReg htag Register.sepc_y v hv
    · exact fullWellFormed_writeReg htag Register.mscratch_y v hv
    · exact fullWellFormed_writeReg htag Register.sscratch_y v hv
    · exact fullWellFormed_writeReg htag Register.ddc v hv
    · exact fullWellFormed_writeReg htag Register.mtidc v hv
    · exact fullWellFormed_writeReg htag Register.stidc v hv
    · exact fullWellFormed_writeReg htag Register.utidc v hv
    · exact fullWellFormed_writeReg htag Register.nextPCC v hv
  downward _ _ _ hw _ := hw

/-! ### 6. Full-System Operation Set & Closed-Loop Main Theorems -/

/-- Architectural capability-touching and RAM-touching operations covered by
    the closed-loop `FullWellFormed` theorem:
    - All 46 unprivileged CHERI instructions (including `AUIPC_capmode`, all 9
      capability memory ops, and `tick_pc`),
    - `wX_bits` (all integer ALU/load writes) and `force_pc`,
    - All 10 YLEN CSR writes (`write_ylen_csr`, `write_ylen_csr_with_xlen`),
    - Trap, NMI, and xRET transitions (`prepare_trap_vector`, `handle_trap_extension`,
      `handle_nmi_extension`, `prepare_xret_target`),
    - Arbitrary non-capability RAM data writes (`write_ram ... false`, any width
      `0 < width ≤ 2^64 - 16`, clearing overlapping tags), and
    - Well-formed capability RAM writes (`write_ram ... 16 data true`). -/
inductive CheriSystemOp where
  | unpriv (op : CheriUnprivOp)
  | auipc_capmode (imm : BitVec 20) (rd : regidx)
  | write_x_bits (rd : regidx) (v : BitVec 64)
  | force_pc (addr : BitVec 64)
  | write_ylen_csr (csr : BitVec 12) (value : Capability)
  | write_ylen_csr_xlen (csr : BitVec 12) (value : BitVec 64)
  | prepare_trap_vector (p : Privilege) (c : BitVec 64)
  | handle_trap_extension (p : Privilege) (pc : BitVec 64)
  | handle_nmi_extension (pc handler_pc : BitVec 64)
  | prepare_xret_target (p : Privilege)
  | ram_data_write (wk : write_kind) (addr : physaddr) (width : Nat)
      (hwidth : 0 < width ∧ width ≤ 2 ^ 64 - 16) (data : BitVec (8 * width))
  | ram_cap_write (wk : write_kind) (addr : physaddr) (data : BitVec 128)
      (hcap : capWellFormed (bitsToCap true data))

noncomputable def execCheriSystemOp : CheriSystemOp → SailM Unit
  | .unpriv op => execCheriUnprivOp op
  | .auipc_capmode imm rd => do let _ ← execute_AUIPC_capmode imm rd; pure ()
  | .write_x_bits rd v => wX_bits rd v
  | .force_pc addr => force_pc addr
  | .write_ylen_csr csr value => do let _ ← write_ylen_csr csr value; pure ()
  | .write_ylen_csr_xlen csr value => do let _ ← write_ylen_csr_with_xlen csr value; pure ()
  | .prepare_trap_vector p c => do let _ ← prepare_trap_vector p c; pure ()
  | .handle_trap_extension p pc => handle_trap_extension p pc
  | .handle_nmi_extension pc handler_pc => handle_nmi_extension pc handler_pc
  | .prepare_xret_target p => do let _ ← prepare_xret_target p; pure ()
  | .ram_data_write wk addr width _ data => do let _ ← write_ram wk addr width data false; pure ()
  | .ram_cap_write wk addr data _ => do let _ ← write_ram wk addr 16 data true; pure ()

noncomputable def execSystemTrace : List CheriSystemOp → SailM Unit
  | [] => pure ()
  | op :: rest => do execCheriSystemOp op; execSystemTrace rest

/-- **Single-Step Closed-Loop Preservation**: Every operation in `CheriSystemOp`
    preserves `FullWellFormed` (both all capability registers and all tagged RAM slots). -/
theorem cheri_system_step_full_wf (htag : TagRamContract) (hsub : MemSubsysFullWF)
    (op : CheriSystemOp) :
    PreservesInv FullWellFormed (execCheriSystemOp op) := by
  have disc : ∀ {α : Type} {m : SailM α},
      PreservesInv FullWellFormed m → PreservesInv FullWellFormed (do let _ ← m; pure ()) :=
    fun h => PreservesInv.bind h fun _ _ => PreservesInv.pure trivial
  cases op with
  | unpriv uop =>
    exact cheri_unpriv_step_inv (UnprivCapInv.fullWF htag)
      ⟨UnprivMemInv.fullWF htag hsub,
       fun _ _ _ _ _ _ _ _ _ _ _ => capWellFormed_clearTagIf_malformed_mid _ _ _,
       fun _ => capWellFormed_unsealCap⟩ uop
  | auipc_capmode imm rd =>
    exact disc (execute_AUIPC_capmode_inv (UnprivCapInv.fullWF htag) imm rd)
  | write_x_bits rd v =>
    exact (UnprivCapInv.fullWF htag).wX_bits rd v
  | force_pc addr =>
    exact (UnprivCapInv.fullWF htag).force_pc addr
  | write_ylen_csr csr value =>
    refine disc (write_ylen_csr_inv (AllCapInv.fullWF htag) csr value fun ht => ?_)
    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
    change capIsMalformed value = false
    unfold capIsMalformed; simp [Functions.not, ht.2.1, ht.2.2.1, ht.2.2.2]
  | write_ylen_csr_xlen csr value =>
    exact disc (write_ylen_csr_with_xlen_inv (AllCapInv.fullWF htag) csr value)
  | prepare_trap_vector p c =>
    exact disc (prepare_trap_vector_inv (AllCapInv.fullWF htag) p c fun _ addr _ hwf =>
      capWellFormed_with_address hwf addr)
  | handle_trap_extension p pc =>
    exact handle_trap_extension_wf_inv (AllCapInv.fullWF htag) (fun _ h => h) p pc
  | handle_nmi_extension pc handler_pc =>
    exact handle_nmi_extension_wf_inv (AllCapInv.fullWF htag) (fun _ h => h) pc handler_pc
  | prepare_xret_target p =>
    exact disc (prepare_xret_target_wf_inv (AllCapInv.fullWF htag) (fun _ => capWellFormed_unsealCap) p)
  | ram_data_write wk addr width hwidth data =>
    exact disc (write_ram_tag_false_preserves_fullWF htag wk addr width hwidth.1 hwidth.2 data)
  | ram_cap_write wk addr data hcap =>
    exact disc (write_ram_cap_preserves_fullWF htag wk addr data hcap)

/-- **Trace Closed-Loop Preservation**: Any finite execution trace of `CheriSystemOp`s
    starting from a well-formed machine state preserves `FullWellFormed`. -/
theorem cheri_system_trace_full_wf (htag : TagRamContract) (hsub : MemSubsysFullWF)
    (trace : List CheriSystemOp) :
    PreservesInv FullWellFormed (execSystemTrace trace) := by
  induction trace with
  | nil => exact PreservesInv.pure trivial
  | cons op rest ih =>
    exact PreservesInv.bind (cheri_system_step_full_wf htag hsub op) fun _ _ => ih

/-- Explicit field-level validity predicate: whenever `c.tag = true`, all reserved
    fields are zero (`reserved_0 = 0#15`, `reserved_1 = 0#7`) and neither permissions
    nor bounds are malformed. -/
def CapFieldsValid (c : Capability) : Prop :=
  c.tag = true →
    c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 ∧
    permsMalformed c = false ∧ boundsMalformed c = false

/-- Predicate stating that a capability is tagged AND violates well-formedness
    (either non-zero `reserved_0`, non-zero `reserved_1`, malformed permissions,
    or malformed bounds). -/
def isTaggedMalformedOrReserved (c : Capability) : Prop :=
  c.tag = true ∧
    (c.reserved_0 ≠ 0#15 ∨ c.reserved_1 ≠ 0#7 ∨
     permsMalformed c = true ∨ boundsMalformed c = true)

private theorem capWellFormed_eq_CapFieldsValid : capWellFormed = CapFieldsValid :=
  funext fun c => propext (capWellFormed_iff c)

private theorem not_isTaggedMalformedOrReserved_of_wf {c : Capability} (hwf : capWellFormed c) :
    ¬ isTaggedMalformedOrReserved c := by
  intro ⟨ht, hbad⟩
  obtain ⟨hr0, hr1, hp, hb⟩ := (capWellFormed_iff c).mp hwf ht
  rcases hbad with h | h | h | h
  · exact h hr0
  · exact h hr1
  · rw [hp] at h; cases h
  · rw [hb] at h; cases h

/-- **Main Closed-Loop Theorem — No Tagged Malformed or Reserved-Bit Capability
    Without a Memory-Subsystem Fault**:
    Assuming a fault-free memory subsystem (`TagRamContract ∧ MemSubsysFullWF`),
    after ANY finite trace of `CheriSystemOp`s starting from a well-formed state
    (`FullWellFormed s0`):
    1. Every capability stored in ANY of the 43 capability registers (`x1`–`x31`,
       `PCC`, `nextPCC`, `ddc`, `mtvec_y`, `stvec_y`, `mepc_y`, `sepc_y`,
       `mscratch_y`, `sscratch_y`, `mtidc`, `stidc`, `utidc`) satisfies
       `CapFieldsValid` (`tag = true → reserved_0 = 0#15 ∧ reserved_1 = 0#7 ∧
       permsMalformed = false ∧ boundsMalformed = false`).
    2. Every 16-byte aligned RAM slot whose tag bit is `true` decodes via
       `bitsToCap true` to a capability with `reserved_0 = 0#15`,
       `reserved_1 = 0#7`, `permsMalformed = false`, and `boundsMalformed = false`. -/
theorem cheri_no_tagged_malformed_or_reserved_without_mem_fault
    (htag : TagRamContract) (hsub : MemSubsysFullWF)
    (trace : List CheriSystemOp) (s0 s' : State)
    (hinit : FullWellFormed s0)
    (hrun : (execSystemTrace trace).run s0 = .ok () s') :
    RegPredInv (RegCapProp CapFieldsValid CapFieldsValid) s' ∧
    (∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
      Sail.BitVec.extractLsb addr 3 0 = 0#4 →
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' →
      (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' →
      let c := bitsToCap true v
      c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 ∧
      permsMalformed c = false ∧ boundsMalformed c = false) := by
  have ⟨hwf_regs, hwf_ram⟩ := (cheri_system_trace_full_wf htag hsub trace s0 () s' hinit hrun).1
  refine ⟨capWellFormed_eq_CapFieldsValid ▸ hwf_regs, fun addr v o halign hrt hrb => ?_⟩
  exact (capWellFormed_iff (bitsToCap true v)).mp (hwf_ram addr v o halign hrt hrb) rfl

/-- **Contrapositive — Observing a Tagged Malformed or Reserved-Bit Capability
    Implies a Memory-Subsystem Fault**:
    Starting from a well-formed initial state (`FullWellFormed s0`), if ANY finite
    execution trace reaches a state `s'` in which ANY architectural capability
    register OR ANY tagged 16-byte RAM slot holds a tagged capability with non-zero
    reserved bits, malformed permissions, or malformed bounds, then the fault-free
    memory-subsystem contract (`TagRamContract ∧ MemSubsysFullWF`) MUST have been
    violated. -/
theorem cheri_malformed_or_reserved_tag_implies_mem_fault
    (trace : List CheriSystemOp) (s0 s' : State)
    (hinit : FullWellFormed s0)
    (hrun : (execSystemTrace trace).run s0 = .ok () s')
    (hobs :
      (¬ RegPredInv (RegCapProp CapFieldsValid CapFieldsValid) s') ∨
      (∃ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
        Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' ∧
        (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' ∧
        isTaggedMalformedOrReserved (bitsToCap true v))) :
    ¬ (TagRamContract ∧ MemSubsysFullWF) := by
  intro ⟨htag, hsub⟩
  have ⟨hreg_ok, hram_ok⟩ :=
    cheri_no_tagged_malformed_or_reserved_without_mem_fault htag hsub trace s0 s' hinit hrun
  rcases hobs with hreg_bad | ⟨addr, v, o, halign, hrt, hrb, hbad⟩
  · exact hreg_bad hreg_ok
  · exact not_isTaggedMalformedOrReserved_of_wf
      ((capWellFormed_iff (bitsToCap true v)).mpr fun _ => hram_ok addr v o halign hrt hrb) hbad

end CheriProofs
