/-
  Tests.TestNoMalformedTag
  ========================
  Regression tests for the closed-loop absence of tagged malformed / reserved-bit
  capabilities without a hardware memory-subsystem fault.

  Main theorems under test:
    - `CheriProofs.cheri_no_tagged_malformed_or_reserved_without_mem_fault`
      (`CheriProofs/NoMalformedTag.lean`)
    - `CheriProofs.cheri_malformed_or_reserved_tag_implies_mem_fault`
      (`CheriProofs/NoMalformedTag.lean`)
    - `CheriProofs.execute_all_well_formed` (`CheriProofs/NoMalformedTag.lean`)

  Includes:
    1. Bug injection (`execute_YHIW_buggy` setting `tag = true` instead of `false`).
    2. Tightness witness (`corrupted_ram_slot_exposes_reserved_bits_tag`) proving
       that a memory-subsystem tag corruption genuinely surfaces non-zero
       `reserved_0` bits through `read_ram` → `bitsToCap`.
    3. Hardware-contract consistency witness (`tagRamContract_consistent`) proving
       `TagRamContract ∧ PlatformExterns` are jointly satisfiable on `State`.

  See also `tests/negative/TestNoMalformedTagBugRejected.lean` for a negative
  compile-failure test rejecting `execute_YHIW_buggy`.
-/

import TestCommon
import CheriProofs.NoMalformedTag

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.NoMalformedTag

/-! ### 1. Bug Injection — `YHIW` Forging a Tagged Malformed Capability -/

/-- **Injected Bug (`YHIW`)**: passes `tag = true` instead of `false` to `bitsToCap`,
    allowing software to forge a tagged capability with arbitrary reserved bits. -/
def execute_YHIW_buggy (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let lo ← rX_bits rs1; let hi ← rX_bits rs2
  wY_bits rd (bitsToCap true (hi +++ lo)); pure RETIRE_SUCCESS

theorem buggy_yhiw_breaks_well_formedness :
    ¬ (∀ (rd rs1 rs2 : regidx), PreservesWellFormed (execute_YHIW_buggy rd rs1 rs2) (fun _ => True)) := by
  intro hspec
  let s0 := singleRegState Register.x2 { null_cap with address := BitVec.allOnes 64 }
  have hwf0 : StateWellFormed s0 := fun r v hget => by
    unfold s0 singleRegState at hget; rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; exact fun ht => by cases ht
    · simp at hget
  let forged := bitsToCap true (BitVec.allOnes 64 +++ 0#64)
  let s1 := { s0 with regs := s0.regs.insert Register.x1 forged }
  have hrun : (execute_YHIW_buggy (regidx.Regidx 1#5) (regidx.Regidx 0#5) (regidx.Regidx 2#5)).run s0 = .ok RETIRE_SUCCESS s1 := by
    unfold execute_YHIW_buggy; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [show (rX_bits (regidx.Regidx 0#5)) s0 = .ok 0#64 s0 from rfl]; dsimp only
    rw [rX_bits_x2_eval (singleRegState_get _ _)]; rfl
  have hwf' := (hspec (regidx.Regidx 1#5) (regidx.Regidx 0#5) (regidx.Regidx 2#5) s0 _ s1 hwf0 hrun).1
  exact absurd (hwf' Register.x1 forged (regs_get_insert_self _ _ _) rfl) (by decide)

/-! ### 2. Tightness Witness — Memory-Subsystem Corruption Exposes Reserved Bits -/

/-- **Tightness of the Memory-Subsystem Fault Hypothesis**:
    If a memory-subsystem fault sets the tag bit to `true` on an aligned 16-byte
    RAM slot whose bytes encode non-zero `reserved_0` bits (`reserved_0 = 1#15`),
    reading that slot through Sail's actual `read_ram` + `bitsToCap` pipeline
    returns a tagged capability satisfying `isTaggedMalformedOrReserved` and
    violating `FullWellFormed`. -/
theorem corrupted_ram_slot_exposes_reserved_bits_tag :
    let v_bad : BitVec 128 := capToMetadataBits { root_cap with reserved_0 := 1#15 } +++ 0#64
    ∀ (s : State) (addr : BitVec 64),
      Sail.BitVec.extractLsb addr 3 0 = 0#4 →
      (∀ i : Fin 16, s.mem[addr.toNat + i.val]? = some (v_bad.extractLsb' (8 * i.val) 8)) →
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s →
      (is_taggable (physaddr.Physaddr addr) 16).run s = .ok true s →
      (read_ram read_kind.Read_plain (physaddr.Physaddr addr) 16 true).run s = .ok (v_bad, true) s ∧
      isTaggedMalformedOrReserved (bitsToCap true v_bad) ∧
      ¬ FullWellFormed s := by
  intro v_bad s addr halign hbytes htag_corrupt htaggable
  have hrb : (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s =
      .ok (v_bad, none) s :=
    readBytes_of_mem_bytes (by omega) addr.toNat v_bad s hbytes
  have hmeta : (__ReadRAM_Meta addr 16).run s = .ok true s := by
    unfold __ReadRAM_Meta
    rw [esm_bind_ok htag_corrupt]
    rw [andM_pure_true, esm_bind_ok htaggable]
    have hca : is_cap_sized_aligned_access addr 16 = true :=
      (is_cap_sized_aligned_access_iff addr 16).mpr ⟨rfl, halign⟩
    simp [hca, EStateM.run_pure]
  have hread : (read_ram read_kind.Read_plain (physaddr.Physaddr addr) 16 true).run s =
      .ok (v_bad, true) s := by
    unfold read_ram
    simp only [↓reduceIte]
    rw [esm_bind_ok hmeta]
    unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read
    simp only [bind_assoc]
    rw [esm_bind_ok hrb]
    rfl
  have hbad : isTaggedMalformedOrReserved (bitsToCap true v_bad) :=
    ⟨rfl, Or.inl (by decide)⟩
  refine ⟨hread, hbad, fun hfull => ?_⟩
  have hwf := hfull.2 addr v_bad none trivial halign htag_corrupt hrb
  have hzero := ((capWellFormed_iff (bitsToCap true v_bad)).mp hwf rfl).1
  exact (by decide : (bitsToCap true v_bad).reserved_0 ≠ 0#15) hzero

/-! ### 3. Hardware-Contract Consistency Witness (`TagRamContract ∧ PlatformExterns`) -/

def TagRamLaws (rd : BitVec 64 → SailM Bool) (wr : BitVec 64 → Bool → SailM Unit) : Prop :=
  (∀ ta, StateEq (rd ta)) ∧
  (∀ ta t s u s', (wr ta t).run s = .ok u s' → s'.regs = s.regs ∧ s'.mem = s.mem) ∧
  (∀ ta t s u s', (wr ta t).run s = .ok u s' → (rd ta).run s' = .ok t s') ∧
  (∀ ta ta' t s u s', ta' ≠ ta → (wr ta t).run s = .ok u s' →
    ∀ b, (rd ta').run s' = .ok b s' ↔ (rd ta').run s = .ok b s) ∧
  (∀ ta s regs mem b,
    (rd ta).run { s with regs := regs, mem := mem } = .ok b { s with regs := regs, mem := mem } ↔
    (rd ta).run s = .ok b s)

def PlatformExternsLaws (rd : BitVec 64 → SailM Bool)
    (lr : BitVec 64 → SailM Unit) (cr : Unit → SailM Unit)
    (ptw : BitVec 8 → SailM Unit) (rng : Unit → SailM (BitVec 16)) : Prop :=
  let pres {α : Type} (m : SailM α) : Prop :=
    ∀ s a s', m.run s = .ok a s' →
      CapRegsEq s s' ∧
      s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
      ModeRegsEq s s' ∧
      CtrlRegsEq s s' ∧
      TlbEq s s' ∧
      s'.mem = s.mem ∧
      ∀ ta b, (rd ta).run s' = .ok b s' ↔ (rd ta).run s = .ok b s
  (∀ addr, pres (lr addr)) ∧ pres (cr ()) ∧ (∀ byte, pres (ptw byte)) ∧ pres (rng ())

private def natToBits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => (if n % 2 = 1 then '1' else '0') :: natToBits k (n / 2)

private def bitsToNat : List Char → Nat
  | [] => 0
  | c :: rest => (if c == '1' then 1 else 0) + 2 * bitsToNat rest

private theorem bitsToNat_natToBits (k n : Nat) (hn : n < 2 ^ k) :
    bitsToNat (natToBits k n) = n := by
  induction k generalizing n with
  | zero => simp [natToBits, bitsToNat]; omega
  | succ k ih =>
    simp only [natToBits, bitsToNat]
    have ih' := ih (n / 2) (by omega)
    split <;> simp <;> omega

private def encodeTagEntry (ta : BitVec 64) (t : Bool) : String :=
  String.ofList ((if t then 'T' else 'F') :: natToBits 64 ta.toNat)

private def decodeTagEntry (s : String) : Option (Nat × Bool) :=
  match s.toList with
  | 'T' :: rest => some (bitsToNat rest, true)
  | 'F' :: rest => some (bitsToNat rest, false)
  | _ => none

private theorem decodeTagEntry_encode (ta : BitVec 64) (t : Bool) :
    decodeTagEntry (encodeTagEntry ta t) = some (ta.toNat, t) := by
  unfold decodeTagEntry encodeTagEntry
  rw [String.toList_ofList]
  cases t <;> simp [bitsToNat_natToBits 64 ta.toNat ta.isLt]

private theorem encodeTagEntry_inj {ta1 ta2 : BitVec 64} {t1 t2 : Bool}
    (h : encodeTagEntry ta1 t1 = encodeTagEntry ta2 t2) : ta1 = ta2 ∧ t1 = t2 := by
  have hdec := congrArg decodeTagEntry h
  rw [decodeTagEntry_encode, decodeTagEntry_encode] at hdec
  injection hdec with hpair
  injection hpair with hnat ht
  exact ⟨BitVec.eq_of_toNat_eq hnat, ht⟩

private def lookupTagLog (ta : BitVec 64) : List String → Bool
  | [] => false
  | entry :: rest =>
    if entry == encodeTagEntry ta true then true
    else if entry == encodeTagEntry ta false then false
    else lookupTagLog ta rest

private def mockReadTag (ta : BitVec 64) : SailM Bool := do
  let s ← get
  pure (lookupTagLog ta s.sailOutput.toList.reverse)

private def mockWriteTag (ta : BitVec 64) (t : Bool) : SailM Unit :=
  modify fun s => { s with sailOutput := s.sailOutput.push (encodeTagEntry ta t) }

/-- **Hardware-Contract Consistency Witness**:
    Proves the 5 laws of `TagRamContract` and 4 laws of `PlatformExterns` are
    jointly satisfiable on `State`, so headline theorems cannot hold vacuously. -/
theorem tagRamContract_consistent :
    ∃ rd wr lr cr ptw rng,
      TagRamLaws rd wr ∧ PlatformExternsLaws rd lr cr ptw rng := by
  refine ⟨mockReadTag, mockWriteTag, fun _ => pure (), fun _ => pure (),
          fun _ => pure (), fun _ => pure 0#16, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ta s b s' h
      simp only [mockReadTag, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
        get, MonadState.get, getThe, MonadStateOf.get, EStateM.get] at h
      exact (EStateM.Result.ok.inj h).2.symm
    · intro ta t s u s' h
      simp only [mockWriteTag, EStateM.run, modify, modifyGet, MonadState.modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet] at h
      cases h; exact ⟨rfl, rfl⟩
    · intro ta t s u s' h
      simp only [mockWriteTag, EStateM.run, modify, modifyGet, MonadState.modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet] at h
      cases h
      simp only [mockReadTag, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
        get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, Array.toList_push,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, lookupTagLog]
      cases t
      · have hne : (encodeTagEntry ta false == encodeTagEntry ta true) = false :=
          beq_false_of_ne fun heq => by cases (encodeTagEntry_inj heq).2
        simp [hne]
      · simp
    · intro ta ta' t s u s' hne h b
      simp only [mockWriteTag, EStateM.run, modify, modifyGet, MonadState.modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet] at h
      cases h
      simp only [mockReadTag, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
        get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, Array.toList_push,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, lookupTagLog]
      have hne1 : (encodeTagEntry ta t == encodeTagEntry ta' true) = false :=
        beq_false_of_ne fun heq => hne (encodeTagEntry_inj heq).1.symm
      have hne2 : (encodeTagEntry ta t == encodeTagEntry ta' false) = false :=
        beq_false_of_ne fun heq => hne (encodeTagEntry_inj heq).1.symm
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      constructor <;> (intro hrb; exact (EStateM.Result.ok.inj hrb).1 ▸ rfl)
    · intro ta s regs mem b
      simp only [mockReadTag, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
        get, MonadState.get, getThe, MonadStateOf.get, EStateM.get]
      constructor <;> (intro h; exact (EStateM.Result.ok.inj h).1 ▸ rfl)
  · refine ⟨fun _ => ?_, ?_, fun _ => ?_, ?_⟩
    all_goals
      intro s a s' h
      obtain ⟨_, rfl⟩ := pure_ok_iff.mp h
      exact ⟨fun _ _ => rfl, rfl, ModeRegsEq.refl s, CtrlRegsEq.refl s, TlbEq.refl s, rfl, fun _ _ => Iff.rfl⟩

/-! ### 4. Input-Unconstrained `DestCapWF` (`minimal_integrity_checks = false`) -/

theorem default_rv64d_full_integrity_checks : sys_cheri_minimal_integrity_checks = false := rfl

theorem yseale_dest_wf_full (rd rs2 : regidx) : DestCapWF rd (execute_YSEALE rd rs2) :=
  execute_YSEALE_dest_wf default_rv64d_full_integrity_checks rd rs2

theorem ymodew_dest_wf_full (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YMODEW rd rs1 rs2) :=
  execute_YMODEW_dest_wf default_rv64d_full_integrity_checks rd rs1 rs2

theorem ypermc_dest_wf_full (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YPERMC rd rs1 rs2) :=
  execute_YPERMC_dest_wf default_rv64d_full_integrity_checks rd rs1 rs2

theorem yaddrw_dest_wf_full (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YADDRW rd rs1 rs2) :=
  execute_YADDRW_dest_wf default_rv64d_full_integrity_checks rd rs1 rs2

/-- **Injected Bug (`YSEALE`)**: clears the tag only on sealed input and omits the
    tag clear when `capIsMalformed rs2_cap`. -/
def execute_YSEALE_buggy_pr58 (rd rs2 : regidx) : SailM ExecutionResult := do
  let rs2_cap ← rY_bits rs2
  wY_bits rd (sealCap (clearTagIf rs2_cap (capIsSealed rs2_cap))); pure RETIRE_SUCCESS

theorem buggy_yseale_malformed_caught :
    ¬ (∀ (rd rs2 : regidx), DestCapWF rd (execute_YSEALE_buggy_pr58 rd rs2)) := by
  intro hspec
  let s0 := singleRegState Register.x1 malformedTaggedCap
  let resCap := sealCap malformedTaggedCap
  let s1 := { s0 with regs := s0.regs.insert Register.x2 resCap }
  have hrun : (execute_YSEALE_buggy_pr58 (regidx.Regidx 2#5) (regidx.Regidx 1#5)).run s0 = .ok RETIRE_SUCCESS s1 := by
    unfold execute_YSEALE_buggy_pr58; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_eval (singleRegState_get _ _)]; rfl
  exact absurd (hspec (regidx.Regidx 2#5) (regidx.Regidx 1#5) s0 RETIRE_SUCCESS s1 hrun resCap s1
    (rY_bits_x2_eval (regs_get_insert_self _ _ _)) rfl) (by decide)

/-- **Historical Bug (`30c6654`, `YMODEW`)**: forgets `capIsMalformed` tag clear
    when `¬canX rs1_cap`. -/
def execute_YMODEW_buggy_30c6654 (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let rs1_cap ← rY_bits rs1
  let mode := pointer_mode_encdec_backwards (BitVec.access (← rX_bits rs2) 0)
  let newCap ← if (← canX rs1_cap) then setCapMode (clearTagIf rs1_cap (capIsSealed rs1_cap)) mode
               else pure (clearTagIf rs1_cap (capIsSealed rs1_cap))
  wY_bits rd newCap; pure RETIRE_SUCCESS

theorem buggy_ymodew_malformed_caught :
    ¬ (∀ (rd rs1 rs2 : regidx), DestCapWF rd (execute_YMODEW_buggy_30c6654 rd rs1 rs2)) := by
  intro hspec
  let s0 := singleRegState Register.x1 malformedTaggedCap
  let s1 := { s0 with regs := s0.regs.insert Register.x2 malformedTaggedCap }
  have hrun : (execute_YMODEW_buggy_30c6654 (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      .ok RETIRE_SUCCESS s1 := by
    unfold execute_YMODEW_buggy_30c6654; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_eval (singleRegState_get _ _)]; dsimp only
    rw [show (rX_bits (regidx.Regidx 0#5)) s0 = .ok 0#64 s0 from rfl]; dsimp only
    rw [show (canX malformedTaggedCap) s0 = .ok false s0 from
      (pureSail_canX malformedTaggedCap).transfer (s := default) rfl s0]; rfl
  exact absurd (hspec (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 RETIRE_SUCCESS s1 hrun
    malformedTaggedCap s1 (rY_bits_x2_eval (regs_get_insert_self _ _ _)) rfl) (by decide)

end CheriProofs.Tests.NoMalformedTag
