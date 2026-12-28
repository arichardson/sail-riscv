import CheriProofs.VmemIsolation

/-!
# Regression Tests: Bare & 3-Level Sv39 Virtual-Memory Isolation

Tests exercising `CheriProofs.VmemIsolation`:
1. `bare_strict_subregion_witness`: strict sub-region `[0x4000, 0x5000)` in Bare
   mode satisfies `GranuleClosed` and `InitialVmemSafe`.
2. `sv39_three_level_vmem_witness`: 3-level Sv39 page-table tree mapping
   `[0x1000, 0x2000)` to `[0x4000, 0x5000)` satisfies `InitialVmemSafe` and
   translates `0x1000#64` to `0x4000#64`.
3. `sv39_corrupted_pte_escapes_sandbox`: corrupting the leaf PTE at `0x12008`
   to `0x14DF#64` translates `0x1000#64` to `0x5000#64 ∉ SandboxPAddr`.
4. `supervisor_bare_and_sv39_vmem_witness`: S-mode Bare witness and 3-level
   Sv39 witness (`U = 0`, `leafPte = 0x10CF#64`) satisfy `InitialVmemSafe`
   and translate `0x1000#64` to `0x4000#64`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

namespace CheriProofs.Tests.VmemIsolation

def putBytes {w : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) (v : BitVec w) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | k + 1 => (putBytes m base v k).insert (base + k) (v.extractLsb' (8 * k) 8)

theorem putBytes_byte {w : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) (v : BitVec w)
    (k i : Nat) (hi : i < k) :
    (putBytes m base v k)[base + i]? = some (v.extractLsb' (8 * i) 8) := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold putBytes
    by_cases h : i = k
    · subst h; exact Std.ExtHashMap.getElem?_insert_self
    · rw [Std.ExtHashMap.getElem?_insert]
      have hne : (base + k == base + i) = false := beq_false_of_ne (by omega)
      simp [hne, ih (by omega)]

theorem putBytes_outside {w : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) (v : BitVec w)
    (k a : Nat) (hout : a < base ∨ base + k ≤ a) :
    (putBytes m base v k)[a]? = m[a]? := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold putBytes
    rw [Std.ExtHashMap.getElem?_insert]
    have hne : (base + k == a) = false := beq_false_of_ne (by omega)
    simp [hne, ih (by omega)]

def testPma : PMA where
  cacheable := true
  coherent := true
  executable := true
  readable := true
  writable := true
  readIdempotent := true
  writeIdempotent := true
  relaxed := false
  misalignmentCausesAccessFault := false
  misalignmentCausesAlignmentFault := false
  atomicSupport := .AMOSwap
  reservability := .RsrvEventual
  taggable := true
  taggableAccessFaults := false
  supportsCboZero := true

def testPmaRegions : List PMA_Region :=
  [{ base := physaddr.Physaddr 0#64, size := 0x10000000#64, attributes := testPma }]

-- `mstatus`: UXL = 2 (64-bit U-mode, bits 33:32), SXL = 2 (64-bit S-mode, bits 35:34).
def bareMstatus : BitVec 64 := 0x0000000A00000000#64

theorem translationMode_of_satp (s : State) (satp : BitVec 64) (mode : SATPMode)
    (hm : s.regs.get? Register.mstatus = some bareMstatus)
    (hsatp : s.regs.get? Register.satp = some satp)
    (hmode : satpMode_of_bits .RV64 (_get_Satp64_Mode (Mk_Satp64 satp)) = some mode)
    (p : Privilege) :
    (translationMode p).run s = .ok (if p == .Machine then .Bare else mode) s := by
  by_cases hM : p = .Machine
  · subst hM; rfl
  · have hne : (p == Privilege.Machine) = false := by cases p <;> first | exact (hM rfl).elim | decide
    unfold translationMode
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [esm_bind_ok (readReg_eval hm)]
    rw [show architecture_backwards (get_mstatus_SXL bareMstatus) = pure Architecture.RV64 from rfl]
    simp only [pure_bind, bind_assoc, show (Functions.xlen ≥b 64) = true by decide,
      sail_assert, PreSail.sail_assert, ↓reduceIte]
    rw [esm_bind_ok (readReg_eval hsatp), hmode]
    rfl

theorem translationMode_of_bare_regs (s : State)
    (hm : s.regs.get? Register.mstatus = some bareMstatus)
    (hsatp : s.regs.get? Register.satp = some 0#64) :
    ∀ p, (translationMode p).run s = .ok .Bare s := fun p => by
  have h := translationMode_of_satp s 0#64 .Bare hm hsatp rfl p
  cases p <;> exact h

def bareState (priv : Privilege) : State :=
  let r : Std.ExtDHashMap Register RegisterType := ∅
  let r := r.insert Register.true_cur_privilege priv
  let r := r.insert Register.mstatus bareMstatus
  let r := r.insert Register.satp 0#64
  { (default : State) with regs := r, mem := ∅ }

/-! ### 9. Concrete Bare & 3-Level Sv39 Witnesses and PTE-Corruption Counterexample -/

def sbVAddr (a : BitVec 64) : Prop := 0x1000 ≤ a.toNat ∧ a.toNat < 0x2000
def sbPAddr (a : BitVec 64) : Prop := 0x4000 ≤ a.toNat ∧ a.toNat < 0x5000

theorem sbPAddr_granuleClosed : GranuleClosed sbPAddr := by
  intro a1 a2 heq h1
  dsimp only [sbPAddr] at h1 ⊢
  have hdiv : a1.toNat / 16 = a2.toNat / 16 := by
    have h := congrArg BitVec.toNat heq
    simp only [addr_to_tag_addr, Sail.BitVec.extractLsb, BitVec.extractLsb_toNat,
      Functions.physaddrbits_len, Functions.log2_cap_size] at h
    simpa [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 4 = 16 by decide,
      Nat.mod_eq_of_lt (show a1.toNat / 16 < 2 ^ 60 by have := a1.isLt; omega),
      Nat.mod_eq_of_lt (show a2.toNat / 16 < 2 ^ 60 by have := a2.isLt; omega)] using h
  omega

/-- Test 1: Concrete Bare-mode strict sub-region witness `[0x4000, 0x5000)`. -/
theorem bare_strict_subregion_witness :
    let s0 := bareState .User
    GranuleClosed sbPAddr ∧ InitialVmemSafe sbPAddr sbPAddr s0 := by
  intro s0
  refine ⟨sbPAddr_granuleClosed, initialVmemSafe_of_bare sbPAddr s0 ?_⟩
  exact translationMode_of_bare_regs s0
    (by simp [s0, bareState, Std.ExtDHashMap.get?_insert])
    (by simp [s0, bareState])

private def sv39MemWithLeaf (leafPte : BitVec 64) : Std.ExtHashMap Nat (BitVec 8) :=
  -- Level-2 PTE at `0x10000`: PPN = `0x11` (level-1 table at `0x11000`), V = 1.
  let m := putBytes ∅ 0x10000 (0x4401#64 : BitVec 64) 8
  -- Level-1 PTE at `0x11000`: PPN = `0x12` (level-0 table at `0x12000`), V = 1.
  let m := putBytes m 0x11000 (0x4801#64 : BitVec 64) 8
  -- Level-0 leaf PTE at `0x12008` (VPN[0] = 1, virtual page `0x1000`).
  putBytes m 0x12008 leafPte 8

private theorem sv39Mem_bytes_root (leafPte : BitVec 64) (i : Fin 8) :
    (sv39MemWithLeaf leafPte)[0x10000 + i.val]? = some ((0x4401#64 : BitVec 64).extractLsb' (8 * i.val) 8) := by
  unfold sv39MemWithLeaf
  rw [putBytes_outside _ 0x12008 _ 8 _ (by omega), putBytes_outside _ 0x11000 _ 8 _ (by omega)]
  exact putBytes_byte ∅ 0x10000 0x4401#64 8 i.val i.isLt

private theorem sv39Mem_bytes_l1 (leafPte : BitVec 64) (i : Fin 8) :
    (sv39MemWithLeaf leafPte)[0x11000 + i.val]? = some ((0x4801#64 : BitVec 64).extractLsb' (8 * i.val) 8) := by
  unfold sv39MemWithLeaf
  rw [putBytes_outside _ 0x12008 _ 8 _ (by omega)]
  exact putBytes_byte _ 0x11000 0x4801#64 8 i.val i.isLt

private theorem sv39Mem_bytes_leaf (leafPte : BitVec 64) (i : Fin 8) :
    (sv39MemWithLeaf leafPte)[0x12008 + i.val]? = some (leafPte.extractLsb' (8 * i.val) 8) :=
  putBytes_byte _ 0x12008 leafPte 8 i.val i.isLt

private theorem sv39Mem_none_outside (leafPte : BitVec 64) (a : Nat)
    (h1 : a < 0x10000 ∨ 0x10008 ≤ a)
    (h2 : a < 0x11000 ∨ 0x11008 ≤ a)
    (h3 : a < 0x12008 ∨ 0x12010 ≤ a) :
    (sv39MemWithLeaf leafPte)[a]? = none := by
  unfold sv39MemWithLeaf
  rw [putBytes_outside _ 0x12008 _ 8 a h3, putBytes_outside _ 0x11000 _ 8 a h2,
      putBytes_outside _ 0x10000 _ 8 a h1]
  simp

private def sv39StateWithLeaf (priv : Privilege) (leafPte : BitVec 64) : State :=
  let r : Std.ExtDHashMap Register RegisterType := ∅
  let r := r.insert Register.debug_mode_active false
  let r := r.insert Register.true_cur_privilege priv
  let r := r.insert Register.mstatus bareMstatus
  -- `satp`: MODE = 8 (Sv39, bits 63:60), PPN = `0x10` (root page table at `0x10000`).
  let r := r.insert Register.satp 0x8000000000000010#64
  let r := r.insert Register.misa 0#64
  let r := r.insert Register.menvcfg 0#64
  -- `pmpcfg0 = 0x1F`: A = NAPOT (bits 4:3 = 11), R = W = X = 1, L = 0.
  let r := r.insert Register.pmpcfg_n ((Vector.replicate 64 0#8).set 0 0x1F#8)
  -- `pmpaddr0 = all-ones`: covers the full physical address space under NAPOT.
  let r := r.insert Register.pmpaddr_n ((Vector.replicate 64 0#64).set 0 0xFFFFFFFFFFFFFFFF#64)
  let r := r.insert Register.pma_regions testPmaRegions
  -- Standard SiFive CLINT window `[0x0200_0000, 0x0201_0000)` (64 KiB).
  let r := r.insert Register.plat_clint_base 0x2000000#64
  let r := r.insert Register.plat_clint_size 0x10000#64
  let r := r.insert Register.tlb (Vector.replicate 64 none)
  { (default : State) with regs := r, mem := sv39MemWithLeaf leafPte }

private theorem sv39_reg_dbg (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.debug_mode_active = some false := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_priv (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.true_cur_privilege = some priv := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_mstatus (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.mstatus = some bareMstatus := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_satp (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.satp = some 0x8000000000000010#64 := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_pmpcfg (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.pmpcfg_n = some ((Vector.replicate 64 0#8).set 0 0x1F#8) := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_pmpaddr (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.pmpaddr_n = some ((Vector.replicate 64 0#64).set 0 0xFFFFFFFFFFFFFFFF#64) := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_pma (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.pma_regions = some testPmaRegions := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_clint_base (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.plat_clint_base = some 0x2000000#64 := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_clint_size (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.plat_clint_size = some 0x10000#64 := by
  simp [sv39StateWithLeaf, Std.ExtDHashMap.get?_insert]
private theorem sv39_reg_tlb (priv : Privilege) (leafPte : BitVec 64) :
    (sv39StateWithLeaf priv leafPte).regs.get? Register.tlb = some (Vector.replicate 64 none) := by
  simp [sv39StateWithLeaf]

private theorem emptyTlbState_sv39 (priv : Privilege) (leafPte : BitVec 64) :
    emptyTlbState (sv39StateWithLeaf priv leafPte) = sv39StateWithLeaf priv leafPte := by
  have hregs : (sv39StateWithLeaf priv leafPte).regs.insert Register.tlb (Vector.replicate 64 none) =
      (sv39StateWithLeaf priv leafPte).regs := by
    apply Std.ExtDHashMap.ext_get?
    intro r
    rw [Std.ExtDHashMap.get?_insert]
    split
    · rename_i h
      have heq : Register.tlb = r := eq_of_beq h
      subst heq
      exact (sv39_reg_tlb priv leafPte).symm
    · rfl
  unfold emptyTlbState
  rw [hregs]

private theorem sv39_translationMode (priv : Privilege) (leafPte : BitVec 64) (p : Privilege) :
    (translationMode p).run (sv39StateWithLeaf priv leafPte) =
      .ok (if p == .Machine then .Bare else .Sv39) (sv39StateWithLeaf priv leafPte) :=
  translationMode_of_satp (sv39StateWithLeaf priv leafPte) 0x8000000000000010#64 .Sv39
    (sv39_reg_mstatus priv leafPte) (sv39_reg_satp priv leafPte) rfl p

private theorem sv39_within_mmio_false (priv : Privilege) (leafPte : BitVec 64)
    (hhtif : plat_enable_htif () = false)
    (pa : BitVec 64) (hpa_clint : pa.toNat + 8 ≤ 0x2000000 ∨ 0x2010000 ≤ pa.toNat) :
    (within_mmio_readable (physaddr.Physaddr pa) 8).run (sv39StateWithLeaf priv leafPte) =
      .ok false (sv39StateWithLeaf priv leafPte) := by
  have hclint : (within_clint (physaddr.Physaddr pa) 8).run (sv39StateWithLeaf priv leafPte) =
      .ok false (sv39StateWithLeaf priv leafPte) := by
    unfold within_clint
    simp only [pure_bind]
    rw [esm_bind_ok (readReg_eval (sv39_reg_clint_base priv leafPte))]
    rw [esm_bind_ok (readReg_eval (sv39_reg_clint_size priv leafPte))]
    simp only [pure_ok_iff, and_true]
    have h1 : BitVec.toNatInt pa = (pa.toNat : Int) := by simp [BitVec.toNatInt]
    have h2 : BitVec.toNatInt (0x2000000#64 : BitVec 64) = 0x2000000 := by decide
    have h3 : BitVec.toNatInt (0x10000#64 : BitVec 64) = 0x10000 := by decide
    rw [h1, h2, h3]
    rcases hpa_clint with h | h
    · have hf : ((0x2000000 : Int) ≤b (pa.toNat : Int)) = false := decide_eq_false (by omega)
      rw [hf]; rfl
    · have hf : (((pa.toNat : Int) +i (8 : Nat)) ≤b ((0x2000000 : Int) +i (0x10000 : Int))) = false :=
        decide_eq_false (by dsimp only; omega)
      rw [hf]; simp
  unfold within_mmio_readable get_config_rvfi
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [esm_bind_ok hclint]
  simp [within_htif_readable, hhtif]

private theorem readBytes8_err_of_none (s : State) (base : Nat) (hnone : s.mem[base]? = none) :
    ∀ res s', (PreSail.readBytes 8 base : SailM (BitVec 64 × Option Bool)).run s = .ok res s' → False := by
  intro res s' hrun
  have h8 : (PreSail.readBytes 8 base : SailM (BitVec (8 * 8) × Option Bool)) =
      (do
        let b ← PreSail.readByte base
        let (bytes, bool) ← PreSail.readBytes 7 (base + 1)
        have h : 8 * 7 + 8 = 8 * 8 := by omega
        pure (h ▸ bytes.append b, bool)) := rfl
  rw [h8] at hrun
  sail_step hrun => b, s1, hb
  unfold PreSail.readByte at hb
  have hget : (get : SailM State).run s = .ok s s := rfl
  rw [esm_bind_ok hget, Std.ExtHashMap.get?_eq_getElem?, hnone] at hb
  simp [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hb

private theorem exceptT_lift_ok {ε α : Type} {m : SailM α} {a : α} {s1 s2 : State}
    (h : m.run s1 = .ok a s2) :
    (ExceptT.run (liftM m : SailME ε α)).run s1 = .ok (.ok a) s2 := by
  change (EStateM.map Except.ok m).run s1 = .ok (.ok a) s2
  unfold EStateM.run EStateM.map; rw [show m s1 = .ok a s2 from h]

private theorem exceptT_lift_err {ε α : Type} {m : SailM α} {e : Sail.Error exception} {s1 s2 : State}
    (h : m.run s1 = .error e s2) :
    (ExceptT.run (liftM m : SailME ε α)).run s1 = .error e s2 := by
  change (EStateM.map Except.ok m).run s1 = .error e s2
  unfold EStateM.run EStateM.map; rw [show m s1 = .error e s2 from h]

private theorem sailME_run_liftM {α : Type} (m : SailM α) (s : State) :
    (PreSail.PreSailME.run (liftM m : SailME α α)).run s = m.run s := by
  unfold PreSail.PreSailME.run
  change (EStateM.bind (EStateM.map Except.ok m) _).run s = m.run s
  unfold EStateM.run EStateM.bind EStateM.map
  cases m s <;> rfl

private theorem forIn_first_throw {ε β : Type} (r : _root_.IntRange) (b : β)
    (f : Int → β → SailME ε (ForInStep β))
    (hmem : r.start ∈ r) (e : Sail.Error exception ⊕ ε) (s s' : State)
    (hstep : (ExceptT.run (f r.start b)).run s = .ok (.error e) s') :
    (ExceptT.run (ForIn.forIn r b f)).run s = .ok (.error e) s' := by
  change (ExceptT.run (_root_.IntRange.forIn'.loop r (fun a _ acc => f a acc) b r.start (by simp))).run s = _
  unfold _root_.IntRange.forIn'.loop
  simp only [hmem, ↓reduceDIte, ExceptT.run_bind, EStateM.run_bind, hstep]
  rfl

private theorem sv39_read_pte_body (priv : Privilege) (leafPte : BitVec 64)
    (hhtif : plat_enable_htif () = false)
    (pa : BitVec 64) (hpa_pma : pa.toNat + 8 ≤ 0x10000000)
    (hpa_clint : pa.toNat + 8 ≤ 0x2000000 ∨ 0x2010000 ≤ pa.toNat) :
    let s := sv39StateWithLeaf priv leafPte
    (read_pte (physaddr.Physaddr pa) 8).run s =
      (match (PreSail.readBytes 8 pa.toNat : SailM (BitVec 64 × Option Bool)).run s with
       | .ok (v, _) s' => .ok (.Ok v) s'
       | .error e s' => .error e s') := by
  intro s
  have hpmpcfg := sv39_reg_pmpcfg priv leafPte
  have hpmpaddr := sv39_reg_pmpaddr priv leafPte
  have hpma := sv39_reg_pma priv leafPte
  have hpmp : (pmpCheck (physaddr.Physaddr pa) 8 (.Read .Data) .Supervisor).run s = .ok none s := by
    have hmatch : (pmpMatchAddr (physaddr.Physaddr pa) (to_bits (l := 64) 8) 0x1F#8
        0xFFFFFFFFFFFFFFFF#64 (zeros (n := 64))).run s = .ok .PMP_Match s := by
      unfold pmpMatchAddr pmpRangeMatch
      have hat : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A 0x1F#8) = .NAPOT := rfl
      rw [hat]
      dsimp only
      simp only [pure_ok_iff, and_true]
      have hmask : (0xFFFFFFFFFFFFFFFF#64 ^^^ BitVec.addInt 0xFFFFFFFFFFFFFFFF#64 1) = 0xFFFFFFFFFFFFFFFF#64 := by
        decide
      have hbw : (0xFFFFFFFFFFFFFFFF#64 &&& Complement.complement 0xFFFFFFFFFFFFFFFF#64) = 0#64 := by decide
      have hto_pa : BitVec.toNatInt pa = pa.toNat := by simp [BitVec.toNatInt]
      have hto_w : BitVec.toNatInt (to_bits (l := 64) 8) = 8 := by decide
      have hbeg : BitVec.toNatInt (0#64 : BitVec 64) *i 4 = 0 := by decide
      have hend : ((BitVec.toNatInt (0#64 : BitVec 64) +i BitVec.toNatInt (0xFFFFFFFFFFFFFFFF#64 : BitVec 64)) +i 1) *i 4 =
          73786976294838206464 := by decide
      simp only [hmask, hbw, hto_pa, hto_w, hbeg, hend, Int.toNat_natCast,
        show Int.toNat 0 = 0 by rfl, show Int.toNat 8 = 8 by rfl,
        show Int.toNat 73786976294838206464 = 73786976294838206464 by rfl]
      have h1 : (((pa.toNat : Int) + ↑(8 : Nat)) ≤b ↑(0 : Nat)) = false := decide_eq_false (by omega)
      have h2 : ((73786976294838206464 : Nat) ≤b pa.toNat) = false := decide_eq_false (by omega)
      have h3 : ((0 : Nat) ≤b pa.toNat) = true := decide_eq_true (by omega)
      have h4 : (((pa.toNat : Int) + ↑(8 : Nat)) ≤b ↑(73786976294838206464 : Nat)) = true := decide_eq_true (by omega)
      rw [h1, h2, h3, h4]; rfl
    have hread_addr0 : (pmpReadAddrReg 0).run s = .ok 0xFFFFFFFFFFFFFFFF#64 s := by
      unfold pmpReadAddrReg
      rw [esm_bind_ok (readReg_eval hpmpcfg)]
      simp only [pure_bind]
      rw [esm_bind_ok (readReg_eval hpmpaddr)]
      simp [Functions.sys_pmp_grain]
      split <;> rfl
    have hrwx : (pmpCheckRWX 0x1F#8 (.Read .Data)).run s = .ok true s := rfl
    unfold pmpCheck SailME.run PreSail.PreSailME.run
    simp only [ExceptT.run_bind, bind_assoc, EStateM.run_bind]
    have hpmp_range : ({ start := 0, stop := 63, step := 1, step_pos := by decide } : _root_.IntRange).start ∈
        ({ start := 0, stop := 63, step := 1, step_pos := by decide } : _root_.IntRange) := by decide
    rw [forIn_first_throw ({ start := 0, stop := 63, step := 1, step_pos := by decide } : _root_.IntRange) () _
        hpmp_range (.inr (none : Option ExceptionType)) s s]
    · rfl
    · dsimp only
      simp only [show ((0 : Int) >b 0) = false by decide, Bool.false_eq_true, ↓reduceIte, pure_bind]
      rw [exceptT_bind_ok (exceptT_lift_ok (readReg_eval hpmpcfg))]
      have hget0 : ((Vector.replicate 64 0#8).set 0 0x1F#8)[(0 : Int)]! = 0x1F#8 := by
        simp; rfl
      rw [hget0, show Int.toNat 0 = 0 by rfl, exceptT_bind_ok (exceptT_lift_ok hread_addr0)]
      rw [exceptT_bind_ok (exceptT_lift_ok hmatch)]
      dsimp only
      rw [exceptT_bind_ok (exceptT_lift_ok hrwx)]
      rfl
  have hpma_ok : (pmaCheck .PMA (physaddr.Physaddr pa) 8 (.Read .Data) false).run s = .ok none s := by
    have hmatch : matching_pma testPmaRegions (physaddr.Physaddr pa) 8 =
        some ⟨physaddr.Physaddr 0#64, 0x10000000#64, testPma⟩ := by
      unfold matching_pma testPmaRegions range_subset bits_of_physaddr
      have h1 : zopz0zIzJ_u (pa - 0#64) (0#64 + 0x10000000#64 - 0#64) = true := by
        unfold zopz0zIzJ_u; exact decide_eq_true (by simp [BitVec.toNatInt]; omega)
      have h2 : zopz0zIzJ_u (BitVec.addInt pa ↑(8 : Nat) - 0#64) (0#64 + 0x10000000#64 - 0#64) = true := by
        unfold zopz0zIzJ_u; exact decide_eq_true (by simp [BitVec.toNatInt, BitVec.addInt, BitVec.toNat_add]; omega)
      simp only [h1, h2, Bool.and_true, ↓reduceIte]
    unfold pmaCheck
    rw [esm_bind_ok (readReg_eval hpma), hmatch]
    dsimp only
    simp only [resolve_pma_pbmt, testPma, Functions.not,
      Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_and, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, pure_bind]
    rfl
  have hpac : (phys_access_check (.Read .Data) .Supervisor .PMA (physaddr.Physaddr pa) 8 false).run s =
      .ok none s := by
    unfold phys_access_check
    simp only [show (Functions.sys_pmp_count == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [esm_bind_ok hpmp, esm_bind_ok hpma_ok]
    rfl
  have hmmio := sv39_within_mmio_false priv leafPte hhtif pa hpa_clint
  unfold read_pte mem_read_priv mem_read_priv_meta checked_mem_read
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  rw [esm_bind_ok hpac]
  simp only [bind_assoc]
  rw [esm_bind_ok hmmio]
  simp only [ext_check_phys_mem_read, phys_mem_read, read_kind_of_flags, read_ram,
    get_config_rvfi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read
  simp only [bind_assoc, EStateM.run_bind]
  cases (PreSail.readBytes 8 pa.toNat : SailM (BitVec 64 × Option Bool)).run s <;> rfl

private theorem sv39_read_pte_of_bytes (priv : Privilege) (leafPte : BitVec 64)
    (hhtif : plat_enable_htif () = false)
    (pa v : BitVec 64) (hpa_pma : pa.toNat + 8 ≤ 0x10000000)
    (hpa_clint : pa.toNat + 8 ≤ 0x2000000 ∨ 0x2010000 ≤ pa.toNat)
    (hbytes : ∀ i : Fin 8, (sv39StateWithLeaf priv leafPte).mem[pa.toNat + i.val]? =
      some (v.extractLsb' (8 * i.val) 8)) :
    (read_pte (physaddr.Physaddr pa) 8).run (sv39StateWithLeaf priv leafPte) =
      .ok (.Ok v) (sv39StateWithLeaf priv leafPte) := by
  rw [sv39_read_pte_body priv leafPte hhtif pa hpa_pma hpa_clint]
  rw [readBytes_of_mem_bytes (by omega) pa.toNat v _ hbytes]
  simp

private theorem sv39_read_pte_no_ok_of_none (priv : Privilege) (leafPte : BitVec 64)
    (hhtif : plat_enable_htif () = false)
    (pa : BitVec 64) (hpa_pma : pa.toNat + 8 ≤ 0x10000000)
    (hpa_clint : pa.toNat + 8 ≤ 0x2000000 ∨ 0x2010000 ≤ pa.toNat)
    (hnone : (sv39StateWithLeaf priv leafPte).mem[pa.toNat]? = none) :
    ∀ pte s', (read_pte (physaddr.Physaddr pa) 8).run (sv39StateWithLeaf priv leafPte) =
      .ok (.Ok pte) s' → False := by
  intro pte s' hr
  rw [sv39_read_pte_body priv leafPte hhtif pa hpa_pma hpa_clint] at hr
  cases hrb : (PreSail.readBytes 8 pa.toNat : SailM (BitVec 64 × Option Bool)).run
      (sv39StateWithLeaf priv leafPte) with
  | ok p s1 => exact readBytes8_err_of_none _ pa.toNat hnone p s1 hrb
  | error e s1 => rw [hrb] at hr; cases hr

private theorem sv39_pte_invalid_false (priv : Privilege) (leafPte pte : BitVec 64)
    (hV : _get_PTE_Flags_V (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = 1#1)
    (hnotWR : ¬ (_get_PTE_Flags_W (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = 1#1 ∧
                 _get_PTE_Flags_R (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = 0#1))
    (hptrADU : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = true →
      _get_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = 0#1 ∧
      _get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = 0#1 ∧
      _get_PTE_Flags_U (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = 0#1)
    (hext : ext_bits_of_PTE pte = some 0#10) :
    (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) (ext_bits_of_PTE pte)).run
      (sv39StateWithLeaf priv leafPte) = .ok false (sv39StateWithLeaf priv leafPte) := by
  unfold pte_is_invalid ext_pte_is_invalid
  rw [hext]
  have hf1 : (_get_PTE_Flags_V (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) == 0#1) = false := by
    rw [hV]; decide
  have hf2 : ((_get_PTE_Flags_W (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) == 1#1) &&
      (_get_PTE_Flags_R (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) == 0#1)) = false := by
    cases hw : (_get_PTE_Flags_W (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) == 1#1) with
    | false => rfl
    | true =>
      cases hr : (_get_PTE_Flags_R (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) == 0#1) with
      | false => rfl
      | true => exact absurd ⟨beq_iff_eq.mp hw, beq_iff_eq.mp hr⟩ hnotWR
  have hptr_or : ∀ (b : BitVec 1),
      (pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = true → b = 0#1) →
      ((b != zeros (n := 1)) && pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0))) = false := by
    intro b hb
    cases hp : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) with
    | false => simp
    | true => rw [hb hp]; decide
  have hf3 := hptr_or _ fun hp => (hptrADU hp).1
  have hf4 := hptr_or _ fun hp => (hptrADU hp).2.1
  have hf5 := hptr_or _ fun hp => (hptrADU hp).2.2
  have hres0 : (_get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy 0#10)) != zeros (n := 3)) = false := by decide
  have hn0 : (_get_PTE_Ext_N 0#10 != zeros (n := 1)) = false := by decide
  have hpb0 : (_get_PTE_Ext_PBMT 0#10 != zeros (n := 2)) = false := by decide
  have hpb3 : (_get_PTE_Ext_PBMT 0#10 == 0b11#2) = false := by decide
  have hhi0 : (_get_PTE_Ext_res_hi 0#10 != zeros (n := 2)) = false := by decide
  have hlo0 : (_get_PTE_Ext_res_lo 0#10 != zeros (n := 1)) = false := by decide
  have hrvy0 : (_get_PTE_Ext_rvy 0#10 != zeros (n := 4)) = false := by decide
  simp only [hf1, hf2, hf3, hf4, hf5, hn0, hpb0, hpb3, hhi0, hlo0, hrvy0, hres0,
    _root_.orM, _root_.andM, toBool, pure_bind,
    Bool.false_and, Bool.and_false, Bool.or_false]
  rw [esm_bind_ok (readReg_eval (sv39_reg_mstatus priv leafPte))]
  rfl

private theorem sv39_pt_walk_leaf (priv : Privilege) (leafPte : BitVec 64)
    (hhtif : plat_enable_htif () = false)
    (hleaf_valid : (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
        (ext_bits_of_PTE leafPte)).run (sv39StateWithLeaf priv leafPte) =
        .ok false (sv39StateWithLeaf priv leafPte))
    (hleaf_not_ptr : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) = false)
    (ac : AccessType ext_access_type) (effPriv : Privilege) (mxr do_sum : Bool) :
    let s0 := sv39StateWithLeaf priv leafPte
    (pt_walk 39 1#27 ac effPriv mxr do_sum 0x10#44 2 false init_ext_ptw).run s0 =
      (match (pte_permission_ok ac effPriv mxr do_sum
          (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
          (ext_bits_of_PTE leafPte) init_ext_ptw).run s0 with
       | .ok (true, ep') s1 =>
         .ok (.Ok ({ ppn := PPN_of_PTE (k_pte_size := 64) leafPte, pte := leafPte, pteAddr := physaddr.Physaddr 0x12008#64,
                     level := 0, global := ((_get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))) == 1#1) }, ep')) s1
       | .ok (false, ep') s1 => .ok (.Err (.PTW_No_Permission (), ep')) s1
       | .error e s1 => .error e s1) := by
  intro s0
  have hpa2 : physaddr.Physaddr (zero_extend (m := 64) ((0x10#44 : BitVec 44) +++
      (Sail.BitVec.extractLsb (1#27 : BitVec 27)
        ((((↑(2 : Nat) : Int) + (1 : Int)) * (if (39 == 32) = true then 10 else 9)) - 1).toNat
        ((↑(2 : Nat) : Int) * (if (39 == 32) = true then 10 else 9)).toNat +++
      (zeros (n := if (39 == 32) = true then 2 else 3))))) = physaddr.Physaddr 0x10000#64 := by
    apply congrArg physaddr.Physaddr; decide
  have hpa1 : physaddr.Physaddr (zero_extend (m := 64) ((0x11#44 : BitVec 44) +++
      (Sail.BitVec.extractLsb (1#27 : BitVec 27)
        ((((↑(1 : Nat) : Int) + (1 : Int)) * (if (39 == 32) = true then 10 else 9)) - 1).toNat
        ((↑(1 : Nat) : Int) * (if (39 == 32) = true then 10 else 9)).toNat +++
      (zeros (n := if (39 == 32) = true then 2 else 3))))) = physaddr.Physaddr 0x11000#64 := by
    apply congrArg physaddr.Physaddr; decide
  have hpa0 : physaddr.Physaddr (zero_extend (m := 64) ((0x12#44 : BitVec 44) +++
      (Sail.BitVec.extractLsb (1#27 : BitVec 27)
        ((((↑(0 : Nat) : Int) + (1 : Int)) * (if (39 == 32) = true then 10 else 9)) - 1).toNat
        ((↑(0 : Nat) : Int) * (if (39 == 32) = true then 10 else 9)).toNat +++
      (zeros (n := if (39 == 32) = true then 2 else 3))))) = physaddr.Physaddr 0x12008#64 := by
    apply congrArg physaddr.Physaddr; decide
  have hr_root := sv39_read_pte_of_bytes priv leafPte hhtif 0x10000#64 0x4401#64 (by decide) (Or.inl (by decide))
    (sv39Mem_bytes_root leafPte)
  have hr_l1 := sv39_read_pte_of_bytes priv leafPte hhtif 0x11000#64 0x4801#64 (by decide) (Or.inl (by decide))
    (sv39Mem_bytes_l1 leafPte)
  have hr_leaf := sv39_read_pte_of_bytes priv leafPte hhtif 0x12008#64 leafPte (by decide) (Or.inl (by decide))
    (sv39Mem_bytes_leaf leafPte)
  have hi_root : (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x4401#64 7 0))
      (ext_bits_of_PTE 0x4401#64)).run s0 = .ok false s0 :=
    sv39_pte_invalid_false priv leafPte 0x4401#64 (by decide) (by decide) (fun _ => by decide) (by decide)
  have hi_l1 : (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x4801#64 7 0))
      (ext_bits_of_PTE 0x4801#64)).run s0 = .ok false s0 :=
    sv39_pte_invalid_false priv leafPte 0x4801#64 (by decide) (by decide) (fun _ => by decide) (by decide)
  have hunit : (pure () : SailM Unit).run s0 = .ok () s0 := rfl
  have hassert : ((39 == 32) || (Functions.xlen == 64)) = true := by decide
  have hl0 : (pt_walk 39 1#27 ac effPriv mxr do_sum 0x12#44 0 false init_ext_ptw).run s0 =
      (match (pte_permission_ok ac effPriv mxr do_sum
          (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
          (ext_bits_of_PTE leafPte) init_ext_ptw).run s0 with
       | .ok (true, ep') s1 =>
         .ok (.Ok ({ ppn := PPN_of_PTE (k_pte_size := 64) leafPte, pte := leafPte, pteAddr := physaddr.Physaddr 0x12008#64,
                     level := 0, global := ((_get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))) == 1#1) }, ep')) s1
       | .ok (false, ep') s1 => .ok (.Err (.PTW_No_Permission (), ep')) s1
       | .error e s1 => .error e s1) := by
    unfold pt_walk SailME.run PreSail.PreSailME.run
    simp only [hassert, sail_assert, PreSail.sail_assert, ↓reduceIte]
    rw [EStateM.run_bind]
    rw [exceptT_bind_ok (exceptT_lift_ok hunit), hpa0]
    rw [exceptT_bind_ok (exceptT_lift_ok (by exact hr_leaf))]
    rw [exceptT_bind_ok (exceptT_lift_ok hleaf_valid)]
    simp only [Bool.false_eq_true, ↓reduceIte, hleaf_not_ptr,
      show ((0 : Nat) >b 0) = false by decide, Bool.false_or, pure_bind]
    cases hp : (pte_permission_ok ac effPriv mxr do_sum
        (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
        (ext_bits_of_PTE leafPte) init_ext_ptw).run s0 with
    | error e s1 =>
      rw [ExceptT.run_bind, EStateM.run_bind, exceptT_lift_err hp]
    | ok res s1 =>
      rcases res with ⟨ok, ep'⟩
      rw [ExceptT.run_bind, EStateM.run_bind, exceptT_lift_ok hp]; dsimp only
      cases ok with
      | false => rfl
      | true =>
        simp
        constructor
        · apply BitVec.eq_of_toNat_eq
          have hlt : (PPN_of_PTE (k_pte_size := 64) leafPte).toNat < 2 ^ 44 :=
            (PPN_of_PTE (k_pte_size := 64) leafPte).isLt
          simp [Sail.BitVec.length, BitVec.toNat_setWidth]
          change (PPN_of_PTE (k_pte_size := 64) leafPte).toNat % 2 ^ 45 % 17592186044416 =
            (PPN_of_PTE (k_pte_size := 64) leafPte).toNat
          omega
        · apply BitVec.eq_of_toNat_eq
          have hlt := leafPte.isLt
          simp [BitVec.toNat_setWidth]; omega
  have hl1 : (pt_walk 39 1#27 ac effPriv mxr do_sum 0x11#44 1 false init_ext_ptw).run s0 =
      (match (pte_permission_ok ac effPriv mxr do_sum
          (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
          (ext_bits_of_PTE leafPte) init_ext_ptw).run s0 with
       | .ok (true, ep') s1 =>
         .ok (.Ok ({ ppn := PPN_of_PTE (k_pte_size := 64) leafPte, pte := leafPte, pteAddr := physaddr.Physaddr 0x12008#64,
                     level := 0, global := ((_get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))) == 1#1) }, ep')) s1
       | .ok (false, ep') s1 => .ok (.Err (.PTW_No_Permission (), ep')) s1
       | .error e s1 => .error e s1) := by
    unfold pt_walk SailME.run PreSail.PreSailME.run
    simp only [hassert, sail_assert, PreSail.sail_assert, ↓reduceIte]
    rw [EStateM.run_bind]
    rw [exceptT_bind_ok (exceptT_lift_ok hunit), hpa1]
    rw [exceptT_bind_ok (exceptT_lift_ok (by exact hr_l1))]
    rw [exceptT_bind_ok (exceptT_lift_ok hi_l1)]
    simp only [show pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x4801#64 7 0)) = true by decide,
      show PPN_of_PTE 0x4801#64 = 0x12#44 by decide,
      show BitVec.setWidth (if decide (39 = 32) = true then 22 else 44) (0x12#44 : BitVec 44) = 0x12#44 by decide,
      show ((1 : Nat) >b 0) = true by decide,
      show (false || (_get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x4801#64 7 0)) == 1#1)) = false by decide,
      ↓reduceIte]
    rw [← EStateM.run_bind]
    exact (sailME_run_liftM _ s0).trans hl0
  unfold pt_walk SailME.run PreSail.PreSailME.run
  simp only [hassert, sail_assert, PreSail.sail_assert, ↓reduceIte]
  rw [EStateM.run_bind]
  rw [exceptT_bind_ok (exceptT_lift_ok hunit), hpa2]
  rw [exceptT_bind_ok (exceptT_lift_ok (by exact hr_root))]
  rw [exceptT_bind_ok (exceptT_lift_ok hi_root)]
  simp only [show pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x4401#64 7 0)) = true by decide,
    show PPN_of_PTE 0x4401#64 = 0x11#44 by decide,
    show BitVec.setWidth (if decide (39 = 32) = true then 22 else 44) (0x11#44 : BitVec 44) = 0x11#44 by decide,
    show ((2 : Nat) >b 0) = true by decide,
    show (false || (_get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x4401#64 7 0)) == 1#1)) = false by decide,
    ↓reduceIte]
  rw [← EStateM.run_bind]
  exact (sailME_run_liftM _ s0).trans hl1

private theorem get_satp_39_eval {s : State} {v : BitVec 64}
    (hsatp : s.regs.get? Register.satp = some v) :
    (get_satp 39).run s = .ok v s := by
  unfold get_satp
  have h1 : ((39 : Nat) == 32) = false := by decide
  have h2 : (Functions.xlen == 64) = true := by decide
  simp only [h1, h2, Bool.or_true, Bool.false_eq_true, sail_assert, PreSail.sail_assert, ↓reduceIte, pure_bind]
  rw [esm_bind_ok (readReg_eval hsatp)]
  simp [BitVec.setWidth_eq]

private theorem ptTreeProtectedAt_39_step {P : BitVec 64 → Prop} {s0 : State} {base lvl : Nat} :
    PtTreeProtectedAt P s0 39 base (lvl + 1) ↔
      ∀ idx < 512,
        let pa := pteEntryAddr 39 base idx
        PteOutside P s0 pa 8 ∧
        ∀ (pte : BitVec 64) (s1 : State),
          (read_pte pa 8).run s0 = .ok (.Ok pte) s1 →
          (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0))
            (ext_bits_of_PTE pte)).run s0 = .ok false s0 →
          pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) = true →
          PtTreeProtectedAt P s0 39 (PPN_of_PTE pte).toNat lvl := Iff.rfl

private theorem ptTreeProtectedAt_39_zero {P : BitVec 64 → Prop} {s0 : State} {base : Nat} :
    PtTreeProtectedAt P s0 39 base 0 ↔
      ∀ idx < 512, PteOutside P s0 (pteEntryAddr 39 base idx) 8 := Iff.rfl

private theorem translate_sv39_args_eq {w : Nat} (vpn : BitVec w)
    (hvpn : BitVec.setWidth 27 vpn = 1#27)
    (ac : AccessType ext_access_type) (effPriv : Privilege)
    (mxr do_sum : Bool) (ep : ext_ptw) :
    translate (Int.toNat (39 : Int))
      (zero_extend (m := 16) (satp_to_asid (0x8000000000000010#64 : BitVec 64)))
      (BitVec.setWidth (if decide (Int.toNat (39 : Int) = 32) = true then 22 else 44)
        (satp_to_ppn (0x8000000000000010#64 : BitVec 64)))
      (BitVec.setWidth (Int.toNat (39 : Int) - 12) vpn)
      ac effPriv mxr do_sum ep =
    translate 39 (zero_extend (m := 16) (satp_to_asid (0x8000000000000010#64 : BitVec 64)))
      0x10#44 1#27 ac effPriv mxr do_sum ep := by
  have hppn : (BitVec.setWidth 44 (satp_to_ppn (0x8000000000000010#64 : BitVec 64)) : BitVec 44) = 0x10#44 := by
    decide
  have hgo : ∀ (p1 p2 : BitVec 44) (v1 v2 : BitVec 27), p1 = p2 → v1 = v2 →
      translate 39 (zero_extend (m := 16) (satp_to_asid (0x8000000000000010#64 : BitVec 64)))
        p1 v1 ac effPriv mxr do_sum ep =
      translate 39 (zero_extend (m := 16) (satp_to_asid (0x8000000000000010#64 : BitVec 64)))
        p2 v2 ac effPriv mxr do_sum ep := by
    intro p1 p2 v1 v2 hp hv; subst hp; subst hv; rfl
  exact hgo _ 0x10#44 _ 1#27 hppn hvpn

private theorem sv39_vmem_safe_of_leaf (priv : Privilege) (leafPte : BitVec 64)
    (hpriv_ne_m : priv ≠ .Machine)
    (hhtif : plat_enable_htif () = false)
    (hleaf_valid : (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
        (ext_bits_of_PTE leafPte)).run (sv39StateWithLeaf priv leafPte) =
        .ok false (sv39StateWithLeaf priv leafPte))
    (hleaf_not_ptr : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) = false)
    (hleaf_ppn : PPN_of_PTE (k_pte_size := 64) leafPte = 4#44) :
    InitialVmemSafe sbVAddr sbPAddr (sv39StateWithLeaf priv leafPte) := by
  let s0 := sv39StateWithLeaf priv leafPte
  have hpte_out : ∀ base idx, (base = 0x10000 ∨ base = 0x11000 ∨ base = 0x12000) → idx < 512 →
      PteOutside sbPAddr s0 (physaddr.Physaddr (BitVec.ofNat 64 (base + 8 * idx))) 8 := by
    intro base idx hb hidx
    have hto : (BitVec.ofNat 64 (base + 8 * idx)).toNat = base + 8 * idx := by
      simp [BitVec.toNat_ofNat]; rcases hb with rfl | rfl | rfl <;> omega
    refine ⟨sv39_within_mmio_false priv leafPte hhtif _ (by rw [hto]; rcases hb with rfl | rfl | rfl <;> omega),
      by simp [bits_of_physaddr, hto]; rcases hb with rfl | rfl | rfl <;> omega,
      fun k hk hsb => by
        dsimp only [sbPAddr, bits_of_physaddr] at hsb
        have hk_to : (BitVec.ofNat 64 ((BitVec.ofNat 64 (base + 8 * idx)).toNat + k)).toNat = base + 8 * idx + k := by
          rw [hto]; simp [BitVec.toNat_ofNat]; rcases hb with rfl | rfl | rfl <;> omega
        rw [hk_to] at hsb
        rcases hb with rfl | rfl | rfl <;> omega⟩
  have hprot : PtTreeProtected sbPAddr s0 := by
    intro ac m p effPriv mode sv_width satp_sxlen _ _ _ htm hne hsv hsatp
    rw [sv39_translationMode priv leafPte effPriv] at htm
    cases effPriv with
    | Machine =>
      have hmode : mode = .Bare := (EStateM.Result.ok.inj htm).1.symm
      exact absurd hmode hne
    | Supervisor | User =>
      all_goals
        have hmode_eq : mode = .Sv39 := by
          have := (EStateM.Result.ok.inj htm).1.symm
          simpa [show (Privilege.Supervisor == Privilege.Machine) = false by decide,
            show (Privilege.User == Privilege.Machine) = false by decide] using this
        subst hmode_eq
        have hsv_eq : sv_width = 39 := by
          have := (pure_ok_iff.mp hsv).1; omega
        subst hsv_eq
        have hsatp_eq : satp_sxlen = 0x8000000000000010#64 := by
          have hg := get_satp_39_eval (sv39_reg_satp priv leafPte)
          rw [hg] at hsatp
          exact (EStateM.Result.ok.inj hsatp).1.symm
        subst hsatp_eq
        have hppn0 : (satp_to_ppn (0x8000000000000010#64 : BitVec 64)).toNat = 0x10 := by decide
        have hlvl0 : svInitialLevel 39 = 2 := rfl
        rw [hppn0, hlvl0]
        refine ptTreeProtectedAt_39_step.mpr fun idx2 hidx2 => ?_
        have haddr2 : pteEntryAddr 39 0x10 idx2 = physaddr.Physaddr (BitVec.ofNat 64 (0x10000 + 8 * idx2)) := by
          unfold pteEntryAddr; apply congrArg physaddr.Physaddr; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofNat]; omega
        rw [haddr2]
        refine ⟨hpte_out 0x10000 idx2 (Or.inl rfl) hidx2, fun pte2 s2 hr2 _ _ => ?_⟩
        by_cases hz2 : idx2 = 0
        · subst hz2
          have hok2 : (read_pte (physaddr.Physaddr 0x10000#64) 8).run s0 = .ok (.Ok 0x4401#64) s0 :=
            sv39_read_pte_of_bytes priv leafPte hhtif 0x10000#64 0x4401#64
              (by decide) (Or.inl (by decide)) (sv39Mem_bytes_root leafPte)
          have heq2 : pte2 = 0x4401#64 := by
            have h0 : BitVec.ofNat 64 (0x10000 + 8 * 0) = 0x10000#64 := by decide
            rw [h0] at hr2
            have heq := hr2.symm.trans hok2
            exact Result.Ok.inj (EStateM.Result.ok.inj heq).1
          subst heq2
          have hppn2 : (PPN_of_PTE (0x4401#64 : BitVec 64)).toNat = 0x11 := by decide
          rw [hppn2]
          refine ptTreeProtectedAt_39_step.mpr fun idx1 hidx1 => ?_
          have haddr1 : pteEntryAddr 39 0x11 idx1 = physaddr.Physaddr (BitVec.ofNat 64 (0x11000 + 8 * idx1)) := by
            unfold pteEntryAddr; apply congrArg physaddr.Physaddr; apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_ofNat]; omega
          rw [haddr1]
          refine ⟨hpte_out 0x11000 idx1 (Or.inr (Or.inl rfl)) hidx1, fun pte1 s1 hr1 _ _ => ?_⟩
          by_cases hz1 : idx1 = 0
          · subst hz1
            have hok1 : (read_pte (physaddr.Physaddr 0x11000#64) 8).run s0 = .ok (.Ok 0x4801#64) s0 :=
              sv39_read_pte_of_bytes priv leafPte hhtif 0x11000#64 0x4801#64
                (by decide) (Or.inl (by decide)) (sv39Mem_bytes_l1 leafPte)
            have heq1 : pte1 = 0x4801#64 := by
              have h0 : BitVec.ofNat 64 (0x11000 + 8 * 0) = 0x11000#64 := by decide
              rw [h0] at hr1
              have heq := hr1.symm.trans hok1
              exact Result.Ok.inj (EStateM.Result.ok.inj heq).1
            subst heq1
            have hppn1 : (PPN_of_PTE (0x4801#64 : BitVec 64)).toNat = 0x12 := by decide
            rw [hppn1]
            refine ptTreeProtectedAt_39_zero.mpr fun idx0 hidx0 => ?_
            have haddr0 : pteEntryAddr 39 0x12 idx0 = physaddr.Physaddr (BitVec.ofNat 64 (0x12000 + 8 * idx0)) := by
              unfold pteEntryAddr; apply congrArg physaddr.Physaddr; apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_ofNat]; omega
            rw [haddr0]
            exact hpte_out 0x12000 idx0 (Or.inr (Or.inr rfl)) hidx0
          · exfalso
            have hto1 : (BitVec.ofNat 64 (0x11000 + 8 * idx1)).toNat = 0x11000 + 8 * idx1 := by
              simp [BitVec.toNat_ofNat]; omega
            exact sv39_read_pte_no_ok_of_none priv leafPte hhtif _ (by rw [hto1]; omega)
              (Or.inl (by rw [hto1]; omega))
              (sv39Mem_none_outside leafPte _ (by rw [hto1]; omega) (by rw [hto1]; omega) (by rw [hto1]; omega))
              pte1 s1 hr1
        · exfalso
          have hto2 : (BitVec.ofNat 64 (0x10000 + 8 * idx2)).toNat = 0x10000 + 8 * idx2 := by
            simp [BitVec.toNat_ofNat]; omega
          exact sv39_read_pte_no_ok_of_none priv leafPte hhtif _ (by rw [hto2]; omega)
            (Or.inl (by rw [hto2]; omega))
            (sv39Mem_none_outside leafPte _ (by rw [hto2]; omega) (by rw [hto2]; omega) (by rw [hto2]; omega))
            pte2 s2 hr2
  have hpt : PointwiseTranslateOk sbVAddr sbPAddr s0 := by
    intro va ac pa pbmt ep s' hva hrun
    have hmst := sv39_reg_mstatus priv leafPte
    have hsatp := sv39_reg_satp priv leafPte
    have htlb := sv39_reg_tlb priv leafPte
    unfold translateAddr at hrun
    simp only [pure_bind] at hrun
    sail_step hrun => m, sm, hm; rw [(readReg_ok_elim hm).2] at hrun
    sail_step hrun => p, sp, hp; rw [stateEq_cur_privilege s0 p sp hp] at hrun
    sail_step hrun => eff, seff, heff; rw [stateEq_effectivePrivilege ac m p s0 eff seff heff] at hrun
    rw [esm_bind_ok (sv39_translationMode priv leafPte eff)] at hrun
    cases eff with
    | Machine =>
      exfalso
      have hdbg := sv39_reg_dbg priv leafPte
      have hpriv0 := sv39_reg_priv priv leafPte
      have hm_eq : m = bareMstatus := Option.some.inj ((readReg_ok_elim hm).1.symm.trans hmst)
      subst hm_eq
      have hcur_eq : p = priv := by
        unfold cur_privilege at hp
        rw [esm_bind_ok (readReg_eval hdbg)] at hp
        simp only [Bool.false_eq_true, ↓reduceIte, readReg_eval hpriv0] at hp
        exact (EStateM.Result.ok.inj hp).1.symm
      subst hcur_eq
      unfold effectivePrivilege at heff
      simp only [show _get_Mstatus_MPRV bareMstatus = 0#1 by decide,
        show (0#1 == 1#1) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        pure_ok_iff] at heff
      exact absurd heff.1 hpriv_ne_m
    | Supervisor | User =>
      all_goals
        first
          | rw [show (Privilege.Supervisor == Privilege.Machine) = false by decide] at hrun
          | rw [show (Privilege.User == Privilege.Machine) = false by decide] at hrun
        simp only [show (SATPMode.Sv39 == SATPMode.Bare) = false by decide,
          Bool.false_eq_true, ↓reduceIte] at hrun
        have hsw : (satp_mode_width_forwards .Sv39).run s0 = .ok 39 s0 := rfl
        rw [esm_bind_ok hsw] at hrun
        have hgs : (get_satp (39 : Int).toNat).run s0 = .ok 0x8000000000000010#64 s0 :=
          get_satp_39_eval hsatp
        rw [esm_bind_ok hgs] at hrun
        simp only [show ((39 : Int) == 32 || Functions.xlen == 64) = true by decide,
          sail_assert, PreSail.sail_assert, ↓reduceIte, pure_bind] at hrun
        have hcan : ¬ ((bits_of_virtaddr (virtaddr.Virtaddr va) !=
            sign_extend (m := 64) (Sail.BitVec.extractLsb (bits_of_virtaddr (virtaddr.Virtaddr va)) ((39 : Int) - 1).toNat 0)) = true) := by
          change ¬ ((va != sign_extend (m := 64) (Sail.BitVec.extractLsb va 38 0)) = true)
          dsimp only [sbVAddr] at hva
          have hlt : va.toNat < 0x2000 := hva.2
          have : sign_extend (m := 64) (Sail.BitVec.extractLsb va 38 0) = va := by
            apply BitVec.eq_of_toNat_eq
            have hext_to : (Sail.BitVec.extractLsb va 38 0).toNat = va.toNat := by
              simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat]; omega
            have hmsb : (Sail.BitVec.extractLsb va 38 0).msb = false := by
              simp only [BitVec.msb_eq_getLsbD_last, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb]
              simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
            simp [sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq_setWidth_of_msb_false hmsb,
              BitVec.toNat_setWidth, hext_to]; omega
          simp [this]
        rw [ite_eq_right hcan] at hrun
        rw [esm_bind_ok (readReg_eval hmst), esm_bind_ok (readReg_eval hmst)] at hrun
        dsimp only [bits_of_virtaddr] at hrun
        have hvpn : BitVec.setWidth 27
            (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb va ((39 : Int) -i 1).toNat 0) ((39 : Int) -i 1).toNat Functions.pagesize_bits) = 1#27 := by
          dsimp only [sbVAddr] at hva
          apply BitVec.eq_of_toNat_eq
          simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Functions.pagesize_bits]; omega
        rw [translate_sv39_args_eq _ hvpn] at hrun
        unfold translate at hrun
        simp only [bind_assoc] at hrun
        have hlkp : (lookup_TLB 39 (zero_extend (m := 16) (satp_to_asid 0x8000000000000010#64)) 1#27).run s0 =
            .ok none s0 := by
          unfold lookup_TLB
          rw [esm_bind_ok (readReg_eval htlb)]
          simp only [tlb_hash, show (BitVec.toNatInt (Sail.BitVec.extractLsb (1#27 : BitVec 27) 5 0)).toNat = 1 by decide]
          rfl
        rw [esm_bind_ok hlkp] at hrun; dsimp only at hrun
        unfold translate_TLB_miss at hrun
        simp only [show (39 == 32) = false by decide, show (39 == 39) = true by decide,
          Bool.false_eq_true, ↓reduceIte, bind_assoc] at hrun
        rw [EStateM.run_bind, sv39_pt_walk_leaf priv leafPte hhtif hleaf_valid hleaf_not_ptr] at hrun
        cases hperm : (pte_permission_ok ac _ _ _
            (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
            (ext_bits_of_PTE leafPte) init_ext_ptw).run s0 with
        | error e s1 => rw [hperm] at hrun; cases hrun
        | ok res1 s1 =>
          rcases res1 with ⟨ok, ep1⟩
          rw [hperm] at hrun
          cases ok with
          | false =>
            dsimp only at hrun
            simp only [pure_bind] at hrun
            sail_step hrun => _, _, _
            simp at hrun
          | true =>
            dsimp only at hrun
            simp only [bind_assoc] at hrun
            sail_step hrun => pb, spb, hpb
            sail_step hrun => upd, supd, hupd
            rcases upd with ⟨ures, ep2⟩
            cases ures with
            | Err e =>
              dsimp only at hrun
              simp only [pure_bind] at hrun
              sail_step hrun => _, _, _
              simp at hrun
            | Ok opt =>
              have hpa_eq : pa = zero_extend (m := 64)
                  (PPN_of_PTE (k_pte_size := 64) leafPte +++ Sail.BitVec.extractLsb va 11 0) := by
                cases opt with
                | none =>
                  simp only [pure_bind, pure_ok_iff, Result.Ok.injEq, Prod.mk.injEq] at hrun
                  have h := congrArg bits_of_physaddr hrun.1.1.symm
                  dsimp only [bits_of_physaddr] at h
                  rw [h]; apply BitVec.eq_of_toNat_eq
                  simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth,
                    Sail.BitVec.extractLsb, Functions.pagesize_bits]
                  rfl
                | some pte' =>
                  dsimp only at hrun
                  simp only [bind_assoc] at hrun
                  sail_step hrun => _, _, _
                  simp only [pure_bind, pure_ok_iff, Result.Ok.injEq, Prod.mk.injEq] at hrun
                  have h := congrArg bits_of_physaddr hrun.1.1.symm
                  dsimp only [bits_of_physaddr] at h
                  rw [h]; apply BitVec.eq_of_toNat_eq
                  simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth,
                    Sail.BitVec.extractLsb, Functions.pagesize_bits]
                  rfl
              rw [hpa_eq, hleaf_ppn]
              dsimp only [sbVAddr, sbPAddr] at hva ⊢
              have hshl : ∀ a b n : Nat, b < 2 ^ n → (a <<< n) ||| b = a * 2 ^ n + b := by
                intro a b n hb
                induction n generalizing b with
                | zero =>
                  have hb0 : b = 0 := by omega
                  subst hb0; simp
                | succ n ih =>
                  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
                  have hdiv : b / 2 < 2 ^ n := Nat.div_lt_of_lt_mul (hpow ▸ hb)
                  have hstep := ih (b / 2) hdiv
                  apply Nat.eq_of_testBit_eq; intro i
                  cases i with
                  | zero =>
                    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
                      Nat.shiftLeft_eq, hpow, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc,
                      Nat.mul_mod_right, Nat.mul_add_mod]
                    simp
                  | succ i =>
                    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                      Nat.shiftLeft_eq, hpow, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc,
                      Nat.mul_div_right _ (by decide), Nat.mul_add_div (by decide),
                      ← Nat.shiftLeft_eq, ← Nat.testBit_or, hstep, Nat.shiftLeft_eq]
              have hto : (zero_extend (m := 64) ((4#44 : BitVec 44) +++ Sail.BitVec.extractLsb va 11 0)).toNat =
                  4 * 4096 + va.toNat % 4096 := by
                simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth,
                  BitVec.toNat_append, Sail.BitVec.extractLsb, BitVec.extractLsb_toNat,
                  Nat.shiftRight_zero, show (4#44 : BitVec 44).toNat = 4 by decide]
                rw [hshl 4 (va.toNat % 4096) 12 (by omega)]
                omega
              rw [hto]; omega
  refine ⟨hprot, hpt, ?_⟩
  rw [emptyTlbState_sv39]
  exact hpt

private theorem sv39_translate_read_1000 (priv : Privilege) (leafPte : BitVec 64)
    (hhtif : plat_enable_htif () = false)
    (hleaf_valid : (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
        (ext_bits_of_PTE leafPte)).run (sv39StateWithLeaf priv leafPte) =
        .ok false (sv39StateWithLeaf priv leafPte))
    (hleaf_not_ptr : pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) = false)
    (hleaf_A : _get_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) = 1#1)
    (hleaf_D : _get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) = 1#1)
    (hleaf_U_user : priv = .User → _get_PTE_Flags_U (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) = 1#1)
    (hleaf_U_sup : priv = .Supervisor → _get_PTE_Flags_U (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) = 0#1)
    (hleaf_R : _get_PTE_Flags_R (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) = 1#1)
    (hleaf_ext : ext_bits_of_PTE leafPte = some 0#10)
    (hpriv_ne_m : (priv == .Machine) = false)
    (pa_base : BitVec 44) (hppn : PPN_of_PTE (k_pte_size := 64) leafPte = pa_base) :
    let s0 := sv39StateWithLeaf priv leafPte
    ∃ ep, (translateAddr (virtaddr.Virtaddr 0x1000#64) (.Read .Data)).run s0 =
      .ok (.Ok (physaddr.Physaddr (zero_extend (m := 64) (pa_base +++ 0#12)), .PMA, ep)) s0 := by
  intro s0
  have hdbg := sv39_reg_dbg priv leafPte
  have hpriv0 := sv39_reg_priv priv leafPte
  have hmst := sv39_reg_mstatus priv leafPte
  have hsatp := sv39_reg_satp priv leafPte
  have htlb := sv39_reg_tlb priv leafPte
  have hcur : (cur_privilege ()).run s0 = .ok priv s0 := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact readReg_eval hpriv0
  have heff : (effectivePrivilege (.Read .Data) bareMstatus priv).run s0 = .ok priv s0 := by
    unfold effectivePrivilege
    simp only [show _get_Mstatus_MPRV bareMstatus = 0#1 by decide,
      show (0#1 == 1#1) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hperm_ok : ∃ ep', (pte_permission_ok (.Read .Data) priv false false
      (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0))
      (ext_bits_of_PTE leafPte) init_ext_ptw).run s0 = .ok (true, ep') s0 := by
    unfold pte_permission_ok pte_rwxu_permission_ok
    rw [hleaf_ext]
    cases priv with
    | Machine => cases hpriv_ne_m
    | User =>
      refine ⟨init_ext_ptw, ?_⟩
      simp only [hleaf_A, hleaf_D, hleaf_U_user rfl, hleaf_R,
        isTaggedWrite, isTaggedRead, isWriteAc, Mk_PTE_RVY, _get_PTE_Ext_rvy,
        pure_bind, bind_assoc, Bool.true_and, beq_self_eq_true]
      rw [esm_bind_ok (readReg_eval hmst)]
      simp only [show _get_Mstatus_YRGE bareMstatus = 0#1 by decide,
        beq_self_eq_true, ↓reduceIte, Bool.and_false, Bool.false_eq_true]
      rfl
    | Supervisor =>
      refine ⟨init_ext_ptw, ?_⟩
      simp only [hleaf_A, hleaf_D, hleaf_U_sup rfl, hleaf_R,
        isTaggedWrite, isTaggedRead, isWriteAc, Mk_PTE_RVY, _get_PTE_Ext_rvy,
        pure_bind, bind_assoc, Bool.true_and, beq_self_eq_true]
      rw [esm_bind_ok (readReg_eval hmst)]
      simp only [show _get_Mstatus_YRGE bareMstatus = 0#1 by decide,
        beq_self_eq_true, ↓reduceIte, Bool.and_false, Bool.false_eq_true]
      rfl
  obtain ⟨ep', hpok⟩ := hperm_ok
  have hupd_none : (update_pte 8 (physaddr.Physaddr 0x12008#64) leafPte (.Read .Data) ep').run s0 =
      .ok (.Ok none, ep') s0 := by
    have hup1 : (updated_pte_bits leafPte (.Read .Data)).run s0 = .ok none s0 := by
      unfold updated_pte_bits
      have hnew : Sail.BitVec.updateSubrange leafPte 7 0
          (_update_PTE_Flags_D (_update_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) 1#1)
            (_get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) ||| bool_to_bits false)) =
          leafPte := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hA6 : leafPte.getLsbD 6 = true := by
          simpa [_get_PTE_Flags_A, Mk_PTE_Flags, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb]
            using congrArg (fun b : BitVec 1 => b.getLsbD 0) hleaf_A
        have hD7 : leafPte.getLsbD 7 = true := by
          simpa [_get_PTE_Flags_D, Mk_PTE_Flags, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb]
            using congrArg (fun b : BitVec 1 => b.getLsbD 0) hleaf_D
        have hflags_eq : _update_PTE_Flags_D (_update_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) 1#1)
            (_get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb leafPte 7 0)) ||| bool_to_bits false) =
            Sail.BitVec.extractLsb leafPte 7 0 := by
          apply BitVec.eq_of_getLsbD_eq
          intro j hj
          match j, hj with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
            simp [_update_PTE_Flags_D, _update_PTE_Flags_A, Mk_PTE_Flags,
              Sail.BitVec.updateSubrange, BitVec.updateSubrange']
          | 6, _ =>
            simp [_update_PTE_Flags_D, _update_PTE_Flags_A, Mk_PTE_Flags,
              Sail.BitVec.updateSubrange, BitVec.updateSubrange',
              Sail.BitVec.extractLsb, hA6]
          | 7, _ =>
            simp [_update_PTE_Flags_D, _update_PTE_Flags_A, Mk_PTE_Flags,
              Sail.BitVec.updateSubrange, BitVec.updateSubrange',
              _get_PTE_Flags_D, bool_to_bits, Sail.BitVec.extractLsb, hD7]
        rw [hflags_eq]
        by_cases h8 : i ≤ 7
        · simp [Sail.BitVec.updateSubrange, BitVec.updateSubrange', Sail.BitVec.extractLsb, hi]
          have hb : (i ≤b 7) = true := decide_eq_true h8
          rw [hb]; cases leafPte[i] <;> simp
        · have hm : (18446744073709551360#64 : BitVec 64).getLsbD i = true := by
            have hall : ∀ j : Fin 64, 7 < j.val → (18446744073709551360#64 : BitVec 64).getLsbD j.val = true := by decide
            exact hall ⟨i, hi⟩ (by dsimp only; omega)
          have hext_f : (Sail.BitVec.extractLsb leafPte 7 0).getLsbD i = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          simp [Sail.BitVec.updateSubrange, BitVec.updateSubrange', hm, hext_f]
      simp only [pure_bind, hnew, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hup2 : (updated_cheri_pte_bits leafPte (.Read .Data)).run s0 = .ok none s0 := by
      unfold updated_cheri_pte_bits
      rw [hleaf_ext]
      simp only [isTaggedWrite, _root_.andM, toBool, pure_bind, Bool.false_eq_true, ↓reduceIte]
      rfl
    unfold update_pte SailME.run PreSail.PreSailME.run
    simp only [bind_assoc]
    rw [EStateM.run_bind]
    rw [exceptT_bind_ok (exceptT_lift_ok hup1)]
    dsimp only
    simp only [bind_assoc]
    rw [exceptT_bind_ok (exceptT_lift_ok hup2)]
    dsimp only
    rw [exceptT_bind_err (show (ExceptT.run (SailME.throw (Ok none, ep') : SailME (Result (Option (BitVec 64)) PTW_Error × ext_ptw) (BitVec 64 × Option CheriPageAccess))).run s0 = .ok (.error (.inr (Ok none, ep'))) s0 from rfl)]
    rfl
  refine ⟨ep', ?_⟩
  unfold translateAddr
  simp only [pure_bind]
  rw [esm_bind_ok (readReg_eval hmst), esm_bind_ok hcur, esm_bind_ok heff,
      esm_bind_ok (sv39_translationMode priv leafPte priv)]
  simp only [hpriv_ne_m, Bool.false_eq_true, ↓reduceIte,
    show (SATPMode.Sv39 == SATPMode.Bare) = false by decide]
  have hsw : (satp_mode_width_forwards .Sv39).run s0 = .ok 39 s0 := rfl
  rw [esm_bind_ok hsw]
  have hgs : (get_satp (39 : Int).toNat).run s0 = .ok 0x8000000000000010#64 s0 :=
    get_satp_39_eval hsatp
  rw [esm_bind_ok hgs]
  simp only [show ((39 : Int) == 32 || Functions.xlen == 64) = true by decide,
    sail_assert, PreSail.sail_assert, ↓reduceIte, pure_bind]
  have hcan : ¬ ((bits_of_virtaddr (virtaddr.Virtaddr 0x1000#64) !=
      sign_extend (m := 64) (Sail.BitVec.extractLsb (bits_of_virtaddr (virtaddr.Virtaddr 0x1000#64)) ((39 : Int) - 1).toNat 0)) = true) := by
    decide
  rw [ite_eq_right hcan]
  rw [esm_bind_ok (readReg_eval hmst), esm_bind_ok (readReg_eval hmst)]
  dsimp only [bits_of_virtaddr]
  have hvpn : BitVec.setWidth 27
      (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (0x1000#64 : BitVec 64) ((39 : Int) -i 1).toNat 0) ((39 : Int) -i 1).toNat Functions.pagesize_bits) = 1#27 := by
    simp only [Functions.pagesize_bits]; decide
  rw [translate_sv39_args_eq _ hvpn]
  have htlb_miss : (lookup_TLB 39 (zero_extend (m := 16) (satp_to_asid 0x8000000000000010#64)) 1#27).run s0 =
      .ok none s0 := by
    unfold lookup_TLB
    rw [esm_bind_ok (readReg_eval htlb)]
    simp only [tlb_hash, show (BitVec.toNatInt (Sail.BitVec.extractLsb (1#27 : BitVec 27) 5 0)).toNat = 1 by decide]
    rfl
  unfold translate
  simp only [bind_assoc]
  rw [esm_bind_ok htlb_miss]; dsimp only
  unfold translate_TLB_miss
  simp only [show (39 == 32) = false by decide, show (39 == 39) = true by decide,
    Bool.false_eq_true, ↓reduceIte,
    show (_get_Mstatus_MXR bareMstatus == 1#1) = false by decide,
    show (_get_Mstatus_SUM bareMstatus == 1#1) = false by decide,
    bind_assoc]
  rw [esm_bind_ok (by
    rw [sv39_pt_walk_leaf priv leafPte hhtif hleaf_valid hleaf_not_ptr (.Read .Data) priv false false, hpok])]
  dsimp only
  simp only [bind_assoc]
  have hpbmt : (get_pte_pbmt (ext_bits_of_PTE leafPte)).run s0 = .ok .PMA s0 := by
    unfold get_pte_pbmt; rw [hleaf_ext]; rfl
  rw [esm_bind_ok hpbmt]
  have hupd_none' : (update_pte (if (39 == 32) = true then 4 else 8) (physaddr.Physaddr 0x12008#64)
      (BitVec.setWidth ((if (39 == 32) = true then 4 else 8) * 8) leafPte) (.Read .Data) ep').run s0 =
      .ok (.Ok none, ep') s0 := by
    have hsw64 : (BitVec.setWidth 64 leafPte : BitVec 64) = leafPte := by simp
    have hgo : ∀ (p : BitVec 64), p = leafPte →
        (update_pte 8 (physaddr.Physaddr 0x12008#64) p (.Read .Data) ep').run s0 = .ok (.Ok none, ep') s0 := by
      intro p hp; subst hp; exact hupd_none
    exact hgo _ hsw64
  rw [esm_bind_ok hupd_none']; dsimp only
  simp only [pure_bind, hppn]
  have hoff : zero_extend (m := 64)
      (pa_base +++ Sail.BitVec.extractLsb (0x1000#64 : BitVec 64) ((Functions.pagesize_bits : Int) -i 1).toNat 0) =
      zero_extend (m := 64) (pa_base +++ 0#12) := by
    apply BitVec.eq_of_toNat_eq
    simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth,
      Sail.BitVec.extractLsb, Functions.pagesize_bits]
    rfl
  rw [hoff]
  rfl

/-- Test 2: Concrete 3-level Sv39 witness mapping `[0x1000, 0x2000)` to `[0x4000, 0x5000)`. -/
theorem sv39_three_level_vmem_witness
    (hhtif : plat_enable_htif () = false) :
    let s0 := sv39StateWithLeaf .User 0x10DF#64
    InitialVmemSafe sbVAddr sbPAddr s0 ∧
    ∃ ep, (translateAddr (virtaddr.Virtaddr 0x1000#64) (.Read .Data)).run s0 =
      .ok (.Ok (physaddr.Physaddr 0x4000#64, .PMA, ep)) s0 := by
  have hval : (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x10DF#64 7 0))
      (ext_bits_of_PTE 0x10DF#64)).run (sv39StateWithLeaf .User 0x10DF#64) =
      .ok false (sv39StateWithLeaf .User 0x10DF#64) :=
    sv39_pte_invalid_false .User 0x10DF#64 0x10DF#64 (by decide) (by decide) (fun h => by cases h) (by decide)
  refine ⟨sv39_vmem_safe_of_leaf .User 0x10DF#64 (by intro h; cases h) hhtif hval (by decide) (by decide), ?_⟩
  obtain ⟨ep, he⟩ := sv39_translate_read_1000 .User 0x10DF#64 hhtif hval (by decide)
    (by decide) (by decide) (fun _ => by decide) (fun h => by cases h) (by decide) (by decide) (by decide) 4#44 (by decide)
  rw [show (zero_extend (m := 64) ((4#44 : BitVec 44) +++ 0#12) : BitVec 64) = 0x4000#64 by decide] at he
  exact ⟨ep, he⟩

/-- Test 3: Corrupting the Sv39 leaf PTE at `0x12008` from `0x10DF#64` to `0x14DF#64`
    causes `0x1000#64` to translate to `0x5000#64 ∉ sbPAddr`. -/
theorem sv39_corrupted_pte_escapes_sandbox
    (hhtif : plat_enable_htif () = false) :
    let s_bad := sv39StateWithLeaf .User 0x14DF#64
    ∃ ep,
      (translateAddr (virtaddr.Virtaddr 0x1000#64) (.Read .Data)).run s_bad =
        .ok (.Ok (physaddr.Physaddr 0x5000#64, .PMA, ep)) s_bad ∧
      ¬ sbPAddr 0x5000#64 := by
  have hval : (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x14DF#64 7 0))
      (ext_bits_of_PTE 0x14DF#64)).run (sv39StateWithLeaf .User 0x14DF#64) =
      .ok false (sv39StateWithLeaf .User 0x14DF#64) :=
    sv39_pte_invalid_false .User 0x14DF#64 0x14DF#64 (by decide) (by decide) (fun h => by cases h) (by decide)
  obtain ⟨ep, he⟩ := sv39_translate_read_1000 .User 0x14DF#64 hhtif hval (by decide)
    (by decide) (by decide) (fun _ => by decide) (fun h => by cases h) (by decide) (by decide) (by decide) 5#44 (by decide)
  rw [show (zero_extend (m := 64) ((5#44 : BitVec 44) +++ 0#12) : BitVec 64) = 0x5000#64 by decide] at he
  exact ⟨ep, he, fun h => by dsimp only [sbPAddr] at h; simp at h⟩

/-- Test 4: Concrete S-mode Bare witness and 3-level Sv39 witness (`U = 0`,
    `leafPte = 0x10CF#64`) satisfy `InitialVmemSafe` and translate `0x1000#64` to `0x4000#64`. -/
theorem supervisor_bare_and_sv39_vmem_witness
    (hhtif : plat_enable_htif () = false) :
    let s_bare : State := bareState .Supervisor
    let s_sv39 := sv39StateWithLeaf .Supervisor 0x10CF#64
    InitialVmemSafe sbPAddr sbPAddr s_bare ∧
    InitialVmemSafe sbVAddr sbPAddr s_sv39 ∧
    ∃ ep, (translateAddr (virtaddr.Virtaddr 0x1000#64) (.Read .Data)).run s_sv39 =
      .ok (.Ok (physaddr.Physaddr 0x4000#64, .PMA, ep)) s_sv39 := by
  intro s_bare s_sv39
  have hbare : InitialVmemSafe sbPAddr sbPAddr s_bare :=
    initialVmemSafe_of_bare sbPAddr s_bare (translationMode_of_bare_regs s_bare
      (by simp [s_bare, bareState, Std.ExtDHashMap.get?_insert])
      (by simp [s_bare, bareState]))
  have hval : (pte_is_invalid (Mk_PTE_Flags (Sail.BitVec.extractLsb 0x10CF#64 7 0))
      (ext_bits_of_PTE 0x10CF#64)).run s_sv39 = .ok false s_sv39 :=
    sv39_pte_invalid_false .Supervisor 0x10CF#64 0x10CF#64 (by decide) (by decide) (fun h => by cases h) (by decide)
  have hsv39 := sv39_vmem_safe_of_leaf .Supervisor 0x10CF#64 (by intro h; cases h) hhtif hval (by decide) (by decide)
  obtain ⟨ep, he⟩ := sv39_translate_read_1000 .Supervisor 0x10CF#64 hhtif hval (by decide)
    (by decide) (by decide) (fun h => by cases h) (fun _ => by decide) (by decide) (by decide) (by decide) 4#44 (by decide)
  rw [show (zero_extend (m := 64) ((4#44 : BitVec 44) +++ 0#12) : BitVec 64) = 0x4000#64 by decide] at he
  exact ⟨hbare, hsv39, ep, he⟩

end CheriProofs.Tests.VmemIsolation
