/-
  CheriProofs.AsrEnforcement
  ==========================
  Formal proofs of exact RISC-V CHERI (RVY) Access System Registers (`PCC.ASR`)
  enforcement against the authoritative RVY specification
  (`riscv-unpriv-integration.adoc:501-524`, `riscv-priv-integration.adoc:663`).

  Main results:
  1. `pcc_access_system_regs` / `ext_check_system_priv`: exact equivalence and
     state preservation.
  2. `execute_MRET_without_asr_illegal` & `execute_SRET_without_asr_illegal`:
     `MRET` and `SRET` ALWAYS trap with `Illegal_Instruction` and leave state
     untouched whenever `PCC.ASR = false`.
  3. `execute_CBO_INVAL_without_asr_illegal`: `CBO.INVAL` ALWAYS traps with
     `Illegal_Instruction` and leaves state untouched whenever `PCC.ASR = false`,
     EVEN when `menvcfg.CBIE`/`senvcfg.CBIE` degrades `CBO.INVAL` to a flush
     (`CBOP_INVAL_FLUSH`). By contrast, `CBO.CLEAN` and `CBO.FLUSH` skip the
     `PCC.ASR` check entirely.
  4. `is_zstid_csr_iff`, `check_CSR_ASR_iff`, `check_CSR_ASR_four_classes`,
     `check_CSR_without_asr_false`, `doCSR_without_asr_illegal`,
     `execute_CSRReg_without_asr_illegal`, `execute_CSRImm_without_asr_illegal`:
     exact 4-class RVY CSR `ASR` characterization:
     - `utidc` (`0x07F`), `stidc` (`0x17F`), `mtidc` (`0x37F`) WRITES require `ASR`;
     - `utidc`, `stidc`, `mtidc` READS do NOT require `ASR`;
     - all other non-User CSRs (`csrPriv csr ≠ 0b00#2`) require `ASR` for both
       reads and writes;
     - all other User CSRs (`csrPriv csr = 0b00#2`, e.g. `ddc`, `fcsr`) do NOT
       require `ASR`.
  5. `execute_WFI_independent_of_asr` & `execute_SFENCE_SINVAL_VMA_independent_of_asr`:
     positive confirmation that `WFI`, `SFENCE.VMA`, and `SINVAL.VMA` do NOT
     check `PCC.ASR` (matching the RVY specification).
-/

import CheriProofs.StateTransitions
import LeanRV64D.RiscvInstsEnd

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 0. Local Read-Only Stepping Helpers -/

private theorem stateEq_encdec_cbie_backwards (v : BitVec 2) :
    StateEq (encdec_cbie_backwards v) := by
  unfold encdec_cbie_backwards
  split <;> first | exact StateEq.pure _ | exact StateEq.internal_error _ _ _

private theorem stateEq_cbop_priv_check (p : Privilege) : StateEq (cbop_priv_check p) := by
  unfold cbop_priv_check
  refine StateEq.bind (StateEq.bind (StateEq.readReg Register.menvcfg) fun _ => stateEq_encdec_cbie_backwards _) fun _ => ?_
  refine StateEq.bind ?_ fun _ => by split <;> exact StateEq.pure _
  refine StateEq.bind (stateEq_currentlyEnabled .Ext_S) fun b => by
    cases b
    · exact StateEq.bind (StateEq.readReg Register.menvcfg) fun _ => stateEq_encdec_cbie_backwards _
    · exact StateEq.bind (StateEq.readReg Register.senvcfg) fun _ => stateEq_encdec_cbie_backwards _

/-! ### 1. `pcc_access_system_regs` and `ext_check_system_priv` -/

theorem ext_check_system_priv_eq :
    ext_check_system_priv () = pcc_access_system_regs () := rfl

/-! ### 2. `MRET` and `SRET` Exact ASR Enforcement -/

/-- **`MRET` ASR Enforcement**: Whenever `pcc_access_system_regs` returns `false`,
    `execute_MRET` ALWAYS traps with `Illegal_Instruction ()` and leaves the entire
    architectural state `s` unchanged (regardless of privilege mode, `mstatus`, or `mepc_y`). -/
theorem execute_MRET_without_asr_illegal (s : State) (res : ExecutionResult) (s' : State)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (execute_MRET ()).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold execute_MRET at hrun
  sail_step hrun => p, s0, hp
  have hs0 := stateEq_cur_privilege s p s0 hp; rw [hs0] at hrun
  sail_step hrun => cond, s1, hcond
  have hcond_true : cond = true ∧ s1 = s := by
    rcases orM_ok_elim hcond with ⟨hpriv, hc⟩ | ⟨s2, hpriv, hasr⟩
    · exact ⟨hc, (pure_ok_iff.mp hpriv).2.symm⟩
    · have hs2 := (pure_ok_iff.mp hpriv).2.symm; rw [hs2] at hasr
      sail_step hasr => a, sa, ha
      rw [ext_check_system_priv_eq, hno_asr] at ha
      cases ha
      obtain ⟨hc, hsa⟩ := pure_ok_iff.mp hasr
      exact ⟨hc.symm, hsa.symm⟩
  obtain ⟨rfl, hs1⟩ := hcond_true
  rw [hs1] at hrun
  simp only [↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

/-- **`SRET` ASR Enforcement**: Whenever `pcc_access_system_regs` returns `false`,
    `execute_SRET` ALWAYS traps with `Illegal_Instruction ()` and leaves the entire
    architectural state `s` unchanged (even in M-mode or S-mode with `TSR = 0`). -/
theorem execute_SRET_without_asr_illegal (s : State) (res : ExecutionResult) (s' : State)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (execute_SRET ()).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold execute_SRET at hrun
  sail_step hrun => cond, s1, hcond
  have hfirst_eq : StateEq (do
      match (← cur_privilege ()) with
      | .User => Pure.pure true
      | .Supervisor =>
        (Pure.pure (Functions.not (← currentlyEnabled .Ext_S))) <||>
        (do Pure.pure (_get_Mstatus_TSR (← readReg Register.mstatus) == 1#1))
      | .Machine => Pure.pure (Functions.not (← currentlyEnabled .Ext_S))) := by
    refine StateEq.bind stateEq_cur_privilege fun p => ?_
    cases p with
    | User => exact StateEq.pure _
    | Machine => exact StateEq.bind (stateEq_currentlyEnabled .Ext_S) fun _ => StateEq.pure _
    | Supervisor =>
      exact StateEq.bind (stateEq_currentlyEnabled .Ext_S) fun _ =>
        StateEq.orM (StateEq.pure _)
          (StateEq.bind (StateEq.readReg Register.mstatus) fun _ => StateEq.pure _)
  have hcond_true : cond = true ∧ s1 = s := by
    rcases orM_ok_elim hcond with ⟨h1, hc⟩ | ⟨s0, h1, hasr⟩
    · exact ⟨hc, hfirst_eq s true s1 h1⟩
    · have hs0 := hfirst_eq s false s0 h1; rw [hs0] at hasr
      sail_step hasr => a, sa, ha
      rw [ext_check_system_priv_eq, hno_asr] at ha
      cases ha
      obtain ⟨hc, hsa⟩ := pure_ok_iff.mp hasr
      exact ⟨hc.symm, hsa.symm⟩
  obtain ⟨rfl, hs1⟩ := hcond_true
  rw [hs1] at hrun
  simp only [↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

/-! ### 3. `CBO.INVAL` vs `CBO.CLEAN` / `CBO.FLUSH` ASR Enforcement -/

private theorem process_clean_inval_cbo_inval_without_asr_illegal
    (rs1 : regidx) (cbop : cbop_zicbom) (s : State) (res : ExecutionResult) (s' : State)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (process_clean_inval rs1 cbop .CBO_INVAL).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold process_clean_inval at hrun
  sail_step hrun => v, s1, hv
  have hs1 := stateEq_rX_bits rs1 s v s1 hv; rw [hs1] at hrun
  dsimp only at hrun
  sail_step hrun => cond, s2, hcond
  have hcond_true : cond = true ∧ s2 = s := by
    rcases andM_ok_elim hcond with ⟨hf, _⟩ | ⟨s0, ht, hasr⟩
    · have h1 := (pure_ok_iff.mp hf).1
      have hbeq : (cbop_zicbom.CBO_INVAL == cbop_zicbom.CBO_INVAL) = true := by decide
      rw [hbeq] at h1; cases h1
    · have hs0 := (pure_ok_iff.mp ht).2.symm; rw [hs0] at hasr
      sail_step hasr => a, sa, ha
      rw [ext_check_system_priv_eq, hno_asr] at ha
      cases ha
      obtain ⟨hc, hsa⟩ := pure_ok_iff.mp hasr
      exact ⟨hc.symm, hsa.symm⟩
  obtain ⟨rfl, hs2⟩ := hcond_true
  rw [hs2] at hrun
  simp only [↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

/-- **`CBO.INVAL` ASR Enforcement**: Whenever `pcc_access_system_regs` returns `false`,
    `execute_ZICBOM .CBO_INVAL rs1` ALWAYS traps with `Illegal_Instruction ()` and leaves
    state `s` untouched — INCLUDING when `menvcfg.CBIE` / `senvcfg.CBIE` degrades
    `CBO.INVAL` to a flush (`CBOP_INVAL_FLUSH`). -/
theorem execute_CBO_INVAL_without_asr_illegal
    (rs1 : regidx) (s : State) (res : ExecutionResult) (s' : State)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (execute_ZICBOM .CBO_INVAL rs1).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold execute_ZICBOM at hrun
  dsimp only at hrun
  sail_step hrun => p, s1, hp
  have hs1 := stateEq_cur_privilege s p s1 hp; rw [hs1] at hrun
  sail_step hrun => chk, s2, hchk
  have hs2 := stateEq_cbop_priv_check p s chk s2 hchk; rw [hs2] at hrun
  cases chk with
  | CBOP_ILLEGAL =>
    obtain ⟨hr, hs⟩ := pure_ok_iff.mp hrun; exact ⟨hr.symm, hs.symm⟩
  | CBOP_ILLEGAL_VIRTUAL => exact absurd hrun internal_error_not_ok
  | CBOP_INVAL_INVAL => exact process_clean_inval_cbo_inval_without_asr_illegal rs1 .CBO_INVAL s res s' hno_asr hrun
  | CBOP_INVAL_FLUSH => exact process_clean_inval_cbo_inval_without_asr_illegal rs1 .CBO_FLUSH s res s' hno_asr hrun

/-- **`CBO.CLEAN` / `CBO.FLUSH` Do Not Require `PCC.ASR`**:
    For `cbop_orig ∈ {.CBO_CLEAN, .CBO_FLUSH}`, the ASR guard in `process_clean_inval`
    short-circuits to `false` without reading `PCC`, proceeding directly to
    `ext_data_get_addr` with `AccessType.Cache .CleanFlush` (matching `cbo.clean.adoc`). -/
theorem process_clean_inval_clean_flush_skips_asr
    (rs1 : regidx) (cbop cbop_orig : cbop_zicbom)
    (hne : cbop_orig = .CBO_CLEAN ∨ cbop_orig = .CBO_FLUSH)
    (s : State) (rs1_val : BitVec 64)
    (hrs1 : (rX_bits rs1).run s = .ok rs1_val s)
    (e : ExtDataErr)
    (herr :
      let cache_block_size := (2 ^i plat_cache_block_size_exp)
      let negative_offset :=
        ((rs1_val &&& (Complement.complement
          (zero_extend (m := 64) (ones (n := plat_cache_block_size_exp))))) - rs1_val)
      (ext_data_get_addr rs1 negative_offset (.Cache .CleanFlush) cache_block_size).run s =
        .ok (.Ext_DataAddr_Error e) s) :
    (process_clean_inval rs1 cbop cbop_orig).run s = .ok (.Ext_DataAddr_Check_Failure e) s := by
  unfold process_clean_inval
  rw [esm_bind_ok hrs1]
  rcases hne with rfl | rfl
  · have hneq : (cbop_zicbom.CBO_CLEAN == cbop_zicbom.CBO_INVAL) = false := by decide
    dsimp only
    simp only [hneq, andM, toBool, pure_bind, Bool.false_eq_true, ↓reduceIte]
    rw [esm_bind_ok herr]; rfl
  · have hneq : (cbop_zicbom.CBO_FLUSH == cbop_zicbom.CBO_INVAL) = false := by decide
    dsimp only
    simp only [hneq, andM, toBool, pure_bind, Bool.false_eq_true, ↓reduceIte]
    rw [esm_bind_ok herr]; rfl

/-! ### 4. Complete 4-Class `check_CSR_ASR` & End-to-End `doCSR` Enforcement -/

private theorem nat_toHex_ne_tidc (n : Nat) :
    Nat.toHex n ≠ "mtidc" ∧ Nat.toHex n ≠ "stidc" ∧ Nat.toHex n ≠ "utidc" := by
  unfold Nat.toHex
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; have h1 := congrArg String.toList h; simp at h1)

private theorem hex_bits_12_forwards_ne_tidc (reg : BitVec 12) (s : State) :
    ∃ str, (hex_bits_12_forwards reg).run s = .ok str s ∧
      str ≠ "mtidc" ∧ str ≠ "stidc" ∧ str ≠ "utidc" := by
  unfold hex_bits_12_forwards hex_bits_forwards_matches hex_bits_forwards
  have hlen : Sail.BitVec.length reg = 12 := rfl
  simp only [hlen, ↓reduceIte]
  refine ⟨Int.toHex (BitVec.toNatInt reg), rfl, ?_⟩
  change Nat.toHex reg.toNat ≠ "mtidc" ∧ Nat.toHex reg.toNat ≠ "stidc" ∧ Nat.toHex reg.toNat ≠ "utidc"
  exact nat_toHex_ne_tidc reg.toNat

private theorem eq_ndrec_symm_const {α β : Type} {x y : α} (v : β) (h : x = y) :
    @Eq.ndrec_symm α y (fun _ => β) v x h = v := by
  subst h; rfl

private theorem dite_eq_prop {α β : Type} {P : β → Prop} {x y : α} [Decidable (x = y)]
    {a : x = y → β} {b : ¬(x = y) → β} (ha : ∀ h, P (a h)) (hb : ∀ h, P (b h)) :
    P (dite (x = y) a b) := by
  by_cases h : x = y
  · simp only [h, ↓reduceDIte]; exact ha h
  · simp only [h, ↓reduceDIte]; exact hb h

set_option maxRecDepth 2000 in
private theorem csr_name_map_forwards_ne_tidc (csr : BitVec 12) (s : State)
    (hc1 : csr ≠ 0x37F#12) (hc2 : csr ≠ 0x17F#12) (hc3 : csr ≠ 0x07F#12) :
    ∃ str, (csr_name_map_forwards csr).run s = .ok str s ∧
      str ≠ "mtidc" ∧ str ≠ "stidc" ∧ str ≠ "utidc" := by
  let P : SailM String → Prop := fun m =>
    ∃ str, m.run s = .ok str s ∧ str ≠ "mtidc" ∧ str ≠ "stidc" ∧ str ≠ "utidc"
  change P (csr_name_map_forwards csr)
  unfold csr_name_map_forwards csr_name_map_forwards.match_1
  have hbase : P (hex_bits_12_forwards csr) := hex_bits_12_forwards_ne_tidc csr s
  repeat (first
    | exact hbase
    | refine dite_eq_prop (P := P)
        (fun h_eq => by
          first
            | exact absurd h_eq hc1
            | exact absurd h_eq hc2
            | exact absurd h_eq hc3
            | (rw [eq_ndrec_symm_const _ h_eq]; dsimp only [P]; exact ⟨_, rfl, by decide⟩))
        (fun _ => ?_))

/-- Exact characterization of `is_zstid_csr`:
    For EVERY 12-bit CSR address `csr`, `is_zstid_csr csr` leaves state unchanged
    and returns `true` iff `csr ∈ {0x37F (mtidc), 0x17F (stidc), 0x07F (utidc)}`. -/
theorem is_zstid_csr_iff (csr : BitVec 12) (s : State) :
    (is_zstid_csr csr).run s =
      .ok ((csr == 0x37F#12) || (csr == 0x17F#12) || (csr == 0x07F#12)) s := by
  by_cases hc1 : csr = 0x37F#12
  · subst hc1; rfl
  by_cases hc2 : csr = 0x17F#12
  · subst hc2; rfl
  by_cases hc3 : csr = 0x07F#12
  · subst hc3; rfl
  have hrhs : ((csr == 0x37F#12) || (csr == 0x17F#12) || (csr == 0x07F#12)) = false := by
    simp [beq_false_of_ne hc1, beq_false_of_ne hc2, beq_false_of_ne hc3]
  rw [hrhs]
  obtain ⟨str, hstr, hm, hs, hu⟩ := csr_name_map_forwards_ne_tidc csr s hc1 hc2 hc3
  unfold is_zstid_csr
  rw [esm_bind_ok hstr]
  simp only [beq_false_of_ne hm, orM_pure_false]
  rw [esm_bind_ok hstr]
  simp only [beq_false_of_ne hs, orM_pure_false]
  rw [esm_bind_ok hstr]
  simp only [beq_false_of_ne hu]; rfl

/-- Helper predicate: true iff `csr` is one of the three `Zstid` CSRs
    (`mtidc = 0x37F`, `stidc = 0x17F`, `utidc = 0x07F`). -/
def isZstidCsrAddr (csr : BitVec 12) : Bool :=
  (csr == 0x37F#12) || (csr == 0x17F#12) || (csr == 0x07F#12)

/-- Helper predicate: exact RVY spec condition for when accessing `csr` with
    write flag `isWrite` requires `PCC.ASR = true`:
    - `utidc` / `stidc` / `mtidc`: required iff `isWrite = true` (NOT for reads);
    - all other CSRs: required iff `csrPriv csr ≠ 0b00#2` (non-User CSRs). -/
def csrRequiresAsr (csr : BitVec 12) (isWrite : Bool) : Bool :=
  if isZstidCsrAddr csr then isWrite else !(check_CSR_priv csr Privilege.User)

/-- **Exact 4-Class `check_CSR_ASR` Specification**:
    For EVERY 12-bit CSR address `csr` and write flag `isWrite`, when
    `(pcc_access_system_regs ()).run s = .ok hasAsr s`, `check_CSR_ASR csr isWrite`
    leaves state unchanged and returns `hasAsr || !(csrRequiresAsr csr isWrite)`. -/
theorem check_CSR_ASR_iff (csr : BitVec 12) (isWrite : Bool) (s : State) (hasAsr : Bool)
    (hasr : (pcc_access_system_regs ()).run s = .ok hasAsr s) :
    (check_CSR_ASR csr isWrite).run s = .ok (hasAsr || !(csrRequiresAsr csr isWrite)) s := by
  unfold check_CSR_ASR csrRequiresAsr isZstidCsrAddr
  rw [esm_bind_ok (is_zstid_csr_iff csr s)]
  cases ((csr == 0x37F#12) || (csr == 0x17F#12) || (csr == 0x07F#12)) <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Functions.not]
    rw [esm_bind_ok hasr]
    rfl)

/-- Corollary for the 4 explicit RVY CSR classes:
    1. `utidc`/`stidc`/`mtidc` writes require `PCC.ASR = true`.
    2. `utidc`/`stidc`/`mtidc` reads NEVER require `PCC.ASR`.
    3. Non-`zstid`, non-User CSRs (`csrPriv csr ≠ 0b00#2`) ALWAYS require `PCC.ASR`.
    4. Non-`zstid`, User CSRs (`csrPriv csr = 0b00#2`, e.g., `ddc`, `fcsr`) NEVER require `PCC.ASR`. -/
theorem check_CSR_ASR_four_classes (s : State) (hasAsr : Bool)
    (hasr : (pcc_access_system_regs ()).run s = .ok hasAsr s) :
    ((check_CSR_ASR 0x07F#12 true).run s = .ok hasAsr s ∧
     (check_CSR_ASR 0x17F#12 true).run s = .ok hasAsr s ∧
     (check_CSR_ASR 0x37F#12 true).run s = .ok hasAsr s) ∧
    ((check_CSR_ASR 0x07F#12 false).run s = .ok true s ∧
     (check_CSR_ASR 0x17F#12 false).run s = .ok true s ∧
     (check_CSR_ASR 0x37F#12 false).run s = .ok true s) ∧
    (∀ csr isWrite, isZstidCsrAddr csr = false → check_CSR_priv csr .User = false →
      (check_CSR_ASR csr isWrite).run s = .ok hasAsr s) ∧
    (∀ csr isWrite, isZstidCsrAddr csr = false → check_CSR_priv csr .User = true →
      (check_CSR_ASR csr isWrite).run s = .ok true s) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [check_CSR_ASR_iff 0x07F#12 true s hasAsr hasr]; simp [csrRequiresAsr, isZstidCsrAddr]
  · rw [check_CSR_ASR_iff 0x17F#12 true s hasAsr hasr]; simp [csrRequiresAsr, isZstidCsrAddr]
  · rw [check_CSR_ASR_iff 0x37F#12 true s hasAsr hasr]; simp [csrRequiresAsr, isZstidCsrAddr]
  · rw [check_CSR_ASR_iff 0x07F#12 false s hasAsr hasr]; simp [csrRequiresAsr, isZstidCsrAddr]
  · rw [check_CSR_ASR_iff 0x17F#12 false s hasAsr hasr]; simp [csrRequiresAsr, isZstidCsrAddr]
  · rw [check_CSR_ASR_iff 0x37F#12 false s hasAsr hasr]; simp [csrRequiresAsr, isZstidCsrAddr]
  · intro csr isWrite hnotz hnotu
    rw [check_CSR_ASR_iff csr isWrite s hasAsr hasr]
    simp [csrRequiresAsr, hnotz, hnotu]
  · intro csr isWrite hnotz hu
    rw [check_CSR_ASR_iff csr isWrite s hasAsr hasr]
    simp [csrRequiresAsr, hnotz, hu]

theorem stateEq_is_CSR_defined (csr : BitVec 12) : StateEq (is_CSR_defined csr) := by
  unfold is_CSR_defined
  repeat (first
    | apply StateEq.ite
    | exact StateEq.pure _
    | exact StateEq.readReg _
    | exact stateEq_currentlyEnabled _
    | exact stateEq_cheri_registers_enabled
    | (refine StateEq.andM ?_ ?_)
    | (refine StateEq.orM ?_ ?_)
    | (refine StateEq.bind ?_ fun _ => ?_)
    | dsimp only)

/-- **`check_CSR` Denies Without `PCC.ASR`**: Whenever `csrRequiresAsr csr isWrite = true`
    and `pcc_access_system_regs` returns `false`, `check_CSR` ALWAYS returns `false`
    without modifying state. -/
theorem check_CSR_without_asr_false (csr : BitVec 12) (p : Privilege) (isWrite : Bool)
    (s : State) (b : Bool) (s' : State)
    (hreq : csrRequiresAsr csr isWrite = true)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (check_CSR csr p isWrite).run s = .ok b s') :
    b = false ∧ s' = s := by
  unfold check_CSR at hrun
  rcases andM_ok_elim hrun with ⟨hdef, rfl⟩ | ⟨s1, hdef, h2⟩
  · exact ⟨rfl, stateEq_is_CSR_defined csr s false s' hdef⟩
  · have hs1 := stateEq_is_CSR_defined csr s true s1 hdef; rw [hs1] at h2
    rcases andM_ok_elim h2 with ⟨hpriv, rfl⟩ | ⟨s2, hpriv, h3⟩
    · exact ⟨rfl, (pure_ok_iff.mp hpriv).2.symm⟩
    · have hs2 := (pure_ok_iff.mp hpriv).2.symm; rw [hs2] at h3
      rcases andM_ok_elim h3 with ⟨hacc, rfl⟩ | ⟨s3, hacc, h4⟩
      · exact ⟨rfl, (pure_ok_iff.mp hacc).2.symm⟩
      · have hs3 := (pure_ok_iff.mp hacc).2.symm; rw [hs3] at h4
        rcases andM_ok_elim h4 with ⟨hasr, rfl⟩ | ⟨s4, hasr, _⟩
        · have heval := check_CSR_ASR_iff csr isWrite s false hno_asr
          simp only [heval, hreq, Bool.not_true, Bool.or_self, EStateM.Result.ok.injEq] at hasr
          exact ⟨rfl, hasr.2.symm⟩
        · have heval := check_CSR_ASR_iff csr isWrite s false hno_asr
          simp only [heval, hreq, Bool.not_true, Bool.or_self, EStateM.Result.ok.injEq] at hasr
          cases hasr.1

/-- **End-to-End `doCSR` ASR Enforcement**: Executing ANY CSR instruction (`CSRRW`, `CSRRS`,
    `CSRRC`, and their immediate / YLEN variants) on a CSR/write pair with
    `csrRequiresAsr csr isWrite = true` while `PCC.ASR = false` ALWAYS returns
    `Illegal_Instruction ()` with ZERO state mutation. -/
theorem doCSR_without_asr_illegal (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (isWrite isImm : Bool) (s : State) (res : ExecutionResult) (s' : State)
    (hreq : csrRequiresAsr csr isWrite = true)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (doCSR csr rs1 rd op isWrite isImm).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold doCSR at hrun
  sail_step hrun => p, s1, hp
  have hs1 := stateEq_cur_privilege s p s1 hp; rw [hs1] at hrun
  sail_step hrun => ok, s2, hok
  obtain ⟨rfl, hs2⟩ := check_CSR_without_asr_false csr p isWrite s ok s2 hreq hno_asr hok
  rw [hs2] at hrun
  simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

theorem execute_CSRReg_without_asr_illegal (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (s : State) (res : ExecutionResult) (s' : State)
    (hreq : csrRequiresAsr csr ((op == csrop.CSRRW) || (bne rs1 zreg)) = true)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (execute_CSRReg csr rs1 rd op).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s :=
  doCSR_without_asr_illegal csr rs1 rd op _ false s res s' hreq hno_asr hrun

theorem execute_CSRImm_without_asr_illegal (csr : BitVec 12) (imm : BitVec 5) (rd : regidx) (op : csrop)
    (s : State) (res : ExecutionResult) (s' : State)
    (hreq : csrRequiresAsr csr ((op == csrop.CSRRW) || (imm != zeros (n := 5))) = true)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (execute_CSRImm csr imm rd op).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s :=
  doCSR_without_asr_illegal csr (.Regidx imm) rd op _ true s res s' hreq hno_asr hrun

/-! ### 5. Spec-Confirmed Non-ASR Privileged Instructions (`WFI`, `SFENCE.VMA`, `SINVAL.VMA`) -/

/-- **`WFI` Does Not Require `PCC.ASR`** (matching `riscv-unpriv-integration.adoc:501-524`):
    In Machine mode, or in Supervisor mode with `mstatus.TW = 0`, `execute_WFI` enters
    `WAIT_WFI` regardless of `PCC` (even when `PCC.ASR = false`). -/
theorem execute_WFI_independent_of_asr (s : State) (p : Privilege)
    (hp : (cur_privilege ()).run s = .ok p s)
    (hallowed : p = .Machine ∨
      (p = .Supervisor ∧ ∃ ms, s.regs.get? Register.mstatus = some ms ∧ _get_Mstatus_TW ms = 0#1)) :
    (execute_WFI ()).run s = .ok (.Enter_Wait .WAIT_WFI) s := by
  unfold execute_WFI
  rw [esm_bind_ok hp]
  rcases hallowed with rfl | ⟨rfl, ms, hms, htw⟩
  · rfl
  · have hm : (readReg Register.mstatus).run s = .ok ms s := by
      sail_run_simp; simp only [hms]; rfl
    rw [esm_bind_ok hm]
    simp only [htw, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]; rfl

/-- **`SFENCE.VMA` and `SINVAL.VMA` Do Not Require `PCC.ASR`**
    (matching `riscv-unpriv-integration.adoc:501-524`):
    With `rs1 = x0, rs2 = x0` in Machine mode (or Supervisor mode with `mstatus.TVM = 0`),
    both `execute_SFENCE_VMA` and `execute_SINVAL_VMA` execute `flush_TLB none none` and
    return `RETIRE_SUCCESS`, without ever reading `PCC` or checking `PCC.ASR`. -/
theorem execute_SFENCE_SINVAL_VMA_independent_of_asr (s : State) (p : Privilege) (s' : State)
    (hp : (cur_privilege ()).run s = .ok p s)
    (hallowed : p = .Machine ∨
      (p = .Supervisor ∧ ∃ ms, s.regs.get? Register.mstatus = some ms ∧ _get_Mstatus_TVM ms = 0#1))
    (hflush : (flush_TLB none none).run s = .ok () s') :
    (execute_SFENCE_VMA zreg zreg).run s = .ok RETIRE_SUCCESS s' ∧
    (execute_SINVAL_VMA zreg zreg).run s = .ok RETIRE_SUCCESS s' := by
  have hsf : (execute_SFENCE_VMA zreg zreg).run s = .ok RETIRE_SUCCESS s' := by
    unfold execute_SFENCE_VMA
    have hzne : bne zreg zreg = false := by decide
    simp only [hzne, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [esm_bind_ok hp]
    rcases hallowed with rfl | ⟨rfl, ms, hms, htvm⟩
    · change (do flush_TLB none none; Pure.pure RETIRE_SUCCESS).run s = _
      rw [esm_bind_ok hflush]; rfl
    · have hm : (readReg Register.mstatus).run s = .ok ms s := by
        sail_run_simp; simp only [hms]; rfl
      rw [esm_bind_ok hm]
      simp only [htvm]
      have h0ne1 : (0#1 : BitVec 1) ≠ 1#1 := by decide
      split
      · rename_i heq; exact absurd heq h0ne1
      · change (do flush_TLB none none; Pure.pure RETIRE_SUCCESS).run s = _
        rw [esm_bind_ok hflush]; rfl
  exact ⟨hsf, hsf⟩

/-! ### 6. CHERI CSR Enablement & Access Control (`ddc`, `*tidc`, Debug CSRs) -/

/-- Exact `is_CSR_defined` characterization for the 7 CHERI CSRs (`ddc`, `mtidc`,
    `stidc`, `utidc`, `drootcsel`, `drootc`, `dddc`). -/
theorem is_CSR_defined_cheri_spec :
    is_CSR_defined 0x03F#12 = cheri_registers_enabled () ∧
    is_CSR_defined 0x37F#12 = cheri_registers_enabled () ∧
    is_CSR_defined 0x17F#12 = ((cheri_registers_enabled ()) <&&> (currentlyEnabled .Ext_S)) ∧
    is_CSR_defined 0x07F#12 = ((cheri_registers_enabled ()) <&&> (currentlyEnabled .Ext_U)) ∧
    is_CSR_defined 0x7BD#12 = ((cheri_registers_enabled ()) <&&> (readReg Register.debug_mode_active)) ∧
    is_CSR_defined 0x7BE#12 = ((cheri_registers_enabled ()) <&&> (readReg Register.debug_mode_active)) ∧
    is_CSR_defined 0x7BF#12 = ((cheri_registers_enabled ()) <&&> (readReg Register.debug_mode_active)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `check_CSR` evaluation for `ddc` (`0x03F`), `mtidc` (`0x37F`),
    `stidc` (`0x17F`), and `utidc` (`0x07F`), capturing enablement gating
    (`cheri_registers_enabled`, `Ext_S`, `Ext_U`), privilege level, and `PCC.ASR`. -/
theorem check_CSR_cheri_iff (p : Privilege) (isWrite : Bool) (s : State)
    (cheri_en s_en u_en has_asr : Bool)
    (hce : (cheri_registers_enabled ()).run s = .ok cheri_en s)
    (hs : (currentlyEnabled .Ext_S).run s = .ok s_en s)
    (hu : (currentlyEnabled .Ext_U).run s = .ok u_en s)
    (hasr : (pcc_access_system_regs ()).run s = .ok has_asr s) :
    (check_CSR 0x03F#12 p isWrite).run s = .ok cheri_en s ∧
    (check_CSR 0x37F#12 p isWrite).run s =
      .ok (cheri_en && check_CSR_priv 0x37F#12 p && (has_asr || !isWrite)) s ∧
    (check_CSR 0x17F#12 p isWrite).run s =
      .ok (cheri_en && s_en && check_CSR_priv 0x17F#12 p && (has_asr || !isWrite)) s ∧
    (check_CSR 0x07F#12 p isWrite).run s =
      .ok (cheri_en && u_en && (has_asr || !isWrite)) s := by
  have htail : ∀ (csr : BitVec 12),
      csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12 →
      check_CSR_access csr isWrite = true ∧
      (check_TVM_SATP csr p).run s = .ok true s ∧
      (check_Counteren csr p).run s = .ok true s ∧
      (check_Stimecmp csr p).run s = .ok true s ∧
      (check_seed_CSR csr p isWrite).run s = .ok true s := by
    intro csr hcsr
    rcases hcsr with rfl | rfl | rfl | rfl <;> exact ⟨by cases isWrite <;> decide, rfl, rfl, rfl, rfl⟩
  have hstep : ∀ (csr : BitVec 12) (hcsr : csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12)
      (def_val : Bool),
      (is_CSR_defined csr).run s = .ok def_val s →
      (check_CSR csr p isWrite).run s =
        .ok (def_val && check_CSR_priv csr p && (has_asr || !(csrRequiresAsr csr isWrite))) s := by
    intro csr hcsr def_val hdef
    obtain ⟨hacc, htvm, hcnt, hst, hsd⟩ := htail csr hcsr
    unfold check_CSR
    have hc_asr := check_CSR_ASR_iff csr isWrite s has_asr hasr
    cases def_val
    · simp only [andM, toBool]
      rw [esm_bind_ok hdef]; rfl
    · simp only [andM, toBool]
      rw [esm_bind_ok hdef]
      cases hpriv : check_CSR_priv csr p
      · rfl
      · simp only [pure_bind, hacc]
        rw [esm_bind_ok hc_asr]
        cases (has_asr || !(csrRequiresAsr csr isWrite))
        · rfl
        · rw [esm_bind_ok htvm, esm_bind_ok hcnt, esm_bind_ok hst, hsd]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hstep 0x03F#12 (Or.inl rfl) cheri_en hce
    rw [h]
    have hpriv_u : check_CSR_priv 0x03F#12 p = true := by cases p <;> decide
    have hreq : csrRequiresAsr 0x03F#12 isWrite = false := by cases isWrite <;> decide
    simp [hpriv_u, hreq]
  · have h := hstep 0x37F#12 (Or.inr (Or.inl rfl)) cheri_en hce
    rw [h]
    have hreq : csrRequiresAsr 0x37F#12 isWrite = isWrite := by cases isWrite <;> decide
    simp [hreq]
  · have hdef : (is_CSR_defined 0x17F#12).run s = .ok (cheri_en && s_en) s := by
      change ((cheri_registers_enabled ()) <&&> (currentlyEnabled .Ext_S)).run s = _
      unfold andM toBool; rw [esm_bind_ok hce]; cases cheri_en
      · rfl
      · exact hs
    have h := hstep 0x17F#12 (Or.inr (Or.inr (Or.inl rfl))) (cheri_en && s_en) hdef
    rw [h]
    have hreq : csrRequiresAsr 0x17F#12 isWrite = isWrite := by cases isWrite <;> decide
    simp [hreq]
  · have hdef : (is_CSR_defined 0x07F#12).run s = .ok (cheri_en && u_en) s := by
      change ((cheri_registers_enabled ()) <&&> (currentlyEnabled .Ext_U)).run s = _
      unfold andM toBool; rw [esm_bind_ok hce]; cases cheri_en
      · rfl
      · exact hu
    have h := hstep 0x07F#12 (Or.inr (Or.inr (Or.inr rfl))) (cheri_en && u_en) hdef
    rw [h]
    have hpriv_u : check_CSR_priv 0x07F#12 p = true := by cases p <;> decide
    have hreq : csrRequiresAsr 0x07F#12 isWrite = isWrite := by cases isWrite <;> decide
    simp [hpriv_u, hreq]

private theorem doCSR_of_is_CSR_defined_false (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (isWrite isImm : Bool) (s : State) (res : ExecutionResult) (s' : State)
    (hundef : (is_CSR_defined csr).run s = .ok false s)
    (hrun : (doCSR csr rs1 rd op isWrite isImm).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold doCSR at hrun
  sail_step hrun => p, s1, hp
  have hs1 := stateEq_cur_privilege s p s1 hp; rw [hs1] at hrun
  sail_step hrun => ok, s2, hok
  unfold check_CSR at hok
  have ⟨hok_f, hs2⟩ : ok = false ∧ s2 = s := by
    unfold andM toBool at hok
    rw [esm_bind_ok hundef] at hok
    exact ⟨(pure_ok_iff.mp hok).1.symm, (pure_ok_iff.mp hok).2.symm⟩
  subst hok_f; rw [hs2] at hrun
  simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

/-- **CHERI CSR Enablement Enforcement**: Whenever `cheri_registers_enabled ()`
    returns `false`, accessing any of the 7 CHERI CSRs (`ddc`, `mtidc`, `stidc`,
    `utidc`, `drootcsel`, `drootc`, `dddc`) traps with `Illegal_Instruction ()`
    and leaves state `s` unchanged. -/
theorem doCSR_cheri_disabled_illegal (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (isWrite isImm : Bool) (s : State) (res : ExecutionResult) (s' : State)
    (hcsr : csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12 ∨
            csr = 0x7BD#12 ∨ csr = 0x7BE#12 ∨ csr = 0x7BF#12)
    (hdis : (cheri_registers_enabled ()).run s = .ok false s)
    (hrun : (doCSR csr rs1 rd op isWrite isImm).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  have hundef : (is_CSR_defined csr).run s = .ok false s := by
    rcases hcsr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdis
    · exact hdis
    · change ((cheri_registers_enabled ()) <&&> (currentlyEnabled .Ext_S)).run s = _
      unfold andM toBool; rw [esm_bind_ok hdis]; rfl
    · change ((cheri_registers_enabled ()) <&&> (currentlyEnabled .Ext_U)).run s = _
      unfold andM toBool; rw [esm_bind_ok hdis]; rfl
    · change ((cheri_registers_enabled ()) <&&> (readReg Register.debug_mode_active)).run s = _
      unfold andM toBool; rw [esm_bind_ok hdis]; rfl
    · change ((cheri_registers_enabled ()) <&&> (readReg Register.debug_mode_active)).run s = _
      unfold andM toBool; rw [esm_bind_ok hdis]; rfl
    · change ((cheri_registers_enabled ()) <&&> (readReg Register.debug_mode_active)).run s = _
      unfold andM toBool; rw [esm_bind_ok hdis]; rfl
  exact doCSR_of_is_CSR_defined_false csr rs1 rd op isWrite isImm s res s' hundef hrun

/-- **`stidc` Requires `Ext_S` Enabled**: Whenever `currentlyEnabled .Ext_S` returns
    `false`, accessing `stidc` (`0x17F`) traps with `Illegal_Instruction ()` and leaves
    state `s` unchanged (even when `cheri_registers_enabled ()` is `true` or errors). -/
theorem doCSR_stidc_without_S_illegal (rs1 rd : regidx) (op : csrop)
    (isWrite isImm : Bool) (s : State) (res : ExecutionResult) (s' : State)
    (hnoS : (currentlyEnabled .Ext_S).run s = .ok false s)
    (hrun : (doCSR 0x17F#12 rs1 rd op isWrite isImm).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold doCSR at hrun
  sail_step hrun => p, s1, hp
  have hs1 := stateEq_cur_privilege s p s1 hp; rw [hs1] at hrun
  sail_step hrun => ok, s2, hok
  unfold check_CSR at hok
  have ⟨hok_f, hs2⟩ : ok = false ∧ s2 = s := by
    rcases andM_ok_elim hok with ⟨hdef, hf⟩ | ⟨sd, hdef, _⟩
    · have hsd : s2 = s := stateEq_is_CSR_defined 0x17F#12 s false s2 hdef
      exact ⟨hf, hsd⟩
    · have hdef' : ((cheri_registers_enabled ()) <&&> (currentlyEnabled .Ext_S)).run s = .ok true sd := hdef
      obtain ⟨sc, hce, hs⟩ := andM_ok_true hdef'
      have hsc := stateEq_cheri_registers_enabled s true sc hce
      rw [hsc, hnoS] at hs
      cases hs
  subst hok_f; rw [hs2] at hrun
  simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

/-- **`utidc` Requires `Ext_U` Enabled**: Whenever `currentlyEnabled .Ext_U` returns
    `false`, accessing `utidc` (`0x07F`) traps with `Illegal_Instruction ()` and leaves
    state `s` unchanged (even when `cheri_registers_enabled ()` is `true` or errors). -/
theorem doCSR_utidc_without_U_illegal (rs1 rd : regidx) (op : csrop)
    (isWrite isImm : Bool) (s : State) (res : ExecutionResult) (s' : State)
    (hnoU : (currentlyEnabled .Ext_U).run s = .ok false s)
    (hrun : (doCSR 0x07F#12 rs1 rd op isWrite isImm).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold doCSR at hrun
  sail_step hrun => p, s1, hp
  have hs1 := stateEq_cur_privilege s p s1 hp; rw [hs1] at hrun
  sail_step hrun => ok, s2, hok
  unfold check_CSR at hok
  have ⟨hok_f, hs2⟩ : ok = false ∧ s2 = s := by
    rcases andM_ok_elim hok with ⟨hdef, hf⟩ | ⟨sd, hdef, _⟩
    · exact ⟨hf, stateEq_is_CSR_defined 0x07F#12 s false s2 hdef⟩
    · have hdef' : ((cheri_registers_enabled ()) <&&> (currentlyEnabled .Ext_U)).run s = .ok true sd := hdef
      obtain ⟨sc, hce, hu⟩ := andM_ok_true hdef'
      have hsc := stateEq_cheri_registers_enabled s true sc hce
      rw [hsc, hnoU] at hu
      cases hu
  subst hok_f; rw [hs2] at hrun
  simp only [Functions.not, Bool.not_false, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

end CheriProofs
