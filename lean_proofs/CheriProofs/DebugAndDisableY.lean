/-
  CheriProofs.DebugAndDisableY
  ============================
  Formal proofs of three CHERI-RISC-V configuration & mode-isolation properties:

  1. **Debug-mode root CSR isolation** (`drootcsel = 0x7BD`, `drootc = 0x7BE`,
     `dddc = 0x7BF`):
     - `is_CSR_defined_debug_cheri_false`: whenever `debug_mode_active = false`,
       `is_CSR_defined` returns `false` for all three debug capability CSRs.
     - `doCSR_debug_cheri_illegal`, `execute_CSRReg_debug_cheri_illegal`,
       `execute_CSRImm_debug_cheri_illegal`: reading or writing `drootcsel`,
       `drootc`, or `dddc` outside debug mode ALWAYS returns
       `Illegal_Instruction ()` with zero state mutation — even in Machine mode
       with `PCC.ASR = true`.
  2. **End-to-end `misa.Y` disable soundness**:
     - `ext_allow_disable_Y_false_of_non_root`: if ANY of the six architectural
       capability CSRs (`PCC`, `ddc`, `mepc_y`, `mtvec_y`, `sepc_y`, `stvec_y`)
       fails `is_root`, `ext_allow_disable_Y ()` returns `false`.
     - `write_CSR_misa_blocks_disable_Y`: writing `value` with `value.Y = 0#1`
       to CSR `misa` (`0x301`) while `misa.Y = 1#1` and `ext_allow_disable_Y () = false`
       leaves `misa` completely unchanged (so `misa.Y` stays `1#1`).
     - `doCSR_misa_preserves_Y_when_non_root`: end-to-end through `doCSR 0x301#12`
       for all CSR operations (`CSRRW`, `CSRRS`, `CSRRC`, register or immediate).
  3. **Baseline RV64 compatibility when CHERI is disabled (`CRE = 0`)**:
     - `root_cap_inCapBounds_ok` / `root_cap_anyByteInCapBounds_ok`: `root_cap`
       authorizes every byte range via `decodedBoundsInfinite 0 (2^64) = true`.
     - `ext_data_get_addr_cre_false_root_ddc_ok`: with `CRE = 0` and
       `ddc = root_cap`, every valid data/cache `AccessType` succeeds with
       `Ext_DataAddr_OK (virtaddr.Virtaddr newAddr)` — zero spurious CHERI data faults.
     - `cheri_fetch_addr_check_root_pcc_ok`: with `PCC = root_cap`, every
       instruction fetch parcel succeeds with `Ext_FetchAddr_OK (virtaddr.Virtaddr addr)`.
     - `cre_false_baseline_rv64_compatible`: packages `effective_cheri_mode = IntPtrMode`
       with fault-free root data/fetch checks (complementing
       `IntPtrSandboxing.ext_decode_cre_false_no_cheri` and
       `IntPtrSandboxing.ext_decode_compressed_cre_false_no_cheri`, which prove CHERI
       decode suppression when `CRE = 0`).
-/

import CheriProofs.ResetBaseCase
import CheriProofs.AsrEnforcement
import CheriProofs.IntPtrSandboxing
import CheriProofs.RvyGatingAndExactSpecs

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege PointerMode ExecutionResult

/-! ### 1. Debug-Mode Root CSR Isolation (`0x7BD`, `0x7BE`, `0x7BF`) -/

/-- True for the three debug-only CHERI root CSRs (`drootcsel`, `drootc`, `dddc`). -/
def isDebugCheriCsr (csr : BitVec 12) : Prop :=
  csr = csrDROOTCSEL ∨ csr = csrDROOTC ∨ csr = csrDDDC

/-- Outside debug mode (`debug_mode_active = false`), `is_CSR_defined` returns
    `false` for `drootcsel` (`0x7BD`), `drootc` (`0x7BE`), and `dddc` (`0x7BF`)
    whenever `cheri_registers_enabled ()` succeeds (regardless of its result). -/
theorem is_CSR_defined_debug_cheri_false (csr : BitVec 12) (s s1 : State) (b : Bool)
    (hcsr : isDebugCheriCsr csr)
    (hndbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (is_CSR_defined csr).run s = .ok b s1) :
    b = false ∧ s1 = s := by
  have hdef : is_CSR_defined csr =
      ((cheri_registers_enabled ()) <&&> readReg Register.debug_mode_active) := by
    rcases hcsr with rfl | rfl | rfl
    · exact is_CSR_defined_cheri_spec.2.2.2.2.1
    · exact is_CSR_defined_cheri_spec.2.2.2.2.2.1
    · exact is_CSR_defined_cheri_spec.2.2.2.2.2.2
  rw [hdef] at hrun
  rcases andM_ok_elim hrun with ⟨hce, rfl⟩ | ⟨sc, hce, hdbg⟩
  · exact ⟨rfl, stateEq_cheri_registers_enabled s false s1 hce⟩
  · have hsc := stateEq_cheri_registers_enabled s true sc hce
    subst sc
    rw [readReg_eval hndbg] at hdbg
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hdbg
    exact ⟨rfl, rfl⟩

/-- **Debug Root CSR Isolation (`doCSR`)**: Outside debug mode, any read or write
    to `drootcsel` (`0x7BD`), `drootc` (`0x7BE`), or `dddc` (`0x7BF`) ALWAYS
    returns `Illegal_Instruction ()` with zero state mutation — even in Machine
    mode with `PCC.ASR = true`. -/
theorem doCSR_debug_cheri_illegal (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (isWrite isImm : Bool) (s : State) (res : ExecutionResult) (s' : State)
    (hcsr : isDebugCheriCsr csr)
    (hndbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (doCSR csr rs1 rd op isWrite isImm).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold doCSR at hrun
  sail_step hrun => p, s1, hp
  have hs1 := stateEq_cur_privilege s p s1 hp
  subst s1
  sail_step hrun => okb, s2, hok
  have ⟨hok_false, hs2⟩ : okb = false ∧ s2 = s := by
    unfold check_CSR at hok
    rcases andM_ok_elim hok with ⟨hdef, hb⟩ | ⟨sd, hdef, _⟩
    · exact ⟨hb, (is_CSR_defined_debug_cheri_false csr s s2 false hcsr hndbg hdef).2⟩
    · have := (is_CSR_defined_debug_cheri_false csr s sd true hcsr hndbg hdef).1
      cases this
  subst okb; subst s2
  dsimp only at hrun
  obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun
  exact ⟨hres.symm, hs'.symm⟩

theorem execute_CSRReg_debug_cheri_illegal (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (s : State) (res : ExecutionResult) (s' : State)
    (hcsr : isDebugCheriCsr csr)
    (hndbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (execute_CSRReg csr rs1 rd op).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s :=
  doCSR_debug_cheri_illegal csr rs1 rd op _ false s res s' hcsr hndbg hrun

theorem execute_CSRImm_debug_cheri_illegal (csr : BitVec 12) (imm : BitVec 5) (rd : regidx) (op : csrop)
    (s : State) (res : ExecutionResult) (s' : State)
    (hcsr : isDebugCheriCsr csr)
    (hndbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (execute_CSRImm csr imm rd op).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s :=
  doCSR_debug_cheri_illegal csr (.Regidx imm) rd op _ true s res s' hcsr hndbg hrun

/-! ### 2. End-to-End `misa.Y` Disable Soundness Through `CSR` Writes -/

private theorem stateEq_is_root (c : Capability) : StateEq (is_root c) := by
  unfold is_root
  exact StateEq.andM (StateEq.pure _) (StateEq.andM (StateEq.pure _)
    (StateEq.bind (pureSail_capBoundsInfinite c).toStateEq fun _ => StateEq.pure _))

/-- If any of the six architectural capability CSRs (`PCC`, `ddc`, `mepc_y`,
    `mtvec_y`, `sepc_y`, `stvec_y`) evaluates `is_root` to `false`, then
    `ext_allow_disable_Y ()` returns `false` without mutating state. -/
theorem ext_allow_disable_Y_false_of_non_root (s : State)
    (hnonroot :
      (∃ c, s.regs.get? Register.PCC = some c ∧ (is_root c).run s = .ok false s) ∨
      (∃ c, s.regs.get? Register.ddc = some c ∧ (is_root c).run s = .ok false s) ∨
      (∃ c, s.regs.get? Register.mepc_y = some c ∧ (is_root c).run s = .ok false s) ∨
      (∃ c, s.regs.get? Register.mtvec_y = some c ∧ (is_root c).run s = .ok false s) ∨
      (∃ c, s.regs.get? Register.sepc_y = some c ∧ (is_root c).run s = .ok false s) ∨
      (∃ c, s.regs.get? Register.stvec_y = some c ∧ (is_root c).run s = .ok false s))
    (b : Bool) (s' : State)
    (hrun : (ext_allow_disable_Y ()).run s = .ok b s') :
    b = false ∧ s' = s := by
  have hse : StateEq (ext_allow_disable_Y ()) := by
    unfold ext_allow_disable_Y
    exact StateEq.bind (StateEq.readReg _) fun _ =>
      StateEq.andM (stateEq_is_root _)
        (StateEq.bind (StateEq.readReg _) fun _ =>
          StateEq.andM (stateEq_is_root _)
            (StateEq.bind (StateEq.readReg _) fun _ =>
              StateEq.andM (stateEq_is_root _)
                (StateEq.bind (StateEq.readReg _) fun _ =>
                  StateEq.andM (stateEq_is_root _)
                    (StateEq.bind (StateEq.readReg _) fun _ =>
                      StateEq.andM (stateEq_is_root _)
                        (StateEq.bind (StateEq.readReg _) stateEq_is_root)))))
  have hs' := hse s b s' hrun
  refine ⟨?_, hs'⟩
  cases b with
  | false => rfl
  | true =>
    exfalso; subst s'
    unfold ext_allow_disable_Y at hrun
    sail_step hrun => r1, s0, hr1; obtain ⟨gr1, hs0⟩ := readReg_ok_elim hr1; subst s0
    obtain ⟨s1, h1, hrun⟩ := andM_ok_true hrun
    have hs1 := stateEq_is_root r1 s true s1 h1; subst s1
    sail_step hrun => r2, s1b, hr2; obtain ⟨gr2, hs1b⟩ := readReg_ok_elim hr2; subst s1b
    obtain ⟨s2, h2, hrun⟩ := andM_ok_true hrun
    have hs2 := stateEq_is_root r2 s true s2 h2; subst s2
    sail_step hrun => r3, s2b, hr3; obtain ⟨gr3, hs2b⟩ := readReg_ok_elim hr3; subst s2b
    obtain ⟨s3, h3, hrun⟩ := andM_ok_true hrun
    have hs3 := stateEq_is_root r3 s true s3 h3; subst s3
    sail_step hrun => r4, s3b, hr4; obtain ⟨gr4, hs3b⟩ := readReg_ok_elim hr4; subst s3b
    obtain ⟨s4, h4, hrun⟩ := andM_ok_true hrun
    have hs4 := stateEq_is_root r4 s true s4 h4; subst s4
    sail_step hrun => r5, s4b, hr5; obtain ⟨gr5, hs4b⟩ := readReg_ok_elim hr5; subst s4b
    obtain ⟨s5, h5, hrun⟩ := andM_ok_true hrun
    have hs5 := stateEq_is_root r5 s true s5 h5; subst s5
    sail_step hrun => r6, s5b, hr6; obtain ⟨gr6, hs5b⟩ := readReg_ok_elim hr6; subst s5b
    rcases hnonroot with ⟨c, hg, hf⟩ | ⟨c, hg, hf⟩ | ⟨c, hg, hf⟩ |
                        ⟨c, hg, hf⟩ | ⟨c, hg, hf⟩ | ⟨c, hg, hf⟩
    · rw [gr1] at hg; cases hg; rw [hf] at h1; cases h1
    · rw [gr2] at hg; cases hg; rw [hf] at h2; cases h2
    · rw [gr3] at hg; cases hg; rw [hf] at h3; cases h3
    · rw [gr4] at hg; cases hg; rw [hf] at h4; cases h4
    · rw [gr5] at hg; cases hg; rw [hf] at h5; cases h5
    · rw [gr6] at hg; cases hg; rw [hf] at hrun; cases hrun

/-- **`write_CSR` on `misa` (`0x301`) Blocks Disabling `misa.Y`**:
    Whenever `misa.Y = 1#1`, `value.Y = 0#1`, and `ext_allow_disable_Y () = false`,
    `write_CSR 0x301#12 value` writes back the old `misa` value unchanged
    (preserving `misa.Y = 1#1`). -/
theorem write_CSR_misa_blocks_disable_Y (m v npc : BitVec 64) (s : State)
    (hm : s.regs.get? Register.misa = some m)
    (hmY : _get_Misa_Y m = 1#1)
    (hvY : _get_Misa_Y v = 0#1)
    (hnpc : s.regs.get? Register.nextPC = some npc)
    (hno : (ext_allow_disable_Y ()).run s = .ok false s) :
    (write_CSR 0x301#12 v).run s = .ok (.Ok m) (setReg s Register.misa m) := by
  have hleg := legalize_misa_blocks_disable_Y m v s npc hmY hvY hnpc hno
  unfold write_CSR
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [esm_bind_ok (readReg_eval hm), esm_bind_ok hleg]
  have hw : (writeReg Register.misa m).run s = .ok () (setReg s Register.misa m) := rfl
  rw [esm_bind_ok hw]
  have hm' : (setReg s Register.misa m).regs.get? Register.misa = some m :=
    setReg_get?_eq s Register.misa m
  rw [esm_bind_ok (readReg_eval hm')]; rfl

private theorem csr_name_map_forwards_misa :
    csr_name_map_forwards 0x301#12 = pure "misa" := by
  unfold csr_name_map_forwards
  repeat' first
    | rfl
    | simp only [beq_self_eq_true, ↓reduceIte]
    | simp only [show ((0x301#12 : BitVec 12) == _) = false by decide,
                 Bool.false_eq_true, ↓reduceIte]

private theorem read_CSR_misa_eq :
    read_CSR 0x301#12 = readReg Register.misa := by
  unfold read_CSR
  repeat' first
    | rfl
    | simp only [beq_self_eq_true, ↓reduceIte]
    | simp only [show ((0x301#12 : BitVec 12) == _) = false by decide,
                 Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- **End-to-End `doCSR` Soundness for `misa.Y`**:
    Executing ANY CSR instruction (`CSRRW`, `CSRRS`, `CSRRC`, register or immediate)
    targeting `misa` (`0x301`) while `misa.Y = 1#1` and `ext_allow_disable_Y () = false`
    ALWAYS retires with `misa.Y = 1#1` (either because the write was rejected as
    illegal, skipped as read-only, or blocked by `legalize_misa`). -/
theorem doCSR_misa_preserves_Y_when_non_root (rs1 rd : regidx) (op : csrop)
    (isWrite isImm : Bool) (m npc : BitVec 64) (s s' : State) (res : ExecutionResult)
    (hm : s.regs.get? Register.misa = some m)
    (hmY : _get_Misa_Y m = 1#1)
    (hnpc : s.regs.get? Register.nextPC = some npc)
    (hno : (ext_allow_disable_Y ()).run s = .ok false s)
    (hrun : (doCSR 0x301#12 rs1 rd op isWrite isImm).run s = .ok res s') :
    ∃ m', s'.regs.get? Register.misa = some m' ∧ _get_Misa_Y m' = 1#1 := by
  unfold doCSR at hrun
  sail_step hrun => p, s1, hp
  have hs1 := stateEq_cur_privilege s p s1 hp
  subst s1
  sail_step hrun => okb, s2, hok
  have hs2 : s2 = s := by
    have hz : is_zstid_csr 0x301#12 = pure false := by
      unfold is_zstid_csr
      rw [csr_name_map_forwards_misa]
      simp [pure_bind]
      rfl
    have hse_asr : StateEq (check_CSR_ASR 0x301#12 isWrite) := by
      unfold check_CSR_ASR pcc_access_system_regs
      rw [hz]
      simp only [pure_bind, Bool.false_eq_true, ↓reduceIte]
      refine StateEq.bind (StateEq.bind (StateEq.readReg _) fun pcc => ?_) fun _ => StateEq.pure _
      exact (pureSail_canASR pcc).toStateEq
    have hse : StateEq (check_CSR 0x301#12 p isWrite) := by
      unfold check_CSR
      refine StateEq.andM (stateEq_is_CSR_defined _)
        (StateEq.andM (StateEq.pure _)
          (StateEq.andM (StateEq.pure _)
            (StateEq.andM hse_asr
              (StateEq.andM ?_
                (StateEq.andM ?_
                  (StateEq.andM ?_ ?_))))))
      · unfold check_TVM_SATP
        exact StateEq.bind
          (StateEq.andM (StateEq.pure _)
            (StateEq.andM (StateEq.pure _)
              (StateEq.bind (StateEq.readReg _) fun _ => StateEq.pure _)))
          fun _ => StateEq.pure _
      · unfold check_Counteren
        have hc : (Functions.not (((zopz0zKzJ_u 0x301#12 0xC00#12) && (zopz0zIzJ_u 0x301#12 0xC1F#12)) ||
            ((zopz0zKzJ_u 0x301#12 0xC80#12) && (zopz0zIzJ_u 0x301#12 0xC9F#12)))) = true := by decide
        simp only [hc, ↓reduceIte]; exact StateEq.pure _
      · unfold check_Stimecmp
        have hs' : ((0x301#12 != 0x14D#12) && (0x301#12 != 0x15D#12)) = true := by decide
        simp only [hs', ↓reduceIte]; exact StateEq.pure _
      · unfold check_seed_CSR
        have hsd : Functions.not (0x301#12 == 0x015#12) = true := by decide
        simp only [hsd, ↓reduceIte]; exact StateEq.pure _
    exact hse s okb s2 hok
  subst s2
  cases okb with
  | false =>
    dsimp only at hrun
    obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
    exact ⟨m, hs' ▸ hm, hmY⟩
  | true =>
    dsimp only at hrun
    unfold handle_csr_op at hrun
    simp only [show is_ylen_csr 0x301#12 = false by decide, Bool.false_eq_true, ↓reduceIte] at hrun
    unfold default_handle_csr_op at hrun
    sail_step hrun => rs1_val, sa1, ha1
    have hsa1 : sa1 = s := by
      cases isImm with
      | true => exact (pure_ok_iff.mp ha1).2.symm
      | false => exact stateEq_rX_bits rs1 s rs1_val sa1 ha1
    subst sa1
    sail_step hrun => csr_val, sa2, ha2
    have hsa2 : sa2 = s := by
      cases isRead : (Functions.not ((op == csrop.CSRRW) && (rd == zreg))) with
      | false =>
        simp only [isRead, Bool.false_eq_true, ↓reduceIte] at ha2
        exact (pure_ok_iff.mp ha2).2.symm
      | true =>
        simp only [isRead, ↓reduceIte, read_CSR_misa_eq] at ha2
        exact (readReg_ok_elim ha2).2
    subst sa2
    have hse_wX : ∀ (v : BitVec 64) st st', (wX_bits rd v).run st = .ok () st' →
        st'.regs.get? Register.misa = st.regs.get? Register.misa := by
      intro v st st' hw
      unfold wX_bits wX at hw
      cases rd with | Regidx r =>
        sail_step hw => _, s_w, h_w
        have hcb : st' = s_w := by
          split at hw
          · exact stateEq_xreg_write_callback _ _ s_w () st' hw
          · exact (pure_ok_iff.mp hw).2.symm
        subst st'
        unfold wX_full at h_w
        dsimp only at h_w
        split at h_w
        · exact (pure_ok_iff.mp h_w).2.symm ▸ rfl
        all_goals
          rw [writeReg_ok_setReg h_w]
          exact setReg_get?_ne st _ (by decide)
    cases isWrite with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      sail_step hrun => _, sb1, hb1
      have hsb1 : sb1 = s := by
        unfold csr_id_read_callback at hb1
        rw [csr_name_map_forwards_misa, pure_bind] at hb1
        exact (pure_ok_iff.mp hb1).2.symm
      subst sb1
      sail_step hrun => _, sb2, hb2
      obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
      subst s'
      exact ⟨m, (hse_wX csr_val s sb2 hb2).trans hm, hmY⟩
    | true =>
      simp only [↓reduceIte] at hrun
      sail_step hrun => wres, sw, hw
      have hsw_misa : ∀ (new_val : BitVec 64),
          (write_CSR 0x301#12 new_val).run s = .ok wres sw →
          ∃ m', sw.regs.get? Register.misa = some m' ∧ _get_Misa_Y m' = 1#1 ∧ wres = .Ok m' := by
        intro new_val hw'
        have hget_upd_Y : ∀ (x : BitVec 64) (y : BitVec 1),
            _get_Misa_Y (_update_Misa_Y x y) = y := fun x y => by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          unfold _get_Misa_Y _update_Misa_Y Sail.BitVec.extractLsb
            Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
          simp
        unfold write_CSR at hw'
        simp only [beq_self_eq_true, ↓reduceIte] at hw'
        rw [esm_bind_ok (readReg_eval hm)] at hw'
        by_cases h0 : _get_Misa_Y new_val = 0#1
        · have hleg := legalize_misa_blocks_disable_Y m new_val s npc hmY h0 hnpc hno
          rw [esm_bind_ok hleg] at hw'
          sail_step hw' => _, st1, hst1
          rw [writeReg_ok_setReg hst1] at hw'
          sail_step hw' => rv, st2, hst2
          obtain ⟨hg, hst2_eq⟩ := readReg_ok_elim hst2; subst st2
          obtain ⟨hwr, rfl⟩ := pure_ok_iff.mp hw'
          rw [setReg_get?_eq] at hg
          cases hg
          exact ⟨m, setReg_get?_eq s Register.misa m, hmY, hwr.symm⟩
        · have h1 : _get_Misa_Y new_val = 1#1 := by
            have hlt := (_get_Misa_Y new_val).isLt
            have hne : (_get_Misa_Y new_val).toNat ≠ 0 :=
              fun h => h0 (BitVec.eq_of_toNat_eq h)
            apply BitVec.eq_of_toNat_eq
            change (_get_Misa_Y new_val).toNat = 1
            omega
          sail_step hw' => m_new, st0, hleg
          have hse_k : StateEq (legalize_misa m new_val) := by
            unfold legalize_misa
            repeat' first
              | exact StateEq.pure _
              | exact StateEq.readReg _
              | exact stateEq_is_root _
              | (refine StateEq.orM ?_ ?_)
              | (refine StateEq.andM ?_ ?_)
              | (refine StateEq.bind ?_ (fun _ => ?_))
              | (split; all_goals exact StateEq.pure _)
          have hst0 := hse_k s m_new st0 hleg
          subst st0
          have hm_val : m_new = m ∨ _get_Misa_Y m_new = 1#1 := by
            unfold legalize_misa at hleg
            sail_step hleg => keep, st_k, _
            cases keep with
            | true =>
              simp only [↓reduceIte] at hleg
              exact Or.inl (pure_ok_iff.mp hleg).1.symm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hleg
              refine Or.inr ?_
              rw [← (pure_ok_iff.mp hleg).1, hget_upd_Y]
              have hsupY : hartSupports extension.Ext_Y = true := by rw [hartSupports]
              rw [hsupY]
              simpa [Mk_Misa] using h1
          sail_step hw' => _, st1, hst1
          rw [writeReg_ok_setReg hst1] at hw'
          sail_step hw' => rv, st2, hst2
          obtain ⟨hg, hst2_eq⟩ := readReg_ok_elim hst2; subst st2
          obtain ⟨hwr, rfl⟩ := pure_ok_iff.mp hw'
          rw [setReg_get?_eq] at hg
          cases hg
          refine ⟨m_new, setReg_get?_eq s Register.misa m_new, ?_, hwr.symm⟩
          rcases hm_val with rfl | h1'
          · exact hmY
          · exact h1'
      obtain ⟨m', hm', hmY', hwres⟩ := hsw_misa _ hw
      subst wres
      dsimp only at hrun
      sail_step hrun => _, sb1, hb1
      have hsb1 : sb1 = sw := by
        unfold csr_id_write_callback at hb1
        rw [csr_name_map_forwards_misa, pure_bind] at hb1
        exact (pure_ok_iff.mp hb1).2.symm
      subst sb1
      sail_step hrun => _, sb2, hb2
      obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
      subst s'
      exact ⟨m', (hse_wX csr_val sw sb2 hb2).trans hm', hmY'⟩

/-! ### 3. Baseline RV64 Compatibility When CHERI Is Disabled (`CRE = 0`) -/

private theorem root_cap_isMalformed_false : capIsMalformed root_cap = false :=
  capIsMalformed_root_cap_with_addr 0#64

private theorem root_cap_boundsInfinite (s : State) : (capBoundsInfinite root_cap).run s = .ok true s :=
  capBoundsInfinite_root_cap_with_addr 0#64 s

private theorem root_cap_canR (s : State) : (canR root_cap).run s = .ok true s := by
  unfold canR getArchPermsLegalized getArchPerms getCapPermsAndMode
  rw [root_cap_isMalformed_false]
  simp [root_cap, null_cap, ap_p_decode]; rfl

private theorem root_cap_canW (s : State) : (canW root_cap).run s = .ok true s := by
  unfold canW getArchPermsLegalized getArchPerms getCapPermsAndMode
  rw [root_cap_isMalformed_false]
  simp [root_cap, null_cap, ap_p_decode]; rfl

private theorem root_cap_canX (s : State) : (canX root_cap).run s = .ok true s := by
  unfold canX getArchPermsLegalized getArchPerms getCapPermsAndMode
  rw [root_cap_isMalformed_false]
  simp [root_cap, null_cap, ap_p_decode]; rfl

private theorem root_cap_getCapBounds (s : State) :
    (getCapBounds root_cap).run s = .ok (some (0, 2 ^ 64)) s := by
  unfold getCapBounds getCapBoundsBits root_cap null_cap
    capBoundsCheckMalformed boundsMalformed
    Functions.cap_max_E Functions.cap_mantissa_width Functions.cap_len_width zeros
  rfl

private theorem decodedBoundsInfinite_root :
    decodedBoundsInfinite 0 (2 ^ 64) = true := by decide

/-- `root_cap` authorizes every byte range (since `decodedBoundsInfinite 0 (2^64) = true`). -/
theorem root_cap_inCapBounds_ok (addr : BitVec 64) (len : Nat) (s : State) :
    (inCapBounds root_cap addr len).run s = .ok true s := by
  unfold inCapBounds
  rw [esm_bind_ok (root_cap_getCapBounds s)]
  dsimp only
  simp only [show decodedBoundsInfinite 0 18446744073709551616 = true from decodedBoundsInfinite_root,
             Bool.or_true]
  rfl

/-- `root_cap` satisfies `anyByteInCapBounds` for every non-empty byte range. -/
theorem root_cap_anyByteInCapBounds_ok (addr : BitVec 64) (len : Nat) (s : State)
    (hpos : 0 < len) :
    (anyByteInCapBounds root_cap addr len).run s = .ok true s := by
  unfold anyByteInCapBounds
  dsimp only
  have hpos_b : (len >b 0) = true := by
    show decide (len > 0) = true; exact decide_eq_true hpos
  rw [esm_bind_ok (by rw [hpos_b]; rfl : (sail_assert (len >b 0) _).run s = .ok () s)]
  rw [esm_bind_ok (root_cap_getCapBounds s)]
  dsimp only
  simp only [show decodedBoundsInfinite 0 18446744073709551616 = true from decodedBoundsInfinite_root,
             Bool.or_true]
  rfl

/-- **Baseline RV64 Data-Access Compatibility**:
    In `IntPtrMode` (in particular whenever `CRE = 0`) with `ddc = root_cap`,
    `ext_data_get_addr` succeeds with `Ext_DataAddr_OK (virtaddr.Virtaddr newAddr)` on
    EVERY valid data/cache access type with `0 < width` — zero spurious CHERI data faults. -/
theorem ext_data_get_addr_cre_false_root_ddc_ok (base_reg : regidx) (offset : BitVec 64)
    (acc : AccessType ext_access_type) (width : Nat) (base_val : BitVec 64) (s : State)
    (hvalid : isValidDataAccessType acc)
    (hmode : (effective_cheri_mode ()).run s = .ok .IntPtrMode s)
    (hddc : s.regs.get? Register.ddc = some root_cap)
    (hxv : (rX_bits base_reg).run s = .ok base_val s)
    (hpos : 0 < width) :
    (ext_data_get_addr base_reg offset acc width).run s =
      .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr (base_val + offset))) s := by
  have hga : (get_cheri_mode_cap_addr base_reg offset).run s =
      .ok (root_cap, virtaddr.Virtaddr (base_val + offset)) s := by
    unfold get_cheri_mode_cap_addr
    rw [esm_bind_ok hmode, esm_bind_ok (readReg_eval hddc), esm_bind_ok hxv]; rfl
  have hR := root_cap_canR s
  have hW := root_cap_canW s
  have htm : capTaggedAndNotMalformed root_cap = true := by
    unfold capTaggedAndNotMalformed
    rw [root_cap_isMalformed_false]; rfl
  have hns : capIsSealed root_cap = false := rfl
  have hin := root_cap_inCapBounds_ok (base_val + offset) width s
  have hany := root_cap_anyByteInCapBounds_ok (base_val + offset) width s hpos
  have hinf := root_cap_boundsInfinite s
  have h4096 : (4096 ≤b Functions.cap_max_len) = true := by
    unfold Functions.cap_max_len; decide
  have hor_inf : ((pure (validAddrRange (base_val + offset) width) : SailM Bool) <||>
      capBoundsInfinite root_cap).run s = .ok true s := by
    cases validAddrRange (base_val + offset) width
    · rw [orM_run_false (rfl : (pure false : SailM Bool).run s = .ok false s)]; exact hinf
    · exact orM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)
  have hcheck :
      ((pure (capTaggedAndNotMalformed root_cap) : SailM Bool) <&&>
       (pure (Functions.not (capIsSealed root_cap)) <&&>
        (pure true <&&>
         (pure true <&&>
          ((pure (validAddrRange (base_val + offset) width) <||> capBoundsInfinite root_cap) <&&>
           (anyByteInCapBounds root_cap (base_val + offset) width <&&>
            (pure false <||> inCapBounds root_cap (base_val + offset) width))))))).run s =
      .ok true s := by
    rw [andM_run_true (by rw [htm]; rfl),
        andM_run_true (by rw [hns]; rfl),
        andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s),
        andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s),
        andM_run_true hor_inf,
        andM_run_true hany,
        orM_run_false (rfl : (pure false : SailM Bool).run s = .ok false s),
        hin]
  have hcheck_cf :
      ((pure (capTaggedAndNotMalformed root_cap) : SailM Bool) <&&>
       (pure (Functions.not (capIsSealed root_cap)) <&&>
        (pure true <&&>
         (pure true <&&>
          ((pure (validAddrRange (base_val + offset) width) <||> capBoundsInfinite root_cap) <&&>
           (anyByteInCapBounds root_cap (base_val + offset) width <&&>
            (pure true <||> inCapBounds root_cap (base_val + offset) width))))))).run s =
      .ok true s := by
    rw [andM_run_true (by rw [htm]; rfl),
        andM_run_true (by rw [hns]; rfl),
        andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s),
        andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s),
        andM_run_true hor_inf,
        andM_run_true hany,
        orM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
  unfold ext_data_get_addr
  rw [esm_bind_ok (by rw [h4096]; rfl : (sail_assert (4096 ≤b Functions.cap_max_len) _).run s = .ok () s)]
  dsimp only
  rw [esm_bind_ok hga]
  dsimp only
  cases acc with
  | Read r =>
    cases r with
    | Data =>
      dsimp only
      simp only [bind_assoc, pure_bind, bits_of_virtaddr]
      rw [esm_bind_ok hR, esm_bind_ok hcheck]; rfl
    | Tagged => cases hvalid
  | Write w =>
    cases w with
    | Data =>
      dsimp only
      simp only [bind_assoc, pure_bind, bits_of_virtaddr]
      rw [esm_bind_ok hW, esm_bind_ok hcheck]; rfl
    | Tagged => cases hvalid
  | ReadWrite rw =>
    rcases rw with ⟨r, w⟩
    cases r <;> cases w <;> (try cases hvalid)
    dsimp only
    simp only [bind_assoc, pure_bind, bits_of_virtaddr]
    rw [esm_bind_ok hR, esm_bind_ok hW, esm_bind_ok hcheck]; rfl
  | Cache c =>
    cases c with
    | CleanFlush =>
      dsimp only
      simp only [bind_assoc, pure_bind, bits_of_virtaddr]
      rw [esm_bind_ok hR, esm_bind_ok hW, esm_bind_ok hcheck_cf]; rfl
    | Inval =>
      dsimp only
      simp only [bind_assoc, pure_bind, bits_of_virtaddr]
      rw [esm_bind_ok hR, esm_bind_ok hW, esm_bind_ok hcheck]; rfl
    | Zero =>
      dsimp only
      simp only [bind_assoc, pure_bind, bits_of_virtaddr]
      rw [esm_bind_ok hW, esm_bind_ok hcheck]; rfl
  | InstructionFetch _ => cases hvalid

/-- **Baseline RV64 Fetch Compatibility**:
    When `PCC = root_cap`, `cheri_fetch_addr_check` succeeds with
    `Ext_FetchAddr_OK (virtaddr.Virtaddr addr)` for every fetch parcel
    (regardless of `validAddr` or `debug_mode_active`). -/
theorem cheri_fetch_addr_check_root_pcc_ok (start_addr addr : BitVec 64) (len : Nat) (s : State)
    (hdbg : ∃ d, s.regs.get? Register.debug_mode_active = some d) :
    (cheri_fetch_addr_check start_addr addr root_cap len).run s =
      .ok (.Ext_FetchAddr_OK (virtaddr.Virtaddr addr)) s := by
  obtain ⟨d, hd⟩ := hdbg
  unfold cheri_fetch_addr_check
  rw [esm_bind_ok (readReg_eval hd)]
  cases d with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htm : capTaggedAndNotMalformed root_cap = true := by
      unfold capTaggedAndNotMalformed
      rw [root_cap_isMalformed_false]; rfl
    have hns : capIsSealed root_cap = false := rfl
    have hX := root_cap_canX s
    have hinf := root_cap_boundsInfinite s
    have hin := root_cap_inCapBounds_ok addr len s
    have hor_inf : ∀ a : BitVec 64,
        ((pure (validAddr a) : SailM Bool) <||> capBoundsInfinite root_cap).run s = .ok true s := by
      intro a
      cases validAddr a
      · rw [orM_run_false (rfl : (pure false : SailM Bool).run s = .ok false s)]; exact hinf
      · exact orM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)
    by_cases hs : start_addr = addr
    · subst hs
      simp only [beq_self_eq_true, ↓reduceIte]
      have hc :
          ((pure (capTaggedAndNotMalformed root_cap) : SailM Bool) <&&>
           (pure (Functions.not (capIsSealed root_cap)) <&&>
            (canX root_cap <&&>
             ((pure (validAddr start_addr) <||> capBoundsInfinite root_cap) <&&>
              inCapBounds root_cap start_addr len)))).run s = .ok true s := by
        rw [andM_run_true (by rw [htm]; rfl),
            andM_run_true (by rw [hns]; rfl),
            andM_run_true hX,
            andM_run_true (hor_inf start_addr),
            hin]
      rw [esm_bind_ok hc]; rfl
    · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte]
      have hc :
          ((pure (validAddr (BitVec.addInt addr 1)) <||> capBoundsInfinite root_cap) <&&>
           inCapBounds root_cap addr len).run s = .ok true s := by
        rw [andM_run_true (hor_inf (BitVec.addInt addr 1)), hin]
      rw [esm_bind_ok hc]; rfl

/-- **Baseline RV64 Compatibility Summary when `CRE = 0`**:
    When `cheri_registers_enabled () = false`:
    1. `effective_cheri_mode () = IntPtrMode`;
    2. with `ddc = root_cap`, every valid data/cache access succeeds without
       spurious CHERI faults;
    3. with `PCC = root_cap`, every instruction fetch check succeeds without
       spurious CHERI faults.

    (Complemented by `IntPtrSandboxing.ext_decode_cre_false_no_cheri` and
    `IntPtrSandboxing.ext_decode_compressed_cre_false_no_cheri` for CHERI decode suppression.) -/
theorem cre_false_baseline_rv64_compatible (s : State)
    (hcre : (cheri_registers_enabled ()).run s = .ok false s)
    (hddc : s.regs.get? Register.ddc = some root_cap)
    (hdbg : ∃ d, s.regs.get? Register.debug_mode_active = some d) :
    (effective_cheri_mode ()).run s = .ok .IntPtrMode s ∧
    (∀ (base_reg : regidx) (offset base_val : BitVec 64)
       (acc : AccessType ext_access_type) (width : Nat),
      isValidDataAccessType acc →
      (rX_bits base_reg).run s = .ok base_val s →
      0 < width →
      (ext_data_get_addr base_reg offset acc width).run s =
        .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr (base_val + offset))) s) ∧
    (∀ (start_addr addr : BitVec 64) (len : Nat),
      (cheri_fetch_addr_check start_addr addr root_cap len).run s =
        .ok (.Ext_FetchAddr_OK (virtaddr.Virtaddr addr)) s) :=
  have hmode := effective_cheri_mode_of_cre_false hcre
  ⟨hmode,
   fun base_reg offset base_val acc width hvalid hxv hpos =>
     ext_data_get_addr_cre_false_root_ddc_ok base_reg offset acc width base_val s
       hvalid hmode hddc hxv hpos,
   fun start_addr addr len =>
     cheri_fetch_addr_check_root_pcc_ok start_addr addr len s hdbg⟩

end CheriProofs
