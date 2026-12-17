/-
  CheriProofs/RvyGatingAndExactSpecs.lean

  Formal verification of RISC-V CHERI (RVY64D) extension gating, CSR legalization,
  permission legalization algebra, and exact functional specifications for capability
  manipulation instructions:

  1. RVY extension gating & CSR legalization:
     - `currentlyEnabled_Y_spec`: Exact iff characterization of `currentlyEnabled Ext_Y`
       (`hartSupports Ext_Y && _get_Misa_Y misa == 1#1`).
     - `cheri_registers_enabled_spec`: Exact gating across `debug_mode_active`,
       `Machine` (`Y`), `Supervisor` (`Y ∧ menvcfg.Y`), and `User`
       (`Y ∧ menvcfg.Y ∧ (¬S ∨ senvcfg.Y)`), matching `riscv-priv-integration.adoc`.
     - `ext_allow_disable_Y_requires_all_six_root`: Clearing `misa.Y` is allowed ONLY
       when ALL 6 architectural capability CSRs (`PCC`, `ddc`, `mepc_y`, `mtvec_y`,
       `sepc_y`, `stvec_y`) satisfy `is_root`.
     - `legalize_misa_blocks_disable_Y`: Attempting to clear `misa.Y` when
       `ext_allow_disable_Y` is `false` leaves `misa` completely unchanged.
     - `legalize_menvcfg_Y_bit`, `legalize_senvcfg_Y_bit`: Exact `Y` bit legalization
       in `menvcfg` and `senvcfg` (confirming `senvcfg.Y` is independent of `menvcfg.Y`).
     - `ext_legalize_mstatus_yrg_spec`, `ext_xstatus_yrg_roundtrip`: Exact `YRGE`,
       `SYRG`, `UYRG` preservation and `mstatus`/`sstatus` lower/lift round-trip.
  2. Permission legalization algebra (`legalizePermsAndMode_64`):
     - `legalizePermsAndMode_64_idempotent`: `legalize ∘ legalize = legalize`.
     - `legalizePermsAndMode_64_monotone`: Never sets any unset permission bit and
       preserves mode whenever `X = true` (complementing
       `IntegrityAndMemChecks.legalizePermsAndMode_64_rules`).
  3. Exact functional specs for capability manipulation instructions:
     - `capToMetadataBits_bitsToCap_roundtrip`, `execute_YHIW_spec`:
       `YHIW` always writes an untagged capability with exact address `rs1` and lossless
       64-bit metadata round-trip back through `capToMetadataBits` (`YHIR`).
     - `execute_YBLD_spec`: Exact iff tag condition (`rs1.tag ∧ ¬rs1.sealed ∧ capIsSubset rs2 rs1`).
     - `execute_YUNSEALS_spec`: Exact iff tag & unsealing condition
       (`rs1.tag ∧ rs2.tag ∧ ¬rs1.sealed ∧ rs2.sealed ∧ capIsSubset (unseal rs2) rs1`).
     - `execute_YSS_spec`: Exact iff result (`1#64` iff `rs1.tag = rs2.tag ∧ capIsSubset rs2 rs1`).
     - `execute_YMODEW_spec`: Exact behavior for sealed/malformed, non-`X`, and `X` capabilities.
     - `execute_YPERMC_spec`: Exact permission clearing, malformed tag clearing, sealed
       modification tag clearing, and tag preservation on unsealed valid capabilities.
     - `execute_YBNDSW_spec`, `execute_YBNDSRW_spec`: Exact iff tag conditions contrasting
       exact-bounds (`YBNDSW`) vs rounded-bounds (`YBNDSRW`).
-/

import CheriProofs.StateTransitions
import CheriProofs.IntegrityAndMemChecks
import LeanRV64D.RiscvInstsEnd

namespace CheriProofs

open LeanRV64D
open LeanRV64D.Functions
open Sail
open Privilege extension PointerMode ExecutionResult

/-! ### 1. RVY Extension Gating & CSR Legalization -/

private theorem andM_true_run (m : SailM Bool) (s : State) :
    ((Pure.pure true : SailM Bool) <&&> m).run s = m.run s := rfl

private theorem andM_false_run (m : SailM Bool) (s : State) :
    ((Pure.pure false : SailM Bool) <&&> m).run s = .ok false s := rfl

private theorem orM_true_run (m : SailM Bool) (s : State) :
    ((Pure.pure true : SailM Bool) <||> m).run s = .ok true s := rfl

private theorem orM_false_run (m : SailM Bool) (s : State) :
    ((Pure.pure false : SailM Bool) <||> m).run s = m.run s := rfl

private theorem andM_run_true {m1 m2 : SailM Bool} {s s1 : State}
    (h : m1.run s = .ok true s1) : (m1 <&&> m2).run s = m2.run s1 := by
  unfold _root_.andM; rw [esm_bind_ok h]; rfl

private theorem andM_run_false {m1 m2 : SailM Bool} {s s1 : State}
    (h : m1.run s = .ok false s1) : (m1 <&&> m2).run s = .ok false s1 := by
  unfold _root_.andM; rw [esm_bind_ok h]; rfl

private theorem orM_run_true {m1 m2 : SailM Bool} {s s1 : State}
    (h : m1.run s = .ok true s1) : (m1 <||> m2).run s = .ok true s1 := by
  unfold _root_.orM; rw [esm_bind_ok h]; rfl

private theorem orM_run_false {m1 m2 : SailM Bool} {s s1 : State}
    (h : m1.run s = .ok false s1) : (m1 <||> m2).run s = m2.run s1 := by
  unfold _root_.orM; rw [esm_bind_ok h]; rfl

/-- **Exact `currentlyEnabled Ext_Y` Specification**:
    When `misa` is present in `s`, `currentlyEnabled Ext_Y` is read-only and evaluates
    to `hartSupports Ext_Y && (_get_Misa_Y misa == 1#1)`. -/
theorem currentlyEnabled_Y_spec (s : State) (misa_v : BitVec 64)
    (hmisa : s.regs.get? Register.misa = some misa_v) :
    (currentlyEnabled Ext_Y).run s =
      .ok (hartSupports Ext_Y && (_get_Misa_Y misa_v == 1#1)) s := by
  unfold currentlyEnabled
  have hrm : (readReg Register.misa).run s = .ok misa_v s := by
    sail_run_simp; simp only [hmisa]; rfl
  cases hartSupports Ext_Y with
  | false => exact andM_false_run _ s
  | true =>
    rw [andM_true_run, Bool.true_and]
    rw [esm_bind_ok hrm]; rfl

/-- **Exact `cheri_registers_enabled` Specification Across All Privilege Levels**:
    Matching `riscv-priv-integration.adoc` (Section "Disabling CHERI"):
    1. In debug mode (`debug_mode_active = true`), `cheri_registers_enabled ()` ALWAYS
       returns `true`.
    2. Outside debug mode (`debug_mode_active = false`), `cheri_registers_enabled ()`
       is read-only and returns:
       - `Machine`: `y_en`
       - `Supervisor`: `y_en && (menvcfg.Y == 1)`
       - `User`: `y_en && (menvcfg.Y == 1) && (!s_en || senvcfg.Y == 1)`
       where `y_en = currentlyEnabled Ext_Y` and `s_en = currentlyEnabled Ext_S`. -/
theorem cheri_registers_enabled_spec (s : State) (dbg : Bool)
    (priv : Privilege) (menv senv : BitVec 64) (y_en s_en : Bool)
    (hdbg : s.regs.get? Register.debug_mode_active = some dbg)
    (hpriv : s.regs.get? Register.true_cur_privilege = some priv)
    (hmenv : s.regs.get? Register.menvcfg = some menv)
    (hsenv : s.regs.get? Register.senvcfg = some senv)
    (hy : (currentlyEnabled Ext_Y).run s = .ok y_en s)
    (hs : (currentlyEnabled Ext_S).run s = .ok s_en s) :
    (cheri_registers_enabled ()).run s =
      .ok (if dbg then true
           else match priv with
           | .Machine => y_en
           | .Supervisor => y_en && (_get_MEnvcfg_Y menv == 1#1)
           | .User => y_en && (_get_MEnvcfg_Y menv == 1#1) && (!s_en || (_get_SEnvcfg_Y senv == 1#1))) s := by
  have hrm_dbg : (readReg Register.debug_mode_active).run s = .ok dbg s := by
    sail_run_simp; simp only [hdbg]; rfl
  have hrm_priv : (readReg Register.true_cur_privilege).run s = .ok priv s := by
    sail_run_simp; simp only [hpriv]; rfl
  have hrm_menv : (readReg Register.menvcfg).run s = .ok menv s := by
    sail_run_simp; simp only [hmenv]; rfl
  have hrm_senv : (readReg Register.senvcfg).run s = .ok senv s := by
    sail_run_simp; simp only [hsenv]; rfl
  have hacc1 : ∀ b : BitVec 1, (BitVec.access b 0 == 1#1) = (b == 1#1) := by
    intro b
    have hcases : b = 0#1 ∨ b = 1#1 := by bv_decide
    rcases hcases with rfl | rfl <;> rfl
  unfold cheri_registers_enabled
  rw [esm_bind_ok hrm_dbg]
  cases dbg with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases y_en with
    | false =>
      rw [andM_run_false hy]
      cases priv <;> rfl
    | true =>
      rw [andM_run_true hy]
      have hcur : (cur_privilege ()).run s = .ok priv s := by
        unfold cur_privilege; rw [esm_bind_ok hrm_dbg]; exact hrm_priv
      rw [esm_bind_ok hcur, esm_bind_ok hrm_menv, esm_bind_ok hrm_senv]
      unfold feature_enabled_for_priv
      cases priv with
      | Machine => rfl
      | Supervisor => simp only [Bool.true_and, hacc1]; rfl
      | User =>
        simp only [Bool.true_and, hacc1]
        cases (_get_MEnvcfg_Y menv == 1#1) with
        | false => exact andM_false_run _ s
        | true =>
          rw [andM_true_run, Bool.true_and, esm_bind_ok hs]; rfl

/-- **`ext_allow_disable_Y` Requires All 6 Architectural Capability CSRs to Be Root**:
    `ext_allow_disable_Y ()` returns `true` ONLY IF `PCC`, `ddc`, `mepc_y`, `mtvec_y`,
    `sepc_y`, and `stvec_y` ALL satisfy `is_root` (tagged, unsealed, infinite bounds,
    all permissions = 1, SDP = 0xf, G = 1). -/
theorem ext_allow_disable_Y_requires_all_six_root (s s' : State)
    (hrun : (ext_allow_disable_Y ()).run s = .ok true s') :
    s' = s ∧
    ∃ pcc ddc mepc mtvec sepc stvec,
      s.regs.get? Register.PCC = some pcc ∧
      s.regs.get? Register.ddc = some ddc ∧
      s.regs.get? Register.mepc_y = some mepc ∧
      s.regs.get? Register.mtvec_y = some mtvec ∧
      s.regs.get? Register.sepc_y = some sepc ∧
      s.regs.get? Register.stvec_y = some stvec ∧
      (is_root pcc).run s = .ok true s ∧
      (is_root ddc).run s = .ok true s ∧
      (is_root mepc).run s = .ok true s ∧
      (is_root mtvec).run s = .ok true s ∧
      (is_root sepc).run s = .ok true s ∧
      (is_root stvec).run s = .ok true s := by
  have his_root_se : ∀ c s0 b s1, (is_root c).run s0 = .ok b s1 → s1 = s0 := by
    intro c s0 b s1 h
    unfold is_root _root_.andM at h
    sail_step h => b1, sa, h1; rw [(pure_ok_iff.mp h1).2.symm] at h
    cases b1
    · exact (pure_ok_iff.mp h).2.symm
    · sail_step h => b2, sb, h2; rw [(pure_ok_iff.mp h2).2.symm] at h
      cases b2
      · exact (pure_ok_iff.mp h).2.symm
      · sail_step h => bi, sc, h3; rw [(pureSail_capBoundsInfinite c).stateEq h3] at h
        exact (pure_ok_iff.mp h).2.symm
  unfold ext_allow_disable_Y at hrun
  sail_step hrun => pcc, sa1, hpcc; obtain ⟨hg_pcc, hsa1⟩ := readReg_ok_elim hpcc; rw [hsa1] at hrun
  obtain ⟨s1, h1, hrun⟩ := andM_ok_true hrun
  have hs1 := his_root_se pcc s true s1 h1; rw [hs1] at h1 hrun
  sail_step hrun => ddc, sa2, hddc; obtain ⟨hg_ddc, hsa2⟩ := readReg_ok_elim hddc; rw [hsa2] at hrun
  obtain ⟨s2, h2, hrun⟩ := andM_ok_true hrun
  have hs2 := his_root_se ddc s true s2 h2; rw [hs2] at h2 hrun
  sail_step hrun => mepc, sa3, hmepc; obtain ⟨hg_mepc, hsa3⟩ := readReg_ok_elim hmepc; rw [hsa3] at hrun
  obtain ⟨s3, h3, hrun⟩ := andM_ok_true hrun
  have hs3 := his_root_se mepc s true s3 h3; rw [hs3] at h3 hrun
  sail_step hrun => mtvec, sa4, hmtvec; obtain ⟨hg_mtvec, hsa4⟩ := readReg_ok_elim hmtvec; rw [hsa4] at hrun
  obtain ⟨s4, h4, hrun⟩ := andM_ok_true hrun
  have hs4 := his_root_se mtvec s true s4 h4; rw [hs4] at h4 hrun
  sail_step hrun => sepc, sa5, hsepc; obtain ⟨hg_sepc, hsa5⟩ := readReg_ok_elim hsepc; rw [hsa5] at hrun
  obtain ⟨s5, h5, hrun⟩ := andM_ok_true hrun
  have hs5 := his_root_se sepc s true s5 h5; rw [hs5] at h5 hrun
  sail_step hrun => stvec, sa6, hstvec; obtain ⟨hg_stvec, hsa6⟩ := readReg_ok_elim hstvec; rw [hsa6] at hrun
  have hs' := his_root_se stvec s true s' hrun; rw [hs'] at hrun
  exact ⟨hs', pcc, ddc, mepc, mtvec, sepc, stvec,
    hg_pcc, hg_ddc, hg_mepc, hg_mtvec, hg_sepc, hg_stvec, h1, h2, h3, h4, h5, hrun⟩

/-- **`legalize_misa` Refuses to Clear `misa.Y` Unless `ext_allow_disable_Y` Holds**:
    If `m.Y = 1`, `v.Y = 0`, and `ext_allow_disable_Y ()` returns `false`, then
    `legalize_misa m v` returns the old `m` completely unchanged (regardless of
    `sys_enable_writable_misa` or `nextPC`). -/
theorem legalize_misa_blocks_disable_Y (m v : BitVec 64) (s : State) (npc : BitVec 64)
    (hmY : _get_Misa_Y m = 1#1)
    (hvY : _get_Misa_Y v = 0#1)
    (hnpc : s.regs.get? Register.nextPC = some npc)
    (hno : (ext_allow_disable_Y ()).run s = .ok false s) :
    (legalize_misa m v).run s = .ok m s := by
  unfold legalize_misa
  have hY_branch : ((pure (_get_Misa_Y m == 1#1) : SailM Bool) <&&>
      ((pure (_get_Misa_Y (Mk_Misa v) == 0#1) : SailM Bool) <&&>
        (do pure (Functions.not (← ext_allow_disable_Y ()))))).run s = .ok true s := by
    simp only [hmY, hvY, Mk_Misa, beq_self_eq_true]
    rw [andM_true_run, andM_true_run, esm_bind_ok hno]; rfl
  have hor : ((pure (Functions.not Functions.sys_enable_writable_misa) : SailM Bool) <||>
      (((pure (_get_Misa_C (Mk_Misa v) == 0#1) <&&>
         (do pure (BitVec.access (← readReg Register.nextPC) 1 == 1#1))) <||>
        (pure (_get_Misa_Y m == 1#1) <&&>
          (pure (_get_Misa_Y (Mk_Misa v) == 0#1) <&&>
            (do pure (Functions.not (← ext_allow_disable_Y ())))))))).run s = .ok true s := by
    cases Functions.sys_enable_writable_misa with
    | false => exact orM_true_run _ s
    | true =>
      rw [show Functions.not true = false from rfl, orM_false_run]
      have hrnpc : (readReg Register.nextPC).run s = .ok npc s := by
        sail_run_simp; simp only [hnpc]; rfl
      cases (_get_Misa_C (Mk_Misa v) == 0#1) with
      | false =>
        rw [orM_run_false (andM_false_run _ s)]
        exact hY_branch
      | true =>
        have hc : ((pure true : SailM Bool) <&&>
            (do pure (BitVec.access (← readReg Register.nextPC) 1 == 1#1))).run s =
            .ok (BitVec.access npc 1 == 1#1) s := by
          rw [andM_true_run, esm_bind_ok hrnpc]; rfl
        cases hbit : (BitVec.access npc 1 == 1#1) with
        | true => rw [hbit] at hc; exact orM_run_true hc
        | false => rw [hbit] at hc; rw [orM_run_false hc]; exact hY_branch
  rw [esm_bind_ok hor]; rfl

private theorem get_update_MEnvcfg_Y (x : BitVec 64) (y : BitVec 1) :
    _get_MEnvcfg_Y (_update_MEnvcfg_Y x y) = y := by
  unfold _get_MEnvcfg_Y _update_MEnvcfg_Y Sail.BitVec.extractLsb
    Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  bv_decide

private theorem get_update_SEnvcfg_Y (x : BitVec 64) (y : BitVec 1) :
    _get_SEnvcfg_Y (_update_SEnvcfg_Y x y) = y := by
  unfold _get_SEnvcfg_Y _update_SEnvcfg_Y Sail.BitVec.extractLsb
    Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  bv_decide

/-- **Exact `Y` Bit Behavior of `legalize_menvcfg`**:
    `legalize_menvcfg o v` sets `menvcfg.Y` to `v.Y` if `currentlyEnabled Ext_Y = true`,
    and hardwires `menvcfg.Y = 0` otherwise. -/
theorem legalize_menvcfg_Y_bit (o v res : BitVec 64) (s s' : State) (y_en : Bool)
    (hy : (currentlyEnabled Ext_Y).run s = .ok y_en s)
    (hrun : (legalize_menvcfg o v).run s = .ok res s') :
    _get_MEnvcfg_Y res = if y_en then _get_MEnvcfg_Y v else 0#1 := by
  unfold legalize_menvcfg at hrun
  sail_step hrun => b1, s1, h1
  have hs1 : s1 = s := by
    sail_step h1 => c, sc, hc
    have hsc : sc = s := by unfold currentlyEnabled at hc; exact (pure_ok_iff.mp hc).2.symm
    rw [hsc] at h1; cases c <;> exact (pure_ok_iff.mp h1).2.symm
  rw [hs1] at hrun
  sail_step hrun => b2, s2, h2
  have hs2 : s2 = s := by
    sail_step h2 => c, sc, hc
    have hsc : sc = s := by unfold currentlyEnabled at hc; exact (pure_ok_iff.mp hc).2.symm
    rw [hsc] at h2; cases c <;> exact (pure_ok_iff.mp h2).2.symm
  rw [hs2] at hrun
  sail_step hrun => b3, s3, h3
  have hs3 : s3 = s := by
    sail_step h3 => c, sc, hc
    have hsc : sc = s := by unfold currentlyEnabled at hc; exact (pure_ok_iff.mp hc).2.symm
    rw [hsc] at h3; cases c <;> exact (pure_ok_iff.mp h3).2.symm
  rw [hs3] at hrun
  sail_step hrun => b4, s4, h4
  have hs4 : s4 = s := by
    sail_step h4 => c, sc, hc
    have hsc : sc = s := by unfold currentlyEnabled at hc; exact (pure_ok_iff.mp hc).2.symm
    rw [hsc] at h4
    cases c
    · exact (pure_ok_iff.mp h4).2.symm
    · simp only [↓reduceIte] at h4; split at h4 <;> exact (pure_ok_iff.mp h4).2.symm
  rw [hs4] at hrun
  sail_step hrun => ybit, s5, h5
  rw [esm_bind_ok hy] at h5
  cases y_en with
  | false =>
    obtain ⟨hybit, _⟩ := pure_ok_iff.mp h5
    obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
    rw [← hres, get_update_MEnvcfg_Y, ← hybit]; rfl
  | true =>
    obtain ⟨hybit, _⟩ := pure_ok_iff.mp h5
    obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
    rw [← hres, get_update_MEnvcfg_Y, ← hybit]; rfl

/-- **Exact `Y` Bit Behavior of `legalize_senvcfg`**:
    `legalize_senvcfg o v` sets `senvcfg.Y` to `v.Y` if `currentlyEnabled Ext_Y = true`
    (independent of `menvcfg.Y`, matching `riscv-priv-integration.adoc`), and hardwires
    `senvcfg.Y = 0` otherwise. -/
theorem legalize_senvcfg_Y_bit (o v res : BitVec 64) (s s' : State) (y_en : Bool)
    (hy : (currentlyEnabled Ext_Y).run s = .ok y_en s)
    (hrun : (legalize_senvcfg o v).run s = .ok res s') :
    _get_SEnvcfg_Y res = if y_en then _get_SEnvcfg_Y v else 0#1 := by
  unfold legalize_senvcfg at hrun
  sail_step hrun => b1, s1, h1
  have hs1 : s1 = s := by
    sail_step h1 => c, sc, hc
    have hsc : sc = s := by unfold currentlyEnabled at hc; exact (pure_ok_iff.mp hc).2.symm
    rw [hsc] at h1; cases c <;> exact (pure_ok_iff.mp h1).2.symm
  rw [hs1] at hrun
  sail_step hrun => b2, s2, h2
  have hs2 : s2 = s := by
    sail_step h2 => c, sc, hc
    have hsc : sc = s := by unfold currentlyEnabled at hc; exact (pure_ok_iff.mp hc).2.symm
    rw [hsc] at h2; cases c <;> exact (pure_ok_iff.mp h2).2.symm
  rw [hs2] at hrun
  sail_step hrun => b3, s3, h3
  have hs3 : s3 = s := by
    sail_step h3 => c, sc, hc
    have hsc : sc = s := by unfold currentlyEnabled at hc; exact (pure_ok_iff.mp hc).2.symm
    rw [hsc] at h3
    cases c
    · exact (pure_ok_iff.mp h3).2.symm
    · simp only [↓reduceIte] at h3; split at h3 <;> exact (pure_ok_iff.mp h3).2.symm
  rw [hs3] at hrun
  sail_step hrun => ybit, s4, h4
  rw [esm_bind_ok hy] at h4
  cases y_en with
  | false =>
    obtain ⟨hybit, _⟩ := pure_ok_iff.mp h4
    obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
    rw [← hres, get_update_SEnvcfg_Y, ← hybit]; rfl
  | true =>
    obtain ⟨hybit, _⟩ := pure_ok_iff.mp h4
    obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun
    rw [← hres, get_update_SEnvcfg_Y, ← hybit]; rfl

/-- **Exact `YRGE`/`SYRG`/`UYRG` Field Specification for `ext_legalize_mstatus` & `lower`/`lift`**:
    1. `ext_legalize_mstatus m v` copies `YRGE`, `SYRG`, and `UYRG` from `v` into `m`.
    2. `ext_lower_mstatus m s0` mirrors `YRGE`, `SYRG`, and `UYRG` from `mstatus` to `sstatus`.
    3. `ext_lift_sstatus m (ext_lower_mstatus m s0) = m` (lossless round-trip of CHERI
       `mstatus`/`sstatus` extension bits!). -/
theorem ext_xstatus_yrg_roundtrip (m v s0 : BitVec 64) :
    _get_Mstatus_YRGE (ext_legalize_mstatus m v) = _get_Mstatus_YRGE v ∧
    _get_Mstatus_SYRG (ext_legalize_mstatus m v) = _get_Mstatus_SYRG v ∧
    _get_Mstatus_UYRG (ext_legalize_mstatus m v) = _get_Mstatus_UYRG v ∧
    _get_Sstatus_YRGE (ext_lower_mstatus m s0) = _get_Mstatus_YRGE m ∧
    _get_Sstatus_SYRG (ext_lower_mstatus m s0) = _get_Mstatus_SYRG m ∧
    _get_Sstatus_UYRG (ext_lower_mstatus m s0) = _get_Mstatus_UYRG m ∧
    ext_lift_sstatus m (ext_lower_mstatus m s0) = m := by
  unfold ext_legalize_mstatus ext_lower_mstatus ext_lift_sstatus
    _get_Mstatus_YRGE _get_Mstatus_SYRG _get_Mstatus_UYRG
    _update_Mstatus_YRGE _update_Mstatus_SYRG _update_Mstatus_UYRG
    _get_Sstatus_YRGE _get_Sstatus_SYRG _get_Sstatus_UYRG
    _update_Sstatus_YRGE _update_Sstatus_SYRG _update_Sstatus_UYRG
    Sail.BitVec.extractLsb Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  simp only [Int.reduceSub, Int.reduceToNat, Nat.reduceSub, Nat.reduceAdd]
  bv_decide

/-! ### 2. `legalizePermsAndMode_64` Algebra (Idempotence & Monotonicity) -/

/-- **Idempotence of `legalizePermsAndMode_64`**:
    Applying `legalizePermsAndMode_64` twice is identical to applying it once for every
    possible `(p, m)` combination. -/
theorem legalizePermsAndMode_64_idempotent (p : ArchPerms) (m : PointerMode) :
    let r := legalizePermsAndMode_64 p m
    legalizePermsAndMode_64 r.1 r.2 = r := by
  rcases p with ⟨_, _, _, _, _, _, _, _⟩
  cases m <;> simp only [legalizePermsAndMode_64, pointer_mode_encdec_backwards] <;> grind

/-- **Monotonicity & Mode Preservation of `legalizePermsAndMode_64`**:
    Complementing `IntegrityAndMemChecks.legalizePermsAndMode_64_rules`, legalization
    NEVER sets a permission bit that was not already set, and preserves `mode` whenever
    `p.X = true`. -/
theorem legalizePermsAndMode_64_monotone (p : ArchPerms) (m : PointerMode) :
    let r := legalizePermsAndMode_64 p m
    (r.1.R = true → p.R = true) ∧
    (r.1.W = true → p.W = true) ∧
    (r.1.C = true → p.C = true) ∧
    (r.1.LM = true → p.LM = true) ∧
    (r.1.LG = true → p.LG = true) ∧
    (r.1.SL = true → p.SL = true) ∧
    (r.1.X = true → p.X = true) ∧
    (r.1.ASR = true → p.ASR = true) ∧
    (p.X = true → r.2 = m) := by
  rcases p with ⟨_, _, _, _, _, _, _, _⟩
  cases m <;> simp only [legalizePermsAndMode_64, pointer_mode_encdec_backwards] <;> grind

/-! ### 3. Exact Functional Specs for Capability Manipulation Instructions -/

private theorem to_bits_6_sub_toNatInt :
    ∀ e : BitVec 6, to_bits (l := 6) (52 -i (52 -i Sail.BitVec.toNatInt e)) = e := by
  decide

private theorem enc_dec_EncMetadata (m : BitVec 64) :
    enc_EncMetadata (dec_EncMetadata m) = m := by
  unfold enc_EncMetadata dec_EncMetadata Mk_EncMetadata_64
    _get_EncMetadata_64_SDP _get_EncMetadata_64_AP_P _get_EncMetadata_64_G
    _get_EncMetadata_64_CT _get_EncMetadata_64_EF _get_EncMetadata_64_Tm
    _get_EncMetadata_64_Bm _get_EncMetadata_64_TE _get_EncMetadata_64_BE
    _get_EncMetadata_64_reserved_1 _get_EncMetadata_64_reserved_0
    _update_EncMetadata_64_SDP _update_EncMetadata_64_AP_P _update_EncMetadata_64_G
    _update_EncMetadata_64_CT _update_EncMetadata_64_EF _update_EncMetadata_64_Tm
    _update_EncMetadata_64_Bm _update_EncMetadata_64_TE _update_EncMetadata_64_BE
    _update_EncMetadata_64_reserved_1 _update_EncMetadata_64_reserved_0
    Sail.BitVec.extractLsb Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    Sail.BitVec.slice Functions.zeros
  simp only [Nat.reduceSub, Nat.reduceAdd]
  bv_decide

private theorem bool_bits_fwd_bwd : ∀ b : BitVec 1, bool_bits_forwards (bool_bits_backwards b) = b := by
  decide

private theorem internal_exp_fwd_bwd :
    ∀ b : BitVec 1, internal_exponent_encdec_forwards (internal_exponent_encdec_backwards b) = b := by
  decide

private theorem extract_tm_roundtrip (top2 : BitVec 2) (tm : BitVec 9) (tl : BitVec 3) :
    Sail.BitVec.extractLsb (top2 +++ (tm +++ tl)) (Functions.cap_mantissa_width -i 3) Functions.cap_xe_width = tm := by
  change BitVec.extractLsb' 3 9 (BitVec.append top2 (BitVec.append tm tl)) = tm; bv_decide

private theorem extract_bm_roundtrip (bm : BitVec 11) (bl : BitVec 3) :
    Sail.BitVec.extractLsb (bm +++ bl) (Functions.cap_mantissa_width -i 1) Functions.cap_xe_width = bm := by
  change BitVec.extractLsb' 3 11 (BitVec.append bm bl) = bm; bv_decide

private theorem extract_tl_roundtrip (top2 : BitVec 2) (tm : BitVec 9) (tl : BitVec 3) :
    Sail.BitVec.extractLsb (top2 +++ (tm +++ tl)) (Functions.cap_xe_width -i 1) 0 = tl := by
  change BitVec.extractLsb' 0 3 (BitVec.append top2 (BitVec.append tm tl)) = tl; bv_decide

private theorem extract_bl_roundtrip (bm : BitVec 11) (bl : BitVec 3) :
    Sail.BitVec.extractLsb (bm +++ bl) (Functions.cap_xe_width -i 1) 0 = bl := by
  change BitVec.extractLsb' 0 3 (BitVec.append bm bl) = bl; bv_decide

private theorem extract_te_roundtrip (te be : BitVec 3) :
    Sail.BitVec.extractLsb (te +++ be) ((Functions.cap_xe_width *i 2) -i 1) Functions.cap_xe_width = te := by
  change BitVec.extractLsb' 3 3 (BitVec.append te be) = te; bv_decide

private theorem extract_be_roundtrip (te be : BitVec 3) :
    Sail.BitVec.extractLsb (te +++ be) (Functions.cap_xe_width -i 1) 0 = be := by
  change BitVec.extractLsb' 0 3 (BitVec.append te be) = be; bv_decide

private theorem capToMetadataBits_of_decoded (tag : Bool) (meta' : EncMetadata) (addr : BitVec 64)
    (hle : meta'.LE = Functions.zeros (n := 0)) :
    let internal_exponent := internal_exponent_encdec_backwards meta'.EF
    let MW := Functions.cap_mantissa_width
    let E : CapExponent := if internal_exponent then Functions.cap_max_E -i Sail.BitVec.toNatInt (getMetadataInternalExponent meta') else 0
    let LMSB := if internal_exponent then 0b01#2 else 0#1 +++ getMetadataLE meta'
    let T_low := if Functions.not internal_exponent then meta'.TE else Functions.zeros (n := 3)
    let B_low := if Functions.not internal_exponent then meta'.BE else Functions.zeros (n := 3)
    let T : BitVec (MW - 2) := meta'.Tm +++ T_low
    let B : BitVec MW := meta'.Bm +++ B_low
    let LCout := if zopz0zI_u T (Sail.BitVec.extractLsb B (MW -i 3) 0) then 0b01#2 else 0b00#2
    let T := ((Sail.BitVec.extractLsb B (MW -i 1) (MW -i 2) + LCout) + LMSB) +++ T
    capToMetadataBits (Capability.mk tag meta'.SDP meta'.AP_P meta'.G
      (bool_bits_backwards meta'.CT) internal_exponent E B T meta'.reserved_0 meta'.reserved_1 addr) =
    enc_EncMetadata meta' := by
  unfold capToMetadataBits
  dsimp only [setMetadataLE]
  cases h_ie : internal_exponent_encdec_backwards meta'.EF with
  | true =>
    simp only [↓reduceIte, Functions.not, Bool.not_true, Bool.false_eq_true]
    have he_eq : to_bits (l := Functions.cap_E_width)
        (Functions.cap_max_E -i (Functions.cap_max_E -i Sail.BitVec.toNatInt (getMetadataInternalExponent meta'))) =
        meta'.TE +++ meta'.BE :=
      to_bits_6_sub_toNatInt (meta'.TE +++ meta'.BE)
    refine congrArg enc_EncMetadata ?_
    cases meta' with | mk sdp ap_p g ct ef tm bm te be r1 r0 le =>
    dsimp only at h_ie hle he_eq ⊢
    congr 1
    · exact bool_bits_fwd_bwd ct
    · rw [← h_ie]; exact internal_exp_fwd_bwd ef
    · exact extract_tm_roundtrip _ tm _
    · exact extract_bm_roundtrip bm _
    · rw [he_eq]; exact extract_te_roundtrip te be
    · rw [he_eq]; exact extract_be_roundtrip te be
    · exact hle.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Functions.not, Bool.not_false]
    refine congrArg enc_EncMetadata ?_
    cases meta' with | mk sdp ap_p g ct ef tm bm te be r1 r0 le =>
    dsimp only at h_ie hle ⊢
    congr 1
    · exact bool_bits_fwd_bwd ct
    · rw [← h_ie]; exact internal_exp_fwd_bwd ef
    · exact extract_tm_roundtrip _ tm te
    · exact extract_bm_roundtrip bm be
    · exact extract_tl_roundtrip _ tm te
    · exact extract_bl_roundtrip bm be
    · exact hle.symm

/-- **Lossless Metadata Round-Trip Between `bitsToCap` and `capToMetadataBits`**:
    For EVERY `tag : Bool` and EVERY 128-bit pattern `hi +++ lo` (even malformed or
    with nonzero reserved bits!), `capToMetadataBits (bitsToCap tag (hi +++ lo)) = hi`
    and `(bitsToCap tag (hi +++ lo)).address = lo`. -/
theorem capToMetadataBits_bitsToCap_roundtrip (tag : Bool) (hi lo : BitVec 64) :
    capToMetadataBits (bitsToCap tag (hi +++ lo)) = hi ∧
    (bitsToCap tag (hi +++ lo)).address = lo := by
  have hhi : Sail.BitVec.extractLsb (hi +++ lo) ((Functions.xlen *i 2) -i 1) Functions.xlen = hi := by
    change BitVec.extractLsb' 64 64 (BitVec.append hi lo) = hi; bv_decide
  have hlo : Sail.BitVec.extractLsb (hi +++ lo) (Functions.xlen -i 1) 0 = lo := by
    change BitVec.extractLsb' 0 64 (BitVec.append hi lo) = lo; bv_decide
  constructor
  · unfold bitsToCap
    rw [hhi]
    exact (capToMetadataBits_of_decoded tag (dec_EncMetadata hi) _ rfl).trans (enc_dec_EncMetadata hi)
  · unfold bitsToCap; exact hlo

/-- **Exact `execute_YHIW` Specification (Untagged + Exact `YHIR` Round-Trip)**:
    `execute_YHIW rd rs1 rs2` ALWAYS writes an untagged capability `newCap` whose
    `address = lo` and `capToMetadataBits newCap = hi` (so a subsequent `YHIR`
    recovers `hi` losslessly). -/
theorem execute_YHIW_spec (rd rs1 rs2 : regidx) (s s' : State) (lo hi : BitVec 64)
    (h1 : (rX_bits rs1).run s = .ok lo s)
    (h2 : (rX_bits rs2).run s = .ok hi s)
    (hw : (wY_bits rd (bitsToCap false (hi +++ lo))).run s = .ok () s') :
    (execute_YHIW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧
    (bitsToCap false (hi +++ lo)).tag = false ∧
    (bitsToCap false (hi +++ lo)).address = lo ∧
    capToMetadataBits (bitsToCap false (hi +++ lo)) = hi := by
  have ⟨hmeta, haddr⟩ := capToMetadataBits_bitsToCap_roundtrip false hi lo
  refine ⟨?_, rfl, haddr, hmeta⟩
  unfold execute_YHIW
  rw [esm_bind_ok h1, esm_bind_ok h2, esm_bind_ok hw]; rfl

/-- **Exact `execute_YBLD` Specification**:
    `execute_YBLD rd rs1 rs2` writes `{ rs2_cap with tag := tag }` to `rd`, where
    `tag = true` IFF `rs1_cap.tag = true ∧ rs1_cap.sealed = false ∧ capIsSubset rs2_cap rs1_cap = true`. -/
theorem execute_YBLD_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability) (sub : Bool)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hsub : (capIsSubset rs2_cap rs1_cap).run s = .ok sub s)
    (hw : (wY_bits rd { rs2_cap with tag := rs1_cap.tag && !rs1_cap.sealed && sub }).run s = .ok () s') :
    (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' := by
  unfold execute_YBLD
  rw [esm_bind_ok h1, esm_bind_ok h2]
  have htag : ((pure rs1_cap.tag : SailM Bool) <&&>
      ((pure (Functions.not (capIsSealed rs1_cap)) : SailM Bool) <&&> capIsSubset rs2_cap rs1_cap)).run s =
      .ok (rs1_cap.tag && !rs1_cap.sealed && sub) s := by
    unfold _root_.andM capIsSealed Functions.not
    cases rs1_cap.tag with
    | false => rfl
    | true =>
      cases rs1_cap.sealed with
      | true => rfl
      | false =>
        simp only [Bool.not_false, Bool.true_and, pure_bind]
        exact hsub
  rw [esm_bind_ok htag, esm_bind_ok hw]; rfl

/-- **Exact `execute_YUNSEALS` Specification**:
    `execute_YUNSEALS rd rs1 rs2` writes `{ rs2_cap with sealed := false, tag := tag }` to `rd`,
    where `tag = true` IFF `rs1_cap.tag = true ∧ rs2_cap.tag = true ∧ rs1_cap.sealed = false ∧
    rs2_cap.sealed = true ∧ capIsSubset { rs2_cap with sealed := false } rs1_cap = true`. -/
theorem execute_YUNSEALS_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability) (sub : Bool)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hsub : (capIsSubset { rs2_cap with sealed := false } rs1_cap).run s = .ok sub s)
    (hw : (wY_bits rd { rs2_cap with
        sealed := false
        tag := rs1_cap.tag && rs2_cap.tag && !rs1_cap.sealed && rs2_cap.sealed && sub }).run s = .ok () s') :
    (execute_YUNSEALS rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' := by
  unfold execute_YUNSEALS
  rw [esm_bind_ok h1, esm_bind_ok h2]
  have htag : ((pure rs1_cap.tag : SailM Bool) <&&>
      ((pure ({ rs2_cap with sealed := false }.tag) : SailM Bool) <&&>
        ((pure (Functions.not (capIsSealed rs1_cap)) : SailM Bool) <&&>
          ((pure (capIsSealed rs2_cap) : SailM Bool) <&&>
            capIsSubset { rs2_cap with sealed := false } rs1_cap)))).run s =
      .ok (rs1_cap.tag && rs2_cap.tag && !rs1_cap.sealed && rs2_cap.sealed && sub) s := by
    unfold _root_.andM capIsSealed Functions.not
    cases rs1_cap.tag with
    | false => rfl
    | true =>
      cases rs2_cap.tag with
      | false => rfl
      | true =>
        cases rs1_cap.sealed with
        | true => rfl
        | false =>
          cases rs2_cap.sealed with
          | false => rfl
          | true =>
            simp only [Bool.not_false, Bool.true_and, pure_bind]
            exact hsub
  rw [esm_bind_ok htag, esm_bind_ok hw]; rfl

/-- **Exact `execute_YSS` Specification**:
    `execute_YSS rd rs1 rs2` writes `1#64` to `rd` IFF `rs1_cap.tag = rs2_cap.tag` AND
    `capIsSubset rs2_cap rs1_cap = true`, and writes `0#64` otherwise. -/
theorem execute_YSS_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap rs2_cap : Capability) (sub : Bool)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hsub : (capIsSubset rs2_cap rs1_cap).run s = .ok sub s)
    (hw : (wX_bits rd (if (rs1_cap.tag == rs2_cap.tag) && sub then 1#64 else 0#64)).run s = .ok () s') :
    (execute_YSS rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' := by
  unfold execute_YSS
  rw [esm_bind_ok h1, esm_bind_ok h2]
  have hcond : ((pure (rs1_cap.tag == rs2_cap.tag) : SailM Bool) <&&> capIsSubset rs2_cap rs1_cap).run s =
      .ok ((rs1_cap.tag == rs2_cap.tag) && sub) s := by
    unfold _root_.andM
    cases (rs1_cap.tag == rs2_cap.tag) with
    | false => rfl
    | true => simp only [Bool.true_and, pure_bind]; exact hsub
  rw [esm_bind_ok hcond]
  have hbits : ∀ b : Bool, zero_extend (m := 64) (bool_bits_forwards b) = if b then 1#64 else 0#64 := by
    intro b; cases b <;> rfl
  rw [hbits, esm_bind_ok hw]; rfl

/-- **Exact `execute_YMODEW` Specification**:
    - If `rs1_cap` is sealed or malformed: clears `rs1_cap.tag` and does NOT change mode.
    - If `rs1_cap` is unsealed and not malformed, and `canX rs1_cap = false`: leaves `rs1_cap` unchanged.
    - If `rs1_cap` is unsealed and not malformed, and `canX rs1_cap = true`: sets mode to `rs2[0]`. -/
theorem execute_YMODEW_spec (rd rs1 rs2 : regidx) (s : State)
    (rs1_cap : Capability) (rs2_val : BitVec 64) (hasX : Bool)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rX_bits rs2).run s = .ok rs2_val s)
    (hx : (canX (clearTagIf rs1_cap (rs1_cap.sealed || capIsMalformed rs1_cap))).run s = .ok hasX s) :
    let cond := rs1_cap.sealed || capIsMalformed rs1_cap
    let base := clearTagIf rs1_cap cond
    let mode := pointer_mode_encdec_backwards (Sail.BitVec.extractLsb rs2_val 0 0)
    (execute_YMODEW rd rs1 rs2).run s =
      (do
        let newCap ← if hasX && !cond then setCapMode base mode else pure base
        wY_bits rd newCap
        pure RETIRE_SUCCESS).run s := by
  unfold execute_YMODEW
  rw [esm_bind_ok h1, esm_bind_ok h2]
  simp only [pure_bind, capIsSealed]
  rw [esm_bind_ok hx]
  rfl

/-- **Exact `execute_YPERMC` Tag & Permission Specification**:
    For `execute_YPERMC rd rs1 rs2`:
    1. Only clears bits requested by `rs2` from `getCapPermsLegalized rs1_cap` (`old &&& ~~~rs2`).
    2. If `capIsMalformed rs1_cap = true`, the resulting capability is ALWAYS untagged (`tag = false`).
    3. If `rs1_cap.sealed = true` and `newCap.ap_p ≠ rs1_cap.ap_p ∨ newCap.sd_perms ≠ rs1_cap.sd_perms`,
       the resulting capability is untagged (`tag = false`).
    4. If `rs1_cap.sealed = false ∧ capIsMalformed rs1_cap = false`, `rs1_cap.tag` is preserved! -/
theorem execute_YPERMC_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap new_arch : Capability) (rs2_val old_perms : BitVec 64)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rX_bits rs2).run s = .ok rs2_val s)
    (hold : (getCapPermsLegalized rs1_cap).run s = .ok old_perms s)
    (hset : (setArchPerms rs1_cap (unpackPerms (old_perms &&& ~~~rs2_val)).1).run s = .ok new_arch s)
    (hrun : (execute_YPERMC rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    let up := unpackPerms (old_perms &&& ~~~rs2_val)
    let newCap := { new_arch with g := up.2.1, sd_perms := up.2.2 }
    let perms_mod := (newCap.ap_p != rs1_cap.ap_p) || (newCap.sd_perms != rs1_cap.sd_perms)
    let outCap := clearTagIf newCap ((rs1_cap.sealed && perms_mod) || capIsMalformed rs1_cap)
    (wY_bits rd outCap).run s = .ok () s' ∧
    (capIsMalformed rs1_cap = true → outCap.tag = false) ∧
    (rs1_cap.sealed = true → perms_mod = true → outCap.tag = false) ∧
    (rs1_cap.sealed = false → capIsMalformed rs1_cap = false → outCap.tag = new_arch.tag) := by
  unfold execute_YPERMC at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2, esm_bind_ok hold] at hrun
  rw [esm_bind_ok hset] at hrun
  simp only [pure_bind, capIsSealed] at hrun
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  subst hs'
  refine ⟨hw, ?_, ?_, ?_⟩
  · intro hm; simp [clearTagIf, Functions.not, hm]
  · intro hs hpm; simp [clearTagIf, Functions.not, hs, hpm]
  · intro hs hm; simp [clearTagIf, Functions.not, hs, hm]

/-- **Exact `execute_YBNDSW` (Exact Bounds) Tag Condition**:
    `execute_YBNDSW rd rs1 rs2` produces a tagged capability `outCap` IFF
    `rs1_cap.tag = true`, `inBounds = true`, `exact = true`, `capIsMalformed newCap = false`,
    and `rs1_cap.sealed = false`. -/
theorem execute_YBNDSW_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap : Capability) (len : BitVec 64) (inBounds : Bool)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rX_bits rs2).run s = .ok len s)
    (hib : (inCapBoundsNoWrap rs1_cap rs1_cap.address (Sail.BitVec.toNatInt len)).run s = .ok inBounds s)
    (hrun : (execute_YBNDSW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len
    let (exact, newCap) := setCapBounds rs1_cap rs1_cap.address newTop
    let outCap := clearTagIf newCap (!(inBounds && exact) || (capIsMalformed newCap || newCap.sealed))
    (wY_bits rd outCap).run s = .ok () s' ∧
    (outCap.tag = true ↔
      newCap.tag = true ∧ inBounds = true ∧ exact = true ∧
      capIsMalformed newCap = false ∧ newCap.sealed = false) := by
  unfold execute_YBNDSW at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun
  sail_step hrun => _, sa, hass; rw [(sail_assert_ok_elim hass).2] at hrun
  rw [esm_bind_ok hib] at hrun
  dsimp only at hrun ⊢
  generalize setCapBounds rs1_cap rs1_cap.address
    (zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len) = sb at hrun ⊢
  rcases sb with ⟨exact, newCap⟩
  dsimp only at hrun ⊢
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  subst hs'
  refine ⟨hw, ?_⟩
  simp only [clearTagIf, Functions.not, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.not_eq_false', and_assoc]

/-- **Exact `execute_YBNDSRW` (Rounded Bounds) Tag Condition**:
    Contrasting `execute_YBNDSW`, `execute_YBNDSRW rd rs1 rs2` produces a tagged capability
    `outCap` IFF `newCap.tag = true`, `inBounds = true`, `capIsMalformed newCap = false`,
    and `newCap.sealed = false` (allowing rounded bounds when `exact = false`). -/
theorem execute_YBNDSRW_spec (rd rs1 rs2 : regidx) (s s' : State)
    (rs1_cap : Capability) (len : BitVec 64) (inBounds : Bool)
    (h1 : (rY_bits rs1).run s = .ok rs1_cap s)
    (h2 : (rX_bits rs2).run s = .ok len s)
    (hib : (inCapBoundsNoWrap rs1_cap rs1_cap.address (Sail.BitVec.toNatInt len)).run s = .ok inBounds s)
    (hrun : (execute_YBNDSRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len
    let newCap := (setCapBounds rs1_cap rs1_cap.address newTop).2
    let outCap := clearTagIf newCap (!inBounds || (capIsMalformed newCap || newCap.sealed))
    (wY_bits rd outCap).run s = .ok () s' ∧
    (outCap.tag = true ↔
      newCap.tag = true ∧ inBounds = true ∧
      capIsMalformed newCap = false ∧ newCap.sealed = false) := by
  unfold execute_YBNDSRW at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun
  sail_step hrun => _, sa, hass; rw [(sail_assert_ok_elim hass).2] at hrun
  rw [esm_bind_ok hib] at hrun
  dsimp only at hrun ⊢
  generalize setCapBounds rs1_cap rs1_cap.address
    (zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len) = sb at hrun ⊢
  rcases sb with ⟨exact, newCap⟩
  dsimp only at hrun ⊢
  sail_step hrun => _, sw, hw
  obtain ⟨_, hs'⟩ := pure_ok_iff.mp hrun
  subst hs'
  refine ⟨hw, ?_⟩
  simp only [clearTagIf, Functions.not, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.not_eq_false']

end CheriProofs
