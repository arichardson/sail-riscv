/-
  Tests.TestIntPtrSandboxing
  ==========================
  Concrete non-vacuity and regression witnesses for `CheriProofs.IntPtrSandboxing`:
  1. Locked U-mode `IntPtrMode` state (`senvcfg.Y = 0`):
     - `cheri_registers_enabled () = false` and `effective_cheri_mode () = IntPtrMode`
     - `ext_decode` of the `YMODESW CapPtrMode` encoding never returns a CHERI instruction
     - `ext_data_get_addr` accepts an in-bounds `ddc` load and rejects an out-of-bounds `ddc` load
     - Satisfies `IntPtrLockedExtra` and `IntPtrLockedUserInv` (empty RAM, Bare vmem),
       instantiating `try_step_user_int_ptr_locked_dichotomy` and
       `int_ptr_locked_user_sandbox_trace`
  2. Hybrid U-mode `IntPtrMode` state (`menvcfg.Y = 1`, `senvcfg.Y = 1`, `PCC` in `IntPtrMode`):
     - Concrete `pcc0` (`IntPtrMode`, read/exec only, no `ASR`), `ddc0` (RW, no `ASR`),
       and sealed sentry `sentryCap` (no `ASR`, `sealed = true`)
     - Discharges `AuthHasNoASR`, `AuthBoundedToVAddr`, and `AuthWriteBoundedToVAddr`
       via `intPtrSandboxAuth_{hasNoASR,boundedToVAddr,writeBoundedToVAddr}`
     - Instantiates `try_step_user_int_ptr_no_direct_sentry` and `int_ptr_user_wx_sandbox_trace`
  3. Mode-transition witness (`execute_YMODESW_exact` vs base `execute_JALR`):
     - `YMODESW CapPtrMode` updates `nextPCC` to `CapPtrMode`
     - Base `JALR` leaves `nextPCC` unchanged (staying in `IntPtrMode`)
-/

import CheriProofs.IntPtrSandboxing
import TestCommon
import TestVmemIsolation

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests
open CheriProofs.Tests.VmemIsolation

namespace CheriProofs.Tests.IntPtrSandboxing

/-! ### Shared Concrete Fixtures -/

/-- Data region: `[0x2000, 0x2800)`. -/
private def dataVAddr (a : BitVec 64) : Prop :=
  0x2000 ≤ a.toNat ∧ a.toNat < 0x2800

/-- Combined sandbox region: `[0x1000, 0x2800)`. -/
private def sandboxVAddr (a : BitVec 64) : Prop :=
  0x1000 ≤ a.toNat ∧ a.toNat < 0x2800

/-- `misa` with `Ext_Y` (bit 24) and `Ext_S` (bit 18) enabled. -/
private def misaYS : BitVec 64 := (1#64 <<< 24) ||| (1#64 <<< 18)

/-- `menvcfg` with `Y` (bit 9) enabled. -/
private def menvcfgY : BitVec 64 := 1#64 <<< 9

/-- `senvcfg` with `Y` (bit 9) enabled. -/
private def senvcfgY : BitVec 64 := 1#64 <<< 9

/-- RV64 `ap_p` bit layout: `(SL, LG, LM, ASR, X, R, W, C, P)` where `P = 1` is `IntPtrMode`. -/
private def rxIntPtrApP : BitVec 9 := 0b000011001#9
private def rxCapPtrApP : BitVec 9 := 0b000011000#9
private def rwcCapPtrApP : BitVec 9 := 0b000001110#9

/-- Code capability in `IntPtrMode` with `R,X` (no `W`, no `ASR`), bounded to `[0x1000, 0x1800)`. -/
private def codePcc0 : Capability :=
  { root_cap with
    ap_p := rxIntPtrApP
    internal_exponent := false
    E := 0
    B := 0x1000#14
    T := 0x1800#14
    address := 0x1000#64 }

/-- Data capability with `R,W,C` (no `X`, no `ASR`), bounded to `[0x2000, 0x2800)`. -/
private def dataDdc0 : Capability :=
  { root_cap with
    ap_p := rwcCapPtrApP
    internal_exponent := false
    E := 0
    B := 0x2000#14
    T := 0x2800#14
    address := 0x2000#64 }

/-- Sealed sentry capability inside the code region with no `ASR`. -/
private def sentryCap : Capability :=
  { codePcc0 with sealed := true }

/-- Concrete `pcc0` in `CapPtrMode` (for `YMODESW` mode-transition witness). -/
private def capModePcc : Capability :=
  { codePcc0 with ap_p := rxCapPtrApP }

private theorem codePcc0_wf : capWellFormed codePcc0 := fun _ => by decide
private theorem dataDdc0_wf : capWellFormed dataDdc0 := fun _ => by decide
private theorem codePcc0_can : CapCanonical codePcc0 := ⟨rfl, by decide⟩
private theorem dataDdc0_can : CapCanonical dataDdc0 := ⟨rfl, by decide⟩

private theorem codePcc0_bounds : capBounds codePcc0 = some (0x1000, 0x1800) := by decide
private theorem dataDdc0_bounds : capBounds dataDdc0 = some (0x2000, 0x2800) := by decide

private theorem codePcc0_in_sandbox : CapBoundsIn sandboxVAddr codePcc0 := fun _ =>
  ⟨0x1000, 0x1800, codePcc0_bounds, fun _ h1 h2 => ⟨h1, by omega⟩⟩

private theorem dataDdc0_in_data : CapBoundsIn dataVAddr dataDdc0 := fun _ =>
  ⟨0x2000, 0x2800, dataDdc0_bounds, fun _ h1 h2 => ⟨h1, h2⟩⟩

private theorem dataDdc0_in_sandbox : CapBoundsIn sandboxVAddr dataDdc0 := fun _ =>
  ⟨0x2000, 0x2800, dataDdc0_bounds, fun _ h1 h2 => ⟨by omega, h2⟩⟩

private theorem getCapMode_codePcc0 (s : State) :
    (getCapMode codePcc0).run s = .ok .IntPtrMode s := by
  unfold getCapMode getCapPermsAndMode
  have hmal : capIsMalformed codePcc0 = false := by decide
  rw [hmal]; rfl

private theorem getCapMode_capModePcc (s : State) :
    (getCapMode capModePcc).run s = .ok .CapPtrMode s := by
  unfold getCapMode getCapPermsAndMode
  have hmal : capIsMalformed capModePcc = false := by decide
  rw [hmal]; rfl

private theorem codePcc0_no_w : (canW codePcc0).run default = .ok false default := by
  unfold canW getArchPermsLegalized getArchPerms getCapPermsAndMode
  have hmal : capIsMalformed codePcc0 = false := by decide
  rw [hmal]; rfl

private theorem dataDdc0_canR (s : State) : (canR dataDdc0).run s = .ok true s := by
  unfold canR getArchPermsLegalized getArchPerms getCapPermsAndMode
  have hmal : capIsMalformed dataDdc0 = false := by decide
  rw [hmal]; rfl

private theorem codePcc0_no_asr :
    ∀ s b s', (canASR codePcc0).run s = .ok b s' → b = false := by
  intro s b s' h
  have hr : (canASR codePcc0).run s = .ok false s := by
    unfold canASR getArchPermsLegalized getArchPerms getCapPermsAndMode
    have hmal : capIsMalformed codePcc0 = false := by decide
    rw [hmal]; rfl
  rw [hr] at h; exact (EStateM.Result.ok.inj h).1.symm

private theorem dataDdc0_no_asr :
    ∀ s b s', (canASR dataDdc0).run s = .ok b s' → b = false := by
  intro s b s' h
  have hr : (canASR dataDdc0).run s = .ok false s := by
    unfold canASR getArchPermsLegalized getArchPerms getCapPermsAndMode
    have hmal : capIsMalformed dataDdc0 = false := by decide
    rw [hmal]; rfl
  rw [hr] at h; exact (EStateM.Result.ok.inj h).1.symm

private theorem sentryCap_no_asr :
    ∀ s b s', (canASR sentryCap).run s = .ok b s' → b = false := by
  intro s b s' h
  have hr : (canASR sentryCap).run s = .ok false s := by
    unfold canASR getArchPermsLegalized getArchPerms getCapPermsAndMode
    have hmal : capIsMalformed sentryCap = false := by decide
    rw [hmal]; rfl
  rw [hr] at h; exact (EStateM.Result.ok.inj h).1.symm

private theorem rX_bits_x1_of_get {s : State} {c : Capability} (h : s.regs.get? Register.x1 = some c) :
    (rX_bits (regidx.Regidx 1#5)).run s = .ok c.address s := by
  change (EStateM.bind (readReg Register.x1) (fun a => EStateM.pure (regval_from_reg a))) s = _
  simp only [EStateM.bind, EStateM.pure]; rw [readReg_app h]; rfl

/-- Concrete `IntPtrMode` authority set for the hybrid U-mode witness. -/
private def hybridAuth : AuthoritySet :=
  intPtrSandboxAuth codePcc0 dataDdc0 (· = sentryCap)

/-- Concrete authority set checks: `hybridAuth` satisfies `AuthHasNoASR`,
    `AuthBoundedToVAddr`, and W^X `AuthWriteBoundedToVAddr`. -/
theorem hybridAuth_hasNoASR : AuthHasNoASR hybridAuth :=
  intPtrSandboxAuth_hasNoASR codePcc0 dataDdc0 (· = sentryCap)
    (fun _ => codePcc0_no_asr) (fun _ => dataDdc0_no_asr) (fun _ h _ => by subst h; exact sentryCap_no_asr)

theorem hybridAuth_boundedToVAddr : AuthBoundedToVAddr hybridAuth sandboxVAddr :=
  intPtrSandboxAuth_boundedToVAddr codePcc0 dataDdc0 (· = sentryCap)
    codePcc0_in_sandbox dataDdc0_in_sandbox (fun _ h => by subst h; rfl)

theorem hybridAuth_wx_writeBoundedToVAddr : AuthWriteBoundedToVAddr hybridAuth dataVAddr :=
  intPtrSandboxAuth_writeBoundedToVAddr codePcc0 dataDdc0 (· = sentryCap)
    (fun _ => codePcc0_no_w) dataDdc0_in_data (fun _ h => by subst h; rfl)

/-! ### 1. Locked (`CRE = 0`, `senvcfg.Y = 0`) U-Mode `IntPtrMode` Witness -/

/-- Minimal U-mode state with `senvcfg.Y = 0` (`cheri_registers_enabled () = false`),
    empty RAM, Bare vmem, and untagged GPRs. -/
private def lockedUserRegs : Std.ExtDHashMap Register RegisterType :=
  (((((((((∅ : Std.ExtDHashMap Register RegisterType).insert
    Register.debug_mode_active false).insert
    Register.true_cur_privilege .User).insert
    Register.misa misaYS).insert
    Register.menvcfg menvcfgY).insert
    Register.senvcfg 0#64).insert
    Register.satp 0#64).insert
    Register.PCC codePcc0).insert
    Register.nextPCC codePcc0).insert
    Register.ddc dataDdc0

private def sLocked : State :=
  { (default : State) with regs := lockedUserRegs }

private theorem cre_eval_of_regs {s : State} {senv : BitVec 64} {expected : Bool}
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hpriv : s.regs.get? Register.true_cur_privilege = some .User)
    (hmisa : s.regs.get? Register.misa = some misaYS)
    (hmenv : s.regs.get? Register.menvcfg = some menvcfgY)
    (hsenv : s.regs.get? Register.senvcfg = some senv)
    (hexp : (_get_SEnvcfg_Y senv == 1#1) = expected) :
    (cheri_registers_enabled ()).run s = .ok expected s := by
  have hsupY : hartSupports .Ext_Y = true := by rw [hartSupports.eq_def]
  have hsupS : hartSupports .Ext_S = true := by rw [hartSupports.eq_def]
  have hsupZ : hartSupports .Ext_Zicsr = true := by rw [hartSupports.eq_def]
  have hy : (currentlyEnabled .Ext_Y).run s = .ok true s := by
    rw [currentlyEnabled_Y_spec s misaYS hmisa]
    have hmy : (_get_Misa_Y misaYS == 1#1) = true := by decide
    simp [hsupY, hmy]
  have hs : (currentlyEnabled .Ext_S).run s = .ok true s := by
    unfold currentlyEnabled
    rw [hsupS, andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
    rw [esm_bind_ok (readReg_eval hmisa)]
    have hms : (_get_Misa_S misaYS == 1#1) = true := by decide
    rw [hms, andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
    unfold currentlyEnabled; rw [hsupZ]; rfl
  rw [cheri_registers_enabled_spec s false .User menvcfgY senv true true hdbg hpriv hmenv hsenv hy hs]
  have hmy : (_get_MEnvcfg_Y menvcfgY == 1#1) = true := by decide
  simp [hmy, hexp]

theorem sLocked_cre_false :
    (cheri_registers_enabled ()).run sLocked = .ok false sLocked :=
  cre_eval_of_regs (s := sLocked) (senv := 0#64) (expected := false)
    (by simp [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by simp [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by simp [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by simp [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by simp [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by decide)

theorem sLocked_effective_int_ptr_mode :
    (effective_cheri_mode ()).run sLocked = .ok .IntPtrMode sLocked :=
  effective_cheri_mode_of_cre_false sLocked_cre_false

/-- Concrete encoding of `YMODESW CapPtrMode`. -/
private def ymodeswCapModeBits : BitVec 32 :=
  0b0101011#7 +++ (pointer_mode_funct5_forwards .CapPtrMode +++
    (0b00000#5 +++ (0b000#3 +++ (0b00000#5 +++ 0b1111011#7))))

/-- In `sLocked` (`CRE = 0`), decoding the `YMODESW CapPtrMode` bit pattern can never
    produce any CHERI instruction (instantiating `ext_decode_cre_false_no_cheri`). -/
theorem sLocked_ext_decode_ymodesw_no_cheri (inst : instruction) (s' : State)
    (hdec : (ext_decode ymodeswCapModeBits).run sLocked = .ok inst s') :
    isAnyCheriInstr inst = false :=
  (ext_decode_cre_false_no_cheri ymodeswCapModeBits sLocked inst s' sLocked_cre_false hdec).1

private theorem getCapBounds_of_capBounds {c : Capability} {b t : Nat}
    (h : capBounds c = some (b, t)) (s : State) :
    (getCapBounds c).run s = .ok (some (b, t)) s := by
  unfold capBounds at h
  cases hg : (getCapBounds c).run default with
  | error e s1 => rw [hg] at h; cases h
  | ok opt s1 =>
    rw [hg] at h; dsimp only at h; subst h
    exact (pureSail_getCapBounds c default (some (b, t)) s1 hg).2.2 s

/-- In `sLocked` (`IntPtrMode`), `ext_data_get_addr` accepts an in-bounds `ddc` load
    at `0x2000#64` and returns the exact authorized `ddc` capability via
    `ext_data_get_addr_int_ptr_mode`. -/
theorem sLocked_ext_data_get_addr_in_bounds :
    let s := { sLocked with regs := sLocked.regs.insert Register.x1 { null_cap with address := 0x2000#64 } }
    ∃ d,
      (ext_data_get_addr (regidx.Regidx 1#5) 0#64 (AccessType.Read .Data) 8).run s =
        .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr 0x2000#64)) s ∧
      s.regs.get? Register.ddc = some d ∧
      capTaggedAndNotMalformed d = true ∧
      capIsSealed d = false := by
  intro s
  have hcre : (cheri_registers_enabled ()).run s = .ok false s :=
    cre_eval_of_regs (s := s) (senv := 0#64) (expected := false)
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by decide)
  have hmode : (effective_cheri_mode ()).run s = .ok .IntPtrMode s :=
    effective_cheri_mode_of_cre_false hcre
  have hx1 : (rX_bits (regidx.Regidx 1#5)).run s = .ok 0x2000#64 s :=
    rX_bits_x1_of_get (c := { null_cap with address := 0x2000#64 }) (by simp [s])
  have hga : (get_cheri_mode_cap_addr (regidx.Regidx 1#5) 0#64).run s =
      .ok (dataDdc0, virtaddr.Virtaddr 0x2000#64) s := by
    unfold get_cheri_mode_cap_addr
    rw [esm_bind_ok hmode]
    rw [esm_bind_ok (readReg_eval (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert] : s.regs.get? Register.ddc = some dataDdc0))]
    rw [esm_bind_ok hx1]; rfl
  have hrun : (ext_data_get_addr (regidx.Regidx 1#5) 0#64 (AccessType.Read .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr 0x2000#64)) s := by
    have htm : capTaggedAndNotMalformed dataDdc0 = true := by decide
    have hseal : capIsSealed dataDdc0 = false := by decide
    have hgb := getCapBounds_of_capBounds dataDdc0_bounds s
    have hvr : validAddrRange 0x2000#64 8 = true := by
      unfold validAddrRange; simp only [validAddr_eq_bv_test]; decide
    have hany : (anyByteInCapBounds dataDdc0 0x2000#64 8).run s = .ok true s := by
      unfold anyByteInCapBounds
      rw [esm_bind_ok (rfl : (sail_assert (8 >b 0) "cheri/cheri_cap_common.sail:516.17-516.18").run s = .ok () s)]
      rw [esm_bind_ok hgb]; simp [decodedBoundsInfinite]; decide
    have hbounds : (inCapBounds dataDdc0 0x2000#64 8).run s = .ok true s := by
      unfold inCapBounds; rw [esm_bind_ok hgb]; simp [decodedBoundsInfinite, Functions.xlen]; decide
    have hcanR := dataDdc0_canR s
    have hass : (sail_assert (4096 ≤b Functions.cap_max_len) "cheri/cheri_addr_checks.sail:95.46-95.47").run s = .ok () s := rfl
    unfold ext_data_get_addr
    rw [esm_bind_ok hass, esm_bind_ok hga]
    dsimp only
    rw [bind_assoc, esm_bind_ok hcanR]
    dsimp only [bits_of_virtaddr, Functions.not]
    simp only [pure_bind, htm, hseal, Bool.not_false]
    have hcond :
        (pure true <&&> pure true <&&> pure true <&&> pure true <&&>
          (pure (validAddrRange 0x2000#64 8) <||> capBoundsInfinite dataDdc0) <&&>
          anyByteInCapBounds dataDdc0 0x2000#64 8 <&&>
          (pure false <||> inCapBounds dataDdc0 0x2000#64 8)).run s =
        EStateM.Result.ok true s := by
      rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
      rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
      rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
      rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
      rw [andM_run_true (by rw [orM_run_true (by simp [hvr]; rfl)])]
      rw [andM_run_true hany]
      rw [orM_run_false (rfl : (pure false : SailM Bool).run s = .ok false s)]
      exact hbounds
    rw [esm_bind_ok hcond]
    rfl
  obtain ⟨_, d, hd, htm, hns, _, _⟩ :=
    ext_data_get_addr_int_ptr_mode (regidx.Regidx 1#5) 0#64 (AccessType.Read .Data) 8
      trivial s 0x2000#64 s hmode hrun
  exact ⟨d, hrun, hd, htm, hns⟩

/-- In `sLocked` (`IntPtrMode`), `ext_data_get_addr` rejects an out-of-bounds `ddc` load
    at `0x4000#64` with a CHERI bounds error. -/
theorem sLocked_ext_data_get_addr_oob_rejected :
    let s := { sLocked with regs := sLocked.regs.insert Register.x1 { null_cap with address := 0x4000#64 } }
    ∃ err,
      (ext_data_get_addr (regidx.Regidx 1#5) 0#64 (AccessType.Read .Data) 8).run s =
        .ok (.Ext_DataAddr_Error err) s := by
  intro s
  have hcre : (cheri_registers_enabled ()).run s = .ok false s :=
    cre_eval_of_regs (s := s) (senv := 0#64) (expected := false)
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
      (by decide)
  have hmode : (effective_cheri_mode ()).run s = .ok .IntPtrMode s :=
    effective_cheri_mode_of_cre_false hcre
  have hx1 : (rX_bits (regidx.Regidx 1#5)).run s = .ok 0x4000#64 s :=
    rX_bits_x1_of_get (c := { null_cap with address := 0x4000#64 }) (by simp [s])
  have hga : (get_cheri_mode_cap_addr (regidx.Regidx 1#5) 0#64).run s =
      .ok (dataDdc0, virtaddr.Virtaddr 0x4000#64) s := by
    unfold get_cheri_mode_cap_addr
    rw [esm_bind_ok hmode]
    rw [esm_bind_ok (readReg_eval (by simp [s, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert] : s.regs.get? Register.ddc = some dataDdc0))]
    rw [esm_bind_ok hx1]; rfl
  have htm : capTaggedAndNotMalformed dataDdc0 = true := by decide
  have hseal : capIsSealed dataDdc0 = false := by decide
  have hgb := getCapBounds_of_capBounds dataDdc0_bounds s
  have hvr : validAddrRange 0x4000#64 8 = true := by
    unfold validAddrRange; simp only [validAddr_eq_bv_test]; decide
  have hany : (anyByteInCapBounds dataDdc0 0x4000#64 8).run s = .ok false s := by
    unfold anyByteInCapBounds
    rw [esm_bind_ok (rfl : (sail_assert (8 >b 0) "cheri/cheri_cap_common.sail:516.17-516.18").run s = .ok () s)]
    rw [esm_bind_ok hgb]; simp [decodedBoundsInfinite]; decide
  have hcanR := dataDdc0_canR s
  have hass : (sail_assert (4096 ≤b Functions.cap_max_len) "cheri/cheri_addr_checks.sail:95.46-95.47").run s = .ok () s := rfl
  refine ⟨{ cause := CapCheckType.CapCheckType_Ld (), addr := virtaddr.Virtaddr 0x4000#64 }, ?_⟩
  unfold ext_data_get_addr
  rw [esm_bind_ok hass, esm_bind_ok hga]
  dsimp only
  rw [bind_assoc, esm_bind_ok hcanR]
  dsimp only [bits_of_virtaddr, Functions.not]
  simp only [pure_bind, htm, hseal, Bool.not_false]
  have hcond :
      (pure true <&&> pure true <&&> pure true <&&> pure true <&&>
        (pure (validAddrRange 0x4000#64 8) <||> capBoundsInfinite dataDdc0) <&&>
        anyByteInCapBounds dataDdc0 0x4000#64 8 <&&>
        (pure false <||> inCapBounds dataDdc0 0x4000#64 8)).run s =
      EStateM.Result.ok false s := by
    rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
    rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
    rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
    rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
    rw [andM_run_true (by rw [orM_run_true (by simp [hvr]; rfl)])]
    exact andM_run_false hany
  rw [esm_bind_ok hcond]
  rfl

/-- `sLocked` satisfies `IntPtrLockedExtra sLocked sLocked` (all GPRs untagged, `CRE = 0`). -/
theorem sLocked_locked_extra : IntPtrLockedExtra sLocked sLocked :=
  ⟨sLocked_cre_false, rfl, rfl, fun _ _ h0 hc => by rw [h0] at hc; cases hc; exact CapMetaEq.refl _,
   fun r hgpr c hc => by
     cases r <;> simp [isGprCapReg, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert] at hgpr hc,
   RamTagsSubset.refl sLocked⟩

/-- `sLocked` satisfies `IntPtrLockedUserInv` (empty RAM, Bare vmem), confirming
    non-vacuity of `try_step_user_int_ptr_locked_dichotomy` and
    `int_ptr_locked_user_sandbox_trace`. -/
theorem sLocked_int_ptr_locked_user_inv :
    IntPtrLockedUserInv hybridAuth sandboxVAddr sLocked sLocked := by
  have hcode_mem : hybridAuth.holds codePcc0 :=
    Or.inr ⟨codePcc0, Or.inl rfl, capLeq_refl_of_bounds codePcc0_wf (fun _ => ⟨0x1000, 0x1800, codePcc0_bounds⟩)⟩
  have hddc_mem : hybridAuth.holds dataDdc0 :=
    Or.inr ⟨dataDdc0, Or.inr (Or.inl rfl), capLeq_refl_of_bounds dataDdc0_wf (fun _ => ⟨0x2000, 0x2800, dataDdc0_bounds⟩)⟩
  refine ⟨⟨⟨?_, ?_, fun _ _ => rfl, ?_,
      by simp [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert],
      by simp [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert],
      rfl, CtrlRegsEq.refl sLocked, TlbSubset.refl sLocked,
      MemTagsEqOutside.refl sandboxVAddr sLocked⟩,
      by simp [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert]⟩,
    sLocked_locked_extra,
    fun np c0 hnp hc0 => by
      have h1 : np = codePcc0 := by
        simpa [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert] using hnp.symm
      have h2 : c0 = codePcc0 := by
        simpa [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert] using hc0.symm
      subst h1; subst h2; exact CapMetaEq.refl _⟩
  · intro r v hget
    cases r <;> simp only [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert] at hget <;>
      first | (cases hget; exact ⟨hcode_mem, fun _ => rfl⟩)
            | (cases hget; exact hcode_mem)
            | (cases hget; exact hddc_mem)
            | (cases hget; trivial)
            | (simp at hget)
  · intro r v hget
    cases r <;> simp only [sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert] at hget <;>
      first | (cases hget; exact codePcc0_can)
            | (cases hget; exact dataDdc0_can)
            | (cases hget; trivial)
            | (simp at hget)
  · intro addr _ _ _ _ _ hrb
    change (do
      let b ← PreSail.readByte addr.toNat
      let (bytes, bool) ← PreSail.readBytes 15 (addr.toNat + 1)
      have h : 8 * 15 + 8 = 8 * 16 := by omega
      pure (h ▸ bytes.append b, bool)).run sLocked = _ at hrb
    sail_step hrb => b, s1, hb
    unfold PreSail.readByte at hb
    have hget : (get : SailM State).run sLocked = .ok sLocked sLocked := rfl
    rw [esm_bind_ok hget, Std.ExtHashMap.get?_eq_getElem?] at hb
    have hnone : sLocked.mem[addr.toNat]? = none := by
      change (∅ : Std.ExtHashMap Nat (BitVec 8))[addr.toNat]? = none; simp
    rw [hnone] at hb
    simp [throw, throwThe, MonadExceptOf.throw, EStateM.run, EStateM.throw] at hb

/-! ### 2. Hybrid (`CRE = 1`, `menvcfg.Y = 1`, `senvcfg.Y = 1`) U-Mode `IntPtrMode` Witness -/

/-- Hybrid U-mode state with `CRE = 1` and `PCC` in `IntPtrMode`. -/
private def sHybrid : State :=
  { sLocked with regs := sLocked.regs.insert Register.senvcfg senvcfgY }

theorem sHybrid_cre_true :
    (cheri_registers_enabled ()).run sHybrid = .ok true sHybrid :=
  cre_eval_of_regs (s := sHybrid) (senv := senvcfgY) (expected := true)
    (by simp [sHybrid, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by simp [sHybrid, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by simp [sHybrid, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by simp [sHybrid, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert])
    (by simp [sHybrid])
    (by decide)

theorem sHybrid_effective_int_ptr_mode :
    (effective_cheri_mode ()).run sHybrid = .ok .IntPtrMode sHybrid := by
  unfold effective_cheri_mode
  rw [esm_bind_ok sHybrid_cre_true]
  simp only [↓reduceIte]
  rw [esm_bind_ok (readReg_eval (by simp [sHybrid, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert] : sHybrid.regs.get? Register.PCC = some codePcc0))]
  exact getCapMode_codePcc0 sHybrid

/-- Concrete instantiation of `try_step_user_int_ptr_no_direct_sentry` on `sHybrid`
    (with any valid `SandboxCtx` and `UserSandboxInv`). -/
theorem sHybrid_no_direct_sentry
    {SandboxPAddr : BitVec 64 → Prop}
    (ctx : SandboxCtx sandboxVAddr SandboxPAddr hybridAuth sHybrid)
    (step_no : Nat) (exit_wait : Bool) (b : Bool) (s' : State)
    (hinv : UserSandboxInv hybridAuth SandboxPAddr sHybrid sHybrid)
    (hrun : (try_step step_no exit_wait).run sHybrid = .ok b s') :
    UserSandboxInv hybridAuth SandboxPAddr sHybrid s' ∨
    TrapEntryStateOn SandboxPAddr hybridAuth sHybrid s' :=
  try_step_user_int_ptr_no_direct_sentry ctx step_no exit_wait sHybrid b s'
    hinv sHybrid_effective_int_ptr_mode hrun

/-- Concrete instantiation of `int_ptr_user_wx_sandbox_trace` (W^X code/data separation)
    for `codePcc0` (no `W`), `dataDdc0`, and `sentryCap`. -/
theorem sHybrid_wx_trace_instantiation
    {SandboxPAddr : BitVec 64 → Prop}
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (hgran : GranuleClosed SandboxPAddr)
    (hvmem : InitialVmemSafe sandboxVAddr SandboxPAddr sHybrid)
    (calleeRel trapRel : State → State → Prop)
    (hcallee : UserSentryCalleeContract hybridAuth SandboxPAddr sHybrid calleeRel)
    (htrap : UserTrapHandlerContract hybridAuth SandboxPAddr sHybrid trapRel)
    (hinit : UserSandboxInv hybridAuth SandboxPAddr sHybrid sHybrid)
    {s' : State}
    (htrace : UserSandboxTrace hybridAuth SandboxPAddr sHybrid calleeRel trapRel sHybrid s') :
    UserSandboxInv hybridAuth SandboxPAddr sHybrid s' :=
  int_ptr_user_wx_sandbox_trace hSvade htag hplat hgran hvmem
    codePcc0_in_sandbox
    (fun _ => codePcc0_no_w)
    dataDdc0_in_sandbox
    (fun _ h => by subst h; rfl)
    calleeRel trapRel hcallee htrap hinit htrace

/-! ### 3. Mode-Transition Witness: `YMODESW CapPtrMode` vs Base `JALR` -/

/-- Executing `YMODESW CapPtrMode` from `sHybrid` (where `PCC` is in `IntPtrMode`)
    updates `nextPCC` to a capability in `CapPtrMode`, exercising `execute_YMODESW_exact`. -/
theorem ymodesw_switches_nextPCC_to_cap_ptr_mode :
    ∃ s' c2,
      (execute_YMODESW .CapPtrMode).run sHybrid = .ok (.Retire_Success ()) s' ∧
      s'.regs.get? Register.nextPCC = some c2 ∧
      (getCapMode c2).run s' = .ok .CapPtrMode s' := by
  have hpcc : sHybrid.regs.get? Register.PCC = some codePcc0 := by
    simp [sHybrid, sLocked, lockedUserRegs, Std.ExtDHashMap.get?_insert]
  have hscm : (setCapMode codePcc0 .CapPtrMode).run sHybrid = .ok capModePcc sHybrid := by
    unfold setCapMode getArchPermsLegalized getArchPerms setCapPermsAndMode getCapPermsAndMode
    have hmal : capIsMalformed codePcc0 = false := by decide
    rw [hmal]; rfl
  have hconv : (convertInvalidAddrCap capModePcc).run sHybrid = .ok capModePcc sHybrid := by
    have hred : convertInvalidAddrBits capModePcc.address = capModePcc.address := by
      change convertInvalidAddrBits 0x1000#64 = 0x1000#64
      rw [convertInvalidAddrBits_eq_bv_test]; decide
    have hvalid : validAddr capModePcc.address = true := by
      change validAddr 0x1000#64 = true
      rw [validAddr_eq_bv_test]; decide
    have hcap_b : capBounds capModePcc = some (0x1000, 0x1800) := by decide
    have hbi : (capBoundsInfinite capModePcc).run sHybrid = .ok false sHybrid := by
      unfold capBoundsInfinite
      rw [esm_bind_ok (getCapBounds_of_capBounds hcap_b sHybrid)]
      simp [decodedBoundsInfinite]
    unfold convertInvalidAddrCap
    dsimp only
    rw [hred]
    have hne : (capModePcc.address != capModePcc.address) = false := by
      cases capModePcc.address; simp [bne]
    simp only [hne, Bool.false_and, Functions.not, Bool.not_false, clearTagIf]
    rw [esm_bind_ok (show _ = EStateM.Result.ok true sHybrid by
      rw [andM_run_true (rfl : (pure true : SailM Bool).run sHybrid = .ok true sHybrid)]
      rw [esm_bind_ok hbi, hvalid]
      simp)]
    rfl
  let s1 : State := { sHybrid with regs := sHybrid.regs.insert Register.nextPCC capModePcc }
  have hrun : (execute_YMODESW .CapPtrMode).run sHybrid = .ok (.Retire_Success ()) s1 := by
    unfold execute_YMODESW set_next_pcc
    rw [bind_assoc, esm_bind_ok (readReg_eval hpcc)]
    rw [bind_assoc, esm_bind_ok (getCapMode_codePcc0 sHybrid)]
    simp only [show (PointerMode.IntPtrMode != PointerMode.CapPtrMode) = true from rfl, ↓reduceIte]
    rw [bind_assoc, esm_bind_ok (readReg_eval hpcc)]
    rw [bind_assoc, esm_bind_ok hscm]
    rw [bind_assoc, esm_bind_ok hconv]
    rfl
  obtain ⟨_, _, _, _, _, _⟩ :=
    execute_YMODESW_exact .CapPtrMode sHybrid (.Retire_Success ()) s1 hrun
  exact ⟨s1, capModePcc, hrun, by simp [s1], getCapMode_capModePcc s1⟩

/-- By contrast, base `JALR` updates only `nextPC` and a GPR, leaving `nextPCC`
    unchanged (so the hart stays in `IntPtrMode`). -/
theorem base_jalr_preserves_nextPCC_mode :
    let s := { sHybrid with regs := (sHybrid.regs.insert Register.x1 { null_cap with address := 0x1008#64 }).insert Register.nextPC 0x1004#64 }
    ∃ s',
      (execute_JALR 0#12 (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s = .ok (.Retire_Success ()) s' ∧
      s'.regs.get? Register.nextPCC = s.regs.get? Register.nextPCC := by
  intro s
  have hx1 : (rX_bits (regidx.Regidx 1#5)).run s = .ok 0x1008#64 s :=
    rX_bits_x1_of_get (c := { null_cap with address := 0x1008#64 }) (by
      simp only [s, Std.ExtDHashMap.get?_insert,
        show (Register.nextPC == Register.x1) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceDIte]
      rfl)
  have htarget : BitVec.update (0x1008#64 + BitVec.signExtend 64 0#12) 0 0#1 = 0x1008#64 := by decide
  have hbit1 : bit_to_bool (BitVec.access (0x1008#64) 1) = false := by decide
  have hconv : convertInvalidAddrBits 0x1008#64 = 0x1008#64 := by
    rw [convertInvalidAddrBits_eq_bv_test]; decide
  have hnpc : s.regs.get? Register.nextPC = some 0x1004#64 := by simp [s]
  let s1 : State := { s with regs := s.regs.insert Register.x2 { null_cap with address := 0x1004#64 } }
  let s2 : State := { s1 with regs := s1.regs.insert Register.nextPC 0x1008#64 }
  have hrun : (execute_JALR 0#12 (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s =
      .ok (.Retire_Success ()) s2 := by
    unfold execute_JALR get_next_pc set_next_pc
    rw [bind_assoc, esm_bind_ok hx1]
    simp only [pure_bind, bits_of_virtaddr, sign_extend, Sail.BitVec.signExtend, htarget, hbit1]
    rw [esm_bind_ok (andM_run_false (rfl : (pure false : SailM Bool).run s = .ok false s))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [esm_bind_ok (readReg_eval hnpc)]
    simp only [hconv]
    rfl
  refine ⟨s2, hrun, ?_⟩
  simp only [s2, s1, Std.ExtDHashMap.get?_insert,
    show (Register.nextPC == Register.nextPCC) = false by decide,
    show (Register.x2 == Register.nextPCC) = false by decide,
    Bool.false_eq_true, ↓reduceDIte]

end CheriProofs.Tests.IntPtrSandboxing
