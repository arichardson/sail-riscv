/-
  Tests.TestMemAndFetchSafety
  ===========================
  Regression tests for capability memory authorization, CBO bounds checking,
  and instruction fetch CHERI checks.

  Main theorems under test:
    - `CheriProofs.cheri_mem_access_authorised` (`CheriProofs/MemorySafety.lean`)
    - `CheriProofs.ext_data_get_addr_valid_spec` (`CheriProofs/MemAndFetchSafety.lean`)
    - `CheriProofs.anyByteInCapBounds_zero_len_false` (`CheriProofs/IntegrityAndMemChecks.lean`)
    - `CheriProofs.cheri_fetch_addr_check_ok_spec` (`CheriProofs/IntegrityAndMemChecks.lean`)
    - `CheriProofs.fetch_rvc_or_base_requires_pcc_bounds` (`CheriProofs/MemAndFetchSafety.lean`)
-/

import TestCommon
import CheriProofs.IntegrityAndMemChecks
import CheriProofs.MemAndFetchSafety

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.MemAndFetchSafety

/-! ### 1. Historical Bug (PR #51) — Zero-Length Cap in `anyByteInCapBounds` -/

/-- **Historical Bug (PR #51, `anyByteInCapBounds`)**: omits the `base < top`
    non-empty range check, allowing a zero-length capability (`base = top`) to
    authorize a multi-byte CBO straddling `base`. -/
def anyByteInCapBounds_buggy_pr51 (cap : Capability) (addr : BitVec 64) (size : Nat) : SailM Bool := do
  sail_assert (size >b 0) "size > 0"
  match ← getCapBounds cap with
  | none => pure false
  | some (base, top) =>
    let a := BitVec.toNatInt addr
    pure (((a <b (top : Int)) && ((a + (size : Int)) >b (base : Int))) || decodedBoundsInfinite base top)

private def zeroLenCap : Capability :=
  { root_cap with internal_exponent := false, E := 0, B := 0x1000#14, T := 0x1000#14, address := 0x1000#64 }

theorem buggy_anyByteInCapBounds_zero_len_caught :
    ¬ (∀ (cap : Capability) (addr : BitVec 64) (size base : Nat),
        size > 0 → capBounds cap = some (base, base) → base < 2 ^ 64 →
        ∀ s res s', (anyByteInCapBounds_buggy_pr51 cap addr size).run s = .ok res s' → res = false) := by
  intro hspec
  cases hspec zeroLenCap 0x0FF8#64 64 0x1000 (by decide) (by decide) (by decide) default true default rfl

/-! ### 2. Injected Bug — `cap_mem_standard_errors` Missing Tag Check -/

/-- **Injected Bug (`cap_mem_access_authorised`)**: omits `capTaggedAndNotMalformed`,
    permitting an untagged capability to pass capability load/store authorization. -/
def cap_mem_standard_errors_buggy_no_tag (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) : SailM (Option ExecutionResult) := do
  let .Virtaddr va := vaddr
  let ok ← (pure (Functions.not (capIsSealed auth_val)) : SailM Bool) <&&> (do
    (match acc_type with
     | .Cap_Read => canR auth_val
     | .Cap_Write => canW auth_val
     | .Cap_ReadWrite => canR auth_val <&&> canW auth_val) <&&> (do
    ((pure (validAddrRange va Functions.cap_size) : SailM Bool) <||> capBoundsInfinite auth_val) <&&>
      inCapBounds auth_val va Functions.cap_size))
  if Functions.not ok then
    pure (some (.CHERI_Exception (.CapCheckType_Ld (), vaddr)))
  else if Functions.not (is_aligned_vaddr vaddr Functions.cap_size) then
    pure (some (.Memory_Exception (vaddr, .E_Load_Access_Fault ())))
  else pure none

theorem buggy_cap_mem_no_tag_check_caught :
    ¬ (∀ (auth_val : Capability) (vaddr : virtaddr) (acc_type : CapAccessType),
        PreservesRegs (cap_mem_standard_errors_buggy_no_tag auth_val vaddr acc_type)
          (fun res => res = none →
            CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type ∧
            is_aligned_vaddr vaddr Functions.cap_size.toNat = true)) := by
  intro hspec
  let untaggedRoot : Capability := { root_cap with tag := false }
  have hcanR : (canR untaggedRoot).run default = .ok true default := by
    have hb : (match (canR untaggedRoot).run default with | .ok b _ => b | .error _ _ => false) = true := by decide
    cases h : (canR untaggedRoot).run default with
    | error _ _ => rw [h] at hb; cases hb
    | ok b s' =>
      rw [h] at hb; dsimp only at hb; subst hb
      rw [(pureSail_canR untaggedRoot).stateEq h]
  have hinb : (inCapBounds untaggedRoot 0#64 Functions.cap_size).run default = .ok true default := by
    have hb : (match (inCapBounds untaggedRoot 0#64 Functions.cap_size).run default with | .ok b _ => b | .error _ _ => false) = true := by decide
    cases h : (inCapBounds untaggedRoot 0#64 Functions.cap_size).run default with
    | error _ _ => rw [h] at hb; cases hb
    | ok b s' =>
      rw [h] at hb; dsimp only at hb; subst hb
      rw [(pureSail_inCapBounds untaggedRoot 0#64 Functions.cap_size).stateEq h]
  have hcond :
      ((pure (Functions.not (capIsSealed untaggedRoot)) : SailM Bool) <&&> (do
        (canR untaggedRoot) <&&> (do
        ((pure (validAddrRange 0#64 Functions.cap_size) : SailM Bool) <||> capBoundsInfinite untaggedRoot) <&&>
          inCapBounds untaggedRoot 0#64 Functions.cap_size))).run default = .ok true default := by
    rw [show Functions.not (capIsSealed untaggedRoot) = true by decide,
        show validAddrRange 0#64 Functions.cap_size = true by decide,
        andM_pure_true]
    unfold andM orM toBool
    rw [esm_bind_ok hcanR]
    simp only [instToBoolBool, pure_bind, hinb]
  have hrun : (cap_mem_standard_errors_buggy_no_tag untaggedRoot (.Virtaddr 0#64) .Cap_Read).run default =
      .ok none default := by
    unfold cap_mem_standard_errors_buggy_no_tag
    rw [esm_bind_ok hcond, show is_aligned_vaddr (.Virtaddr 0#64) Functions.cap_size = true by decide]
    rfl
  have ⟨hauth, _⟩ := (hspec untaggedRoot (.Virtaddr 0#64) .Cap_Read default none default hrun).2 rfl
  cases hauth.1

/-! ### 3. Injected Bug — `cheri_fetch_addr_check` Missing `canX` Check -/

/-- **Injected Bug (`cheri_fetch_addr_check`)**: omits `canX auth_cap` on the
    start-of-instruction fetch check, allowing instruction fetch through a
    non-executable data capability. -/
def cheri_fetch_addr_check_buggy_no_canX (start_addr addr : BitVec 64)
    (auth_cap : Capability) (len : Nat) : SailM (Ext_FetchAddr_Check Unit) := do
  if ← readReg Register.debug_mode_active then
    pure (.Ext_FetchAddr_OK (.Virtaddr addr))
  else if start_addr == addr then
    if ← ((pure (capTaggedAndNotMalformed auth_cap) : SailM Bool) <&&> (do
         (pure (Functions.not (capIsSealed auth_cap)) : SailM Bool) <&&> (do
         ((pure (validAddr addr) : SailM Bool) <||> capBoundsInfinite auth_cap) <&&>
           inCapBounds auth_cap addr len)))
    then pure (.Ext_FetchAddr_OK (.Virtaddr addr))
    else pure (.Ext_FetchAddr_Ext_Error ())
  else cheri_fetch_addr_check start_addr addr auth_cap len

-- `0x00C#9` = data R + W, X = 0 (non-executable capability).
private def dataOnlyCap : Capability := { root_cap with ap_p := 0x00C#9 }

theorem buggy_fetch_no_canX_caught :
    ¬ (∀ (addr : BitVec 64) (auth_cap : Capability) (len : Nat) (s s' : State),
        s.regs.get? Register.debug_mode_active = some false →
        (cheri_fetch_addr_check_buggy_no_canX addr addr auth_cap len).run s =
          .ok (.Ext_FetchAddr_OK (.Virtaddr addr)) s' →
        (canX auth_cap).run s = .ok true s) := by
  intro hspec
  let s0 := singleRegState Register.debug_mode_active false
  have hdbg : s0.regs.get? Register.debug_mode_active = some false :=
    singleRegState_get Register.debug_mode_active false
  have hdbg_r : (readReg Register.debug_mode_active).run s0 = .ok false s0 := readReg_app hdbg
  have hinb : (inCapBounds dataOnlyCap 0x1000#64 2).run s0 = .ok true s0 :=
    (pureSail_inCapBounds dataOnlyCap 0x1000#64 2).transfer (s := default) rfl s0
  have hcond :
      ((pure (capTaggedAndNotMalformed dataOnlyCap) : SailM Bool) <&&> (do
        (pure (Functions.not (capIsSealed dataOnlyCap)) : SailM Bool) <&&> (do
        ((pure (validAddr 0x1000#64) : SailM Bool) <||> capBoundsInfinite dataOnlyCap) <&&>
          inCapBounds dataOnlyCap 0x1000#64 2))).run s0 = .ok true s0 := by
    rw [show capTaggedAndNotMalformed dataOnlyCap = true by decide,
        show Functions.not (capIsSealed dataOnlyCap) = true by decide,
        show validAddr 0x1000#64 = true by decide,
        andM_pure_true, andM_pure_true]
    unfold andM orM toBool
    simp only [instToBoolBool, pure_bind, hinb]
  have hrun : (cheri_fetch_addr_check_buggy_no_canX 0x1000#64 0x1000#64 dataOnlyCap 2).run s0 =
      .ok (.Ext_FetchAddr_OK (.Virtaddr 0x1000#64)) s0 := by
    unfold cheri_fetch_addr_check_buggy_no_canX
    rw [esm_bind_ok hdbg_r]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [esm_bind_ok hcond]
    rfl
  have hcanX := hspec 0x1000#64 dataOnlyCap 2 s0 s0 hdbg hrun
  have hfalse : (canX dataOnlyCap).run s0 = .ok false s0 :=
    (pureSail_canX dataOnlyCap).transfer (s := default) rfl s0
  rw [hfalse] at hcanX; cases hcanX

end CheriProofs.Tests.MemAndFetchSafety
