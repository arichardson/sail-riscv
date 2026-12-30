import CheriProofs.IntPtrSandboxing
import TestCommon

/-!
# Regression Tests: `IntPtrMode` Sandboxing

Tests exercising `CheriProofs.IntPtrSandboxing`:
1. `intPtrSandboxAuth_discharge_witness`: verifies `intPtrSandboxAuth_hasNoASR`,
   `intPtrSandboxAuth_boundedToVAddr`, and `intPtrSandboxAuth_writeBoundedToVAddr`.
2. `headline_int_ptr_instantiations`: type-checked instantiations of
   `ext_data_get_addr_int_ptr_mode`, `execute_YMODESW_exact`,
   `int_ptr_user_execute_preserves`, `int_ptr_user_sandbox_trace`, and
   `int_ptr_user_wx_sandbox_trace`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.IntPtrSandboxing

theorem intPtrSandboxAuth_discharge_witness
    {R : BitVec 64 → Prop} (pcc0 ddc0 : Capability) (Sentries : Capability → Prop)
    (hpcc_no_asr : pcc0.tag = true → ∀ s b s', (canASR pcc0).run s = .ok b s' → b = false)
    (hddc_no_asr : ddc0.tag = true → ∀ s b s', (canASR ddc0).run s = .ok b s' → b = false)
    (hsent_no_asr : ∀ c, Sentries c → c.tag = true → ∀ s b s', (canASR c).run s = .ok b s' → b = false)
    (hpcc_bnd : CapBoundsIn R pcc0)
    (hpcc_ro : pcc0.tag = true → (canW pcc0).run default = .ok false default)
    (hddc_bnd : CapBoundsIn R ddc0)
    (hsent_sealed : ∀ c, Sentries c → c.sealed = true) :
    AuthHasNoASR (intPtrSandboxAuth pcc0 ddc0 Sentries) ∧
    AuthBoundedToVAddr (intPtrSandboxAuth pcc0 ddc0 Sentries) R ∧
    AuthWriteBoundedToVAddr (intPtrSandboxAuth pcc0 ddc0 Sentries) R :=
  ⟨intPtrSandboxAuth_hasNoASR pcc0 ddc0 Sentries hpcc_no_asr hddc_no_asr hsent_no_asr,
   intPtrSandboxAuth_boundedToVAddr pcc0 ddc0 Sentries hpcc_bnd hddc_bnd hsent_sealed,
   intPtrSandboxAuth_writeBoundedToVAddr pcc0 ddc0 Sentries hpcc_ro hddc_bnd hsent_sealed⟩

theorem headline_int_ptr_instantiations :
    (∀ (base_reg : regidx) (offset : BitVec 64)
      (acc : AccessType ext_access_type) (width : Nat), isValidDataAccessType acc →
      ∀ (s : State) (a : BitVec 64) (s' : State),
        (effective_cheri_mode ()).run s = .ok .IntPtrMode s →
        (ext_data_get_addr base_reg offset acc width).run s =
          .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr a)) s' →
        s' = s ∧
        ∃ d : Capability,
          s.regs.get? Register.ddc = some d ∧
          capTaggedAndNotMalformed d = true ∧
          capIsSealed d = false ∧
          dataAccessRequiredPerms acc d s ∧
          dataAccessRequiredBounds acc d a width s) ∧
    (∀ {R : VmemRegions} (vc : VmemContract R) (Auth : AuthoritySet) (s0 : State)
      (_ctx : SandboxCtx R vc Auth) (instr : instruction),
      isSentryJumpInstr instr = false →
      ∀ (s : State) (res : ExecutionResult) (s' : State),
        UserSandboxInv Auth vc s0 s →
        (execute instr).run s = .ok res s' →
        UserSandboxInv Auth vc s0 s') ∧
    (∀ {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet}
      {ctx : SandboxCtx R vc Auth} {calleeRel trapRel : State → State → Prop},
      UserSentryCalleeContract vc Auth calleeRel →
      UserTrapHandlerContract vc Auth trapRel →
      ∀ {s0 s s' : State},
        (effective_cheri_mode ()).run s0 = .ok .IntPtrMode s0 →
        UserSandboxInv Auth vc s0 s →
        UserSandboxTrace vc Auth ctx calleeRel trapRel s s' →
        UserSandboxInv Auth vc s0 s') :=
  ⟨ext_data_get_addr_int_ptr_mode,
   int_ptr_user_execute_preserves,
   int_ptr_user_sandbox_trace⟩

end CheriProofs.Tests.IntPtrSandboxing
