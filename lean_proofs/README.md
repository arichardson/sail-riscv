# CHERI-Alliance Sail RISC-V Security Proofs (Lean 4)

This standalone Lean 4 project formalizes the core architectural security properties
of the **CHERI-Alliance Sail RISC-V (RV64D)** model (`Lean_RV64D`), reproducing and
extending the headline theorems from the landmark CHERI formal verification publications:

- **CHERI-MIPS (IEEE S&P 2020)** — Nienhuis et al., _"Rigorous Engineering for Hardware Security: Formal Modelling and Proof in the CHERI Design and Implementation Process"_
- **Arm Morello (ESOP 2022)** — Bauereiss et al., _"Verified Security for the Morello Capability-Enhanced Prototype Arm Architecture"_ (`CTSRD-CHERI/sail-morello-proofs`)

Every theorem is proved **directly against the Sail-generated Lean 4 model** (`Lean_RV64D`,
generated from the CHERI-Alliance Sail sources with zero hand-translated models, zero
`sorry`s, and zero user-declared axioms in `CheriProofs/` or `tests/Test*.lean`).
See **Explicit Assumptions & Scope** below for the exact trusted computing base
(including Sail's extern stubs and Lean 4's compiled `bv_decide` LRAT checker).

---

## Verified Security Properties (One File per Property Family)

Each distinct security property lives in its own proof file under `CheriProofs/`,
paired with a dedicated CamelCase bug-injection regression suite under `tests/`:

| #   | Property                                            | Proof Module(s)                          | Main Theorem(s)                                                                                                  | Regression Test Suite                                                                |
| --- | --------------------------------------------------- | ---------------------------------------- | ---------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------ |
| 1   | **Closed-Loop No Tagged Malformed / Reserved Bits** | `CheriProofs/NoMalformedTag.lean`        | `cheri_no_tagged_malformed_or_reserved_without_mem_fault`, `cheri_malformed_or_reserved_tag_implies_mem_fault`, `execute_all_well_formed` | `tests/TestNoMalformedTag.lean`, `tests/negative/TestNoMalformedTagBugRejected.lean` |
| 2   | **Unconstrained Full-Machine Capability Monotonicity** | `CheriProofs/CapMonotonicity.lean`, `CheriProofs/StepAndDecode.lean` | `execute_all_monotonicity`, `try_step_monotonicity`, `try_step_trace_monotonicity`, `execute_all_unpriv_monotonicity`, `execute_all_user_step_monotonicity` | `tests/TestCapMonotonicity.lean`, `tests/TestStepAndDecode.lean`, `tests/negative/TestCapMonotonicityBugRejected.lean` |
| 3   | **JALR Sentry Invocation Discipline**               | `CheriProofs/SentryDiscipline.lean`      | `cheri_jalr_sentry_discipline` (`UnprivInvOrSentry`, no `hUnsealClosed` assumption), `execute_JALR_capmode_nonzero_imm_unpriv` | `tests/TestSentryDiscipline.lean`, `tests/negative/TestJalrBugRejected.lean`         |
| 4   | **Memory Access Authorization, CBO, & Fetch Bounds** | `CheriProofs/MemorySafety.lean`, `CheriProofs/MemAndFetchSafety.lean` | `cheri_mem_access_authorised`, `ext_data_get_addr_valid_spec`, `fetch_rvc_or_base_requires_pcc_bounds`           | `tests/TestMemAndFetchSafety.lean`                                                   |
| 5   | **`PCC.ASR` Enforcement, CHERI CSR Gating, `medeleg`, & Trap / xRET Safety** | `CheriProofs/AsrEnforcement.lean`, `CheriProofs/CsrAndTraps.lean`, `CheriProofs/TrapAndXret.lean` | `check_CSR_ASR_iff`, `check_CSR_cheri_iff`, `doCSR_cheri_disabled_illegal`, `execute_CSRReg_without_asr_illegal`, `execute_MRET_without_asr_illegal`, `execute_SRET_without_asr_illegal`, `execute_CBO_INVAL_without_asr_illegal`, `write_medeleg_delegates_cheri_exception`, `read_ylen_csr_mepc_spec`, `tvec_vector_bounds_convex`, `prepare_trap_vector_bounded_of_validTvec`, `prepare_xret_target_ialign32` | `tests/TestAsrAndCsrIsolation.lean`, `tests/negative/TestAsrBugRejected.lean`, `tests/negative/TestTvecBugRejected.lean` |
| 6   | **Capability Load/Store (`C`/`LG`/`LM`/`SL`) & CHERI PTEs (`Svade` + `Svadu`)** | `CheriProofs/CapLoadStorePermissions.lean`, `CheriProofs/VmemAndPte.lean` | `execute_LoadCapImm_no_C_no_tag`/`_no_LG`/`_no_LM`, `execute_StoreCapImm_no_C_no_tag`, `pte_permission_ok_YRGE0_spec`/`_YRGE1_spec`, `update_pte_svade_spec`, `update_pte_svadu_spec`, `translate_TLB_hit_svade_*`, `translate_TLB_hit_svadu_yd0_updates_pte_and_tlb` | `tests/TestLoadStoreAndPte.lean`                                                     |
| 7   | **RVY Gating, Exact Specs (`YAMASK`), Invalid-Addr Conversion, & Compression** | `CheriProofs/RvyGatingAndExactSpecs.lean`, `CheriProofs/CapOps.lean`, `CheriProofs/Compression.lean` | `currentlyEnabled_Y_spec`, `cheri_registers_enabled_spec`, `legalize_menvcfg_Y_bit`, `legalize_senvcfg_Y_bit`, `pureSail_convertInvalidAddrCap`, `setCapBounds_contains_requested_range`, `setCapBounds_exact_iff_bounds_eq`, `execute_YAMASK_spec` | `tests/TestCompression.lean`, `tests/TestInvalidAddr.lean`                           |
| 8   | **Exact `YBLD` Specification & Edge Cases**         | `CheriProofs/YbldSpec.lean`, `CheriProofs/RvyGatingAndExactSpecs.lean` | `execute_YBLD_tag_iff` (`YbldSpec.lean`), `execute_YBLD_spec` (`RvyGatingAndExactSpecs.lean`)                    | `tests/TestYbldSpec.lean`                                                            |
| 9   | **Full `fetch` → `decode` → `execute` (`try_step`) & Decode Gating** | `CheriProofs/StepAndDecode.lean`, `CheriProofs/NotXret.lean` | `ext_decode_int_ptr_mode`, `ext_decode_cap_ptr_mode`, `execute_NOT_CAPMODE_unreachable`, `execute_trap_pc_eq_PC`, `run_hart_active_full_wf`, `try_step_full_wf`, `try_step_trace_full_wf`, `try_step_monotonicity`, `try_step_trace_monotonicity`, `run_hart_active_unpriv_monotonicity` | `tests/TestStepAndDecode.lean`                                                       |
| 10  | **Full-ISA Local-Capability (`G`/`SL`) Non-Leakage** | `CheriProofs/LocalCapNonLeakage.lean`, `CheriProofs/Sandboxing.lean` | `execute_all_preserves_ramGlobalOn`, `execute_all_local_cap_non_leakage`, `try_step_user_preserves_ramGlobalOn`, `user_sandbox_local_non_leakage`, `user_sandbox_no_SL_ram_global`, `try_step_supervisor_preserves_ramGlobalOn`, `supervisor_sandbox_local_non_leakage`, `supervisor_sandbox_no_SL_ram_global` | `tests/TestLocalCapNonLeakage.lean`, `tests/TestSandboxing.lean`                     |
| 11  | **Concrete U-Mode & S-Mode (No `ASR`) Region-Scoped Sandboxing & Vmem** | `CheriProofs/CtrlAndMemSafety.lean`, `CheriProofs/VmemIsolation.lean`, `CheriProofs/Sandboxing.lean` | `execute_all_non_priv_non_cap_non_sfence_regionCtrlRel`, `flush_TLB_preserves_ctrl_mem_tlbSubset`, `translateAddr_sound_of_vmemInv`, `try_step_user_sandbox_trichotomy`, `try_step_user_no_asr_preserves_utidc`, `try_step_user_trace_until_exit`, `user_sandbox_bare_trace_until_exit`, `user_sandbox_isolation_trace`, `try_step_supervisor_sandbox_trichotomy`, `try_step_supervisor_trace_until_exit`, `supervisor_sandbox_bare_trace_until_exit`, `supervisor_sandbox_isolation_trace` | `tests/TestSandboxing.lean`, `tests/TestVmemIsolation.lean`, `tests/TestAxiomsAndStatements.lean` |
| 12  | **Sealed Capability Immutability & Unsealing Discipline (`Zylg` + No-`Zylg`)** | `CheriProofs/SealedCaps.lean`, `../lean_proofs_no_zylg/` | `try_step_sealed_discipline`, `try_step_no_zylg_sealed_discipline`, `sealed_cap_no_unseal_or_modify_without_superset`, `sealed_cap_completely_immutable_without_superset` | `tests/TestSealedCaps.lean`, `tests/negative/TestSealedCapBugRejected.lean`, `../lean_proofs_no_zylg/TestNoZylg.lean` |
| 13  | **Svadu Hardware Page-Table Integrity**             | `CheriProofs/SvaduIntegrity.lean`        | `update_pte_svadu_ad_yd_only`, `write_pte_svadu_locality`, `translateAddr_svadu_pt_integrity`                     | `tests/TestSvaduIntegrity.lean`                                                      |
| 14  | **Error-Freedom & Totality (`MRET`/`SRET`, YLEN CSRs, Svade Translation)** | `CheriProofs/Totality.lean`              | `execute_MRET_total`, `execute_SRET_total`, `doCSR_ylen_total`, `translateAddr_svade_total`                       | `tests/TestTotality.lean`                                                            |
| 15  | **RV32 64-Bit Capability Codec & Compression**      | `../lean_proofs_rv32/CheriProofsRV32/`   | `legalizePermsAndMode_32_encodable`/`_idempotent`/`_monotonic`, `ap_p_encdec_32_roundtrip`, `metadata_decode_canonical32`, `metadata_roundtrip_rv32`, `setCapBounds_rv32_preserves_fields` | `../lean_proofs_rv32/tests/TestRV32.lean`                                            |
| 16  | **Integer Pointer Mode (`IntPtrMode`) Sandboxing (Hybrid & Locked `CRE = 0`)** | `CheriProofs/IntPtrSandboxing.lean`      | `ext_data_get_addr_int_ptr_mode`, `ext_decode_int_ptr_mode_no_sentry`, `ext_decode_cre_false_no_cheri`, `execute_YMODESW_exact`, `try_step_user_int_ptr_no_direct_sentry`, `try_step_supervisor_int_ptr_no_direct_sentry`, `int_ptr_user_sandbox_trace`, `int_ptr_user_wx_sandbox_trace`, `int_ptr_supervisor_sandbox_trace`, `try_step_user_int_ptr_locked_dichotomy`, `try_step_supervisor_int_ptr_locked_dichotomy`, `int_ptr_locked_user_sandbox_trace`, `int_ptr_locked_supervisor_sandbox_trace`, `int_ptr_locked_user_trace_until_exit`, `int_ptr_locked_supervisor_trace_until_exit` | `tests/TestIntPtrSandboxing.lean`, `tests/TestAxiomsAndStatements.lean`              |
| 17  | **Reset & Cold-Boot Base Case Invariants**          | `CheriProofs/ResetBaseCase.lean`         | `ext_reset_cheri_establishes_wf`, `ext_reset_cheri_allow_disable_Y`, `reset_establishes_wf`, `cold_boot_establishes_invariants`, `try_step_trace_full_wf_from_cold_boot`, `try_step_trace_monotonicity_from_cold_boot` | `tests/TestResetBaseCase.lean`, `tests/TestAxiomsAndStatements.lean`                 |
| 18  | **Debug Root CSR Isolation, `misa.Y` Disable Soundness, & `CRE = 0` Compatibility** | `CheriProofs/DebugAndDisableY.lean` | `is_CSR_defined_debug_cheri_false`, `doCSR_debug_cheri_illegal`, `ext_allow_disable_Y_false_of_non_root`, `write_CSR_misa_blocks_disable_Y`, `doCSR_misa_preserves_Y_when_non_root`, `ext_data_get_addr_cre_false_root_ddc_ok`, `cheri_fetch_addr_check_root_pcc_ok`, `cre_false_baseline_rv64_compatible` | `tests/TestDebugAndDisableY.lean`, `tests/TestAxiomsAndStatements.lean` |
| 19  | **Exact Bounds, Address Arithmetic, & `YSS` (`capLeq`) Semantics** | `CheriProofs/BoundsAndArithExact.lean` | `encdec_ybndsw_imm_forwards_exact`, `execute_YBNDSWI_spec`, `execute_YBNDSW_exact_bounds`, `execute_YBNDSWI_exact_bounds`, `execute_YBNDSRW_enclosing_bounds`, `execute_YADDRW_spec`, `execute_YADDI_spec`, `execute_YADD_spec`, `execute_ZBA_Y_RTYPE_spec`, `execute_ZBA_Y_RTYPEUW_spec`, `execute_AUIPC_capmode_spec`, `capIsSubset_true_iff`, `execute_YSS_true_implies_capLeq` | `tests/TestBoundsAndArithExact.lean`, `tests/TestAxiomsAndStatements.lean` |
| 20  | **CHERI Exception Priority & Trap CSR Exactness** | `CheriProofs/CheriExceptions.lean` | `cap_mem_standard_errors_priority`, `ext_data_get_addr_error_exact`, `handle_cheri_exception_exact`, `ext_handle_fetch_check_error_exact` | `tests/TestCheriExceptions.lean`, `tests/TestAxiomsAndStatements.lean` |
| 21  | **End-to-End Vmem Cap Load/Store, PMP, & PMA Enforcement** | `CheriProofs/VmemCapLoadStorePmp.lean` | `update_pte_preserves_cap_load_behaviour`, `translateAddr_ok_ptw_spec`, `translateAddr_ok_YRGE0_cor`, `translateAddr_ok_YRGE1_cor`, `execute_LoadResCap_CapLoadClear_no_tag`, `execute_AMOSwapCap_CapLoadClear_no_tag`, `execute_LoadCapImm_CapLoadTrap_rejects_tagged`, `execute_LoadResCap_CapLoadTrap_rejects_tagged`, `ext_pma_check_spec`, `pmpCheck_first_match_sound`, `pmpCheck_no_match_denies_non_machine`, `pmaCheck_rejects_untaggable_or_unmapped`, `phys_access_check_propagates_fault`, `mem_read_cap_err_of_phys_access_fault`, `mem_write_cap_err_of_phys_access_fault` | `tests/TestVmemCapLoadStorePmp.lean`, `tests/TestAxiomsAndStatements.lean` |
| 22  | **Remaining CHERI Exact Specs & Register-Instruction Totality** | `CheriProofs/CheriExactSpecsAndTotality.lean` | `execute_YBASER_spec`, `execute_YTOPR_spec`, `execute_YLENR_spec`, `execute_YTAGR_spec`, `execute_YTYPER_spec`, `execute_YPERMR_spec`, `execute_YMODER_spec`, `execute_YHIR_spec`, `execute_YEQ_spec`, `execute_YMV_spec`, `execute_C_YMV_spec`, `execute_YSEALE_spec`, `execute_YHIW_untagged_spec`, `execute_YMODESW_spec`, `cheri_reg_insts_total` | `tests/TestCheriExactSpecsAndTotality.lean`, `tests/TestAxiomsAndStatements.lean` |
| 23  | **Sandbox Read Confidentiality & Non-Interference** | `CheriProofs/LowEqAuto.lean`, `CheriProofs/SandboxConfidentiality.lean` | `fetch_nonInterf`, `execute_all_nonInterf`, `try_step_sandbox_confidentiality`, `user_sandbox_confidentiality_until_exit`, `supervisor_sandbox_confidentiality_until_exit`, `user_sandbox_confidentiality_with_handlers`, `user_sandbox_bare_confidentiality` | `tests/TestSandboxConfidentiality.lean`, `tests/TestAxiomsAndStatements.lean` |
| 24  | **Two-Compartment Mutual Distrust (Call/Return)**   | `CheriProofs/MutualDistrust.lean`        | `two_comp_step_isolation`, `two_comp_step_confidentiality`, `two_comp_phase_isolation_and_confidentiality`, `two_comp_call_return_roundtrip`, `two_comp_bare_call_return_roundtrip`, `two_comp_mutual_integrity_trace`, `two_comp_multi_round_confidentiality`, `regClearingSwitch_satisfies_contract`, `detRegClearingSwitch_lowEq` | `tests/TestMutualDistrust.lean`, `tests/TestAxiomsAndStatements.lean` |

### What Each Property Means in Plain English

1. **Closed-Loop Absence of Tagged Malformed or Reserved-Bit Capabilities (`NoMalformedTag.lean`)**:
   Starting from any well-formed state (`FullWellFormed := StateWellFormed ∧ RamCapsWellFormed`),
   across any finite trace of `CheriSystemOp` — **any** instruction `instr : LeanRV64D.instruction`
   executed through Sail's top-level `execute` (all 386 RV64GCBVK + Zicond + Zicbo + Zicsr + Zfh + Zfa
   + Zb* + CHERI opcodes, including `MRET`/`SRET`/`CSR*`), `tick_pc`, arbitrary integer writes
   (`wX_bits`), `force_pc`, all 10 YLEN CSR writes, trap/NMI/xRET transitions, arbitrary non-capability
   RAM data writes (`write_ram ... false`, which clear every overlapping 16-byte tag slot), and
   well-formed capability RAM writes (`write_ram ... true`):
   no tagged capability in **any** of the 43 architectural capability registers **or any** 16-byte
   aligned RAM slot can ever have non-zero `reserved_0`, non-zero `reserved_1`, malformed permissions,
   or malformed bounds — unless the memory/platform contracts fail (`¬ (TagRamContract ∧ PlatformExterns)`).
   This closed-loop invariant holds for **both** `extensions.Y.minimal_integrity_checks = false` and
   `extensions.Y.minimal_integrity_checks = true` (verified separately in `../lean_proofs_minimal_integrity/`).
   `NoMalformedTag.lean` also proves input-agnostic destination well-formedness (`DestCapWF`) for
   `YSEALE`, `YMODEW`, `YPERMC`, and `YADDRW` when `minimal_integrity_checks = false`, and
   unconditionally for `YHIW`.
   `tests/TestNoMalformedTag.lean` includes a tightness witness (`corrupted_ram_slot_exposes_reserved_bits_tag`)
   confirming that a corrupted tag bit on non-zero `reserved_0` bytes in RAM genuinely surfaces through
   `read_ram` → `bitsToCap`.

2. **Unconstrained Full-Machine Capability Monotonicity (`CapMonotonicity.lean`, `StepAndDecode.lean`)**:
   Quantifying directly over Sail's top-level `execute (instr : instruction)` (covering **all 386
   constructors** of `LeanRV64D.instruction`) and `try_step` (`execute_all_monotonicity`,
   `try_step_monotonicity`, `try_step_trace_monotonicity`):
   given any downward-closed authority set `Auth` closed under sentry unsealing (`hUnsealClosed`),
   starting from any state satisfying `FullCapStateInv Auth` (all 43 capability registers and all
   tagged 16-byte RAM slots bounded by `Auth`, canonical capability representations, `ValidTvec`,
   `PcPccCoupled`, and `PccUnsealed`), every instruction, every 12-bit CSR, every privilege mode
   (M/S/U), with or without `PCC.ASR`, with or without `debug_mode_active`, hardware interrupts,
   traps, `MRET`/`SRET`, and `tick_pc` preserves `FullCapStateInv Auth`.
   Sandbox-specific helpers (`execute_all_unpriv_monotonicity`, `execute_all_user_step_monotonicity`)
   separately track `AuthHasNoASR` and `PrivCapCsrsEq` for U-mode and S-mode-without-`ASR` sandboxing
   in `CheriProofs/Sandboxing.lean`.
   All 336 monadic non-capability instructions (348 including 12 pure-return) are proved automatically via `NonCapEffect` + `NonCapAuto`,
   and CHERI Concentrate floating-point bounds compression monotonicity (`setCapBounds_monotonic_canonical`)
   is **proved directly in Lean** (`CheriProofs/Compression.lean`) with zero compression assumptions.

3. **JALR Sentry Invocation Discipline (`SentryDiscipline.lean`)**:
   With no `hUnsealClosed` assumption on `Auth`, `cheri_jalr_sentry_discipline` proves `JALR_capmode`
   keeps every GPR and `ddc` inside `Auth` and can only install an unsealed sentry into `nextPCC`
   when `imm = 0`, `rs1.address[0] = 0`, and `nextPCC.address = convertInvalidAddrBits c1.address`.

4. **Memory Access Authorization, CBO, Fetch, & RAM Tag Semantics (`MemorySafety.lean`, `MemAndFetchSafety.lean`, `MemorySubsystem.lean`)**:
   - Before any capability load, store, or AMO translates an address or touches memory,
     `cheri_mem_access_authorised` guarantees the authorizing capability is tagged, non-malformed,
     unsealed, permitted (`R`, `W`, or both), in-bounds over `[vaddr, vaddr + cap_size)`, and
     16-byte aligned.
   - `ext_data_get_addr_valid_spec` gives a complete specification across all 6 valid data/cache
     `AccessType`s (including zero-length CBO rejection, `anyByteInCapBounds` for `CBO.CLEAN`/`FLUSH`,
     and full `inCapBounds` for `CBO.INVAL`/`ZERO`).
   - `fetch_rvc_or_base_requires_pcc_bounds` verifies instruction fetch bounds against the same
     executing `PCC` and state `s` (both `[pc, pc+2)` for 16-bit RVC and `[pc+2, pc+4)` for
     32-bit instructions).
   - `ReadRAM_Meta_true_iff`, `WriteRAM_Meta_tag_true_aligned_eval`, and `WriteRAM_Meta_tag_false_eval`
     verify exact 16-byte alignment, taggability checks, and tag-clearing semantics.

5. **`PCC.ASR` Enforcement, CHERI CSR Gating, `medeleg`, & Trap / xRET Safety (`AsrEnforcement.lean`, `CsrAndTraps.lean`, `TrapAndXret.lean`)**:
   - `check_CSR_ASR_iff` verifies all 4 CSR classes (`utidc`/`stidc`/`mtidc` writes vs reads,
     non-User CSRs, and other User CSRs); `execute_CSRReg_without_asr_illegal`,
     `execute_CSRImm_without_asr_illegal`, `execute_MRET_without_asr_illegal`,
     `execute_SRET_without_asr_illegal`, and `execute_CBO_INVAL_without_asr_illegal` enforce
     `Illegal_Instruction` without state changes when `PCC.ASR = false`, while confirming
     per-spec ASR independence for `WFI` and `SFENCE.VMA`/`SINVAL.VMA`.
   - `is_CSR_defined_cheri_spec`, `check_CSR_cheri_iff`, `doCSR_cheri_disabled_illegal`,
     `doCSR_stidc_without_S_illegal`, and `doCSR_utidc_without_U_illegal` verify
     `cheri_registers_enabled ()` gating across all 7 CHERI CSRs (`ddc`, `mtidc`, `stidc`,
     `utidc`, `drootcsel`, `drootc`, `dddc`) plus `Ext_S`/`Ext_U` gating on `stidc`/`utidc`.
   - All 10 YLEN CSR writes (`write_ylen_csr`, `write_ylen_csr_with_xlen`), `set_mtvec*`/`set_stvec*`,
     `prepare_trap_vector`, `handle_trap_extension`, `handle_nmi_extension`, `prepare_xret_target`,
     and `tick_pc`/`force_pc` (`PcPccCoupled`) preserve well-formedness and authority bounds.
   - `align_pc_spec`, `read_ylen_csr_mepc_spec`, `read_ylen_csr_sepc_spec`, and
     `prepare_xret_target_ialign32` verify `IALIGN = 32` alignment when `Ext_Zca` is disabled
     and tag clearing on sealed capabilities whose address changes on read or `xRET`.
   - `num_of_cheri_exception_spec`, `legalize_medeleg_cheri_bit`,
     `exception_delegatee_cheri_spec`, and `write_medeleg_delegates_cheri_exception` verify
     `medeleg` delegation for all 5 CHERI exception causes (bits `32..36`).

6. **Capability Load/Store Permissions (`C`, `LG`, `LM`, `SL`), CHERI PTEs, & `Vmem` (`CapLoadStorePermissions.lean`, `VmemAndPte.lean`)**:
   - End-to-end proofs for `LY`, `LR.Y`, `AMOSWAP.Y` (including trap-before-write ordering), `SY`,
     `SC.Y`, and compressed variants.
   - Complete `YRGE = 0` / `YRGE = 1` PTE permission/update/exception specs and `translate_TLB_hit`
     proofs for **both Svade (`dirty_update = false`) and Svadu (`dirty_update = true`)**,
     including the formal witness (`bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st`)
     of the Svade `pte.YD = 0` + `pte.D = 0` fault-priority bug in `model/cheri/cheri_vmem_pte_ext.sail`.

7. **RVY Extension Gating & Exact Instruction/Metadata Specs (`RvyGatingAndExactSpecs.lean`)**:
   Verifies `misa.Y` / `menvcfg.Y` / `senvcfg.Y` legalization and gating (`currentlyEnabled_Y_spec`,
   `cheri_registers_enabled_spec`, `ext_allow_disable_Y_requires_all_six_root`, `legalize_misa_blocks_disable_Y`,
   `legalize_menvcfg_Y_bit`, `legalize_senvcfg_Y_bit`, `ext_xstatus_yrg_roundtrip`), permission
   legalization algebra, exact specs for `YHIW`/`YBLD`/`YUNSEALS`/`YSS`/`YMODEW`/`YPERMC`/`YBNDSW`/`YBNDSRW`,
   and lossless `capToMetadataBits` ∘ `bitsToCap` roundtrips.

8. **Sealed Capability Immutability, Svadu Page-Table Integrity, & Totality (`SealedCaps.lean`, `SvaduIntegrity.lean`, `Totality.lean`)**:
   - `SealedCaps.lean`: proves sealed capabilities cannot be unsealed or modified except via `JALR_capmode`/`xRET`
     into `nextPCC` (or clearing `G` via loads/AMOs/`YPERMC` when `Zylg = true`), and complete immutability when
     `Zylg = false` (verified in `../lean_proofs_no_zylg/`).
   - `SvaduIntegrity.lean`: proves hardware Svadu PTE updates touch only `{A, D, YD}` bits within the targeted
     PTE slot while keeping all other PTE fields (`Pte64StaticFieldsEq`) and protected page-table bytes unchanged.
   - `Totality.lean`: proves error-freedom and termination (`NoInternalError` / `NoError`) for `MRET`, `SRET`,
     YLEN CSR access, and Svade `translateAddr`.

9. **Integer Pointer Mode (`IntPtrMode`) Sandboxing (`IntPtrSandboxing.lean`)**:
   Proves both hybrid (`CRE = 1`) and locked (`CRE = 0`, e.g., `menvcfg.Y = 0` or `senvcfg.Y = 0`)
   `IntPtrMode` sandboxing over Sail's `try_step` loop under Svade. In `IntPtrMode`, every
   authorized data/cache access checks `ddc` (`ext_data_get_addr_int_ptr_mode`), and decoding never
   produces a sentry jump (`ext_decode_int_ptr_mode_no_sentry`,
   `ext_decode_compressed_int_ptr_mode_no_sentry`). In hybrid mode, `intPtrSandboxAuth` packages
   `(pcc0, ddc0, Sentries)` (with RW, W^X, and execute-only bounds lemmas) and proves no escape
   from `SandboxPAddr`, control CSRs, or privilege level even if the sandbox runs `YMODESW CapPtrMode`
   or calls sentries (assuming valid trap-handler and sentry-callee contracts). When `CRE = 0`,
   decoding never yields any CHERI instruction including `YMODESW` (`ext_decode_cre_false_no_cheri`,
   `ext_decode_compressed_cre_false_no_cheri`), sentry calls are unreachable, `ddc` and `nextPCC`
   stay byte-for-byte unchanged, `PCC` preserves its metadata (hence stays in `IntPtrMode`), all
   GPRs (`x1`–`x31`) remain untagged, and no new capability tags enter RAM (`RamTagsSubset`).

10. **Reset & Cold-Boot Base Case (`ResetBaseCase.lean`)**:
    Closes the induction base case directly over Sail's `ext_reset_cheri`, `reset`, and cold boot
    (`sail_model_init () >>= fun _ => init_model ""`), establishing `StateWellFormed`,
    `StateCanonical`, `ValidTvec`, `PcPccCoupled`, `PccUnsealed`, `debug_mode_active = false`,
    `true_cur_privilege = Machine`, `hart_state = HART_ACTIVE ()`, `ext_allow_disable_Y () = true`,
    and `FullCapStateInv (derivableFrom (fun c => c = root_cap))` (plus `try_step` trace closures
    `try_step_trace_full_wf_from_cold_boot` and `try_step_trace_monotonicity_from_cold_boot`).

11. **Debug Root CSR Isolation, `misa.Y` Disable Soundness, & `CRE = 0` Compatibility (`DebugAndDisableY.lean`)**:
    Proves that the debug-only capability root CSRs (`drootcsel`, `drootc`, `dddc`) are undefined and
    always raise `Illegal_Instruction` without state mutation outside debug mode (even in Machine mode
    with `PCC.ASR = true`), that disabling `misa.Y` through `write_CSR` or any `doCSR` operation is
    blocked whenever any of the six architectural capability CSRs (`PCC`, `ddc`, `mepc_y`, `mtvec_y`,
    `sepc_y`, `stvec_y`) is non-root, and that when `CRE = 0` with root `ddc`/`PCC`, data and fetch
    checks succeed with zero spurious CHERI faults (complementing CHERI decode suppression in
    `IntPtrSandboxing.lean`).

12. **Exact Bounds, Address Arithmetic, & `YSS` (`capLeq`) Semantics (`BoundsAndArithExact.lean`)**:
    Proves totality and range `[1, 4096]` for `encdec_ybndsw_imm_forwards`, exact decoded bounds for
    tagged `YBNDSW`/`YBNDSWI` outputs, enclosing monotonic bounds for `YBNDSRW`, exact address and
    tag-preservation specs for `YADDRW`, `YADDI`, `YADD`, `ZBA_Y` (`YSH1ADD`..`YSH4ADD` and
    32-bit zero-extended `YSH1ADDUW`..`YSH4ADDUW`), and `AUIPC_capmode`, plus the exact `↔`
    characterization of `capIsSubset` and that a true `YSS` on an unsealed tagged capability implies
    `Authority.capLeq`.

13. **CHERI Exception Priority & Trap CSR Exactness (`CheriExceptions.lean`)**:
    Proves that CHERI authorization failure strictly takes precedence over 16-byte alignment in
    `cap_mem_standard_errors`, gives exact `cause` and faulting virtual address (with offset
    stripped for all three CBO cache operations) for `ext_data_get_addr` errors, and traces
    `handle_cheri_exception` / `ext_handle_fetch_check_error` through `trap_handler` for both
    Machine and Supervisor delegation to prove exact `mcause`/`scause` (interrupt bit `0`, code
    `32..36`), exact `mtval`/`stval` (`convertInvalidAddrBits addr`, `0#64` for fetch), and
    preservation of all GPRs (`x1`–`x31`) and `ddc`.

14. **End-to-End Vmem Cap Load/Store, PMP, & PMA Enforcement (`VmemCapLoadStorePmp.lean`)**:
    Connects full non-Bare `translateAddr` (`Sv39`/`Sv48`/`Sv57`, both TLB hit and miss, Svade and
    Svadu) to `pte_permission_ok` and the `YRGE = 0`/`1` capability load/store rules, proves
    `CapLoadClear` tag clearing on `LR.Y`/`AMOSWAP.Y` and `CapLoadTrap` rejection on `LY`/`LR.Y`,
    characterizes `ext_pma_check` exactly (tagged writes to non-taggable PMAs with
    `taggableAccessFaults = true`), proves first-match soundness and non-Machine denial for the
    64-entry `pmpCheck` loop, and propagates PMP/PMA faults through `phys_access_check`,
    `mem_read_cap`, and `mem_write_cap`.

15. **Remaining CHERI Exact Specs & Register-Instruction Totality (`CheriExactSpecsAndTotality.lean`)**:
    Completes exact input/output specifications for the remaining CHERI register instructions
    (`YBASER`, `YTOPR`, `YLENR`, `YTAGR`, `YTYPER`, `YPERMR`, `YMODER`, `YHIR`, `YEQ`, `YMV`,
    `C.YMV`, `YSEALE`, untagged `YHIW`, and `YMODESW`) and proves unified totality
    (`cheri_reg_insts_total`) for all 26 non-memory CHERI register executors under
    `AllRegsPresent ∧ StateCanonical`.

---

## Module Structure

### `CheriProofs` Library (44 Pure Proof Modules)

- **Layer 1 — Foundations & Pure Capability Algebra**:
  - `CheriProofs/Basic.lean`: `capWellFormed`, `CapCanonical`, `StateWellFormed`, `StateCanonical`,
    `CapRegsEq`, `ModeRegsEq`, `CsrAddr`, Hoare judgment hierarchy (`PureSail`, `StateEq`, `PreservesRegs`,
    `PreservesInv`, `Hoare`), monadic stepping tactics (`sail_step`), and generic `IntRange` /
    terminating-loop induction helpers (`intRange_forIn'_rel`, `forIn_loop_terminating_rel`,
    `sailME_forIn_loop_post`).
  - `CheriProofs/SailAuto.lean`: shared `MetaM` monadic-extension proof helpers reused by
    `NonCapAuto.lean` and `NotXret.lean`.
  - `CheriProofs/Authority.lean`: Authority preorder `capLeq` / `capLeqStrict`, `AuthoritySet` /
    `StrictAuthoritySet` / `derivableFrom`, `PccNotSealed`, `StateBoundedBy`, `PrivCapCsrsEq`
    (8 M/S-mode capability CSRs), and `UnprivInv Auth s0`.
  - `CheriProofs/CapOps.lean`: Pure capability operation proofs (`PureSail`), exhaustive 9-bit RV64
    permission legalization/encoding (including `legalizePermsAndMode_64_rules` and
    `getCapPermsLegalized_malformed_zero`), `SetCapAddrCheckedSpec`, `ConvertInvalidAddrCapSpec`,
    well-formedness, `CapCanonical` preservation, and `capLeq` / `capLeqStrict` monotonicity.
  - `CheriProofs/Compression.lean`: Direct Lean proof of CHERI Concentrate floating-point bounds
    compression monotonicity (`setCapBounds_monotonic_canonical`) and `bitsToCap ∘ capToBits` roundtrip.
  - `CheriProofs/StateTransitions.lean`: Universal `stateEq_currentlyEnabled`, `UnprivCapInv`,
    GPR/PC/PCC transitions, and `get_cheri_mode_cap_addr`.
- **Layer 2 — Memory Subsystem, Per-Instruction Lemmas, & Full-ISA Dispatch Engine**:
  - `CheriProofs/RamAndContracts.lean`: Concrete byte RAM, tag metadata (`__ReadRAM_Meta`/`__WriteRAM_Meta`),
    control-register / TLB / RAM-region predicates (`CtrlRegsEq`, `TlbEq`, `TlbSubset`,
    `MemTagsEqOutside`), `TagRamContract` / `PlatformExterns`, `StateEq` proofs for PMP/PMA/MMIO/vmem,
    and `mmio_write` capability-state preservation.
  - `CheriProofs/MemorySubsystem.lean`: Closed-loop `RamCapsPredOn` preservation across
    `read_ram`/`write_ram`/`mem_read_cap`/`mem_write_cap`, mode-independent (`Svade` + `Svadu`)
    `translateAddr` preservation, `mmio_write` `TlbEq`, Svade `StateEq` translation proofs, and
    region-safe RAM writes.
  - `CheriProofs/MemorySafety.lean`: `CapMemAuthorised`, `cheri_mem_access_authorised`, `UnprivMemInv`,
    and unified `UnprivCapInv` proofs for the 5 uncompressed capability memory instructions
    (the 4 compressed wrappers live in `AllInstructions.lean`).
  - `CheriProofs/Monotonicity.lean`: Per-instruction well-formedness and monotonicity lemmas for all
    unprivileged CHERI instructions (discharging bounds narrowing via `Compression`).
  - `CheriProofs/NonCapEffect.lean`: Fast-path relational effect predicate (`NonCapRel` / `NonCapRelME`),
    Sail primitive lemmas, and single-pass bridges to `FullWellFormed` and `FullUnprivInv(On)`.
  - `CheriProofs/CtrlEffect.lean`: Control-preserving effect predicate (`PureCtrlStep`, `PureCtrlRel`,
    `PureCtrlRelME`) and proofs for `dirty_fd_context`, `dirty_v_context`, `mmio_write`, and
    `vmem_read` under Svade.
  - `CheriProofs/NonCapAuto.lean`: Syntax-directed, zero-backtracking, bottom-up memoized Lean 4
    metaprogram (`noncap_auto`, `pure_ctrl_auto`, `derive_noncap`, `derive_noncap_execute`,
    `derive_pure_ctrl_execute`) with fail-closed blacklists over capability/control/RAM operations.
  - `CheriProofs/AllInstructions.lean`: Shared `derive_noncap_execute` cache, `UnprivStepCtx`,
    `UnprivNoSentryCtx`, and O(1) `dispatch_execute_o1` / `dispatch_execute_no_sentry_o1` dispatchers.
  - `CheriProofs/NotXret.lean`: Lightweight `PostSail` / `PostSailME` combinators,
    `execute_not_xret_trap`, and zero-assumption `execute_trap_pc_eq_PC` across all 386 instructions.
- **Layer 3 — Distinct Security Property Proof Files**:
  - `CheriProofs/CsrAndTraps.lean`: `AllCapInv` proofs for all 10 YLEN CSRs, `mtvec`/`stvec`,
    `prepare_trap_vector`, `mepc`/`sepc` reads and writes (`IALIGN = 32` legalization), and
    CHERI exception delegation in `medeleg` (bits `32..36`).
  - `CheriProofs/AsrEnforcement.lean`: `ASR` enforcement across CSRs, `MRET`/`SRET`, `CBO.INVAL`,
    per-spec ASR independence of `WFI` and `SFENCE.VMA`/`SINVAL.VMA`, and CHERI CSR enablement
    gating (`cheri_registers_enabled`, `Ext_S`, `Ext_U`).
  - `CheriProofs/TrapAndXret.lean`: `handle_trap_extension`, `handle_nmi_extension`,
    `prepare_xret_target` (including `IALIGN = 32` sealed-tag clearing), `legalize_tvec_y`
    sealed-tag clearing, `tvec_vector_bounds_convex`, `ValidTvec` preservation,
    `prepare_trap_vector_bounded_of_validTvec`, and `PcPccCoupled`.
  - `CheriProofs/NoMalformedTag.lean`: Full-ISA well-formedness (`execute_all_well_formed`),
    closed-loop no-malformed/reserved-tag theorems over `CheriSystemOp`, and input-agnostic `DestCapWF`.
  - `CheriProofs/CapMonotonicity.lean`: `MachineCapStateInv`, `CapPredicateSpec`, `ReadableTidcBounded`,
    unconstrained full-ISA 386-instruction capability monotonicity (`execute_all_monotonicity`), plus
    sandbox-scoped helpers (`execute_all_unpriv_monotonicity`, `execute_all_user_step_monotonicity`).
  - `CheriProofs/SentryDiscipline.lean`: Single-step `JALR_capmode` sentry invocation discipline
    (`cheri_jalr_sentry_discipline`, no `hUnsealClosed` assumption).
  - `CheriProofs/MemAndFetchSafety.lean`: Complete 6-arm `ext_data_get_addr` spec, zero-length CBO
    rejection, instruction fetch bounds (`cheri_fetch_addr_check_ok_spec`,
    `fetch_rvc_or_base_requires_pcc_bounds`), and `SC.Y` (`execute_StoreCondCap`) specs.
  - `CheriProofs/CapLoadStorePermissions.lean`: `C`/`LG`/`LM`/`SL` load/store enforcement and
    `AMOSwapCap` trap-before-write ordering.
  - `CheriProofs/VmemAndPte.lean`: Complete CHERI PTE `YRGE = 0`/`1` specs, Svade/Svadu
    `update_pte` bit-level specs, `translate_TLB_hit` proofs, VATP fault priorities,
    exhaustive `translationException` specs, and the Svade `pte.YD = 0` + `pte.D = 0` bug witness.
  - `CheriProofs/RvyGatingAndExactSpecs.lean`: RVY extension gating, `misa`/`menvcfg`/`senvcfg`
    legalization, exact instruction semantics, and metadata encoding roundtrips.
  - `CheriProofs/YbldSpec.lean`: Complete field-level `YBLD` tag condition (`execute_YBLD_tag_iff`).
  - `CheriProofs/StepAndDecode.lean`: Decode gating (`ext_decode*`), exact `run_hart_waiting_spec`,
    full `run_hart_active` / `try_step` well-formedness, `try_step_trace_full_wf`, unconstrained
    `try_step_monotonicity` and `try_step_trace_monotonicity`, and `run_hart_active_unpriv_monotonicity`.
  - `CheriProofs/SealedCaps.lean`: `Zylg` and no-`Zylg` sealed-capability immutability and unsealing
    discipline (`try_step_sealed_discipline`, `try_step_no_zylg_sealed_discipline`,
    `sealed_cap_no_unseal_or_modify_without_superset`, `sealed_cap_completely_immutable_without_superset`).
  - `CheriProofs/Totality.lean`: Error-freedom and termination (`wpTotal` / `NoInternalError` / `NoError`)
    for `MRET`, `SRET`, YLEN CSR access, and Svade `translateAddr`.
  - `CheriProofs/LocalCapNonLeakage.lean`: Single-step full-ISA local-capability (`G`/`SL`)
    non-leakage on shared RAM (`execute_all_preserves_ramGlobalOn`, `execute_all_local_cap_non_leakage`).
  - `CheriProofs/CtrlAndMemSafety.lean`: `RegionCtrlStep`/`RegionCtrlRel`, `tryStepPostTick`,
    control-CSR preservation (`CtrlRegsEq`, `MstatusCtrlEq`), raw byte+tag RAM isolation
    (`MemTagsEqOutside`), `execute_all_non_priv_non_cap_non_sfence_regionCtrlRel`, and
    `flush_TLB_preserves_ctrl_mem_tlbSubset`.
  - `CheriProofs/VmemCongruence.lean`: Initial virtual-memory safety predicates (`InitialVmemSafe`,
    `InitialSharedVmemSafe`), `mstatus`/`CtrlRegsEq` congruence helpers (`MstatusControlFieldsEq`),
    and PMP/PMA/CLINT/MMIO/PTE/`pt_walk` congruence proofs under Svade.
  - `CheriProofs/VmemIsolation.lean`: Main `translateAddr` congruence and sub-page soundness theorems
    (`initialVmemSafe_of_bare`, `translateAddr_matches_s0_or_emptyTlb`,
    `translateAddr_same_page_offset`, `translateAddr_subpage_bytes_sound`,
    `translateAddr_sound_of_vmemInv`).
  - `CheriProofs/SvaduIntegrity.lean`: Svadu hardware page-table integrity (`Pte64StaticFieldsEq`,
    `update_pte_svadu_ad_yd_only`, `write_pte_svadu_locality`, `translateAddr_svadu_pt_integrity`).
  - `CheriProofs/SandboxCore.lean`: `CoreSandboxInv`, `UserSandboxInv`, `TrapStablePrivCsrs`,
    sentry-jump predicates, region-scoped capability/CHERI/U-mode privileged proofs, and `tick_pc`
    / post-tick helpers.
  - `CheriProofs/SandboxTraps.lean`: `TrapEntryStateOn`, `PreTrapState`, and trap-handler lifting
    theorems over Sail's `try_step` tail.
  - `CheriProofs/Sandboxing.lean`: Direct `try_step` region-scoped sandboxing and local-capability
    non-leakage without `hUnsealClosed` for U-mode (`try_step_user_sandbox_trichotomy`,
    `try_step_user_no_asr_preserves_utidc`, `try_step_user_trace_until_exit`,
    `user_sandbox_bare_trace_until_exit`, `user_sandbox_isolation_trace`,
    `try_step_user_preserves_ramGlobalOn`, `user_sandbox_local_non_leakage`,
    `user_sandbox_no_SL_ram_global`) and S-mode without `PCC.ASR` (`SupervisorSandboxInv`,
    `try_step_supervisor_sandbox_trichotomy`, `try_step_supervisor_trace_until_exit`,
    `supervisor_sandbox_bare_trace_until_exit`, `supervisor_sandbox_isolation_trace`,
    `try_step_supervisor_preserves_ramGlobalOn`, `supervisor_sandbox_local_non_leakage`,
    `supervisor_sandbox_no_SL_ram_global`).
  - `CheriProofs/IntPtrSandboxing.lean`: Hybrid (`CRE = 1`) and locked (`CRE = 0`) integer
    pointer mode (`IntPtrMode`) sandboxing over `try_step` (`ext_data_get_addr_int_ptr_mode`,
    `intPtrSandboxAuth` with RW/W^X/XO bounds lemmas, `ext_decode_int_ptr_mode_no_sentry`,
    `ext_decode_cre_false_no_cheri`, `execute_YMODESW_exact`,
    `try_step_{user,supervisor}_int_ptr_no_direct_sentry`, `int_ptr_{user,user_wx,supervisor}_sandbox_trace`,
    `IntPtrLockedExtra`, `try_step_{user,supervisor}_int_ptr_locked_dichotomy`,
    `int_ptr_locked_{user,supervisor}_{sandbox_trace,trace_until_exit}`).
  - `CheriProofs/ResetBaseCase.lean`: `ext_reset_cheri`, `reset`, and cold-boot base case
    invariants (`ExtResetCheriPost`, `ext_reset_cheri_establishes_wf`,
    `ext_reset_cheri_allow_disable_Y`, `reset_establishes_wf`, `cold_boot_establishes_invariants`,
    `try_step_trace_full_wf_from_cold_boot`, `try_step_trace_monotonicity_from_cold_boot`).
  - `CheriProofs/DebugAndDisableY.lean`: Debug root CSR isolation (`drootcsel`, `drootc`, `dddc`),
    end-to-end `misa.Y` disable soundness through `write_CSR`/`doCSR`, and `CRE = 0` root
    data/fetch compatibility (`is_CSR_defined_debug_cheri_false`, `doCSR_debug_cheri_illegal`,
    `ext_allow_disable_Y_false_of_non_root`, `write_CSR_misa_blocks_disable_Y`,
    `doCSR_misa_preserves_Y_when_non_root`, `ext_data_get_addr_cre_false_root_ddc_ok`,
    `cheri_fetch_addr_check_root_pcc_ok`, `cre_false_baseline_rv64_compatible`).
  - `CheriProofs/BoundsAndArithExact.lean`: Exact `YBNDSW`/`YBNDSWI`/`YBNDSRW` decoded bounds,
    `encdec_ybndsw_imm_forwards_exact`, exact address arithmetic (`YADDRW`, `YADDI`, `YADD`,
    `ZBA_Y`, `AUIPC_capmode`), `capIsSubset_true_iff`, and `execute_YSS_true_implies_capLeq`.
  - `CheriProofs/CheriExceptions.lean`: CHERI authorization-before-alignment priority
    (`cap_mem_standard_errors_priority`), exact `ext_data_get_addr` error causes and CBO offset
    stripping (`ext_data_get_addr_error_exact`), and end-to-end `handle_cheri_exception` /
    `ext_handle_fetch_check_error` trap CSR exactness (`mcause`/`scause`, `mtval`/`stval`, GPR/`ddc`
    preservation).
  - `CheriProofs/VmemCapLoadStorePmp.lean`: End-to-end `translateAddr` (`Sv39`/`Sv48`/`Sv57`,
    TLB hit & miss, Svade & Svadu) → `pte_permission_ok`, `LR.Y`/`AMOSWAP.Y`/`LY`
    `CapLoadClear`/`CapLoadTrap` enforcement, `ext_pma_check_spec`, 64-entry `pmpCheck`
    first-match soundness and non-Machine denial, and PMP/PMA fault propagation through
    `phys_access_check`, `mem_read_cap`, and `mem_write_cap`.
  - `CheriProofs/CheriExactSpecsAndTotality.lean`: Exact specs for `YBASER`, `YTOPR`, `YLENR`,
    `YTAGR`, `YTYPER`, `YPERMR`, `YMODER`, `YHIR`, `YEQ`, `YMV`, `C.YMV`, `YSEALE`, untagged
    `YHIW`, and `YMODESW`, plus unified totality (`cheri_reg_insts_total`) for all 26 non-memory
    CHERI register instructions under `AllRegsPresent ∧ StateCanonical`.

### `Tests` Library (`tests/Test*.lean`) & Negative Rejection Tests (`tests/negative/`)

- `tests/TestCommon.lean`: Shared exploit fixtures and symbolic evaluation helpers.
- `tests/TestCapMonotonicity.lean`: Bug-injection counterexamples (`YADDRW`,
  `getCapPermsLegalized`, `legalizePermsAndMode_64`) and non-vacuity witnesses
  (`headline_theorems_non_vacuous`, `full_isa_monotonicity_non_vacuous`).
- `tests/TestNoMalformedTag.lean`: `YHIW` tag-forging bug injection, `YSEALE`/`YMODEW`
  malformed-check regressions under `minimal_integrity_checks = false`, RAM corruption tightness
  witness (`corrupted_ram_slot_exposes_reserved_bits_tag`), and hardware-contract consistency
  witness (`tagRamContract_consistent`).
- `tests/TestSentryDiscipline.lean`: `JALR_capmode` bug injections (missing `setCapAddrChecked`,
  missing odd-address check, missing `imm == 0` check, non-zero offset entry address check).
- `tests/TestMemAndFetchSafety.lean`: Zero-length CBO bug, missing tag check in
  `cap_mem_standard_errors`, and missing `canX` check in `cheri_fetch_addr_check`.
- `tests/TestAsrAndCsrIsolation.lean`: Missing `ASR` check on `utidc` writes in `check_CSR_ASR`,
  missing `ASR` check in `execute_MRET`, missing `Ext_S`/`Ext_U` and `cheri_registers_enabled`
  gating in `is_CSR_defined`, 32-bit `medeleg` mask truncation, raw `mepc_y` reads skipping
  `IALIGN = 32`, and the real `mtvec` range-check witness.
- `tests/TestLoadStoreAndPte.lean`: Missing `C`/`LG`/`LM` checks, `pte.Y = 0` clear bug,
  `AMOSWAP.Y` `else if` bug, Svade `YD = 0 + D = 0` bug witness, and Svadu missing `YD` update
  bug injection.
- `tests/TestSealedCaps.lean`, `tests/TestSvaduIntegrity.lean`, `tests/TestTotality.lean`,
  `tests/TestInvalidAddr.lean`: Witnesses for sealed-cap immutability under `Zylg`, Svadu PTE
  A/D/YD transitions, totality/non-vacuity (`execute_MRET_total`, `execute_SRET_total`,
  `doCSR_ylen_total`, `translateAddr_svade_total`), and Sv57 invalid virtual address conversion.
- `tests/TestYbldSpec.lean`, `tests/TestCompression.lean`, `tests/TestStepAndDecode.lean`,
  `tests/TestLocalCapNonLeakage.lean`, `tests/TestVmemIsolation.lean`, `tests/TestSandboxing.lean`:
  Property-specific tests (including Bare and 3-level Sv39 witnesses and the corrupted-PTE
  counterexample in `TestVmemIsolation.lean`, and the concrete U-mode `try_step` fetch-fault
  witness, S-mode `SFENCE.VMA` without `ASR`, and S-mode `csrw satp, x0` counterexample with `ASR`
  in `TestSandboxing.lean`).
- `tests/TestIntPtrSandboxing.lean`: Concrete locked (`senvcfg.Y = 0`) and hybrid (`CRE = 1`)
  U-mode `IntPtrMode` witnesses, `ext_decode` rejection of `YMODESW` when `CRE = 0`, in-bounds
  vs out-of-bounds `ddc` checks in `ext_data_get_addr`, `IntPtrLockedUserInv` non-vacuity, and
  `YMODESW CapPtrMode` vs base `JALR` mode-transition witnesses.
- `tests/TestResetBaseCase.lean`: Warm-reset scrubbing of malformed tagged GPRs and `utidc`,
  `ext_allow_disable_Y = true`, and tightness witnesses for non-zero `PC` and reserved `mtvec`
  mode `0b10#2`.
- `tests/TestDebugAndDisableY.lean`: Concrete M-mode witnesses for debug-only CSR rejection
  outside debug mode, `write_CSR misa` preserving `misa.Y` with untagged `ddc`, and fault-free
  root data/fetch checks when `CRE = 0`.
- `tests/TestBoundsAndArithExact.lean`: Concrete witnesses for `YBNDSWI` immediate decoding,
  exact vs rounded bounds (`YBNDSW` vs `YBNDSRW`), representable vs unrepresentable `YADDI`/`YADD`,
  `ZBA_Y` shift-adds, and `YSS` implying `capLeq`.
- `tests/TestCheriExceptions.lean`: Concrete witnesses for CHERI exception priority over
  alignment, CBO offset stripping in `ext_data_get_addr`, and exact `mcause`/`mtval`/GPR/`ddc`
  behavior in `handle_cheri_exception`.
- `tests/TestVmemCapLoadStorePmp.lean`: Concrete witnesses for `ext_pma_check` rejecting tagged
  writes to non-taggable PMAs, all-`OFF` PMP denying User loads while permitting Machine loads,
  and `CapLoadClear`/`CapLoadTrap` behavior on `LR.Y` and `LY`.
- `tests/TestCheriExactSpecsAndTotality.lean`: Concrete witnesses for `YMV`/`YTAGR`/`YTYPER`/`YEQ`
  on `root_cap` vs `null_cap`, `YSEALE` sealing vs clearing already-sealed caps, untagged `YHIW`,
  and direct instantiation of `cheri_reg_insts_total`.
- `tests/TestAxiomsAndStatements.lean`: Whole-library `Lean.collectAxioms` trust-boundary allowlist
  across every `CheriProofs.*` module (verifying `bv_decide` trust-boundary declarations by exact
  `verifyBVExpr` type) and exact statement/field pinning (185 `example` checks covering every
  headline theorem and core contract/specification structure).
- `tests/negative/Test*BugRejected.lean`: All 6 compile-failure regression tests verifying Lean
  rejects proof attempts on buggy implementations at the exact bug site:
  `TestJalrBugRejected`, `TestCapMonotonicityBugRejected`, `TestNoMalformedTagBugRejected`,
  `TestAsrBugRejected`, `TestTvecBugRejected`, and `TestSealedCapBugRejected`.

---

## Companion Proof Packages

| Package | Model Configuration | Verification Script |
| --- | --- | --- |
| `lean_proofs/` | RV64D (`Zylg = true`, `minimal_integrity_checks = false`) | `./tests/test_bug_detection.sh` |
| `lean_proofs_rv32/` | RV32D (64-bit capability codec & compression) | `./tests/test_rv32.sh` |
| `lean_proofs_no_zylg/` | RV64D (`Zylg = false`, strict sealed-cap immutability) | `./test_no_zylg.sh` |
| `lean_proofs_minimal_integrity/` | RV64D (`minimal_integrity_checks = true`) | `./test_minimal_integrity.sh` |
| `lean_proofs_svadu/` | RV64D (`dirty_update = true`, Svadu) | `./test_svadu.sh` |

All five packages enforce zero `sorry`/`admit`/`native_decide`/`implemented_by`/`unsafe`/`skipKernelTC`,
zero user-declared `axiom`s, and automated `Lean.collectAxioms` trust-boundary audits.

---

## Explicit Assumptions & Scope

Following Morello (ESOP 2022), all hardware assumptions are stated explicitly as Lean `structure`
parameters rather than user-declared axioms in `CheriProofs/`:

1. **Trusted Computing Base (TCB)**:
   - Lean 4's kernel and standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - Sail-generated external data declarations in `LeanRV64D/RiscvExtras.lean` (e.g.
     `read_tag_bool`, `write_tag_bool`, reservation/HTIF/float stubs); none of the `Prop`-valued
     `RiscvExtras` axioms (`sys_pmp_count_ok`, `sys_pmp_grain_ok`) are used.
   - Lean 4's compiled `bv_decide` LRAT certificate checker (`_native.bv_decide.ax_*`), which is
     trusted (not kernel-checked) for the bitvector lemmas that invoke `bv_decide`.
2. **Exact external hardware boundary (`RamAndContracts.lean`)**:
   Sail's Lean backend leaves `SequentialState.tags : Unit` abstract and declares 6 uninterpreted
   external functions in `LeanRV64D/RiscvExtras.lean` reachable during ISA execution:
   - **`TagRamContract`**: 5-law fault-free contract for `read_tag_bool` / `write_tag_bool`
     (constraining `.ok` results).
   - **`PlatformExterns`**: `PreservesCapState` contract for `load_reservation`, `cancel_reservation`,
     `plat_term_write` (at `BitVec 8`), and `get_16_random_bits` (Zkr `seed` CSR).
   - Every Sail-defined memory-subsystem function (`pmpCheck`, `pmaCheck`, `within_clint`,
     `mmio_read`, `mmio_write`, `read_ram`, `write_ram`, `mem_read_cap`, `mem_write_cap`,
     `read_pte`, `write_pte`, `pt_walk`, `update_pte`, `write_TLB`, `add_to_TLB`, `translateAddr`)
     is **proved directly**, not assumed.
   - `TestNoMalformedTag.tagRamContract_consistent` proves `TagRamContract` and `PlatformExterns` are
     jointly satisfiable on `State`, and `TestCapMonotonicity.headline_theorems_non_vacuous` /
     `full_isa_monotonicity_non_vacuous` exhibit concrete initial states and succeeding traces
     (including real RV64I `ADDI` and CHERI `YADDI` through `execute`).
3. **Model configuration & scope notes**:
   - **RV64D, single-hart, sequential, `.ok` paths**: All full-ISA proofs target single-hart
     sequential `LeanRV64D` and quantify over terminating `.ok` executions (excluding Sail
     `throw`/assertion failures). RV32 (`../lean_proofs_rv32/`) covers the 64-bit capability codec
     and compression proofs. `../lean_proofs_no_zylg/` verifies strict sealed-cap immutability when
     `Zylg = false`. `../lean_proofs_minimal_integrity/` verifies
     `extensions.Y.minimal_integrity_checks = true` (omitting reliability-only malformed checks
     while preserving bounds checking and closed-loop invariants).
   - **Direct `try_step` multi-step traces**: `StepAndDecode.try_step_full_wf` /
     `try_step_trace_full_wf`, unconstrained `StepAndDecode.try_step_monotonicity` /
     `try_step_trace_monotonicity`, and the U-mode and S-mode-without-`ASR` theorems in
     `CheriProofs/Sandboxing.lean` (`try_step_user_sandbox_trichotomy`,
     `try_step_user_no_asr_preserves_utidc`, `try_step_user_trace_until_exit`,
     `user_sandbox_bare_trace_until_exit`, `user_sandbox_isolation_trace`,
     `try_step_user_preserves_ramGlobalOn`, `user_sandbox_local_non_leakage`,
     `user_sandbox_no_SL_ram_global`, `try_step_supervisor_sandbox_trichotomy`,
     `try_step_supervisor_trace_until_exit`, `supervisor_sandbox_bare_trace_until_exit`,
     `supervisor_sandbox_isolation_trace`, `try_step_supervisor_preserves_ramGlobalOn`,
     `supervisor_sandbox_local_non_leakage`, `supervisor_sandbox_no_SL_ram_global`) operate
     over Sail's `try_step`, covering waiting and active harts, pending interrupts, fetch faults,
     decode, all 386 opcodes, and hardware trap dispatch (`TrapEntryStateOn`).
   - **Svade and Svadu coverage**: Full-ISA well-formedness, capability monotonicity,
     `LocalCapNonLeakage`, and `VmemAndPte` keep `plat_enable_dirty_update` abstract, proving both
     Svade (`dirty_update = false`, `PTW_PTE_Update`) and Svadu (`dirty_update = true`,
     `write_pte` → `write_ram ... false` clearing overlapping tags + `write_TLB`/`add_to_TLB`)
     simultaneously. `SvaduIntegrity` proves Svadu page-table integrity directly. Concrete
     virtual-memory translation congruence (`VmemIsolation`) and concrete U-mode /
     S-mode-without-`ASR` sandboxing (`Sandboxing`) parameterize over Svade
     (`Functions.plat_enable_dirty_update = false`).
   - **Sentry closure (`hUnsealClosed`)**: Unconstrained monotonicity (`execute_all_monotonicity`,
     `try_step_monotonicity`, `try_step_trace_monotonicity`) and sandbox monotonicity helpers
     (`execute_all_unpriv_monotonicity`, `execute_all_user_step_monotonicity`) take
     `hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c)` because `JALR_capmode` is included;
     `SentryDiscipline.cheri_jalr_sentry_discipline` and all sandboxing theorems in
     `CheriProofs/Sandboxing.lean` hold with **no** `hUnsealClosed` assumption.
   - **Full-ISA instruction coverage (386 / 386 opcodes)**: `AllInstructions` / `NoMalformedTag` /
     `CapMonotonicity` / `StepAndDecode` / `Sandboxing` quantify directly over
     `instr : LeanRV64D.instruction` via Sail's `execute`. Exhaustiveness is enforced by Lean's
     pattern match over every constructor of `instruction`. Unconstrained `execute_all_monotonicity`
     and `try_step_monotonicity` impose **no** `AuthHasNoASR`, `PccTagged`, or `ReadableTidcBounded`
     restriction; the sandbox helper `execute_all_unpriv_monotonicity` takes `PccTagged s`, which
     `try_step_user_sandbox_trichotomy`, `try_step_supervisor_sandbox_trichotomy`, and
     `run_hart_active_unpriv_monotonicity` derive directly from `fetch_rvc_or_base_requires_pcc_bounds`.
   - **Zero compression assumptions**: CHERI Concentrate bounds-narrowing monotonicity is proved
     directly in `CheriProofs/Compression.lean` under `StateCanonical`.

---

## Building and Running Regression Tests

Prerequisites:

1. Build the Sail-generated `Lean_RV64D` model in `../build/model/Lean_RV64D` (and any companion
   model directories for the satellite packages).
2. Build and run each proof package sequentially (avoid running concurrent `lake build` jobs):

```bash
(cd lean_proofs && ./tests/test_bug_detection.sh)
(cd lean_proofs_rv32 && ./tests/test_rv32.sh)
(cd lean_proofs_no_zylg && ./test_no_zylg.sh)
(cd lean_proofs_minimal_integrity && ./test_minimal_integrity.sh)
(cd lean_proofs_svadu && ./test_svadu.sh)
```

Or build the pure proof library or test suites individually with Lake:

```bash
(cd lean_proofs && lake build CheriProofs && lake build Tests)
```
