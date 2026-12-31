# CHERI-Alliance Sail RISC-V Security Proofs (Lean 4)

This standalone Lean 4 project formalizes the core architectural security properties of the **CHERI-Alliance Sail RISC-V (RV64D)** model (`Lean_RV64D`), reproducing and extending the headline theorems from:

- **CHERI-MIPS (IEEE S&P 2020)** — Nienhuis et al., _"Rigorous Engineering for Hardware Security: Formal Modelling and Proof in the CHERI Design and Implementation Process"_
- **Arm Morello (ESOP 2022)** — Bauereiss et al., _"Verified Security for the Morello Capability-Enhanced Prototype Arm Architecture"_ (`CTSRD-CHERI/sail-morello-proofs`)

Every theorem is proved **directly against the Sail-generated Lean 4 model** (`Lean_RV64D`, generated from the CHERI-Alliance Sail sources with zero hand-translated models, zero `sorry`s, and zero user-declared axioms in `CheriProofs/` or `tests/Test*.lean`).
See **Explicit Assumptions & Scope** below for the exact trusted computing base (including Sail's extern stubs, explicit `Prop` contracts, and Lean 4's compiled `bv_decide` LRAT checker).

---

## Verified Security Properties (One File per Property Family)

Each distinct security property lives in its own proof file under `CheriProofs/`, paired with a dedicated CamelCase regression suite under `tests/`:

| #   | Property                                                                         | Proof Module(s)                                                                                                     | Main Theorem(s)                                                                                                                                                                                                                                                                                                                                                                                                  | Regression Test Suite                                                                                                    |
| --- | -------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------ |
| 1   | **Closed-Loop No Tagged Malformed / Reserved Bits**                              | `CheriProofs/NoMalformedTag.lean`                                                                                   | `cheri_no_tagged_malformed_or_reserved_without_mem_fault`, `cheri_malformed_or_reserved_tag_implies_mem_fault`, `execute_all_well_formed`                                                                                                                                                                                                                                                                        | `tests/TestNoMalformedTag.lean`, `tests/negative/TestNoMalformedTagBugRejected.lean`                                     |
| 2   | **Unconstrained Full-Machine Capability Monotonicity**                           | `CheriProofs/CapMonotonicity.lean`, `CheriProofs/StepAndDecode.lean`                                                | `execute_all_monotonicity`, `execute_and_tick_pc_monotonicity`                                                                                                                                                                                                                                                                                                                                                   | `tests/TestCapMonotonicity.lean`, `tests/TestStepAndDecode.lean`, `tests/negative/TestCapMonotonicityBugRejected.lean`   |
| 3   | **JALR Sentry Invocation Discipline**                                            | `CheriProofs/SentryDiscipline.lean`                                                                                 | `cheri_jalr_sentry_discipline` (`UnprivInvOrSentry`, no `hUnsealClosed` assumption), `execute_JALR_capmode_nonzero_imm_unpriv`                                                                                                                                                                                                                                                                                   | `tests/TestSentryDiscipline.lean`, `tests/negative/TestJalrBugRejected.lean`                                             |
| 4   | **Memory Access Authorization, CBO, & Fetch Bounds**                             | `CheriProofs/Memory/MemorySafety.lean`, `CheriProofs/MemAndFetchSafety.lean`, `CheriProofs/Memory/CapMemSpecs.lean` | `cheri_mem_access_authorised`, `ext_data_get_addr_valid_spec`, `fetch_rvc_or_base_requires_pcc_bounds`, `execute_LoadCapImm_elim`..`execute_AMOSwapCap_elim`                                                                                                                                                                                                                                                     | `tests/TestMemAndFetchSafety.lean`                                                                                       |
| 5   | **`PCC.ASR` Enforcement, CHERI CSR Gating, `medeleg`, & Trap / xRET Safety**     | `CheriProofs/AsrEnforcement.lean`, `CheriProofs/CsrAndTraps.lean`, `CheriProofs/TrapAndXret.lean`                   | `check_CSR_ASR_iff`, `check_CSR_cheri_iff`, `doCSR_cheri_disabled_illegal`, `execute_CSRReg_without_asr_illegal`, `execute_MRET_without_asr_illegal`, `execute_SRET_without_asr_illegal`, `execute_CBO_INVAL_without_asr_illegal`, `write_medeleg_delegates_cheri_exception`, `read_ylen_csr_mepc_spec`, `tvec_vector_bounds_convex`, `prepare_trap_vector_bounded_of_validTvec`, `prepare_xret_target_ialign32` | `tests/TestAsrAndCsrIsolation.lean`, `tests/negative/TestAsrBugRejected.lean`, `tests/negative/TestTvecBugRejected.lean` |
| 6   | **Capability Load/Store (`C`/`LG`/`LM`/`SL`) & CHERI PTEs (`Svade` + `Svadu`)**  | `CheriProofs/CapLoadStorePermissions.lean`, `CheriProofs/VmemAndPte.lean`                                           | `execute_LoadCapImm_no_C_no_tag`/`_no_LG`/`_no_LM`, `execute_StoreCapImm_no_C_no_tag`, `pte_permission_ok_YRGE0_spec`/`_YRGE1_spec`, `update_pte_svade_spec`, `update_pte_svadu_spec`, `translate_TLB_hit_svade_*`, `translate_TLB_hit_svadu_yd0_updates_pte_and_tlb`                                                                                                                                            | `tests/TestLoadStoreAndPte.lean`                                                                                         |
| 7   | **Invalid-Addr Conversion, CHERI Concentrate Compression, & Encoding Roundtrip** | `CheriProofs/Core/CapOps.lean`, `CheriProofs/Core/Compression.lean`, `CheriProofs/CapEncodingRoundtrip.lean`        | `pureSail_convertInvalidAddrCap`, `setCapBounds_monotonic_canonical`, `setCapBounds_contains_requested_range`, `setCapBounds_exact_iff_bounds_eq`, `bitsToCap_capToBits_roundtrip`                                                                                                                                                                                                                               | `tests/TestCompression.lean`, `tests/TestInvalidAddr.lean`                                                               |
| 8   | **Exact `YBLD` Specification & Edge Cases**                                      | `CheriProofs/YbldSpec.lean`                                                                                         | `execute_YBLD_tag_iff`                                                                                                                                                                                                                                                                                                                                                                                           | `tests/TestYbldSpec.lean`                                                                                                |
| 9   | **Full `fetch` → `decode` → `execute` → `tick_pc` & Decode Gating**              | `CheriProofs/StepAndDecode.lean`                                                                                    | `ext_decode_int_ptr_mode`, `ext_decode_cap_ptr_mode`, `execute_and_tick_pc_full_wf`, `execute_and_tick_pc_monotonicity`, `trap_handler_fullCap`, `execute_and_tick_pc_sealed_discipline`, `execute_and_tick_pc_no_zylg_sealed_discipline`                                                                                                                                                                        | `tests/TestStepAndDecode.lean`                                                                                           |
| 10  | **Full-ISA Local-Capability (`G`/`SL`) Non-Leakage**                             | `CheriProofs/LocalCapNonLeakage.lean`, `CheriProofs/Sandboxing.lean`                                                | `execute_all_preserves_ramGlobalOn`, `execute_all_local_cap_non_leakage`, `user_sandbox_local_non_leakage`, `user_sandbox_no_SL_ram_global`, `supervisor_sandbox_local_non_leakage`, `supervisor_sandbox_no_SL_ram_global`                                                                                                                                                                                       | `tests/TestLocalCapNonLeakage.lean`, `tests/TestSandboxing.lean`                                                         |
| 11  | **Mode-Independent U-Mode & S-Mode (No `ASR`) Sandboxing & `VmemContract`**      | `CheriProofs/Memory/VmemContract.lean`, `CheriProofs/Sandboxing.lean`                                               | `VmemContract.ofBare`, `NonCheriInstrContract`, `flush_TLB_preserves_nonCap_ctrl_mem`, `fetch_preserves_userSandboxInv`, `execute_unpriv_non_sentry_preserves`, `user_sandbox_isolation_trace`, `user_sandbox_bare_trace`, `supervisor_sandbox_isolation_trace`, `supervisor_sandbox_bare_trace`                                                                                                                 | `tests/TestSandboxing.lean`, `tests/TestAxiomsAndStatements.lean`                                                        |
| 12  | **Sealed Capability Immutability & Unsealing Discipline (`Zylg` + No-`Zylg`)**   | `CheriProofs/SealedCaps.lean`, `../lean_proofs_no_zylg/`                                                            | `execute_and_tick_pc_sealed_discipline`, `execute_and_tick_pc_no_zylg_sealed_discipline`, `sealed_cap_no_unseal_or_modify_without_superset`, `sealed_cap_completely_immutable_without_superset`                                                                                                                                                                                                                  | `tests/TestSealedCaps.lean`, `tests/negative/TestSealedCapBugRejected.lean`, `../lean_proofs_no_zylg/TestNoZylg.lean`    |
| 13  | **RV32 64-Bit Capability Codec & Compression**                                   | `../lean_proofs_rv32/CheriProofsRV32/`                                                                              | `legalizePermsAndMode_32_encodable`/`_idempotent`/`_monotonic`, `ap_p_encdec_32_roundtrip`, `metadata_decode_canonical32`, `metadata_roundtrip_rv32`, `setCapBounds_rv32_preserves_fields`                                                                                                                                                                                                                       | `../lean_proofs_rv32/tests/TestRV32.lean`                                                                                |
| 14  | **Integer Pointer Mode (`IntPtrMode`) Sandboxing (Hybrid & Locked `CRE = 0`)**   | `CheriProofs/IntPtrSandboxing.lean`                                                                                 | `ext_data_get_addr_int_ptr_mode`, `ext_decode_int_ptr_mode_no_sentry`, `ext_decode_cre_false_no_cheri`, `execute_YMODESW_exact`, `int_ptr_user_sandbox_trace`, `int_ptr_user_wx_sandbox_trace`, `int_ptr_supervisor_sandbox_trace`, `int_ptr_locked_user_sandbox_trace`, `int_ptr_locked_supervisor_sandbox_trace`                                                                                               | `tests/TestIntPtrSandboxing.lean`, `tests/TestAxiomsAndStatements.lean`                                                  |
| 15  | **Sandbox Read Confidentiality & Non-Interference**                              | `CheriProofs/SandboxConfidentiality.lean`                                                                           | `NonCheriNonInterfContract`, `fetch_nonInterf`, `execute_all_nonInterf`, `user_sandbox_step_confidentiality`, `user_sandbox_confidentiality_trace`, `user_sandbox_bare_confidentiality`                                                                                                                                                                                                                          | `tests/TestSandboxConfidentiality.lean`, `tests/TestAxiomsAndStatements.lean`                                            |
| 16  | **Two-Compartment Mutual Distrust (Call/Return)**                                | `CheriProofs/MutualDistrust.lean`                                                                                   | `two_comp_step_isolation`, `two_comp_step_confidentiality`, `two_comp_phase_isolation_and_confidentiality`, `two_comp_call_return_roundtrip`, `two_comp_bare_call_return_roundtrip`, `two_comp_mutual_integrity_trace`, `two_comp_multi_round_confidentiality`                                                                                                                                                   | `tests/TestMutualDistrust.lean`, `tests/TestAxiomsAndStatements.lean`                                                    |

---

## Module Structure

### `CheriProofs` Library (33 Pure Proof Modules)

The 15 shared infrastructure modules live in `Core/`, `Memory/`, and `Auto/`, leaving only the 18 security property proofs at the top level of `CheriProofs/`:

- **Core (`CheriProofs/Core/`) — Foundations & Pure Capability Algebra**:
  - `CheriProofs/Core/Basic.lean`: `capWellFormed`, `CapCanonical`, `StateWellFormed`, `StateCanonical`, `CapRegsEq`, `ModeRegsEq`, `CsrAddr`, Hoare judgment hierarchy (`PureSail`, `StateEq`, `PreservesRegs`, `PreservesInv`, `Hoare`), monadic stepping tactics (`sail_step`), and loop induction helpers (`intRange_forIn'_preserves`, `forIn_loop_terminating_rel`).
  - `CheriProofs/Core/Authority.lean`: Authority preorder `capLeq` / `capLeqStrict`, `AuthoritySet` / `StrictAuthoritySet` / `derivableFrom`, `PccNotSealed`, `StateBoundedBy`, `PrivCapCsrsEq`, and `UnprivInv Auth s0`.
  - `CheriProofs/Core/CapOps.lean`: Pure capability operation proofs (`PureSail`), exhaustive 9-bit RV64 permission legalization/encoding, `SetCapAddrCheckedSpec`, `ConvertInvalidAddrCapSpec`, well-formedness, `CapCanonical` preservation, and `capLeq` / `capLeqStrict` monotonicity.
  - `CheriProofs/Core/Compression.lean`: Direct Lean proof of CHERI Concentrate floating-point bounds compression monotonicity (`setCapBounds_monotonic_canonical`).
  - `CheriProofs/Core/StateTransitions.lean`: Universal `stateEq_currentlyEnabled`, `stateEq_cheri_registers_enabled`, `UnprivCapInv`, GPR/PC/PCC transitions, and `get_cheri_mode_cap_addr`.
- **Memory (`CheriProofs/Memory/`) — Memory Subsystem & Vmem Contract**:
  - `CheriProofs/Memory/RamAndContracts.lean`: Concrete byte RAM, tag metadata (`__ReadRAM_Meta`/`__WriteRAM_Meta`), control-register / TLB / RAM-region predicates (`CtrlRegsEq`, `TlbEq`, `TlbSubset`, `MemTagsEqOutside`), `PreservesCapState` (including `TlbEq`), `TagRamContract`, and `PlatformExterns` (including non-CHERI PMP/PMA/MMIO checks).
  - `CheriProofs/Memory/MemorySubsystem.lean`: Closed-loop `RamCapsPredOn` preservation across `read_ram`/`write_ram`/`mem_read_cap`/`mem_write_cap`, mode-independent (`Svade` + `Svadu`) `translateAddr` preservation, and region-safe RAM writes.
  - `CheriProofs/Memory/MemorySafety.lean`: `CapMemAuthorised`, `cheri_mem_access_authorised`, `UnprivMemInv`, and unified `UnprivCapInv` proofs for the 5 uncompressed capability memory instructions (the 4 compressed wrappers live in `Auto/AllInstructions.lean`).
  - `CheriProofs/Memory/CapMemSpecs.lean`: Shared elimination theorems for the 5 uncompressed CHERI capability memory executors (`execute_LoadCapImm_elim`, `execute_LoadResCap_elim`, `execute_StoreCapImm_elim`, `execute_StoreCondCap_elim`, `execute_AMOSwapCap_elim`), reused by `CapLoadStorePermissions`, `LocalCapNonLeakage`, `Sandboxing`, and `SandboxConfidentiality`.
  - `CheriProofs/Memory/VmemContract.lean`: Mode-independent `VmemContract R` interface (including `flush_tlb_preserves`) with unconditional Bare-mode discharge (`VmemContract.ofBare`; `TODO(svadu-vmem)` for paged translation).
- **Auto (`CheriProofs/Auto/`) — Automation & Full-ISA Dispatch**:
  - `CheriProofs/Auto/SailAuto.lean`: shared `MetaM` monadic-extension proof helpers used by `Auto/NonCapAuto.lean`.
  - `CheriProofs/Auto/NonCapEffect.lean`: Fast-path relational effect predicate (`NonCapRel` / `NonCapRelME`), Sail primitive lemmas, and single-pass bridges to `FullWellFormed` and `FullUnprivInv(On)`.
  - `CheriProofs/Auto/NonCapAuto.lean`: Syntax-directed, zero-backtracking, bottom-up memoized Lean 4 metaprogram (`noncap_auto`, `derive_noncap`, `derive_noncap_execute`) with fail-closed blacklists over capability/control/RAM operations.
  - `CheriProofs/Auto/AllInstructions.lean`: Shared `derive_noncap_execute` cache, `UnprivStepCtx`, `UnprivNoSentryCtx`, `UnprivNoStoreCtx`, and O(1) `dispatch_execute_*` dispatchers.
  - `CheriProofs/Auto/Monotonicity.lean`: Per-instruction well-formedness and monotonicity lemmas for unprivileged CHERI instructions (discharging bounds narrowing via `Core/Compression.lean`).
- **Top-Level Security Properties (`CheriProofs/*.lean`)**:
  - `CheriProofs/CapEncodingRoundtrip.lean`: Standalone `bitsToCap_capToBits_roundtrip` encoding/decoding roundtrip proof.
  - `CheriProofs/CsrAndTraps.lean`: `AllCapInv` proofs for all 10 YLEN CSRs, `mtvec`/`stvec`, `prepare_trap_vector`, `mepc`/`sepc` reads and writes (`IALIGN = 32` legalization), and CHERI exception delegation in `medeleg` (bits `32..36`).
  - `CheriProofs/AsrEnforcement.lean`: `ASR` enforcement across CSRs, `MRET`/`SRET`, `CBO.INVAL`, per-spec ASR independence of `WFI` and `SFENCE.VMA`/`SINVAL.VMA`, and CHERI CSR enablement gating.
  - `CheriProofs/TrapAndXret.lean`: `handle_trap_extension`, `handle_nmi_extension`, `prepare_xret_target`, `legalize_tvec_y`, `tvec_vector_bounds_convex`, `ValidTvec` preservation, `prepare_trap_vector_bounded_of_validTvec`, and `PcPccCoupled`.
  - `CheriProofs/NoMalformedTag.lean`: Full-ISA well-formedness (`execute_all_well_formed`), closed-loop no-malformed/reserved-tag theorems over `CheriSystemOp`, and input-agnostic `DestCapWF`.
  - `CheriProofs/CapMonotonicity.lean`: `MachineCapStateInv`, `CapPredicateSpec`, `ReadableTidcBounded`, and unconstrained full-ISA 386-instruction capability monotonicity (`execute_all_monotonicity`).
  - `CheriProofs/SentryDiscipline.lean`: Single-step `JALR_capmode` sentry invocation discipline (`cheri_jalr_sentry_discipline`, no `hUnsealClosed` assumption).
  - `CheriProofs/MemAndFetchSafety.lean`: Complete 6-arm `ext_data_get_addr` spec, zero-length CBO rejection, instruction fetch bounds (`fetch_rvc_or_base_requires_pcc_bounds`), and `SC.Y` (`execute_StoreCondCap`) specs.
  - `CheriProofs/CapLoadStorePermissions.lean`: `C`/`LG`/`LM`/`SL` load/store enforcement and `AMOSwapCap` trap-before-write ordering (consuming `CapMemSpecs`).
  - `CheriProofs/VmemAndPte.lean`: Complete CHERI PTE `YRGE = 0`/`1` specs, Svade/Svadu `update_pte` bit-level specs, `translate_TLB_hit` proofs, VATP fault priorities, exhaustive `translationException` specs, and the Svade `pte.YD = 0` + `pte.D = 0` bug witness.
  - `CheriProofs/YbldSpec.lean`: Complete field-level `YBLD` tag condition (`execute_YBLD_tag_iff`).
  - `CheriProofs/StepAndDecode.lean`: Decode gating (`ext_decode*`), `noncap_fetch`, `trap_handler_fullCap`, `execute_and_tick_pc_full_wf`, `execute_and_tick_pc_monotonicity`, and `execute_and_tick_pc_*_sealed_discipline`.
  - `CheriProofs/SealedCaps.lean`: `Zylg` and no-`Zylg` sealed-capability immutability and unsealing discipline (`execute_and_tick_pc_sealed_discipline`, `execute_and_tick_pc_no_zylg_sealed_discipline`, `sealed_cap_no_unseal_or_modify_without_superset`, `sealed_cap_completely_immutable_without_superset`).
  - `CheriProofs/LocalCapNonLeakage.lean`: Single-step full-ISA local-capability (`G`/`SL`) non-leakage on shared RAM (consuming `CapMemSpecs` and `execute_all_monotonicity`).
  - `CheriProofs/Sandboxing.lean`: `NonCheriInstrContract` (`TODO(non-cheri-instr-contract)`), `flush_TLB_preserves_nonCap_ctrl_mem`, region-scoped CHERI capability memory / sentry-jump / CSR / `tick_pc` proofs (consuming `CapMemSpecs`), and U-mode / S-mode (no `ASR`) sandboxing and local-capability non-leakage traces.
  - `CheriProofs/IntPtrSandboxing.lean`: Hybrid (`CRE = 1`) and locked (`CRE = 0`) integer pointer mode (`IntPtrMode`) sandboxing.
  - `CheriProofs/SandboxConfidentiality.lean`: `LowEq`, `NonCheriNonInterfContract` (`TODO(non-cheri-instr-contract)`), `read_ram_nonInterf`, `translateAddr_bare_lowEq`, CHERI capability memory non-interference (consuming `CapMemSpecs`), and U-mode / S-mode confidentiality traces.
  - `CheriProofs/MutualDistrust.lean`: Two-compartment mutual distrust call/return isolation and confidentiality parameterized over `NonCheriInstrContract` and `NonCheriNonInterfContract`.

### `Tests` Library (`tests/Test*.lean`) & Negative Rejection Tests (`tests/negative/`)

- `tests/TestCommon.lean`: Shared exploit fixtures and symbolic evaluation helpers.
- `tests/TestCapMonotonicity.lean`: Bug-injection counterexamples and non-vacuity witnesses (`headline_theorems_non_vacuous`, `full_isa_monotonicity_non_vacuous`).
- `tests/TestNoMalformedTag.lean`: `YHIW` tag-forging regression, `YSEALE`/`YMODEW` malformed-check regressions, RAM corruption tightness witness, and `tagRamContract_consistent`.
- `tests/TestSentryDiscipline.lean`: `JALR_capmode` bug injections (missing `setCapAddrChecked`, odd address, non-zero `imm`, non-zero entry offset).
- `tests/TestMemAndFetchSafety.lean`: Zero-length CBO, missing tag check in `cap_mem_standard_errors`, and missing `canX` check in `cheri_fetch_addr_check`.
- `tests/TestAsrAndCsrIsolation.lean`: Missing `ASR` checks (`check_CSR_ASR`, `execute_MRET`), `is_CSR_defined` gating, `medeleg` mask, `mepc_y` `IALIGN = 32`, and `mtvec` range-check witness.
- `tests/TestLoadStoreAndPte.lean`: Missing `C`/`LG`/`LM` checks, `pte.Y = 0` clear bug, `AMOSWAP.Y` `else if` bug, Svade `YD = 0 + D = 0` bug witness, and Svadu missing `YD` update regression.
- `tests/TestSealedCaps.lean`, `tests/TestInvalidAddr.lean`, `tests/TestYbldSpec.lean`, `tests/TestCompression.lean`, `tests/TestStepAndDecode.lean`, `tests/TestLocalCapNonLeakage.lean`, `tests/TestSandboxing.lean`, `tests/TestIntPtrSandboxing.lean`, `tests/TestSandboxConfidentiality.lean`, `tests/TestMutualDistrust.lean`: Property-specific witnesses and regressions.
- `tests/TestAxiomsAndStatements.lean`: Whole-library `Lean.collectAxioms` trust-boundary allowlist across every `CheriProofs.*` module and exact statement/field pinning checks for headline theorems and contracts.
- `tests/negative/Test*BugRejected.lean`: All 6 compile-failure regression tests verifying Lean rejects proof attempts on buggy implementations:
  `TestJalrBugRejected`, `TestCapMonotonicityBugRejected`, `TestNoMalformedTagBugRejected`, `TestAsrBugRejected`, `TestTvecBugRejected`, and `TestSealedCapBugRejected`.

---

## Companion Proof Packages

| Package                          | Model Configuration                                       | Verification Script             |
| -------------------------------- | --------------------------------------------------------- | ------------------------------- |
| `lean_proofs/`                   | RV64D (`Zylg = true`, `minimal_integrity_checks = false`) | `./tests/test_bug_detection.sh` |
| `lean_proofs_rv32/`              | RV32D (64-bit capability codec & compression)             | `./tests/test_rv32.sh`          |
| `lean_proofs_no_zylg/`           | RV64D (`Zylg = false`, strict sealed-cap immutability)    | `./test_no_zylg.sh`             |
| `lean_proofs_minimal_integrity/` | RV64D (`minimal_integrity_checks = true`)                 | `./test_minimal_integrity.sh`   |
| `lean_proofs_svadu/`             | RV64D (`dirty_update = true`, Svadu)                      | `./test_svadu.sh`               |

All five packages enforce zero `sorry`/`admit`/`native_decide`/`implemented_by`/`unsafe`/`skipKernelTC`, zero user-declared `axiom`s, and automated `Lean.collectAxioms` trust-boundary audits.

---

## Explicit Assumptions & Scope

Following Morello (ESOP 2022), all hardware assumptions are stated explicitly as Lean `structure` parameters rather than user-declared axioms in `CheriProofs/`:

1. **Trusted Computing Base (TCB)**:
   - Lean 4's kernel and standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - Sail-generated external data declarations in `LeanRV64D/RiscvExtras.lean` (e.g., `read_tag_bool`, `write_tag_bool`, reservation/HTIF/float stubs); none of the `Prop`-valued `RiscvExtras` axioms (`sys_pmp_count_ok`, `sys_pmp_grain_ok`) are used.
   - Lean 4's compiled `bv_decide` LRAT certificate checker (`_native.bv_decide.ax_*`), which is trusted (not kernel-checked) for bitvector lemmas invoking `bv_decide`.
2. **Exact external hardware boundary (`Memory/RamAndContracts.lean`)**:
   - **`TagRamContract`**: 5-law fault-free contract for `read_tag_bool` / `write_tag_bool` (constraining `.ok` results).
   - **`PlatformExterns`**: `PreservesCapState` contract for `load_reservation`, `cancel_reservation`, `plat_term_write` (at `BitVec 8`), and `get_16_random_bits` (Zkr `seed` CSR), plus non-CHERI platform checks (`within_mmio_readable`, `within_mmio_writable`, `mmio_read`, `mmio_write`, `pmpCheck`, `pmaCheck`, `phys_access_check`).
   - Every Sail-defined memory/CHERI-subsystem function (`read_ram`, `write_ram`, `mem_read_cap`, `mem_write_cap`, `read_pte`, `write_pte`, `pt_walk`, `update_pte`, `write_TLB`, `add_to_TLB`, `translateAddr`) is **proved directly** where exercised.
3. **Explicit modular contracts (`Memory/VmemContract.lean`, `Sandboxing.lean`, `SandboxConfidentiality.lean`)**:
   - **`VmemContract`**: virtual-memory translation and `flush_TLB` preservation invariants (`TODO(svadu-vmem)`), discharged unconditionally in Bare mode via `VmemContract.ofBare`.
   - **`NonCheriInstrContract`** and **`NonCheriNonInterfContract`**: non-CHERI scalar/vector instruction and non-ylen CSR contracts (`TODO(non-cheri-instr-contract)`) used by the sandboxing, confidentiality, and mutual-distrust modules; all CHERI capability memory instructions, sentry jumps, CSR/ASR enforcement, and local-capability non-leakage are proved directly from Sail.
4. **Model configuration & scope notes**:
   - **RV64D, single-hart, sequential, `.ok` paths**: All full-ISA proofs target single-hart sequential `LeanRV64D` and quantify over terminating `.ok` executions (excluding Sail `throw`/assertion failures).
   - **Svade and Svadu coverage**: Full-ISA well-formedness, capability monotonicity, `LocalCapNonLeakage`, and `VmemAndPte` keep `plat_enable_dirty_update` abstract, proving both Svade and Svadu simultaneously.
   - **Sentry closure (`hUnsealClosed`)**: Unconstrained monotonicity (`execute_all_monotonicity`, `execute_and_tick_pc_monotonicity`) takes `hUnsealClosed` because `JALR_capmode` is included; `SentryDiscipline.cheri_jalr_sentry_discipline` and the sandboxing theorems in `CheriProofs/Sandboxing.lean` hold with **no** `hUnsealClosed` assumption.
   - **Full-ISA instruction coverage (386 / 386 opcodes)**: `AllInstructions`, `NoMalformedTag`, `CapMonotonicity`, `StepAndDecode`, and `SealedCaps` quantify directly over `instr : LeanRV64D.instruction` via Sail's `execute`. Exhaustiveness is enforced by Lean's pattern match over every constructor of `instruction`.
   - **Zero compression assumptions**: CHERI Concentrate bounds-narrowing monotonicity is proved directly in `CheriProofs/Core/Compression.lean` under `StateCanonical`.

---

## Building and Running Regression Tests

Prerequisites:

1. Build the Sail-generated `Lean_RV64D` model in `../build/model/Lean_RV64D` (and any companion model directories for the satellite packages).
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
