# CHERI-Alliance Sail RISC-V Security Proofs (Lean 4)

This standalone Lean 4 project formalizes the core architectural security properties
of the **CHERI-Alliance Sail RISC-V (RV64D)** model (`Lean_RV64D`), reproducing and
extending the headline theorems from the landmark CHERI formal verification publications:

- **CHERI-MIPS (IEEE S&P 2020)** — Nienhuis et al., _"Rigorous Engineering for Hardware Security: Formal Modelling and Proof in the CHERI Design and Implementation Process"_
- **Arm Morello (ESOP 2022)** — Bauereiss et al., _"Verified Security for the Morello Capability-Enhanced Prototype Arm Architecture"_ (`CTSRD-CHERI/sail-morello-proofs`)

Every theorem is proved **directly against the Sail-generated Lean 4 model** (`Lean_RV64D`,
generated from the CHERI-Alliance Sail sources with zero hand-translated models, zero
`sorry`s, and zero custom axioms in `CheriProofs/` or `tests/Test*.lean`).

---

## Verified Security Properties (One File per Property Family)

Each distinct security property lives in its own proof file under `CheriProofs/`,
paired with a dedicated CamelCase bug-injection regression suite under `tests/`:

| #   | Property                                            | Proof Module(s)                          | Main Theorem(s)                                                                                                  | Regression Test Suite                                                                |
| --- | --------------------------------------------------- | ---------------------------------------- | ---------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------ |
| 1   | **Closed-Loop No Tagged Malformed / Reserved Bits** | `CheriProofs/NoMalformedTag.lean`        | `cheri_no_tagged_malformed_or_reserved_without_mem_fault`, `cheri_malformed_or_reserved_tag_implies_mem_fault`, `execute_all_well_formed` | `tests/TestNoMalformedTag.lean`, `tests/negative/TestNoMalformedTagBugRejected.lean` |
| 2   | **Full-ISA Capability Monotonicity & CSR Isolation** | `CheriProofs/CapMonotonicity.lean`       | `execute_all_monotonicity`, `execute_all_user_step_monotonicity`, `execute_all_trace_monotonicity` (all 386 opcodes in `execute`, zero compression assumptions) | `tests/TestCapMonotonicity.lean`, `tests/negative/TestCapMonotonicityBugRejected.lean` |
| 3   | **JALR Sentry Invocation Discipline**               | `CheriProofs/SentryDiscipline.lean`      | `cheri_jalr_sentry_discipline` (`UnprivInvOrSentry`, no `hsentry` assumption), `execute_JALR_capmode_nonzero_imm_unpriv` | `tests/TestSentryDiscipline.lean`, `tests/negative/TestJalrBugRejected.lean`         |
| 4   | **Memory Access Authorization, CBO, & Fetch Bounds** | `CheriProofs/MemorySafety.lean`, `CheriProofs/MemAndFetchSafety.lean`, `CheriProofs/IntegrityAndMemChecks.lean` | `cheri_mem_access_authorised`, `ext_data_get_addr_valid_spec`, `fetch_rvc_or_base_requires_pcc_bounds`           | `tests/TestMemAndFetchSafety.lean`                                                   |
| 5   | **`PCC.ASR` Enforcement & Trap / xRET Safety**      | `CheriProofs/AsrEnforcement.lean`, `CheriProofs/CsrAndTraps.lean`, `CheriProofs/TrapAndXret.lean` | `check_CSR_ASR_iff`, `execute_CSRReg_without_asr_illegal`, `execute_MRET_without_asr_illegal`, `execute_SRET_without_asr_illegal`, `execute_CBO_INVAL_without_asr_illegal`, `prepare_trap_vector_wf`, `prepare_xret_target_wf` | `tests/TestAsrAndCsrIsolation.lean`, `tests/negative/TestAsrBugRejected.lean`        |
| 6   | **Capability Load/Store (`C`/`LG`/`LM`/`SL`) & CHERI PTEs (`Svade` + `Svadu`)** | `CheriProofs/LoadStoreAndPte.lean`, `CheriProofs/VmemAndPte.lean` | `execute_LoadCapImm_no_C_no_tag`/`_no_LG`/`_no_LM`, `execute_StoreCapImm_no_C_no_tag`, `pte_permission_ok_YRGE0_spec`/`_YRGE1_spec`, `update_pte_svade_spec`, `update_pte_svadu_spec`, `translate_TLB_hit_svade_*`, `translate_TLB_hit_svadu_yd0_updates_pte_and_tlb` | `tests/TestLoadStoreAndPte.lean`                                                     |
| 7   | **RVY Gating, Exact Specs (`YAMASK`), & Compression** | `CheriProofs/RvyGatingAndExactSpecs.lean`, `CheriProofs/Compression.lean` | `currentlyEnabled_Y_spec`, `cheri_registers_enabled_spec`, `legalize_menvcfg_Y_bit`, `legalize_senvcfg_Y_bit`, `setCapBounds_contains_requested_range`, `setCapBounds_exact_iff_bounds_eq`, `execute_YAMASK_spec` | `tests/TestCompression.lean`                                                         |
| 8   | **Exact `YBLD` Specification & Edge Cases**         | `CheriProofs/YbldSpec.lean`              | `execute_YBLD_spec`, `execute_YBLD_tag_iff`, `execute_YBLD_subset_preserves_metadata`, `execute_YBLD_clears_tag_when_auth_sealed`, `execute_YBLD_clears_tag_when_auth_untagged`, `execute_YBLD_clears_tag_when_not_subset` | `tests/TestYbldSpec.lean`                                                            |
| 9   | **Full `fetch` → `decode` → `execute` (`try_step`) & Decode Gating** | `CheriProofs/StepAndDecode.lean` | `ext_decode_int_ptr_mode`, `ext_decode_cap_ptr_mode`, `execute_NOT_CAPMODE_unreachable`, `run_hart_active_full_wf`, `try_step_full_wf`, `try_step_trace_full_wf`, `run_hart_active_unpriv_monotonicity` | `tests/TestStepAndDecode.lean`                                                       |
| 10  | **Full-ISA Local-Capability (`G`/`SL`) Trace Non-Leakage** | `CheriProofs/LocalCapNonLeakage.lean` | `execute_all_preserves_ramGlobalOn`, `execute_all_local_cap_non_leakage`, `execInstrTrace_local_cap_non_leakage`, `execInstrTrace_no_SL_ram_global` (all 386 opcodes) | `tests/TestLocalCapNonLeakage.lean`                                                  |
| 11  | **Full-ISA Sandboxing / Compartmentalization (Zero `hsentry`)** | `CheriProofs/Sandboxing.lean` | `execute_all_no_hsentry`, `sandbox_isolation_trace`, `sandbox_isolation_local_non_leakage`, minimal `SentryCalleeContract` & `TrapHandlerContract` | `tests/TestSandboxing.lean`                                                          |
| 12  | **RV32 64-Bit Capability Codec & Compression**      | `../lean_proofs_rv32/CheriProofsRV32/`   | `legalizePermsAndMode_32_encodable`/`_idempotent`/`_monotonic`, `ap_p_encdec_32_roundtrip`, `metadata_decode_canonical32`, `metadata_roundtrip_rv32`, `setCapBounds_rv32_preserves_fields` | `../lean_proofs_rv32/tests/TestRV32.lean`                                            |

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
   or malformed bounds — unless there was a fault in the memory/platform hardware
   (`¬ (TagRamContract ∧ PlatformExterns)`). `tests/TestNoMalformedTag.lean` includes a tightness
   witness (`corrupted_ram_slot_exposes_reserved_bits_tag`) confirming that a corrupted tag bit on
   non-zero `reserved_0` bytes in RAM genuinely surfaces through `read_ram` → `bitsToCap`.

2. **Full-ISA Closed-Loop Capability Monotonicity & Privileged CSR Isolation (`CapMonotonicity.lean`)**:
   Quantifying directly over Sail's top-level `execute (instr : instruction)` (covering **all 386
   constructors** of `LeanRV64D.instruction` with zero hand-maintained opcode exclusion list):
   given any initial downward-closed authority set `Auth` whose tagged capabilities do not grant
   `ASR` (`AuthHasNoASR Auth`), starting from any canonical state whose 35 U-mode-readable
   capability registers (`x1`–`x31`, `PCC` unsealed, `nextPCC`, `ddc`, `utidc`) and all tagged
   16-byte RAM slots are bounded by `Auth`, no single step (`execute_all_monotonicity`,
   `execute_all_user_step_monotonicity`) or finite fetch-guarded trace (`execute_all_trace_monotonicity`)
   of **any** RV64GCBVK + CHERI instruction can forge a tag, widen `[base, top]` bounds, gain
   permissions, mutate a sealed capability's address/permissions/bounds, break `StateCanonical`,
   or modify any of the 8 M/S-mode privileged capability CSRs (`PrivCsrsEq s0`) — in registers OR in RAM.
   In U-mode (`execute_all_user_step_monotonicity`), `check_CSR_priv` blocks reads of `mtidc`/`stidc`
   with zero assumption on their contents.
   All 335 non-capability instructions are proved automatically via `NonCapEffect` + `NonCapAuto`,
   and CHERI Concentrate floating-point bounds compression monotonicity (`setCapBounds_monotonic_canonical`)
   is **proved directly in Lean** (`CheriProofs/Compression.lean`) with zero compression assumptions.

3. **JALR Sentry Invocation Discipline (`SentryDiscipline.lean`)**:
   With no `hsentry` assumption on `Auth`, `cheri_jalr_sentry_discipline` proves `JALR_capmode`
   keeps every GPR and `ddc` inside `Auth` and can only install an unsealed sentry into `nextPCC`
   when `imm = 0`, `rs1.address[0] = 0`, and `nextPCC.address` equals the sentry's exact unchanged address.

4. **Memory Access Authorization, CBO, Fetch, & RAM Tag Semantics (`MemorySafety.lean`, `MemAndFetchSafety.lean`, `IntegrityAndMemChecks.lean`, `MemorySubsystem.lean`)**:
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

5. **`PCC.ASR` Enforcement & Trap / xRET Safety (`AsrEnforcement.lean`, `CsrAndTraps.lean`, `TrapAndXret.lean`)**:
   - `check_CSR_ASR_iff` verifies all 4 CSR classes (`utidc`/`stidc`/`mtidc` writes vs reads,
     non-User CSRs, and other User CSRs); `execute_CSRReg_without_asr_illegal`,
     `execute_CSRImm_without_asr_illegal`, `execute_MRET_without_asr_illegal`,
     `execute_SRET_without_asr_illegal`, and `execute_CBO_INVAL_without_asr_illegal` enforce
     `Illegal_Instruction` without state changes when `PCC.ASR = false`, while confirming
     per-spec ASR independence for `WFI` and `SFENCE.VMA`/`SINVAL.VMA`.
   - All 10 YLEN CSR writes (`write_ylen_csr`, `write_ylen_csr_with_xlen`), `set_mtvec*`/`set_stvec*`,
     `prepare_trap_vector`, `handle_trap_extension`, `handle_nmi_extension`, `prepare_xret_target`,
     and `tick_pc`/`force_pc` (`PcPccCoupled`) preserve well-formedness and authority bounds.

6. **Capability Load/Store Permissions (`C`, `LG`, `LM`, `SL`), CHERI PTEs, & `Vmem` (`LoadStoreAndPte.lean`, `VmemAndPte.lean`)**:
   - End-to-end proofs for `LY`, `LR.Y`, `AMOSWAP.Y`, `SY`, `SC.Y`, and compressed variants.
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

---

## Module Structure

### `CheriProofs` Library (22 Pure Proof Modules)

- **Layer 1 — Foundations & Pure Capability Algebra**:
  - `CheriProofs/Basic.lean`: `capWellFormed`, `CapCanonical`, `StateWellFormed`, `StateCanonical`,
    `CapRegsEq`, Hoare judgment hierarchy (`PureSail`, `StateEq`, `PreservesRegs`, `PreservesInv`, `Hoare`),
    and monadic stepping tactics (`sail_step`).
  - `CheriProofs/Authority.lean`: Authority preorder `capLeq`, `AuthoritySet` / `derivableFrom`,
    `PccNotSealed`, `StateBoundedBy`, `PrivCsrsEq` (8 M/S-mode CSRs), and `UnprivInv Auth s0`.
  - `CheriProofs/CapOps.lean`: Pure capability operation proofs (`PureSail`), exhaustive 9-bit RV64
    permission legalization/encoding, well-formedness, `CapCanonical` preservation, and `capLeq` monotonicity.
  - `CheriProofs/Compression.lean`: Direct Lean proof of CHERI Concentrate floating-point bounds
    compression monotonicity (`setCapBounds_monotonic_canonical`) and `bitsToCap ∘ capToBits` roundtrip.
  - `CheriProofs/StateTransitions.lean`: Universal `stateEq_currentlyEnabled`, `UnprivCapInv`,
    GPR/PC/PCC transitions, and `get_cheri_mode_cap_addr`.
- **Layer 2 — Memory Subsystem, Per-Instruction Lemmas, & Full-ISA Dispatch Engine**:
  - `CheriProofs/MemorySubsystem.lean`: Concrete byte RAM, tag metadata (`__ReadRAM_Meta`/`__WriteRAM_Meta`),
    PMP, PMA, MMIO, `pt_walk`/`read_pte`/`update_pte`/`write_pte`/`translateAddr`, and closed-loop
    `RamCapsPred` preservation across `read_ram`/`write_ram`/`mem_read_cap`/`mem_write_cap`.
  - `CheriProofs/MemorySafety.lean`: `CapMemAuthorised`, `cheri_mem_access_authorised`, `UnprivMemInv`,
    and unified `UnprivCapInv` proofs for all 9 capability memory instructions.
  - `CheriProofs/Monotonicity.lean`: Per-instruction well-formedness and monotonicity lemmas for all
    unprivileged CHERI instructions (discharging bounds narrowing via `Compression`).
  - `CheriProofs/NonCapEffect.lean`: Fast-path relational effect predicate (`NonCapRel` / `NonCapRelME`)
    with single-pass bridges to both `FullWellFormed` and `FullUnprivInv Auth s0`.
  - `CheriProofs/NonCapAuto.lean`: Syntax-directed, zero-backtracking, bottom-up memoized Lean 4
    metaprogram (`noncap_auto`, `derive_noncap`, `derive_noncap_execute`) with a fail-closed capability
    blacklist that automatically proves all 335 non-capability instructions.
  - `CheriProofs/AllInstructions.lean`: Shared `derive_noncap_execute` cache, `UnprivStepCtx`,
    O(1) `dispatch_execute_o1` dispatcher, and `execInstrStep` / `execInstrTrace`.
- **Layer 3 — Distinct Security Property Proof Files**:
  - `CheriProofs/NoMalformedTag.lean`: Full-ISA well-formedness (`execute_all_well_formed`) and
    closed-loop no-malformed/reserved-tag theorems over `CheriSystemOp`.
  - `CheriProofs/CapMonotonicity.lean`: Full-ISA 386-instruction capability monotonicity & privileged
    CSR isolation (`execute_all_monotonicity`, `execute_all_user_step_monotonicity`,
    `execute_all_trace_monotonicity`).
  - `CheriProofs/SentryDiscipline.lean`: Single-step `JALR_capmode` sentry invocation discipline
    (`cheri_jalr_sentry_discipline`, no `hsentry` assumption).
  - `CheriProofs/CsrAndTraps.lean`: `AllCapInv` proofs for all 10 YLEN CSRs, `mtvec`/`stvec`,
    `prepare_trap_vector`, `mepc`/`sepc`, `check_CSR_ASR`, and `is_CSR_defined`.
  - `CheriProofs/AsrEnforcement.lean`: `ASR` enforcement across CSRs, `MRET`/`SRET`, `CBO.INVAL`,
    and per-spec ASR independence of `WFI` and `SFENCE.VMA`/`SINVAL.VMA`.
  - `CheriProofs/TrapAndXret.lean`: `handle_trap_extension`, `handle_nmi_extension`,
    `prepare_xret_target`, `legalize_tvec_y` sealed-tag clearing, `PcPccCoupled`, and `AUIPC_capmode`.
  - `CheriProofs/IntegrityAndMemChecks.lean`: Input-agnostic `DestCapWF`, RV64 permission
    legalization (`SL → C ∧ W`), zero-length CBO rejection, `cbo.inval`/fetch checks, and
    `AMOSwapCap` trap-before-write ordering.
  - `CheriProofs/MemAndFetchSafety.lean`: Complete 6-arm `ext_data_get_addr` spec, instruction
    fetch bounds (`fetch_rvc_or_base_requires_pcc_bounds`), and `SC.Y` (`execute_StoreCondCap`) specs.
  - `CheriProofs/LoadStoreAndPte.lean`: `C`/`LG`/`LM`/`SL` load/store enforcement, CHERI PTE
    `YRGE = 0`/`1` specs, and the formal Svade `pte.YD = 0` + `pte.D = 0` bug witness.
  - `CheriProofs/VmemAndPte.lean`: Virtual-memory translation (`translate_TLB_hit`), VATP fault
    priorities, and `update_pte` bit-level specs for both Svade and Svadu.
  - `CheriProofs/RvyGatingAndExactSpecs.lean`: RVY extension gating, `misa`/`menvcfg`/`senvcfg`
    legalization, exact instruction semantics, and metadata encoding roundtrips.

### `Tests` Library (`tests/Test*.lean`) & Negative Rejection Tests (`tests/negative/`)

- `tests/TestCommon.lean`: Shared exploit fixtures and symbolic evaluation helpers.
- `tests/TestCapMonotonicity.lean`: Bug-injection counterexamples (`YADDRW`, `YSEALE` PR #58,
  `YMODEW` `30c6654`, `getCapPermsLegalized` PR #34, `legalizePermsAndMode_64` PR #43) and
  non-vacuity witnesses (`headline_theorems_non_vacuous`, `full_isa_monotonicity_non_vacuous`).
- `tests/TestNoMalformedTag.lean`: `YHIW` tag-forging bug injection, RAM corruption tightness
  witness (`corrupted_ram_slot_exposes_reserved_bits_tag`), and hardware-contract consistency
  witness (`tagRamContract_consistent`).
- `tests/TestSentryDiscipline.lean`: 3 `JALR_capmode` bug injections (missing `setCapAddrChecked`,
  missing odd-address check, missing `imm == 0` check).
- `tests/TestMemAndFetchSafety.lean`: Zero-length CBO bug (PR #51), missing tag check in
  `cap_mem_standard_errors`, and missing `canX` check in `cheri_fetch_addr_check`.
- `tests/TestAsrAndCsrIsolation.lean`: Missing `ASR` check on `utidc` writes in `check_CSR_ASR`,
  missing `ASR` check in `execute_MRET`, and the real `mtvec` range-check witness.
- `tests/TestLoadStoreAndPte.lean`: Missing `C`/`LG`/`LM` checks, `pte.Y = 0` clear bug,
  `AMOSWAP.Y` `else if` bug (PR #44), real Svade `YD = 0 + D = 0` bug witness, and Svadu
  missing `YD` update bug injection.
- `tests/negative/Test*BugRejected.lean`: Compile-failure regression tests verifying Lean
  immediately rejects proof attempts on buggy implementations (`TestJalrBugRejected`,
  `TestCapMonotonicityBugRejected`, `TestNoMalformedTagBugRejected`, `TestAsrBugRejected`).

---

## Explicit Assumptions & Scope

Following Morello (ESOP 2022), all hardware assumptions are stated explicitly as Lean `structure`
parameters rather than hidden axioms in `CheriProofs/`:

1. **Exact external hardware boundary (`MemorySubsystem.lean`)**:
   Sail's Lean backend leaves `SequentialState.tags : Unit` abstract and declares 6 uninterpreted
   external functions in `LeanRV64D/RiscvExtras.lean` reachable during ISA execution:
   - **`TagRamContract`**: 5-law fault-free contract for `read_tag_bool` / `write_tag_bool`.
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
2. **Model configuration & scope notes**:
   - **Both Svade (`dirty_update = false`) and Svadu (`dirty_update = true`)**: All security proofs
     never unfold `plat_enable_dirty_update`, proving BOTH the Svade (`PTW_PTE_Update`) and Svadu
     (`write_pte` → `write_ram ... false` clearing overlapping tags + `write_TLB`/`add_to_TLB`)
     branches simultaneously, and `VmemAndPte` proves exact PTE/`update_pte`/`translate_TLB_hit`
     specs for both modes.
   - **Sentry closure (`hsentry`)**: Trace monotonicity (`execute_all_trace_monotonicity`) takes
     `hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c)` because `JALR_capmode` is included;
     `SentryDiscipline.cheri_jalr_sentry_discipline` proves exact single-step sentry discipline
     with **no** `hsentry` assumption.
   - **Full-ISA instruction coverage (386 / 386 opcodes)**: `AllInstructions` / `NoMalformedTag` /
     `CapMonotonicity` quantify directly over `instr : LeanRV64D.instruction` via Sail's `execute`.
     Single-step `execute_all_monotonicity` takes `PccTagged s` (enforced by Sail's
     `ext_fetch_check_pc` before `execute` runs), and `execInstrStep` mirrors this fetch guard on
     `PCC.tag` so multi-step `execute_all_trace_monotonicity` closes with zero per-step assumptions.
   - **Zero compression assumptions**: CHERI Concentrate bounds-narrowing monotonicity is proved
     directly in `CheriProofs/Compression.lean` under `StateCanonical`.

---

## Building and Running Regression Tests

Prerequisites:

1. Build the Sail-generated `Lean_RV64D` model in `../build/model/Lean_RV64D`.
2. Build and run the full proof + bug-detection regression harness:

```bash
cd lean_proofs
./tests/test_bug_detection.sh
```

Or build the pure proof library or test suites individually with Lake:

```bash
cd lean_proofs
lake build CheriProofs
lake build Tests
```
