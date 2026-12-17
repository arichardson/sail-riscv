# CHERI-Alliance Sail RISC-V Security Proofs (Lean 4)

This standalone Lean 4 project formalizes the core architectural security properties
of the **CHERI-Alliance Sail RISC-V (RV64D)** model (`Lean_RV64D`), reproducing and
extending the headline theorems from the landmark CHERI formal verification publications:

- **CHERI-MIPS (IEEE S&P 2020)** — Nienhuis et al., _"Rigorous Engineering for Hardware Security: Formal Modelling and Proof in the CHERI Design and Implementation Process"_
- **Arm Morello (ESOP 2022)** — Bauereiss et al., _"Verified Security for the Morello Capability-Enhanced Prototype Arm Architecture"_ (`CTSRD-CHERI/sail-morello-proofs`)

Every theorem is proved **directly against the Sail-generated Lean 4 model** (`Lean_RV64D`,
generated from the CHERI-Alliance Sail sources with zero hand-translated models, zero
`sorry`s, and zero custom axioms in `CheriProofs/`).

---

## Verified Security Properties

| #   | Property                                           | Published Reference                                    | Main Theorem(s)                                                                                                  |
| --- | -------------------------------------------------- | ------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------- |
| 1   | **Closed-Loop No Tagged Malformed / Reserved Bits** | CHERI-MIPS / Morello invariant + RAM tag closure       | `cheri_no_tagged_malformed_or_reserved_without_mem_fault`, `cheri_malformed_or_reserved_tag_implies_mem_fault`, `execute_all_well_formed` |
| 2   | **Memory Access Authorization & Fetch / CBO**      | CHERI-MIPS Property 1 / Morello `CHERI_Mem_Properties` | `cheri_mem_access_authorised`, `ext_data_get_addr_valid_spec`, `fetch_rvc_or_base_requires_pcc_bounds`           |
| 3   | **Full-ISA Closed-Loop Capability Monotonicity**   | CHERI-MIPS Property 2 / Morello `CHERI_Monotonicity`   | `execute_all_monotonicity`, `execute_all_user_step_monotonicity`, `execute_all_trace_monotonicity`, `cheri_unpriv_trace_monotonicity` (all 386 opcodes in `execute`, zero compression assumptions) |
| 4   | **System Register Isolation & ASR Enforcement**    | CHERI-MIPS Property 3                                  | `execute_all_trace_monotonicity` (`PrivCsrsEq s0`), `check_CSR_ASR_iff`, `execute_CSRReg_without_asr_illegal`, `execute_MRET_without_asr_illegal`, `execute_SRET_without_asr_illegal`, `execute_CBO_INVAL_without_asr_illegal` |
| 5   | **Sentry Invocation Discipline**                   | CHERI-MIPS / Morello sentry transitions                | `cheri_jalr_sentry_discipline` (`UnprivInvOrSentry`, no `hsentry` assumption)                                    |
| 6   | **CSR, `mtvec`/`stvec`, Trap, NMI, & xRET Safety** | CHERI-RISC-V privileged CSRs & traps                   | `write_ylen_csr_wf`/`_bounded`, `prepare_trap_vector_wf`/`_bounded`, `handle_trap_extension_*`, `handle_nmi_extension_*`, `prepare_xret_target_*` |
| 7   | **C/LG/LM/SL, CHERI PTE `Y` Bits, & `Vmem`**       | CHERI-RISC-V load/store permissions & `Svyrg` PTEs     | `execute_LoadCapImm_no_C_no_tag`/`_no_LG`/`_no_LM`, `execute_StoreCapImm_no_C_no_tag`, `pte_permission_ok_YRGE0_spec`/`_YRGE1_spec`, `translate_TLB_hit_svade_*` |
| 8   | **RVY Gating, Exact Specs, & Encoding Roundtrips** | RVY64D ISA specification                               | `currentlyEnabled_Y_spec`, `cheri_registers_enabled_spec`, `legalize_menvcfg_Y_bit`, `legalize_senvcfg_Y_bit`, `capToMetadataBits_bitsToCap_roundtrip` |

### What Each Property Means in Plain English

1. **Closed-Loop Absence of Tagged Malformed or Reserved-Bit Capabilities (`NoMalformedTag`, `AllInstructions`)**:
   Starting from any well-formed state (`FullWellFormed := StateWellFormed ∧ RamCapsWellFormed`),
   across any finite trace of `CheriSystemOp` — **any** instruction `instr : LeanRV64D.instruction`
   executed through Sail's top-level `execute` (all 386 RV64GCBVK + Zicond + Zicbo + Zicsr + Zfh + Zfa
   + Zb* + CHERI opcodes, including `MRET`/`SRET`/`CSR*`), all 46 unprivileged CHERI operations,
   arbitrary integer writes (`wX_bits`), `force_pc`, all 10 YLEN CSR writes, trap/NMI/xRET transitions,
   arbitrary non-capability RAM data writes (`write_ram ... false`, which clear every overlapping
   16-byte tag slot), and well-formed capability RAM writes (`write_ram ... true`):
   no tagged capability in **any** of the 43 architectural capability registers **or any** 16-byte
   aligned RAM slot can ever have non-zero `reserved_0`, non-zero `reserved_1`, malformed permissions,
   or malformed bounds — unless there was a fault in the memory/platform hardware
   (`¬ (TagRamContract ∧ PlatformExterns)`). The regression suite includes a tightness witness
   (`corrupted_ram_slot_exposes_reserved_bits_tag`) confirming that a corrupted tag bit on non-zero
   `reserved_0` bytes in RAM does indeed surface through `read_ram` → `bitsToCap`.

2. **Memory Access Authorization, CBO, Fetch, & RAM Tag Semantics (`MemorySafety`, `IntegrityAndMemChecks`, `MemAndFetchSafety`, `MemorySubsystem`)**:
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
     (in `MemorySubsystem.lean`) verify exact 16-byte alignment, taggability checks, and
     tag-clearing semantics.

3. **Full-ISA Closed-Loop Reachable Capability Monotonicity (`AllInstructions`, `NonCapEffect`, `NonCapAuto`, `Monotonicity`, `Compression`, `MemorySubsystem`, `MainTheorems`)**:
   Quantifying directly over Sail's top-level `execute (instr : instruction)` (covering **all 386
   constructors** of `LeanRV64D.instruction` with zero hand-maintained opcode exclusion list):
   given any initial downward-closed authority set `Auth` whose tagged capabilities do not grant
   `ASR` (`AuthHasNoASR Auth`), starting from any canonical state whose 35 U-mode-readable
   capability registers (`x1`–`x31`, `PCC` unsealed, `nextPCC`, `ddc`, `utidc`) and all tagged
   16-byte RAM slots are bounded by `Auth`, no single step (`execute_all_monotonicity`,
   `execute_all_user_step_monotonicity`) or finite fetch-guarded trace (`execute_all_trace_monotonicity`)
   of **any** RV64GCBVK + CHERI instruction can forge a tag, widen `[base, top]` bounds, gain
   permissions, mutate a sealed capability's address/permissions/bounds, or break `StateCanonical`
   — in registers OR in RAM.
   All 335 non-capability instructions (base RVI, M, A, F, D, C, B, V, K, Zicond, Zicbo, Zfh, Zfa,
   and read-only CHERI queries) are proved automatically in ~12 seconds via a fast-path relational
   effect predicate (`NonCapRel`) and a syntax-directed, zero-backtracking, memoized Lean 4
   metaprogram (`NonCapAuto`), while CHERI Concentrate floating-point bounds compression monotonicity
   (`setCapBounds_monotonic_canonical`) is **proved directly in Lean** (`CheriProofs/Compression.lean`)
   with zero compression assumptions.

4. **System Register Isolation & `ASR` Enforcement (`AllInstructions`, `MainTheorems`, `AsrEnforcement`)**:
   Every instruction in `execute` (without `PCC.ASR`, and with tagged `PCC` as enforced by fetch)
   leaves all 8 M/S-mode privileged capability CSRs (`mtvec_y`, `stvec_y`, `mepc_y`, `sepc_y`,
   `mscratch_y`, `sscratch_y`, `mtidc`, `stidc`) strictly unchanged (`PrivCsrsEq s0`; `utidc` is
   U-mode readable and bounded by `Auth.holds`). In U-mode (`execute_all_user_step_monotonicity`),
   `check_CSR_priv` blocks reads of `mtidc`/`stidc` with zero assumption on their contents.
   `AsrEnforcement` verifies `check_CSR_ASR_iff` across all 4 CSR classes, `execute_CSRReg_without_asr_illegal`,
   `execute_CSRImm_without_asr_illegal`, `execute_MRET_without_asr_illegal`, `execute_SRET_without_asr_illegal`,
   `execute_CBO_INVAL_without_asr_illegal`, and confirms per-spec ASR independence for `WFI` and
   `SFENCE.VMA`/`SINVAL.VMA`.

5. **Sentry Invocation Discipline (`Monotonicity`, `MainTheorems`)**:
   With no `hsentry` assumption on `Auth`, `cheri_jalr_sentry_discipline` proves `JALR_capmode`
   keeps every GPR and `ddc` inside `Auth` and can only install an unsealed sentry into `nextPCC`
   when `imm = 0`, `rs1.address[0] = 0`, and `nextPCC.address` equals the sentry's exact unchanged address.

6. **CSR, `mtvec`/`stvec`, Trap, NMI, & xRET Safety (`CsrAndTraps`, `TrapAndXret`)**:
   All 10 YLEN CSR writes (`write_ylen_csr`, `write_ylen_csr_with_xlen`), `set_mtvec*`/`set_stvec*`,
   `prepare_trap_vector`, `handle_trap_extension`, `handle_nmi_extension`, `prepare_xret_target`
   (which unseals `mepc_y`/`sepc_y` into `nextPCC` and clears bit 0 of the returned address), and
   `tick_pc`/`force_pc` (`PcPccCoupled` invariant) preserve well-formedness and authority bounds.

7. **Capability Load/Store Permissions (`C`, `LG`, `LM`, `SL`), CHERI PTEs, & `Vmem` (`LoadStoreAndPte`, `VmemAndPte`)**:
   End-to-end proofs for `LY`, `LR.Y`, `AMOSWAP.Y`, `SY`, `SC.Y`, and compressed variants, plus
   complete `YRGE = 0` / `YRGE = 1` PTE permission/update/exception specs, `translate_TLB_hit`
   64-bit translation proofs, and a formal witness (`bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st`)
   of a genuine Svade `pte.YD = 0` + `pte.D = 0` fault-priority bug in `model/cheri/cheri_vmem_pte_ext.sail`.

8. **RVY Extension Gating & Exact Instruction/Metadata Specs (`RvyGatingAndExactSpecs`)**:
   Verifies `misa.Y` / `menvcfg.Y` / `senvcfg.Y` legalization and gating (`currentlyEnabled_Y_spec`,
   `cheri_registers_enabled_spec`, `ext_allow_disable_Y_requires_all_six_root`, `legalize_misa_blocks_disable_Y`,
   `legalize_menvcfg_Y_bit`, `legalize_senvcfg_Y_bit`, `ext_xstatus_yrg_roundtrip`), permission
   legalization algebra, exact specs for `YHIW`/`YBLD`/`YUNSEALS`/`YSS`/`YMODEW`/`YPERMC`/`YBNDSW`/`YBNDSRW`,
   and lossless `capToMetadataBits` ∘ `bitsToCap` roundtrips.

---

## Module Structure (22 Modules in 4 Layers)

- **Layer 1 — Foundations & Pure Capability Algebra**:
  - `CheriProofs/Basic.lean`: `capWellFormed`, `CapCanonical`, `StateWellFormed`, `StateCanonical`,
    `CapRegsEq`, Hoare judgment hierarchy (`PureSail`, `StateEq`, `PreservesRegs`, `PreservesInv`, `Hoare`),
    and monadic stepping tactics (`sail_step`).
  - `CheriProofs/Authority.lean`: Authority preorder `capLeq` (including full sealed-sentry immutability),
    `AuthoritySet` / `derivableFrom`, `PccNotSealed`, `StateBoundedBy`, `PrivCsrsEq` (8 M/S-mode CSRs),
    and `UnprivInv Auth s0`.
  - `CheriProofs/CapOps.lean`: Pure capability operation proofs (`PureSail`), exhaustive 9-bit RV64
    permission legalization/encoding, well-formedness, `CapCanonical` preservation, and `capLeq` monotonicity.
  - `CheriProofs/Compression.lean`: Direct Lean proof of CHERI Concentrate floating-point bounds
    compression monotonicity (`setCapBounds_monotonic_canonical`) and `bitsToCap ∘ capToBits` roundtrip.
  - `CheriProofs/StateTransitions.lean`: Universal `stateEq_currentlyEnabled` across all extensions,
    `UnprivCapInv` abstraction, GPR/PC/PCC transitions, and `get_cheri_mode_cap_addr`.
- **Layer 2 — Memory Subsystem, Memory Safety, & Unprivileged Monotonicity**:
  - `CheriProofs/MemorySubsystem.lean`: Direct proofs against `LeanRV64D` for concrete byte RAM
    (`readBytes`/`writeBytes`), tag metadata (`__ReadRAM_Meta`/`__WriteRAM_Meta`), PMP, PMA, MMIO
    read/write, `pt_walk`/`read_pte`/`update_pte`/`translateAddr`, and closed-loop `RamCapsPred`
    preservation across `read_ram`/`write_ram`/`mem_read_cap`/`mem_write_cap`.
  - `CheriProofs/MemorySafety.lean`: `CapMemAuthorised`, `UnprivMemInv`, closed-loop store lemmas,
    and unified `UnprivCapInv` proofs for all 9 capability memory instructions.
  - `CheriProofs/Monotonicity.lean`: Per-instruction well-formedness, monotonicity (discharging bounds
    narrowing via `Compression`), sentry invocation discipline (`UnprivInvOrSentry`), and CSR isolation.
- **Layer 3 — Privileged Architecture, ISA Specs, & Virtual Memory**:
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
  - `CheriProofs/VmemAndPte.lean`: Virtual-memory translation (`translate_TLB_hit`,
    VATP fault priorities, and `update_pte` bit-level specs).
  - `CheriProofs/RvyGatingAndExactSpecs.lean`: RVY extension gating, `misa`/`menvcfg`/`senvcfg`
    legalization, exact instruction semantics, and metadata encoding roundtrips.
- **Layer 4 — Top-Level Theorems, Full-ISA Automation, & Adversarial Witnesses**:
  - `CheriProofs/MainTheorems.lean`: Top-level single-step and trace theorems (`FullWellFormed`,
    `CapMemAuthorised`, `FullUnprivInv Auth s0`, `UnprivInvOrSentry`).
  - `CheriProofs/NonCapEffect.lean`: Fast-path relational effect predicate (`NonCapRel` / `NonCapRelME`)
    with single-pass bridges to both `FullWellFormed` and `FullUnprivInv Auth s0`, O(1) monad/register/RAM/loop
    combinators, and assumption-free `MonadTail` for Sail partial fixpoints.
  - `CheriProofs/NonCapAuto.lean`: Syntax-directed, zero-backtracking, bottom-up memoized Lean 4
    metaprogram (`noncap_auto`, `derive_noncap`, `derive_noncap_execute`) with a fail-closed capability
    blacklist that automatically proves all 335 non-capability instructions in ~12 seconds.
  - `CheriProofs/AllInstructions.lean`: Exhaustive 386-instruction closed-loop proofs directly over
    Sail's `execute (instr : instruction)` (`execute_all_well_formed`, `execute_all_monotonicity`,
    `execute_all_user_step_monotonicity`, `execute_all_trace_well_formed`, `execute_all_trace_monotonicity`).
  - `CheriProofs/NoMalformedTag.lean`: Full-system `CheriSystemOp` trace theorem (including
    `CheriSystemOp.exec_instr` for all 386 opcodes) and contrapositive.
  - `CheriProofs/RegressionTests.lean`: 17 formal bug-injection counterexample proofs (`¬ ...`),
    RAM corruption tightness witness, hardware-contract consistency witness (`tagRamContract_consistent`),
    and non-vacuity witnesses (`headline_theorems_non_vacuous`, `full_isa_monotonicity_non_vacuous`).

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
   - `RegressionTests.tagRamContract_consistent` proves `TagRamContract` and `PlatformExterns` are
     jointly satisfiable by a concrete model on `State`, and `RegressionTests.headline_theorems_non_vacuous`
     / `full_isa_monotonicity_non_vacuous` exhibit concrete initial states and succeeding traces
     (including real RV64I `ADDI` and CHERI `YADDI` through `execute`) satisfying all headline preconditions.
2. **Model configuration & scope notes**:
   - **Both Svade (`dirty_update = false`) and Svadu (`dirty_update = true`)**: All security proofs
     (`preservesCapRegsAndRam_translateAddr`, `NonCapEffect`, `AllInstructions`, `NoMalformedTag`,
     `MemorySafety`, `MainTheorems`, `MemAndFetchSafety`) never unfold `plat_enable_dirty_update`,
     proving BOTH the Svade (`PTW_PTE_Update`) and Svadu (`write_pte` → `write_ram ... false`
     clearing overlapping tags + `write_TLB`/`add_to_TLB`) branches simultaneously. `VmemAndPte`
     additionally proves exact PTE/`update_pte`/`translate_TLB_hit` specs for both Svade
     (`update_pte_svade_spec`, `translate_TLB_hit_svade_*`) and Svadu (`update_pte_svadu_spec`,
     `translate_TLB_hit_svadu_yd0_updates_pte_and_tlb`), and the full suite compiles cleanly against
     both Svade and Svadu Sail-generated `Lean_RV64D` models.
   - **Sentry closure (`hsentry`)**: Trace monotonicity (`execute_all_trace_monotonicity`,
     `cheri_unpriv_trace_monotonicity`) takes `hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c)`
     because `JALR_capmode` is included; Theorem 5 (`cheri_jalr_sentry_discipline`) proves exact
     single-step sentry discipline with **no** `hsentry` assumption.
   - **Full-ISA instruction coverage (386 / 386 opcodes)**: `AllInstructions.lean` quantifies directly
     over `instr : LeanRV64D.instruction` via Sail's `execute` (335 non-capability RV64GCBVK + Zicond
     + Zicbo + Zfh + Zfa + Zb* + read-only CHERI instructions proved automatically by `NonCapAuto`,
     12 pure-return instructions, 34 capability-modifying unprivileged CHERI instructions, and 4
     privileged instructions `MRET`/`SRET`/`CSRReg`/`CSRImm`, plus 16-bit/32-bit fetch checks).
     Single-step `execute_all_monotonicity` takes `PccTagged s` (enforced by Sail's `ext_fetch_check_pc`
     before `execute` runs), and `execInstrStep` mirrors this fetch guard on `PCC.tag` so multi-step
     `execute_all_trace_monotonicity` closes with zero per-step assumptions. Adding any new
     capability-modifying instruction to the Sail model will fail compilation until explicitly proved.
   - **Zero compression assumptions**: CHERI Concentrate bounds-narrowing monotonicity is proved
     directly in `CheriProofs/Compression.lean` under `StateCanonical` (tracked automatically in
     `UnprivInv` / `FullUnprivInv`).

---

## Building and Running Regression Tests

Prerequisites:

1. Build the Sail-generated `Lean_RV64D` model in `../build/model/Lean_RV64D`.
2. Build and run the full proof + bug-detection regression harness:

```bash
cd lean_proofs
./tests/test_bug_detection.sh
```

Or build directly with Lake:

```bash
cd lean_proofs
lake build CheriProofs
```
