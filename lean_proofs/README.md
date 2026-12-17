# CHERI-Alliance Sail RISC-V Security Proofs (Lean 4)

This standalone Lean 4 project formalizes the core architectural security properties
of the **CHERI-Alliance Sail RISC-V (RV64D)** model (`Lean_RV64D`), reproducing and
extending the headline theorems from the landmark CHERI formal verification publications:

- **CHERI-MIPS (IEEE S&P 2020)** — Nienhuis et al., _"Rigorous Engineering for Hardware Security: Formal Modelling and Proof in the CHERI Design and Implementation Process"_
- **Arm Morello (ESOP 2022)** — Bauereiss et al., _"Verified Security for the Morello Capability-Enhanced Prototype Arm Architecture"_ (`CTSRD-CHERI/sail-morello-proofs`)

Every theorem is proved **directly against the Sail-generated Lean 4 model** (`Lean_RV64D`,
generated from the CHERI-Alliance Sail sources with zero hand-translated models, zero
`sorry`s, and zero custom axioms).

---

## Verified Security Properties

| #   | Property                                           | Published Reference                                    | Main Theorem(s)                                                                                           |
| --- | -------------------------------------------------- | ------------------------------------------------------ | --------------------------------------------------------------------------------------------------------- |
| 1   | **Closed-Loop No Tagged Malformed / Reserved Bits** | CHERI-MIPS / Morello invariant + RAM tag closure       | `cheri_no_tagged_malformed_or_reserved_without_mem_fault`, `cheri_malformed_or_reserved_tag_implies_mem_fault` |
| 2   | **Memory Access Authorization & Fetch / CBO**      | CHERI-MIPS Property 1 / Morello `CHERI_Mem_Properties` | `cap_mem_access_authorised_spec`, `ext_data_get_addr_valid_spec`, `fetch_base_requires_both_parcels_in_bounds` |
| 3   | **Reachable Capability Monotonicity**              | CHERI-MIPS Property 2 / Morello `CHERI_Monotonicity`   | `cheri_unpriv_trace_monotonicity` (with `Compression.setCapBounds_monotonic_canonical` — zero compression assumptions!) |
| 4   | **System Register Isolation & ASR Enforcement**    | CHERI-MIPS Property 3                                  | `cheri_unpriv_trace_monotonicity` (`PrivCsrsEq s0`), `check_CSR_ASR_*`, `csrrw_csr_requires_asr`          |
| 5   | **Sentry Invocation Discipline**                   | CHERI-MIPS / Morello sentry transitions                | `cheri_jalr_sentry_discipline` (`UnprivInvOrSentry`)                                                      |
| 6   | **CSR, `mtvec`/`stvec`, Trap, NMI, & xRET Safety** | CHERI-RISC-V privileged CSRs & traps                   | `write_ylen_csr_*`, `prepare_trap_vector_*`, `handle_trap_extension_*`, `handle_nmi_extension_*`, `prepare_xret_target_*` |
| 7   | **C/LG/LM/SL, CHERI PTE `Y` Bits, & `Vmem`**       | CHERI-RISC-V load/store permissions & `Svyrg` PTEs     | `execute_*_no_C_no_tag`, `execute_*_no_LG`, `execute_*_no_LM`, `pte_*_YRGE*_spec`, `translate_TLB_hit_*`  |
| 8   | **RVY Gating, Exact Specs, & Encoding Roundtrips** | RVY64D ISA specification                               | `y_extension_disabled_gating`, `legalize_menvcfg_Y_bit_*`, `extract_meta_roundtrip`, `bitsToCap_roundtrip` |

### What Each Property Means in Plain English

1. **Closed-Loop Absence of Tagged Malformed or Reserved-Bit Capabilities (`NoMalformedTag`)**:
   Starting from any well-formed state (`FullWellFormed := StateWellFormed ∧ RamCapsWellFormed`),
   across any finite trace of all 45 unprivileged CHERI instructions (including all 9 capability
   memory instructions), `AUIPC_capmode`, `wX_bits`, `force_pc`, all 10 YLEN CSR writes, trap/NMI/xRET
   transitions, arbitrary non-capability RAM data writes (`write_ram ... false`, which clear every
   overlapping 16-byte tag slot), and well-formed capability RAM writes (`write_ram ... true`):
   no tagged capability in **any** of the 43 architectural capability registers **or any** 16-byte
   aligned RAM slot can ever have non-zero `reserved_0`, non-zero `reserved_1`, malformed permissions,
   or malformed bounds — unless there was a fault in the memory subsystem
   (`¬ (TagRamContract ∧ MemSubsysFullWF)`). The regression suite includes a tightness witness
   (`corrupted_ram_slot_exposes_reserved_bits_tag`) confirming that a corrupted tag bit on non-zero
   `reserved_0` bytes in RAM does indeed surface through `read_ram` → `bitsToCap`.

2. **Memory Access Authorization, CBO, Fetch, & RAM Tag Clearing (`MemorySafety`, `IntegrityAndMemChecks`, `MemAndFetchSafety`)**:
   - Before any capability load, store, or AMO translates an address or touches memory,
     `cap_mem_access_authorised` guarantees the authorizing capability is tagged, non-malformed,
     unsealed, permitted (`R`, `W`, or both), and in-bounds over `[vaddr, vaddr + cap_size)`.
   - `ext_data_get_addr_valid_spec` gives a complete specification across all 6 valid data/cache
     `AccessType`s (including zero-length CBO rejection, `anyByteInCapBounds` for `CBO.CLEAN`/`FLUSH`,
     and full `inCapBounds` for `CBO.INVAL`/`ZERO`).
   - `fetch_rvc_requires_pcc_bounds` and `fetch_base_requires_both_parcels_in_bounds` verify
     instruction fetch bounds on both 16-bit parcels against `PCC`.
   - `ReadRAM_Meta_true_iff`, `WriteRAM_Meta_tag_true_aligned_eval`, and `WriteRAM_Meta_tag_false_eval`
     verify exact 16-byte alignment, taggability checks, and tag-clearing semantics.

3. **Reachable Capability Monotonicity (`Monotonicity`, `Compression`, `MainTheorems`)**:
   Given any initial downward-closed authority set `Auth` whose tagged capabilities are
   129-bit hardware-representable (`CapCanonical`), no sequence of unprivileged CHERI instructions
   can forge a tag, widen `[base, top]` bounds, gain permissions, or mutate a sealed capability.
   CHERI Concentrate floating-point bounds compression monotonicity (`setCapBounds_monotonic_canonical`)
   is **proved directly in Lean** (`CheriProofs/Compression.lean`) with zero compression assumptions.

4. **System Register Isolation & `ASR` Enforcement (`MainTheorems`, `AsrEnforcement`)**:
   Every unprivileged CHERI instruction and trace leaves all 9 privileged capability CSRs
   strictly unchanged (`PrivCsrsEq s0`). `AsrEnforcement` verifies `check_CSR_ASR`,
   privileged/debug CSR gating, `MRET`/`SRET`/`WFI`/`SFENCE.VMA`/`HFENCE`/`SINVAL` ASR checks,
   and `xtidc` read/write ASR rules.

5. **Sentry Invocation Discipline (`Monotonicity`, `MainTheorems`)**:
   With no `hsentry` assumption on `Auth`, `JALR_capmode` keeps every GPR and `ddc` inside `Auth`
   and can only install an unsealed sentry into `nextPCC` when `imm = 0`, `address[0] = 0`, and
   `nextPCC.address` equals the sentry's exact unchanged address.

6. **CSR, `mtvec`/`stvec`, Trap, NMI, & xRET Safety (`CsrAndTraps`, `TrapAndXret`)**:
   All 10 YLEN CSR writes (`write_ylen_csr`, `write_ylen_csr_with_xlen`), `set_mtvec*`/`set_stvec*`,
   `prepare_trap_vector`, `handle_trap_extension`, `handle_nmi_extension`, `prepare_xret_target`
   (which unseals `mepc_y`/`sepc_y` into `nextPCC`), and `tick_pc`/`force_pc` (`PCC.address = PC`
   coupling) preserve well-formedness and authority bounds.

7. **Capability Load/Store Permissions (`C`, `LG`, `LM`, `SL`), CHERI PTEs, & `Vmem` (`LoadStoreAndPte`, `VmemAndPte`)**:
   End-to-end proofs for `LY`, `LR.Y`, `AMOSWAP.Y`, `SY`, `SC.Y`, and compressed variants, plus
   complete `YRGE = 0` / `YRGE = 1` PTE permission/update/exception specs, `translate_TLB_hit`
   64-bit translation proofs, and a formal witness (`bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st`)
   of a genuine Svade `pte.YD = 0` + `pte.D = 0` fault-priority bug in `model/cheri/cheri_vmem_pte_ext.sail`.

8. **RVY Extension Gating & Exact Instruction/Metadata Specs (`RvyGatingAndExactSpecs`)**:
   Verifies `misa.Y` / `menvcfg.Y` / `senvcfg.Y` legalization and gating, exact semantics of
   capability inspection/manipulation instructions (`YTYPER`, `YTOPR`, `YTAGR`, `YSS`, `YPERMR`,
   `YMODER`, `YLENR`, `YHIR`, `YEQ`, `YBASER`, `YAMASK`, `YHIW`, `YBLD`, `YUNSEALS`), and
   `capToMetadataBits` / `bitsToCap` roundtrips.

---

## Module Structure

The proofs are organized in layered, self-contained modules:

- **`CheriProofs/Basic.lean`**: Core definitions (`capWellFormed`, `capWellFormed_iff`,
  `StateWellFormed`), Hoare-triple combinators (`PreservesInv`, `PreservesWF`, `PreservesRegs`,
  `StateEq`, `PureSail`, `Hoare`), and monadic stepping tactics (`sail_step`).
- **`CheriProofs/Authority.lean`**: Capability authority preorder (`capLeq`), downward-closed
  `AuthoritySet` / `derivableFrom`, `StateBoundedBy`, `PrivCsrsEq`, and `UnprivInv Auth s0`.
- **`CheriProofs/CapOps.lean`**: Pure capability operation lemmas — exhaustive RV64 permission
  legalization/encoding, bounds/permission query state-independence, and well-formedness +
  monotonicity of all capability modifiers.
- **`CheriProofs/Compression.lean`**: Direct Lean proof of CHERI Concentrate floating-point
  bounds compression monotonicity (`setCapBounds_monotonic_canonical` for all 129-bit
  hardware-representable `CapCanonical` capabilities).
- **`CheriProofs/StateTransitions.lean`**: Universal `stateEq_currentlyEnabled` across all
  extensions, `UnprivCapInv` abstraction, GPR/PC/PCC transitions, and `get_cheri_mode_cap_addr`.
- **`CheriProofs/MemorySafety.lean`**: `CapMemAuthorised`, `UnprivMemInv`, closed-loop store
  lemmas, and unified `UnprivCapInv` proofs for all 9 capability memory instructions.
- **`CheriProofs/Monotonicity.lean`**: Per-instruction well-formedness, monotonicity (discharging
  bounds narrowing via `Compression`), sentry invocation discipline (`UnprivInvOrSentry`), and
  CSR isolation across all unprivileged CHERI instructions.
- **`CheriProofs/MainTheorems.lean`**: Top-level single-step and trace theorems combining
  well-formedness, memory access authorization, authority monotonicity, CSR isolation, and
  sentry discipline.
- **`CheriProofs/CsrAndTraps.lean`**: `AllCapInv` proofs for all 10 YLEN CSRs, `mtvec`/`stvec`,
  `prepare_trap_vector`, `mepc`/`sepc`, `check_CSR_ASR`, and `is_CSR_defined`.
- **`CheriProofs/TrapAndXret.lean`**: `handle_trap_extension`, `handle_nmi_extension`,
  `prepare_xret_target`, `legalize_tvec_y` sealed-tag clearing, `PcPccCoupled`, and
  `execute_AUIPC_capmode_bounded`.
- **`CheriProofs/AsrEnforcement.lean`**: Comprehensive `ASR` enforcement proofs across CSR
  accesses and privileged system instructions.
- **`CheriProofs/IntegrityAndMemChecks.lean`**: Input-agnostic `DestCapWF`, RV64 permission
  legalization (`SL → C ∧ W`), zero-length CBO rejection, `cbo.inval`/fetch checks, and
  `AMOSwapCap` trap-before-write ordering.
- **`CheriProofs/MemAndFetchSafety.lean`**: Complete 6-arm `ext_data_get_addr` spec, instruction
  fetch bounds, `SC.Y` (`execute_StoreCondCap`) specs, and `__ReadRAM_Meta`/`__WriteRAM_Meta`
  alignment and tag-clearing proofs.
- **`CheriProofs/LoadStoreAndPte.lean`**: `C`/`LG`/`LM`/`SL` load/store enforcement, CHERI PTE
  `YRGE = 0`/`1` specs, and the formal Svade `pte.YD = 0` + `pte.D = 0` bug witness.
- **`CheriProofs/VmemAndPte.lean`**: Virtual-memory translation (`translate_TLB_hit`,
  `translateAddr` error paths) and PTE bit-level specifications.
- **`CheriProofs/RvyGatingAndExactSpecs.lean`**: RVY extension gating, `menvcfg`/`senvcfg`
  legalization, exact instruction semantics, and metadata encoding roundtrips.
- **`CheriProofs/NoMalformedTag.lean`**: Closed-loop concrete byte-RAM (`readBytes`/`writeBytes`)
  + fault-free tag-RAM (`TagRamContract`) proof of `FullWellFormed := StateWellFormed ∧ RamCapsWellFormed`
  across all registers, RAM slots, unprivileged/memory/CSR/trap ops, and arbitrary RAM writes,
  proving `cheri_no_tagged_malformed_or_reserved_without_mem_fault` and its contrapositive
  `cheri_malformed_or_reserved_tag_implies_mem_fault`.
- **`CheriProofs/RegressionTests.lean`**: Bug-injection and tightness regression suite proving the
  formal negation (`¬ ...`) of our security theorems on 17 realistic / historical buggy variants
  plus the RAM corruption tightness witness (`corrupted_ram_slot_exposes_reserved_bits_tag`).

---

## Explicit Assumptions & Scope

Following Morello (ESOP 2022), all assumptions are stated explicitly as Lean `structure`
parameters rather than hidden `axiom`s:

1. **Closed-loop well-formedness (`NoMalformedTag.lean`)**:
   - **`TagRamContract`**: Minimal 5-property fault-free contract for the abstract tag-RAM
     primitives (`read_tag_bool` / `write_tag_bool` in `RiscvExtras.lean`), paired with
     **concrete** byte RAM (`PreSail.readBytes` / `PreSail.writeBytes`).
   - **`MemSubsysFullWF`**: Non-RAM external/platform hooks (`translateAddr`, `mmio_read`,
     `mmio_write`, `pmpCheck`, `within_clint`, `load_reservation`, `cancel_reservation`)
     preserve `FullWellFormed`. Both `read_ram`/`mem_read_cap` and `write_ram`/`mem_write_cap`
     are **proved** (not assumed).
2. **Authority monotonicity (`MainTheorems.lean`)**:
   - **`PlatformExternsPreserveRegs`**: External platform hooks do not mutate CPU registers.
   - **`MemoryAuthorityBounded Auth`**: Memory reads return capabilities within `Auth`
     (inductively justified by `stored_cap_bounded_by_auth`).
   - **Zero compression assumptions**: `CheriCompressionProps` has been completely discharged
     via `CheriProofs.Compression.setCapBounds_monotonic_canonical` (requiring only that
     tagged capabilities in `Auth` are 129-bit `CapCanonical`).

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
