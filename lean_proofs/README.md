# CHERI-Alliance Sail RISC-V Security Proofs (Lean 4)

This standalone Lean 4 project formalizes the core architectural security properties
of the **CHERI-Alliance Sail RISC-V (RV64D)** model (`Lean_RV64D`), reproducing the
headline theorems from the landmark CHERI formal verification publications:

- **CHERI-MIPS (IEEE S&P 2020)** — Nienhuis et al., _"Rigorous Engineering for Hardware Security: Formal Modelling and Proof in the CHERI Design and Implementation Process"_
- **Arm Morello (ESOP 2022)** — Bauereiss et al., _"Verified Security for the Morello Capability-Enhanced Prototype Arm Architecture"_ (`CTSRD-CHERI/sail-morello-proofs`)

Every theorem is proved **directly against the Sail-generated Lean 4 model** (`Lean_RV64D`,
generated from the CHERI-Alliance Sail sources with zero hand-translated models and zero
`sorry`s).

---

## The Four Verified Security Properties

| #   | Property                              | Published Reference                                    | Main Theorem(s)                                                  |
| --- | ------------------------------------- | ------------------------------------------------------ | ---------------------------------------------------------------- |
| 1   | **Capability Well-Formedness**        | CHERI-MIPS / Morello invariant                         | `cheri_trace_well_formed` (`StateWellFormed`)                    |
| 2   | **Memory Access Authorization**       | CHERI-MIPS Property 1 / Morello `CHERI_Mem_Properties` | `cap_mem_access_authorised_spec`, `cap_mem_standard_errors_spec` |
| 3   | **Reachable Capability Monotonicity** | CHERI-MIPS Property 2 / Morello `CHERI_Monotonicity`   | `cheri_unpriv_trace_monotonicity` (`StateBoundedBy Auth`)        |
| 4   | **System Register Isolation**         | CHERI-MIPS Property 3                                  | `cheri_unpriv_trace_monotonicity` (`PrivCsrsEq s0`)              |
| 5   | **Sentry Invocation Discipline**      | CHERI-MIPS / Morello sentry transitions                | `cheri_jalr_sentry_discipline` (`UnprivInvOrSentry`)             |

### What Each Property Means in Plain English

1. **Capability Well-Formedness (`StateWellFormed`)**:
   No tagged capability in any general-purpose register (`x1`–`x31`), `PCC`, `nextPCC`,
   `ddc`, or capability CSR can ever have malformed bounds, malformed permission bits,
   or non-zero reserved bits — unless there was a fault in the memory subsystem.

2. **Memory Access Authorization (`CapMemAuthorised`)**:
   Before any capability memory instruction (`LoadCapImm`, `LoadResCap`, `StoreCapImm`,
   `StoreCondCap`, `AMOSwapCap`, `C_LYSP`, `C_LY`, `C_SYSP`, `C_SY`) translates an
   address or touches memory, `cap_mem_access_authorised` guarantees that the
   authorizing capability is:

   - tagged (`tag = true`),
   - well-formed (`capIsMalformed = false`),
   - unsealed (`capIsSealed = false`),
   - permitted for the access (`R` for loads, `W` for stores, both for atomics), and
   - in-bounds (`base ≤ vaddr` and `vaddr + cap_size ≤ top`).

3. **Reachable Capability Monotonicity (`StateBoundedBy Auth`)**:
   Given any initial downward-closed authority set `Auth` (for example, `derivableFrom S`
   for the capabilities initially reachable to an unprivileged compartment), no sequence
   of unprivileged CHERI instructions can ever:

   - forge a capability tag,
   - widen `[base, top]` bounds,
   - gain architectural, global (`G`), or software-defined permissions, or
   - mutate a sealed capability's address or sealing status.

4. **System Register Isolation (`PrivCsrsEq s0`)**:
   Every unprivileged CHERI instruction and finite trace leaves all 9 privileged
   capability CSRs (`mtvec_y`, `stvec_y`, `mepc_y`, `sepc_y`, `mscratch_y`,
   `sscratch_y`, `mtidc`, `stidc`, `utidc`) strictly unchanged.

5. **Sentry Invocation Discipline (`UnprivInvOrSentry`)**:
   With **no** `hsentry` assumption on `Auth`, `JALR_capmode` keeps every GPR and `ddc`
   inside `Auth` and can only install an unsealed sentry into `nextPCC` when `imm = 0`,
   the sentry's address is even (`address[0] = 0`), and `nextPCC.address` equals the
   sentry's exact unchanged address.

---

## Module Structure

The proofs are organized in clean, novice-friendly layers:

- **`CheriProofs/Basic.lean`**: Core definitions (`capWellFormed`, `StateWellFormed`),
  generic Hoare-style invariant preservation (`PreservesInv`, `PreservesWF`, `PreservesRegs`),
  and monad combinators for `SailM`.
- **`CheriProofs/Authority.lean`**: The capability authority partial preorder (`capLeq`),
  downward-closed `AuthoritySet` / `derivableFrom`, `StateBoundedBy`, `PrivCsrsEq`, and
  the combined unprivileged invariant `UnprivInv Auth s0`.
- **`CheriProofs/CapOps.lean`**: Pure capability operation lemmas — exhaustive finite
  verification of RV64 permission legalization and encoding (`decide` / `bv_decide`),
  state-independence of bounds/permission queries, and well-formedness + monotonicity
  of every capability modifier (`setCapPermsAndMode`, `setArchPerms`, `setCapMode`,
  `setCapAddrChecked`, `incCapAddrChecked`, `capIsSubset`, load/store legalization,
  `convertInvalidAddrCap`, `setCapCSRAddr`).
- **`CheriProofs/StateTransitions.lean`**: Preservation of both `StateWellFormed` and
  `UnprivInv Auth s0` for GPR accessors (`rY`/`wY`/`rX`/`wX`), PC/PCC transitions
  (`set_next_pc`, `set_next_pcc`, `tick_pc`, `force_pc`), and `get_cheri_mode_cap_addr`.
- **`CheriProofs/MemorySafety.lean`**: Property 1 (`cap_mem_access_authorised_spec`),
  closed-loop store theorems (`stored_cap_well_formed`, `stored_cap_bounded_by_auth`),
  and proofs for all 9 capability memory instructions.
- **`CheriProofs/Monotonicity.lean`**: Per-instruction well-formedness, monotonicity,
  sentry invocation discipline (`UnprivInvOrSentry`), and CSR isolation proofs for all
  unprivileged CHERI instructions imported directly from `LeanRV64D.RiscvInstsEnd`.
- **`CheriProofs/MainTheorems.lean`**: Top-level single-step and multi-step trace
  theorems combining all properties.
- **`CheriProofs/RegressionTests.lean`**: Bug-injection regression suite proving the
  formal negation (`¬ ...`) of our security theorems on 5 realistic buggy instruction
  variants (3 `JALR_capmode` tag-escape bugs, `YADDRW` sealed mutation, and `YHIW`
  reserved-bit / malformed forgery).

---

## Explicit Assumptions & Scope vs. CHERI-MIPS / Morello

Following Morello (ESOP 2022), all assumptions are stated explicitly as Lean `structure`
parameters rather than hidden `axiom`s:

1. **`PlatformExternsPreserveRegs`**: External platform hooks (`load_reservation`,
   `cancel_reservation`, `plat_term_write`, `plat_term_read`, `get_16_random_bits`) do
   not mutate CPU registers.
2. **`MemorySubsystemNoFault`** / **`MemoryAuthorityBounded Auth`**: Page-table walks
   and memory accesses do not mutate CPU registers, and memory does not spontaneously
   corrupt capability tags/metadata (inductively justified by `stored_cap_well_formed`
   and `stored_cap_bounded_by_auth`).
3. **`CheriCompressionProps`**: Pure 64-bit CHERI Concentrate floating-point bounds
   compression monotonicity (`setCapBounds` on a sub-interval `[newBase, newBase + len]`
   never widens decoded `[base, top]`). Everything else — tags, reserved bits, RV64
   permission encoding/legalization, `packPerms`/`unpackPerms`, `capIsSubset`, sealing,
   address representability, and register/CSR/memory rules — is proved directly in Lean.

### Remaining Scope Differences vs. Full CHERI-MIPS / Arm Morello Proofs

- **Full-ISA step coverage**: CHERI-MIPS (S&P 2020) and Arm Morello (ESOP 2022) cover
  the entire top-level `step` function (instruction fetch, decode, all base integer/FP/CSR/
  system instructions, and exception entry/return). This suite currently covers the 45
  unprivileged CHERI operations (`CheriUnprivOp`), not yet base non-CHERI RV64D
  instructions, `ext_fetch_check_pc`, or `execute_CSR` / `ASR` gating.
- **Explicit byte+tag memory model**: CHERI-MIPS and Morello thread an explicit
  byte+tag memory state and inspect emitted `Read_mem`/`Write_mem` traces; here memory
  reads are axiomatized via `MemoryAuthorityBounded Auth` and writes are checked via
  `cap_mem_access_authorised_spec` + `stored_cap_well_formed` / `stored_cap_bounded_by_auth`.
- **Discharging `CheriCompressionProps`**: Morello verified bounds compression
  monotonicity via Sail's SMT backend; discharging `CheriCompressionProps` via SMT or
  `bv_decide` remains future work.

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
