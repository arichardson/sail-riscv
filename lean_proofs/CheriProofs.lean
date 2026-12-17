-- Layer 1: Foundations, authority preorder, pure capability operations, and bounds compression
import CheriProofs.Basic
import CheriProofs.Authority
import CheriProofs.CapOps
import CheriProofs.Compression
import CheriProofs.StateTransitions

-- Layer 2: Memory subsystem proofs, memory access safety, and unprivileged monotonicity
import CheriProofs.MemorySubsystem
import CheriProofs.MemorySafety
import CheriProofs.Monotonicity

-- Layer 3: Privileged CSRs, ASR enforcement, traps/xRET, and detailed ISA / VMEM / RVY specs
import CheriProofs.CsrAndTraps
import CheriProofs.AsrEnforcement
import CheriProofs.TrapAndXret
import CheriProofs.IntegrityAndMemChecks
import CheriProofs.MemAndFetchSafety
import CheriProofs.LoadStoreAndPte
import CheriProofs.VmemAndPte
import CheriProofs.RvyGatingAndExactSpecs

-- Layer 4: Headline security theorems, full-ISA proofs, closed-loop tag/RAM invariant, and regression witnesses
import CheriProofs.MainTheorems
import CheriProofs.NonCapEffect
import CheriProofs.NonCapAuto
import CheriProofs.AllInstructions
import CheriProofs.NoMalformedTag
import CheriProofs.RegressionTests
