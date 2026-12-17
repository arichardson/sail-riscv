-- Layer 1: Foundations, authority preorder, pure capability operations, and bounds compression
import CheriProofs.Basic
import CheriProofs.Authority
import CheriProofs.CapOps
import CheriProofs.Compression
import CheriProofs.StateTransitions

-- Layer 2: Memory subsystem, per-instruction lemmas, and full-ISA non-capability dispatch engine
import CheriProofs.MemorySubsystem
import CheriProofs.MemorySafety
import CheriProofs.Monotonicity
import CheriProofs.NonCapEffect
import CheriProofs.NonCapAuto
import CheriProofs.AllInstructions

-- Layer 3: Distinct security property proof files (one file per property family)
import CheriProofs.NoMalformedTag
import CheriProofs.CapMonotonicity
import CheriProofs.SentryDiscipline
import CheriProofs.CsrAndTraps
import CheriProofs.AsrEnforcement
import CheriProofs.TrapAndXret
import CheriProofs.IntegrityAndMemChecks
import CheriProofs.MemAndFetchSafety
import CheriProofs.LoadStoreAndPte
import CheriProofs.VmemAndPte
import CheriProofs.RvyGatingAndExactSpecs
import CheriProofs.YbldSpec
import CheriProofs.StepAndDecode
import CheriProofs.LocalCapNonLeakage
import CheriProofs.Sandboxing
