-- Layer 1: Foundations, authority preorder, pure capability operations, and bounds compression
import CheriProofs.Basic
import CheriProofs.SailAuto
import CheriProofs.Authority
import CheriProofs.CapOps
import CheriProofs.Compression
import CheriProofs.StateTransitions

-- Layer 2: Memory subsystem, per-instruction lemmas, and full-ISA non-capability dispatch engine
import CheriProofs.RamAndContracts
import CheriProofs.MemorySubsystem
import CheriProofs.MemorySafety
import CheriProofs.Monotonicity
import CheriProofs.NonCapEffect
import CheriProofs.CtrlEffect
import CheriProofs.NonCapAuto
import CheriProofs.AllInstructions
import CheriProofs.NotXret

-- Layer 3: Distinct security property proof files (one file per property family)
import CheriProofs.CsrAndTraps
import CheriProofs.AsrEnforcement
import CheriProofs.TrapAndXret
import CheriProofs.NoMalformedTag
import CheriProofs.CapMonotonicity
import CheriProofs.SentryDiscipline
import CheriProofs.MemAndFetchSafety
import CheriProofs.CapLoadStorePermissions
import CheriProofs.VmemAndPte
import CheriProofs.RvyGatingAndExactSpecs
import CheriProofs.YbldSpec
import CheriProofs.StepAndDecode
import CheriProofs.LocalCapNonLeakage
import CheriProofs.CtrlAndMemSafety
import CheriProofs.VmemCongruence
import CheriProofs.VmemIsolation
import CheriProofs.SvaduIntegrity
import CheriProofs.SandboxCore
import CheriProofs.SandboxTraps
import CheriProofs.Sandboxing
import CheriProofs.Totality
import CheriProofs.SealedCaps
import CheriProofs.IntPtrSandboxing
import CheriProofs.ResetBaseCase
import CheriProofs.DebugAndDisableY
import CheriProofs.BoundsAndArithExact
import CheriProofs.CheriExceptions
import CheriProofs.VmemCapLoadStorePmp
import CheriProofs.CheriExactSpecsAndTotality
import CheriProofs.LowEqAuto
import CheriProofs.SandboxConfidentiality
import CheriProofs.MutualDistrust
