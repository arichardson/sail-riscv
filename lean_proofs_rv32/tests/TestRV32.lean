import Lean
import CheriProofsRV32

/-!
# RV32 (64-bit Capability Format) Regression Tests

Concrete bug injections and RV32-specific capability checks:
1. `buggy_legalizePermsAndMode_32_caught`: dropping rule `RV32-l1-4` from
   `legalizePermsAndMode_32` produces an unencodable `(ArchPerms, PointerMode)` pair
   (`ap_p_encdec_32_backwards_matches = false`), caught by `legalizePermsAndMode_32_encodable`.
2. `reserved_bits_malformed_rv32`: setting any bit in `reserved_0` or `reserved_1`
   marks an RV32 capability malformed (`capIsMalformed = true`).
3. `rv32_LE_extra_precision_exact`: a 384-byte capability at `E = 0` with `LE = 1`
   is represented **exactly** (`exact = true`, `internal_exponent = false`, `E = 0`)
   thanks to RV32's `cap_use_LE_32 = true`!
-/

open Sail
open LeanRV32D
open LeanRV32D.Functions
open CheriProofsRV32

namespace CheriProofsRV32.Tests

/-- Buggy `legalizePermsAndMode_32` that omits rule `RV32-l1-4` (clearing `X` when
    `C/LM/LG/SL` is not a valid executable combination). -/
private def buggy_legalizePermsAndMode_32_no_l1_4 (perms : ArchPerms) (mode : PointerMode) :
    ArchPerms × PointerMode :=
  let perms := if perms.R then perms else { perms with C := false }
  let perms := if perms.R then perms else { perms with X := false }
  let perms := if (LeanRV32D.Functions.not perms.C) || perms.LM then perms else { perms with W := false }
  let perms := if perms.W || perms.C then perms else { perms with X := false }
  let perms := if perms.C then perms else { perms with LM := false }
  let perms := if perms.W || perms.LG then perms else { perms with LM := false }
  let perms := if perms.LM then perms else { perms with LG := false }
  let perms := if perms.LM && perms.W then perms else { perms with SL := false }
  -- BUG: missing RV32-l1-4!
  let perms := if perms.W && perms.C && perms.X then perms else { perms with ASR := false }
  let mode  := if perms.X then mode else pointer_mode_encdec_backwards 0b0#1
  (perms, mode)

/-- Witness input: `R=true, W=true, C=true, LM=true, LG=false, SL=false, X=true, ASR=false`.
    The buggy legalizer leaves `X=true` with `C=true, LG=false`, which has NO 5-bit
    `ap_p_encdec_32` encoding; the real `legalizePermsAndMode_32` clears `X` to `false`. -/
theorem buggy_legalizePermsAndMode_32_caught :
    let p : ArchPerms :=
      { R := true, W := true, C := true, LM := true, LG := false, SL := false, X := true, ASR := false }
    (ap_p_encdec_32_backwards_matches (buggy_legalizePermsAndMode_32_no_l1_4 p .CapPtrMode)).run default = .ok false default ∧
    (ap_p_encdec_32_backwards_matches (legalizePermsAndMode_32 p .CapPtrMode)).run default = .ok true default :=
  ⟨rfl, rfl⟩

/-- Setting any reserved bit in RV32 (`reserved_0` or `reserved_1`) makes `capIsMalformed = true`. -/
theorem reserved_bits_malformed_rv32 :
    capIsMalformed { root_cap with reserved_0 := 1#2 } = true ∧
    capIsMalformed { root_cap with reserved_1 := 1#1 } = true :=
  ⟨rfl, rfl⟩

/-- RV32-specific `LE` extra precision (`cap_use_LE_32 = true`):
    a 384-byte capability (`[0x1000, 0x1180)`, length `0x180 ∈ [256, 511]`) is encoded
    **exactly** at `E = 0` with `internal_exponent = false` and `LE = 1` (impossible
    without `LE`, which would be capped at 255 bytes for `E = 0`), and its metadata
    encodes `LE = 1#1` and decodes bounds `[0x1000, 0x1180)` cleanly. -/
theorem rv32_LE_extra_precision_exact :
    let res := setCapBounds root_cap 0x00001000#32 0x000001180#33
    res.1 = true ∧
    res.2.internal_exponent = false ∧
    res.2.E = 0 ∧
    capIsMalformed res.2 = false ∧
    (dec_EncMetadata (capToMetadataBits res.2)).LE = 1#1 ∧
    (getCapBounds res.2).run default = .ok (some (0x1000, 0x1180)) default :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Trust-boundary dependency audit for all RV32 capability codec and compression theorems.
private def isBvDecideAxiom (env : Lean.Environment) (n : Lean.Name) : Bool :=
  match n, env.find? n with
  | .str (.str (.str _ "_native") "bv_decide") s, some (.axiomInfo ai) =>
    s.startsWith "ax_" && (s.drop 3).all (fun c => c.isDigit || c == '_') &&
    match ai.type.eq? with
    | some (ty, lhs, rhs) =>
      ty.isConstOf ``Bool &&
      lhs.isAppOfArity `Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
      rhs.isConstOf ``Bool.true
    | none => false
  | _, _ => false

run_cmd do
  let env ← Lean.getEnv
  let thms := [
    ``capCanonical32_null_cap,
    ``capCanonical32_root_cap,
    ``metadata_decode_canonical32,
    ``dec_enc_EncMetadata_32,
    ``metadata_roundtrip_rv32,
    ``setCapBounds_rv32_preserves_fields,
    ``legalizePermsAndMode_32_encodable,
    ``legalizePermsAndMode_32_idempotent,
    ``legalizePermsAndMode_32_monotonic,
    ``ap_p_encdec_32_roundtrip,
    ``legalizePermsAndMode_32_roundtrip,
    ``capIsMalformed_false_iff_rv32,
    ``null_cap_not_malformed_rv32,
    ``root_cap_tagged_not_malformed_rv32,
    ``buggy_legalizePermsAndMode_32_caught,
    ``reserved_bits_malformed_rv32,
    ``rv32_LE_extra_precision_exact,
    ``rv32_pcrel_hi20_lo12_exact,
    ``rv32_auipc_yaddi_representable,
    ``rv32_execute_auipc_yaddi_preserves_tag,
    ``isav9_auipc_yaddi_fails_witness
  ]
  for thm in thms do
    let deps ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms thm)
    for dep in deps do
      if dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound || isBvDecideAxiom env dep then
        continue
      match env.getModuleIdxFor? dep, env.find? dep with
      | some idx, some ci =>
        let modName := env.header.moduleNames[idx.toNat]!
        if modName.toString.startsWith "LeanRV32D" then
          let prop? ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.MetaM.run' <| Lean.Meta.isProp ci.type
          if !prop? then continue
        throwError "Unexpected trust-boundary dependency `{dep}` (from {modName}) in `{thm}`"
      | _, _ =>
        throwError "Unexpected trust-boundary dependency `{dep}` in `{thm}`"

end CheriProofsRV32.Tests
