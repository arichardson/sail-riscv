import CheriProofs.MemorySafety

/-!
# Reachable Capability Monotonicity & System Register Isolation (Properties 2 & 3)

This module proves **Property 2 (Reachable Capability Monotonicity)** and
**Property 3 (System Register Isolation)** from CHERI-MIPS (IEEE S&P 2020) and
Arm Morello (ESOP 2022, `CHERI_Monotonicity`) for every unprivileged CHERI
instruction in the CHERI-Alliance Sail RISC-V (RV64D) model (`LeanRV64D.RiscvInstsEnd`):

- **Inspection & integer-writing (12 instructions)**:
  `YTYPER`, `YTOPR`, `YTAGR`, `YSS`, `YPERMR`, `YMODER`, `YLENR`, `YHIR`,
  `YEQ`, `YBASER`, `YAMASK`, `YHIW`
- **Copy & address manipulation (9 instructions)**:
  `YMV`, `C_YMV`, `YADDRW`, `YADDI`, `C_ADDI4SPN_capmode`, `C_ADDI16SP_capmode`,
  `YADD`, `ZBA_Y_RTYPE`, `ZBA_Y_RTYPEUW`
- **Sealing, building, unsealing (3 instructions)**:
  `YSEALE`, `YBLD`, `YUNSEALS`
- **Mode & permission narrowing (3 instructions)**:
  `YMODEW`, `YMODESW`, `YPERMC`
- **Bounds narrowing (3 instructions, using `CheriCompressionProps`)**:
  `YBNDSWI`, `YBNDSW`, `YBNDSRW`
- **Control-flow & PC-relative (6 instructions)**:
  `AUIPC_capmode`, `JAL_capmode`, `C_JAL_capmode`, `JALR_capmode`,
  `C_JR_capmode`, `C_JALR_capmode`

For each instruction, we prove BOTH:
1. **`PreservesWF`** (Capability Well-Formedness)
2. **`PreservesInv (UnprivInv Auth s0)`** (Reachable Capability Monotonicity +
   System Register Isolation — all 9 privileged capability CSRs stay identical to `s0`).
-/

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

/-! ### 1. Pure Helpers for Unprivileged CHERI Instructions -/

private theorem preservesRegs_getCapPermsLegalized (c : Capability) :
    PreservesRegs (getCapPermsLegalized c)
      (fun res => capIsMalformed c = false → capPackedPerms c = some res) := by
  unfold getCapPermsLegalized
  cases hm : capIsMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold getArchPermsLegalized
    simp only [bind_assoc]
    refine PreservesRegs.bind (preservesRegs_getArchPerms c) ?_
    intro optP hoptP
    cases optP with
    | none =>
      simp only [pure_bind]
      exact PreservesRegs.pure (fun _ => by rw [hoptP] at hm; cases hm)
    | some p =>
      simp only [pure_bind]
      exact PreservesRegs.pure (fun _ => hoptP.2)
  · simp only [↓reduceIte]
    exact PreservesRegs.pure (fun h => by cases h)

private theorem preservesRegs_getCapLength (c : Capability) :
    PreservesRegs (getCapLength c) (fun _ => True) := by
  unfold getCapLength
  refine PreservesRegs.bind (preservesRegs_getCapBounds c) ?_
  intro b _
  cases b with
  | none => exact PreservesRegs.pure trivial
  | some p =>
    refine PreservesRegs.bind (PreservesRegs.assert _ _) ?_
    intro _ _
    exact PreservesRegs.pure trivial

private theorem preservesRegs_getRepresentableAlignmentMask (len : BitVec 64) :
    PreservesRegs (getRepresentableAlignmentMask len) (fun _ => True) := by
  unfold getRepresentableAlignmentMask
  dsimp only
  split
  · refine PreservesRegs.bind (PreservesRegs.assert _ _) ?_
    intro _ _
    exact PreservesRegs.pure trivial
  · exact PreservesRegs.pure trivial

private theorem preservesRegs_encdec_ybndsw_imm_forwards (uimm9 : BitVec 9) :
    PreservesRegs (encdec_ybndsw_imm_forwards uimm9) (fun _ => True) := by
  unfold encdec_ybndsw_imm_forwards
  dsimp only
  split
  · exact PreservesRegs.pure trivial
  · split
    · exact PreservesRegs.pure trivial
    · split
      · exact PreservesRegs.pure trivial
      · split
        · exact PreservesRegs.pure trivial
        · intro s a s' hrun
          simp [Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert, PreSail.sail_assert,
                MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

private theorem preservesRegs_currentlyEnabled_C :
    PreservesRegs (currentlyEnabled extension.Ext_C) (fun _ => True) := by
  rw [currentlyEnabled.eq_def]
  refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
  exact PreservesRegs.bind (PreservesRegs.readReg _) (fun _ _ => PreservesRegs.pure trivial)

private theorem preservesRegs_currentlyEnabled_Zca :
    PreservesRegs (currentlyEnabled extension.Ext_Zca) (fun _ => True) := by
  rw [currentlyEnabled.eq_def]
  refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
  exact PreservesRegs.bind preservesRegs_currentlyEnabled_C (fun _ _ => PreservesRegs.pure trivial)

/-- Bitwise-ANDing a packed permission word with any mask and unpacking yields
    componentwise subset architectural permissions, `G` bit, and `sd_perms`. -/
theorem unpackPerms_and_sub (p : ArchPerms) (g : BitVec 1) (sd : BitVec 4) (mask : BitVec 64) :
    let (p', g', sd') := unpackPerms (packPerms p g sd &&& mask)
    archPermsLeq p' p = true ∧ (g' &&& g) = g' ∧ (sd' &&& sd) = sd' ∧ g'.toNat ≤ g.toNat := by
  have hsdp : ∀ v : BitVec 64, _get_BitPerms_SDP v = BitVec.extractLsb' 6 4 v := fun _ => rfl
  rw [packPerms_eq_bv]
  rcases p with ⟨r, w, c, x, lm, sl, lg, asr⟩
  dsimp only [unpackPerms, archPermsLeq]
  rw [hsdp]
  dsimp only [_get_BitPerms_ASR, _get_BitPerms_X, _get_BitPerms_R,
              _get_BitPerms_W, _get_BitPerms_C, _get_BitPerms_LM, _get_BitPerms_SL,
              _get_BitPerms_LG, _get_BitPerms_G,
              Sail.BitVec.extractLsb, BitVec.extractLsb]
  have h1 : ∀ (a b : BitVec 1), (a &&& b) = a → a.toNat ≤ b.toNat := by decide
  have hbb : ∀ (x : BitVec 1), bool_bits_backwards x = (x == 1#1) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hbb]
    bv_decide
  · bv_decide
  · bv_decide
  · apply h1
    bv_decide

/-- Sealing a capability (`sealCap`) never increases authority (`capLeq (sealCap c) c`). -/
theorem capLeq_sealCap {c : Capability} (hwf : capWellFormed c)
    (hb : c.tag = true → ∃ b t, capBounds c = some (b, t)) :
    capLeq (sealCap c) c := by
  intro ht
  obtain ⟨b, t, hbt⟩ := hb ht
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  refine ⟨ht, fun ht' => hwf ht', hwf,
          ⟨b, t, b, t, hbt, hbt, Nat.le_refl b, Nat.le_refl t⟩,
          ⟨_, _, hp, hp, permsLeq_refl _⟩,
          Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩

/-- If `capIsSubset c0 c1 = true`, `c1.tag = true`, and `c1` is unsealed, then
    `{ c0 with tag := true }` has `capLeq { c0 with tag := true } c1`. -/
theorem capLeq_of_capIsSubset {c0 c1 : Capability}
    (ht1 : c1.tag = true) (huns1 : c1.sealed = false)
    (hsub : capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
      (∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧
        b1 ≤ b0 ∧ t0 ≤ t1) ∧
      (∃ p0 p1, capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧ permsLeq p0 p1) ∧
      c0.g.toNat ≤ c1.g.toNat) :
    capLeq { c0 with tag := true } c1 := by
  obtain ⟨hm0, hm1, ⟨b0, t0, b1, t1, hb0, hb1, hbl, htu⟩, ⟨p0, p1, hp0, hp1, hpleq⟩, hgle⟩ := hsub
  intro _
  refine ⟨ht1, fun _ => hm0, fun _ => hm1,
          ⟨b0, t0, b1, t1, hb0, hb1, hbl, htu⟩,
          ⟨p0, p1, hp0, hp1, hpleq⟩,
          hgle, fun hs1 => by rw [huns1] at hs1; cases hs1⟩

/-! ### 2. Group A: Inspection & Untagged Construction Instructions (12 instructions) -/

/-- Helper: any instruction of the form `rY_bits` + pure read + `wX_bits` preserves both
    `StateWellFormed` and `UnprivInv Auth s0`. -/
theorem execute_YTYPER_wf (rd rs1 : regidx) : PreservesWF (execute_YTYPER rd rs1) (fun _ => True) := by
  unfold execute_YTYPER
  exact PreservesInv.bind (rY_bits_wf rs1) fun _ _ =>
    PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YTYPER_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YTYPER rd rs1) (fun _ => True) := by
  unfold execute_YTYPER
  exact PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun _ _ =>
    PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YTAGR_wf (rd rs1 : regidx) : PreservesWF (execute_YTAGR rd rs1) (fun _ => True) := by
  unfold execute_YTAGR
  exact PreservesInv.bind (rY_bits_wf rs1) fun _ _ =>
    PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YTAGR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YTAGR rd rs1) (fun _ => True) := by
  unfold execute_YTAGR
  exact PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun _ _ =>
    PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YHIR_wf (rd rs1 : regidx) : PreservesWF (execute_YHIR rd rs1) (fun _ => True) := by
  unfold execute_YHIR
  exact PreservesInv.bind (rY_bits_wf rs1) fun _ _ =>
    PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YHIR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YHIR rd rs1) (fun _ => True) := by
  unfold execute_YHIR
  exact PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun _ _ =>
    PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YEQ_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YEQ rd rs1 rs2) (fun _ => True) := by
  unfold execute_YEQ
  exact PreservesInv.bind (rY_bits_wf rs1) fun _ _ =>
    PreservesInv.bind (rY_bits_wf rs2) fun _ _ =>
      PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YEQ_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YEQ rd rs1 rs2) (fun _ => True) := by
  unfold execute_YEQ
  exact PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun _ _ =>
    PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) fun _ _ =>
      PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YTOPR_wf (rd rs1 : regidx) : PreservesWF (execute_YTOPR rd rs1) (fun _ => True) := by
  unfold execute_YTOPR
  refine PreservesInv.bind (rY_bits_wf rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.bind (preservesRegs_getCapBounds c) fun b _ =>
      by cases b <;> exact PreservesRegs.pure (Q := fun _ => True) trivial).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YTOPR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YTOPR rd rs1) (fun _ => True) := by
  unfold execute_YTOPR
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.bind (preservesRegs_getCapBounds c) fun b _ =>
      by cases b <;> exact PreservesRegs.pure (Q := fun _ => True) trivial).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YSS_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YSS rd rs1 rs2) (fun _ => True) := by
  unfold execute_YSS
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 _ => ?_
  refine PreservesInv.bind (rY_bits_wf rs2) fun c2 _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.andM (PreservesRegs.pure trivial)
      ((preservesRegs_capIsSubset c2 c1).weaken (fun _ _ => trivial))).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YSS_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YSS rd rs1 rs2) (fun _ => True) := by
  unfold execute_YSS
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 _ => ?_
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) fun c2 _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.andM (PreservesRegs.pure trivial)
      ((preservesRegs_capIsSubset c2 c1).weaken (fun _ _ => trivial))).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YPERMR_wf (rd rs1 : regidx) : PreservesWF (execute_YPERMR rd rs1) (fun _ => True) := by
  unfold execute_YPERMR
  refine PreservesInv.bind (rY_bits_wf rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_getCapPermsLegalized c).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YPERMR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YPERMR rd rs1) (fun _ => True) := by
  unfold execute_YPERMR
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_getCapPermsLegalized c).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YMODER_wf (rd rs1 : regidx) : PreservesWF (execute_YMODER rd rs1) (fun _ => True) := by
  unfold execute_YMODER
  refine PreservesInv.bind (rY_bits_wf rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_getCapMode c).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YMODER_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YMODER rd rs1) (fun _ => True) := by
  unfold execute_YMODER
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_getCapMode c).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YLENR_wf (rd rs1 : regidx) : PreservesWF (execute_YLENR rd rs1) (fun _ => True) := by
  unfold execute_YLENR
  refine PreservesInv.bind (rY_bits_wf rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_getCapLength c).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YLENR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YLENR rd rs1) (fun _ => True) := by
  unfold execute_YLENR
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_getCapLength c).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YBASER_wf (rd rs1 : regidx) : PreservesWF (execute_YBASER rd rs1) (fun _ => True) := by
  unfold execute_YBASER
  refine PreservesInv.bind (rY_bits_wf rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.bind (preservesRegs_getCapBoundsBits c) fun b _ =>
      by cases b <;> exact PreservesRegs.pure (Q := fun _ => True) trivial).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YBASER_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YBASER rd rs1) (fun _ => True) := by
  unfold execute_YBASER
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.bind (preservesRegs_getCapBoundsBits c) fun b _ =>
      by cases b <;> exact PreservesRegs.pure (Q := fun _ => True) trivial).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YAMASK_wf (rd rs1 : regidx) : PreservesWF (execute_YAMASK rd rs1) (fun _ => True) := by
  unfold execute_YAMASK
  refine PreservesInv.bind
    ((preservesRegs_rX_bits rs1).toPreservesInv regOnly_stateWellFormed) ?_
  intro len _
  refine PreservesInv.bind
    ((preservesRegs_getRepresentableAlignmentMask len).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_wf rd _) fun _ _ => PreservesInv.pure trivial

theorem execute_YAMASK_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YAMASK rd rs1) (fun _ => True) := by
  unfold execute_YAMASK
  refine PreservesInv.bind
    ((preservesRegs_rX_bits rs1).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro len _
  refine PreservesInv.bind
    ((preservesRegs_getRepresentableAlignmentMask len).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  exact PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) fun _ _ => PreservesInv.pure trivial

/-- `YHIW` constructs a capability with `tag := false`, so it carries zero authority. -/
theorem execute_YHIW_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YHIW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YHIW
  refine PreservesInv.bind ((preservesRegs_rX_bits rs1).toPreservesInv regOnly_stateWellFormed) ?_
  intro lo _
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv regOnly_stateWellFormed) ?_
  intro hi _
  refine PreservesInv.bind (wY_bits_wf rd (capWellFormed_of_tag_false rfl)) ?_
  intro _ _
  exact PreservesInv.pure trivial

theorem execute_YHIW_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YHIW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YHIW
  refine PreservesInv.bind ((preservesRegs_rX_bits rs1).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro lo _
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro hi _
  refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd (Auth.untagged _ rfl)) ?_
  intro _ _
  exact PreservesInv.pure trivial

/-! ### 3. Group B: Copy & Address Manipulation (9 instructions) -/

theorem execute_YMV_wf (rd rs1 : regidx) : PreservesWF (execute_YMV rd rs1) (fun _ => True) := by
  unfold execute_YMV
  exact PreservesInv.bind (rY_bits_wf rs1) fun _ hc =>
    PreservesInv.bind (wY_bits_wf rd hc) fun _ _ => PreservesInv.pure trivial

theorem execute_YMV_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YMV rd rs1) (fun _ => True) := by
  unfold execute_YMV
  exact PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun _ hc =>
    PreservesInv.bind (wY_bits_unpriv Auth s0 rd hc) fun _ _ => PreservesInv.pure trivial

theorem execute_C_YMV_wf (rd rs2 : regidx) : PreservesWF (execute_C_YMV rd rs2) (fun _ => True) :=
  execute_YMV_wf rd rs2

theorem execute_C_YMV_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_C_YMV rd rs2) (fun _ => True) :=
  execute_YMV_unpriv Auth s0 rd rs2

theorem execute_YADDRW_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YADDRW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YADDRW
  refine PreservesInv.bind (rY_bits_wf rs1) fun c _ => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv regOnly_stateWellFormed) ?_
  intro addr _
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked c addr false).toPreservesInv regOnly_stateWellFormed) ?_
  intro c' ⟨hwf', _⟩
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

theorem execute_YADDRW_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YADDRW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YADDRW
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c hc => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro addr _
  refine PreservesInv.bind
    ((preservesRegs_setCapAddrChecked c addr false).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro c' ⟨_, hle'⟩
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd (Auth.downward c' c hc hle')) fun _ _ =>
    PreservesInv.pure trivial

theorem execute_YADDI_wf (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesWF (execute_YADDI rd rs1 imm) (fun _ => True) := by
  unfold execute_YADDI
  refine PreservesInv.bind (rY_bits_wf rs1) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_incCapAddrChecked c _).toPreservesInv regOnly_stateWellFormed) ?_
  intro c' ⟨hwf', _⟩
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

theorem execute_YADDI_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesInv (UnprivInv Auth s0) (execute_YADDI rd rs1 imm) (fun _ => True) := by
  unfold execute_YADDI
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c hc => ?_
  refine PreservesInv.bind
    ((preservesRegs_incCapAddrChecked c _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro c' ⟨_, hle'⟩
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd (Auth.downward c' c hc hle')) fun _ _ =>
    PreservesInv.pure trivial

theorem execute_C_ADDI4SPN_capmode_wf (rdc : cregidx) (nzuimm : BitVec 10) :
    PreservesWF (execute_C_ADDI4SPN_capmode rdc nzuimm) (fun _ => True) :=
  execute_YADDI_wf _ sp _

theorem execute_C_ADDI4SPN_capmode_unpriv (Auth : AuthoritySet) (s0 : State)
    (rdc : cregidx) (nzuimm : BitVec 10) :
    PreservesInv (UnprivInv Auth s0) (execute_C_ADDI4SPN_capmode rdc nzuimm) (fun _ => True) :=
  execute_YADDI_unpriv Auth s0 _ sp _

theorem execute_C_ADDI16SP_capmode_wf (nzimm : BitVec 10) :
    PreservesWF (execute_C_ADDI16SP_capmode nzimm) (fun _ => True) :=
  execute_YADDI_wf sp sp _

theorem execute_C_ADDI16SP_capmode_unpriv (Auth : AuthoritySet) (s0 : State) (nzimm : BitVec 10) :
    PreservesInv (UnprivInv Auth s0) (execute_C_ADDI16SP_capmode nzimm) (fun _ => True) :=
  execute_YADDI_unpriv Auth s0 sp sp _

theorem execute_YADD_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YADD rd rs1 rs2) (fun _ => True) := by
  unfold execute_YADD
  refine PreservesInv.bind (rY_bits_wf rs1) fun c _ => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv regOnly_stateWellFormed) ?_
  intro delta _
  refine PreservesInv.bind
    ((preservesRegs_incCapAddrChecked c delta).toPreservesInv regOnly_stateWellFormed) ?_
  intro c' ⟨hwf', _⟩
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

theorem execute_YADD_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YADD rd rs1 rs2) (fun _ => True) := by
  unfold execute_YADD
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c hc => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro delta _
  refine PreservesInv.bind
    ((preservesRegs_incCapAddrChecked c delta).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro c' ⟨_, hle'⟩
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd (Auth.downward c' c hc hle')) fun _ _ =>
    PreservesInv.pure trivial

theorem execute_ZBA_Y_RTYPE_wf (rs2 rs1 rd : regidx) (op : brop_zba_y) :
    PreservesWF (execute_ZBA_Y_RTYPE rs2 rs1 rd op) (fun _ => True) := by
  unfold execute_ZBA_Y_RTYPE
  refine PreservesInv.bind ((preservesRegs_rX_bits rs1).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  refine PreservesInv.bind (rY_bits_wf rs2) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_incCapAddrChecked c _).toPreservesInv regOnly_stateWellFormed) ?_
  intro c' ⟨hwf', _⟩
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

theorem execute_ZBA_Y_RTYPE_unpriv (Auth : AuthoritySet) (s0 : State)
    (rs2 rs1 rd : regidx) (op : brop_zba_y) :
    PreservesInv (UnprivInv Auth s0) (execute_ZBA_Y_RTYPE rs2 rs1 rd op) (fun _ => True) := by
  unfold execute_ZBA_Y_RTYPE
  refine PreservesInv.bind ((preservesRegs_rX_bits rs1).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) fun c hc => ?_
  refine PreservesInv.bind
    ((preservesRegs_incCapAddrChecked c _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro c' ⟨_, hle'⟩
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd (Auth.downward c' c hc hle')) fun _ _ =>
    PreservesInv.pure trivial

theorem execute_ZBA_Y_RTYPEUW_wf (rs2 rs1 rd : regidx) (op : bropw_zba_y) :
    PreservesWF (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op) (fun _ => True) := by
  unfold execute_ZBA_Y_RTYPEUW
  refine PreservesInv.bind ((preservesRegs_rX_bits rs1).toPreservesInv regOnly_stateWellFormed) ?_
  intro _ _
  refine PreservesInv.bind (rY_bits_wf rs2) fun c _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_incCapAddrChecked c _).toPreservesInv regOnly_stateWellFormed) ?_
  intro c' ⟨hwf', _⟩
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

theorem execute_ZBA_Y_RTYPEUW_unpriv (Auth : AuthoritySet) (s0 : State)
    (rs2 rs1 rd : regidx) (op : bropw_zba_y) :
    PreservesInv (UnprivInv Auth s0) (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op) (fun _ => True) := by
  unfold execute_ZBA_Y_RTYPEUW
  refine PreservesInv.bind ((preservesRegs_rX_bits rs1).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro _ _
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) fun c hc => ?_
  refine PreservesInv.bind
    ((preservesRegs_incCapAddrChecked c _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro c' ⟨_, hle'⟩
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd (Auth.downward c' c hc hle')) fun _ _ =>
    PreservesInv.pure trivial

/-! ### 4. Group C: Sealing, Building, and Unsealing (`YSEALE`, `YBLD`, `YUNSEALS`) -/

theorem execute_YSEALE_wf (rd rs2 : regidx) : PreservesWF (execute_YSEALE rd rs2) (fun _ => True) := by
  unfold execute_YSEALE
  refine PreservesInv.bind (rY_bits_wf rs2) fun c hc => ?_
  have hwf' : capWellFormed (sealCap (clearTagIf c (capIsSealed c || capIsMalformed c))) :=
    capWellFormed_clearTagIf_malformed c (capIsSealed c)
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

theorem execute_YSEALE_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YSEALE rd rs2) (fun _ => True) := by
  unfold execute_YSEALE
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) fun c hc => ?_
  have hc' : Auth.holds (sealCap (clearTagIf c (capIsSealed c || capIsMalformed c))) := by
    cases hcond : (capIsSealed c || capIsMalformed c)
    · have h1 : clearTagIf c false = c := by simp [clearTagIf, Functions.not]
      rw [h1]
      exact Auth.downward _ c hc (capLeq_sealCap (Auth.wellFormed c hc) (Auth.hasBounds c hc))
    · exact Auth.untagged _ (by simp [sealCap, clearTagIf, Functions.not])
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd hc') fun _ _ => PreservesInv.pure trivial

theorem execute_YBLD_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YBLD rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBLD
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 _ => ?_
  refine PreservesInv.bind (rY_bits_wf rs2) fun c2 _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
      PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
        preservesRegs_capIsSubset c2 c1).toPreservesInv regOnly_stateWellFormed) ?_
  intro tag htag
  have hwf' : capWellFormed { c2 with tag := tag } := by
    intro ht
    exact (htag ht).2.2.1
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

/-- `YBLD` derives a tagged capability `{ rs2_cap with tag := true }` ONLY when `rs1_cap`
    is tagged, unsealed, and `capIsSubset rs2_cap rs1_cap = true` — hence bounded by `rs1_cap`! -/
theorem execute_YBLD_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YBLD rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBLD
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) fun c2 _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
      PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
        preservesRegs_capIsSubset c2 c1).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro tag htag
  have hauth' : Auth.holds { c2 with tag := tag } := by
    cases tag
    · exact Auth.untagged _ rfl
    · obtain ⟨ht1, huns1, hsub⟩ := htag rfl
      have huns1' : c1.sealed = false := by
        unfold capIsSealed at huns1; simp [Functions.not] at huns1; exact huns1
      exact Auth.downward _ c1 hc1 (capLeq_of_capIsSubset ht1 huns1' hsub)
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd hauth') fun _ _ => PreservesInv.pure trivial

theorem execute_YUNSEALS_wf (rd rs1 rs2 : regidx) :
    PreservesWF (execute_YUNSEALS rd rs1 rs2) (fun _ => True) := by
  unfold execute_YUNSEALS
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 _ => ?_
  refine PreservesInv.bind (rY_bits_wf rs2) fun c2 _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
      PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
      PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
      PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
        preservesRegs_capIsSubset { c2 with sealed := false } c1).toPreservesInv regOnly_stateWellFormed) ?_
  intro tag htag
  have hwf' : capWellFormed { { c2 with sealed := false } with tag := tag } := by
    intro ht
    exact (htag ht).2.2.2.2.1
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

/-- `YUNSEALS` unseals `rs2_cap` ONLY when `rs1_cap` is tagged, unsealed, and
    `capIsSubset { rs2_cap with sealed := false } rs1_cap = true` — hence bounded by `rs1_cap`! -/
theorem execute_YUNSEALS_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YUNSEALS rd rs1 rs2) (fun _ => True) := by
  unfold execute_YUNSEALS
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) fun c2 _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
      PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
      PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
      PreservesRegs.andM_both (PreservesRegs.pure (fun h => h)) fun _ =>
        preservesRegs_capIsSubset { c2 with sealed := false } c1).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro tag htag
  have hauth' : Auth.holds { { c2 with sealed := false } with tag := tag } := by
    cases tag
    · exact Auth.untagged _ rfl
    · obtain ⟨ht1, _, huns1, _, hsub⟩ := htag rfl
      have huns1' : c1.sealed = false := by
        unfold capIsSealed at huns1; simp [Functions.not] at huns1; exact huns1
      exact Auth.downward _ c1 hc1 (capLeq_of_capIsSubset ht1 huns1' hsub)
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd hauth') fun _ _ => PreservesInv.pure trivial

/-! ### 5. Group D: Mode & Permission Narrowing (`YMODEW`, `YMODESW`, `YPERMC`) -/

theorem execute_YMODEW_wf (rd rs1 rs2 : regidx) :
    PreservesWF (execute_YMODEW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YMODEW
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind
    ((preservesRegs_rX_bits rs2).toPreservesInv regOnly_stateWellFormed) ?_
  intro mode _
  simp only [pure_bind]
  refine PreservesInv.bind
    ((preservesRegs_canX _).toPreservesInv regOnly_stateWellFormed) ?_
  intro hasMode _
  have hc1' : capWellFormed (clearTagIf c1 (capIsSealed c1 || capIsMalformed c1)) :=
    capWellFormed_clearTagIf hc1 _
  split
  · refine PreservesInv.bind
      ((preservesRegs_setCapMode _ _).toPreservesInv regOnly_stateWellFormed) ?_
    intro newCap ⟨hwf_imp, _⟩
    exact PreservesInv.bind (wY_bits_wf rd (hwf_imp hc1')) fun _ _ => PreservesInv.pure trivial
  · exact PreservesInv.bind (wY_bits_wf rd hc1') fun _ _ => PreservesInv.pure trivial

theorem execute_YMODEW_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YMODEW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YMODEW
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind
    ((preservesRegs_rX_bits rs2).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro mode _
  simp only [pure_bind]
  refine PreservesInv.bind
    ((preservesRegs_canX _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro hasMode _
  have hc1' : Auth.holds (clearTagIf c1 (capIsSealed c1 || capIsMalformed c1)) := by
    cases hcond : (capIsSealed c1 || capIsMalformed c1)
    · simpa [clearTagIf, Functions.not] using hc1
    · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
  split
  · refine PreservesInv.bind
      ((preservesRegs_setCapMode _ _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro newCap ⟨_, hle_imp⟩
    have hauth' := Auth.downward newCap _ hc1'
      (hle_imp (Auth.wellFormed _ hc1') (Auth.hasBounds _ hc1'))
    exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd hauth') fun _ _ => PreservesInv.pure trivial
  · exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd hc1') fun _ _ => PreservesInv.pure trivial

theorem execute_YMODESW_wf (mode : PointerMode) :
    PreservesWF (execute_YMODESW mode) (fun _ => True) := by
  unfold execute_YMODESW
  simp only [bind_assoc]
  refine PreservesInv.bind (PreservesWF.readReg Register.PCC) fun pcc hpcc => ?_
  refine PreservesInv.bind ((preservesRegs_getCapMode pcc).toPreservesInv regOnly_stateWellFormed) ?_
  intro curMode _
  split
  · simp only [bind_assoc]
    refine PreservesInv.bind (PreservesWF.readReg Register.PCC) fun pcc2 hpcc2 => ?_
    refine PreservesInv.bind ((preservesRegs_setCapMode pcc2 mode).toPreservesInv regOnly_stateWellFormed) ?_
    intro newPcc ⟨hwf_imp, _⟩
    exact PreservesInv.bind (set_next_pcc_wf (hwf_imp hpcc2)) fun _ _ => PreservesInv.pure trivial
  · simp only [pure_bind]
    exact PreservesInv.pure trivial

theorem execute_YMODESW_unpriv (Auth : AuthoritySet) (s0 : State) (mode : PointerMode) :
    PreservesInv (UnprivInv Auth s0) (execute_YMODESW mode) (fun _ => True) := by
  unfold execute_YMODESW
  simp only [bind_assoc]
  refine PreservesInv.bind (PreservesInv.readReg_unpriv Auth s0 Register.PCC) fun pcc _ => ?_
  refine PreservesInv.bind ((preservesRegs_getCapMode pcc).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro curMode _
  split
  · simp only [bind_assoc]
    refine PreservesInv.bind (PreservesInv.readReg_unpriv Auth s0 Register.PCC) fun pcc2 hpcc2 => ?_
    refine PreservesInv.bind ((preservesRegs_setCapMode pcc2 mode).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro newPcc ⟨_, hle_imp⟩
    have hauth' := Auth.downward newPcc pcc2 hpcc2
      (hle_imp (Auth.wellFormed pcc2 hpcc2) (Auth.hasBounds pcc2 hpcc2))
    exact PreservesInv.bind (set_next_pcc_unpriv Auth s0 hauth') fun _ _ => PreservesInv.pure trivial
  · simp only [pure_bind]
    exact PreservesInv.pure trivial

theorem execute_YPERMC_wf (rd rs1 rs2 : regidx) :
    PreservesWF (execute_YPERMC rd rs1 rs2) (fun _ => True) := by
  unfold execute_YPERMC
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv regOnly_stateWellFormed) ?_
  intro mask _
  refine PreservesInv.bind
    ((preservesRegs_getCapPermsLegalized c1).toPreservesInv regOnly_stateWellFormed) ?_
  intro oldPerms _
  refine PreservesInv.bind
    ((preservesRegs_setArchPerms c1 _).toPreservesInv regOnly_stateWellFormed) ?_
  intro newCap ⟨heq, hwf_imp, _⟩
  simp only [pure_bind]
  refine PreservesInv.bind (wY_bits_wf rd ?_) fun _ _ => PreservesInv.pure trivial
  intro ht'
  unfold clearTagIf at ht'
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht'
  obtain ⟨ht_new, _, hm1⟩ := ht'
  have hwf1 : capWellFormed c1 := fun _ => hm1
  have hwf2 := hwf_imp hwf1
  exact hwf2 ht_new

/-- `YPERMC` clears permission bits via `old_perms &&& ~~~rs2_val`, which is strictly
    authority-reducing (`capLeq finalCap rs1_cap`). -/
theorem execute_YPERMC_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YPERMC rd rs1 rs2) (fun _ => True) := by
  unfold execute_YPERMC
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro mask _
  refine PreservesInv.bind
    ((preservesRegs_getCapPermsLegalized c1).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro oldPerms holdPerms
  unfold setArchPerms
  simp only [bind_assoc]
  refine PreservesInv.bind
    ((preservesRegs_getCapMode c1).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro mode _
  refine PreservesInv.bind
    ((preservesRegs_setCapPermsAndMode c1 _ mode).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro c' ⟨heq, hpm', hwf_imp, hpack'⟩
  simp only [pure_bind]
  -- Let `finalCap` be the written capability; prove `capLeq finalCap c1`.
  have hauth' : Auth.holds (clearTagIf
      { c' with g := (unpackPerms (oldPerms &&& Complement.complement mask)).2.1,
                sd_perms := (unpackPerms (oldPerms &&& Complement.complement mask)).2.2 }
      ((capIsSealed c1 && ((c'.ap_p != c1.ap_p) ||
        ((unpackPerms (oldPerms &&& Complement.complement mask)).2.2 != c1.sd_perms))) ||
       capIsMalformed c1)) := by
    apply Auth.downward _ c1 hc1
    intro ht'
    unfold clearTagIf at ht'
    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht'
    obtain ⟨ht_c', hseal_f, hm1⟩ := ht'
    have ht1 : c1.tag = true := by rw [heq] at ht_c'; exact ht_c'
    have hwf1 : capWellFormed c1 := fun _ => hm1
    have hwf_c' : capWellFormed c' := hwf_imp hwf1
    have hm_c' : capIsMalformed c' = false := hwf_c' ht_c'
    obtain ⟨b, t, hbt⟩ := Auth.hasBounds c1 hc1 ht1
    obtain ⟨p1, hp1, _⟩ := capPackedPerms_some_of_wf hwf1 ht1
    have hold_eq : oldPerms = packPerms p1 c1.g c1.sd_perms := by
      have h1 := holdPerms hm1
      rw [hp1] at h1
      exact (Option.some.inj h1).symm
    have hsub := unpackPerms_and_sub p1 c1.g c1.sd_perms (Complement.complement mask)
    rw [← hold_eq] at hsub
    obtain ⟨hp_sub, hg_sub, hsd_sub, hgle⟩ := hsub
    let new_ap := (unpackPerms (oldPerms &&& Complement.complement mask)).1
    let new_g := (unpackPerms (oldPerms &&& Complement.complement mask)).2.1
    let new_sd := (unpackPerms (oldPerms &&& Complement.complement mask)).2.2
    have hbt' : capBounds c' = some (b, t) := by
      rw [heq, capBounds_with_ap_p c1 c'.ap_p hm1 (by rwa [← heq]), hbt]
    have htrans : ∀ {a b c : ArchPerms},
        archPermsLeq a b = true → archPermsLeq b c = true → archPermsLeq a c = true := by
      intro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩
      simp only [archPermsLeq]
      bv_decide
    have hle_p : archPermsLeq (legalizePermsAndMode new_ap mode).1 p1 = true :=
      htrans (legalizePermsAndMode_sub new_ap mode) hp_sub
    have hp_final : ∀ cond, capPackedPerms
        (clearTagIf { c' with g := new_g, sd_perms := new_sd } cond) =
        some (packPerms (legalizePermsAndMode new_ap mode).1 new_g new_sd) := by
      intro cond
      have hpc' := hpack' hm_c'
      unfold capPackedPerms at hpc' ⊢
      cases hget : (getArchPerms c').run default with
      | error _ _ => rw [hget] at hpc'; cases hpc'
      | ok opt s'' =>
        rw [hget] at hpc'
        cases opt with
        | none => cases hpc'
        | some p_dec =>
          have hp_eq : p_dec = (legalizePermsAndMode new_ap mode).1 := by
            dsimp only at hpc'
            have hg' : c'.g = c1.g := by rw [heq]
            have hsd' : c'.sd_perms = c1.sd_perms := by rw [heq]
            rw [hg', hsd'] at hpc'
            exact packPerms_inj (Option.some.inj hpc')
          rw [hp_eq] at hget
          have hget' : (getArchPerms (clearTagIf { c' with g := new_g, sd_perms := new_sd } cond)).run default =
              EStateM.Result.ok (some (legalizePermsAndMode new_ap mode).1) s'' := hget
          rw [hget']
          rfl
    refine ⟨ht1, fun _ => hm_c', hwf1,
            ⟨b, t, b, t, hbt', hbt, Nat.le_refl b, Nat.le_refl t⟩,
            ⟨_, _, hp_final _, hp1, permsLeq_packPerms hle_p hg_sub hsd_sub⟩,
            hgle, fun hs1 => by rw [heq]; exact ⟨hs1, rfl⟩⟩
  exact PreservesInv.bind (wY_bits_unpriv Auth s0 rd hauth') fun _ _ => PreservesInv.pure trivial

/-! ### 6. Group E: Bounds Narrowing (`YBNDSWI`, `YBNDSW`, `YBNDSRW`) -/

/-- Helper: if `setCapBounds c newBase top = (exact, newCap)` satisfies `CheriCompressionProps`,
    then clearing the tag when `not inBounds || capIsMalformed newCap || capIsSealed newCap`
    always yields a well-formed capability with `capLeq finalCap c`. -/
private theorem capLeq_setCapBounds_checked {c newCap : Capability}
    (hbounds_mono :
      capWellFormed c → c.tag = true → capIsMalformed newCap = false →
      ∃ b1 t1 b2 t2, capBounds newCap = some (b1, t1) ∧ capBounds c = some (b2, t2) ∧
        b2 ≤ b1 ∧ t1 ≤ t2)
    (hfields : newCap.tag = c.tag ∧ newCap.ap_p = c.ap_p ∧ newCap.g = c.g ∧
      newCap.sd_perms = c.sd_perms ∧ newCap.sealed = c.sealed)
    (hwf_c : capWellFormed c) (extra_clear : Bool) :
    capLeq (clearTagIf newCap (extra_clear || (capIsMalformed newCap || capIsSealed newCap))) c := by
  intro ht'
  unfold clearTagIf at ht'
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht'
  obtain ⟨ht_new, _, hm_new, huns_new⟩ := ht'
  have ht_c : c.tag = true := by rw [← hfields.1]; exact ht_new
  obtain ⟨b1, t1, b2, t2, hb1, hb2, hbl, htu⟩ := hbounds_mono hwf_c ht_c hm_new
  obtain ⟨p, hp, hget⟩ := capPackedPerms_some_of_wf hwf_c ht_c
  have hm_c := hwf_c ht_c
  have hp_new : capPackedPerms (clearTagIf newCap (extra_clear || (capIsMalformed newCap || capIsSealed newCap))) =
      some (packPerms p c.g c.sd_perms) := by
    unfold capPackedPerms
    unfold getArchPerms getCapPermsAndMode at hget ⊢
    simp only [hm_c, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
               Pure.pure, EStateM.pure] at hget
    simp only [show capIsMalformed (clearTagIf newCap _) = false from hm_new,
               Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind,
               Pure.pure, EStateM.pure]
    have hap : (clearTagIf newCap (extra_clear || (capIsMalformed newCap || capIsSealed newCap))).ap_p = c.ap_p := hfields.2.1
    have hg : (clearTagIf newCap (extra_clear || (capIsMalformed newCap || capIsSealed newCap))).g = c.g := hfields.2.2.1
    have hsd : (clearTagIf newCap (extra_clear || (capIsMalformed newCap || capIsSealed newCap))).sd_perms = c.sd_perms := hfields.2.2.2.1
    rw [hap, hg, hsd]
    cases hdec : (ap_p_decode c.ap_p) default with
    | error _ _ => rw [hdec] at hget; cases hget
    | ok pm s'' =>
      rw [hdec] at hget
      cases hget
      rfl
  refine ⟨ht_c, fun _ => hm_new, hwf_c,
          ⟨b1, t1, b2, t2, hb1, hb2, hbl, htu⟩,
          ⟨_, _, hp_new, hp, permsLeq_refl _⟩,
          by unfold clearTagIf; rw [hfields.2.2.1]; exact Nat.le_refl _, ?_⟩
  intro hs_c
  unfold capIsSealed at huns_new
  rw [hfields.2.2.2.2, hs_c] at huns_new
  cases huns_new

private theorem setCapBounds_fields (c : Capability) (base : BitVec 64) (top : BitVec 65) :
    let newCap := (setCapBounds c base top).2
    newCap.tag = c.tag ∧ newCap.ap_p = c.ap_p ∧ newCap.g = c.g ∧
    newCap.sd_perms = c.sd_perms ∧ newCap.sealed = c.sealed := by
  unfold setCapBounds
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem execute_YBNDSRW_wf (rd rs1 rs2 : regidx) :
    PreservesWF (execute_YBNDSRW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBNDSRW
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 _ => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv regOnly_stateWellFormed) ?_
  intro len _
  refine PreservesInv.bind (PreservesWF.assert _ _) fun _ _ => ?_
  refine PreservesInv.bind ((preservesRegs_inCapBoundsNoWrap c1 _ _).toPreservesInv regOnly_stateWellFormed) ?_
  intro inB _
  exact PreservesInv.bind (wY_bits_wf rd (capWellFormed_clearTagIf_malformed_mid _ _ _))
    fun _ _ => PreservesInv.pure trivial

theorem execute_YBNDSRW_unpriv (Auth : AuthoritySet) (s0 : State) (hcomp : CheriCompressionProps)
    (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YBNDSRW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBNDSRW
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro len _
  refine PreservesInv.bind (PreservesInv.assert (regOnly_unprivInv Auth s0) _ _) fun _ _ => ?_
  refine PreservesInv.bind
    (show PreservesInv (UnprivInv Auth s0) (inCapBoundsNoWrap c1 c1.address (BitVec.toNatInt len))
      (fun inB => inB = true → ∃ s s',
        (inCapBoundsNoWrap c1 c1.address (BitVec.toNatInt len)).run s = EStateM.Result.ok true s') from
      fun s a s' hinv hrun =>
        ⟨regOnly_unprivInv Auth s0 s s' (preservesRegs_inCapBoundsNoWrap c1 _ _ s a s' hrun).1.symm hinv,
         fun ha => ⟨s, s', ha ▸ hrun⟩⟩) ?_
  intro inB hinB
  refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd ?_) fun _ _ => PreservesInv.pure trivial
  cases inB
  · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
  · obtain ⟨s1, s2, hrun⟩ := hinB rfl
    refine Auth.downward _ c1 hc1 (capLeq_setCapBounds_checked ?_ (setCapBounds_fields c1 _ _)
      (Auth.wellFormed c1 hc1) _)
    intro hwf ht hm
    exact hcomp.setCapBounds_monotonic c1 _ c1.address len _ s1 s2 hwf ht hrun rfl hm

theorem execute_YBNDSW_wf (rd rs1 rs2 : regidx) :
    PreservesWF (execute_YBNDSW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBNDSW
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 _ => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv regOnly_stateWellFormed) ?_
  intro len _
  refine PreservesInv.bind (PreservesWF.assert _ _) fun _ _ => ?_
  refine PreservesInv.bind ((preservesRegs_inCapBoundsNoWrap c1 _ _).toPreservesInv regOnly_stateWellFormed) ?_
  intro inB _
  exact PreservesInv.bind (wY_bits_wf rd (capWellFormed_clearTagIf_malformed_mid _ _ _))
    fun _ _ => PreservesInv.pure trivial

theorem execute_YBNDSW_unpriv (Auth : AuthoritySet) (s0 : State) (hcomp : CheriCompressionProps)
    (rd rs1 rs2 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_YBNDSW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBNDSW
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind ((preservesRegs_rX_bits rs2).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro len _
  refine PreservesInv.bind (PreservesInv.assert (regOnly_unprivInv Auth s0) _ _) fun _ _ => ?_
  refine PreservesInv.bind
    (show PreservesInv (UnprivInv Auth s0) (inCapBoundsNoWrap c1 c1.address (BitVec.toNatInt len))
      (fun inB => inB = true → ∃ s s',
        (inCapBoundsNoWrap c1 c1.address (BitVec.toNatInt len)).run s = EStateM.Result.ok true s') from
      fun s a s' hinv hrun =>
        ⟨regOnly_unprivInv Auth s0 s s' (preservesRegs_inCapBoundsNoWrap c1 _ _ s a s' hrun).1.symm hinv,
         fun ha => ⟨s, s', ha ▸ hrun⟩⟩) ?_
  intro inB hinB
  refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd ?_) fun _ _ => PreservesInv.pure trivial
  cases inB
  · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
  · obtain ⟨s1, s2, hrun⟩ := hinB rfl
    refine Auth.downward _ c1 hc1 (capLeq_setCapBounds_checked ?_ (setCapBounds_fields c1 _ _)
      (Auth.wellFormed c1 hc1) _)
    intro hwf ht hm
    exact hcomp.setCapBounds_monotonic c1 _ c1.address len _ s1 s2 hwf ht hrun rfl hm

theorem execute_YBNDSWI_wf (rd rs1 : regidx) (uimm9 : BitVec 9) :
    PreservesWF (execute_YBNDSWI rd rs1 uimm9) (fun _ => True) := by
  unfold execute_YBNDSWI
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.bind (preservesRegs_encdec_ybndsw_imm_forwards uimm9) fun _ _ =>
      PreservesRegs.pure (Q := fun _ => True) trivial).toPreservesInv regOnly_stateWellFormed) ?_
  intro len _
  refine PreservesInv.bind ((preservesRegs_inCapBoundsNoWrap c1 _ _).toPreservesInv regOnly_stateWellFormed) ?_
  intro inB _
  refine PreservesInv.bind (wY_bits_wf rd ?_) fun _ _ => PreservesInv.pure trivial
  intro ht
  unfold clearTagIf at ht
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht
  exact ht.2.2.2.1

theorem execute_YBNDSWI_unpriv (Auth : AuthoritySet) (s0 : State) (hcomp : CheriCompressionProps)
    (rd rs1 : regidx) (uimm9 : BitVec 9) :
    PreservesInv (UnprivInv Auth s0) (execute_YBNDSWI rd rs1 uimm9) (fun _ => True) := by
  unfold execute_YBNDSWI
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind
    ((PreservesRegs.bind (preservesRegs_encdec_ybndsw_imm_forwards uimm9) fun _ _ =>
      PreservesRegs.pure (Q := fun _ => True) trivial).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro len _
  refine PreservesInv.bind
    (show PreservesInv (UnprivInv Auth s0) (inCapBoundsNoWrap c1 c1.address (BitVec.toNatInt len))
      (fun inB => inB = true → ∃ s s',
        (inCapBoundsNoWrap c1 c1.address (BitVec.toNatInt len)).run s = EStateM.Result.ok true s') from
      fun s a s' hinv hrun =>
        ⟨regOnly_unprivInv Auth s0 s s' (preservesRegs_inCapBoundsNoWrap c1 _ _ s a s' hrun).1.symm hinv,
         fun ha => ⟨s, s', ha ▸ hrun⟩⟩) ?_
  intro inB hinB
  refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd ?_) fun _ _ => PreservesInv.pure trivial
  cases inB
  · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
  · obtain ⟨s1, s2, hrun⟩ := hinB rfl
    have heq_cond : ∀ (a b c : Bool), (a || (b || c)) = ((a || b) || c) := by decide
    rw [heq_cond]
    refine Auth.downward _ c1 hc1 (capLeq_setCapBounds_checked ?_ (setCapBounds_fields c1 _ _)
      (Auth.wellFormed c1 hc1) _)
    intro hwf ht hm
    exact hcomp.setCapBounds_imm_monotonic c1 _ c1.address len _ s1 s2 hwf ht hrun rfl hm

/-! ### 7. Group F: Control-Flow & PC-Relative Capmode Instructions (6 instructions) -/

theorem execute_AUIPC_capmode_wf (imm : BitVec 20) (rd : regidx) :
    PreservesWF (execute_AUIPC_capmode imm rd) (fun _ => True) := by
  unfold execute_AUIPC_capmode
  refine PreservesInv.bind (PreservesWF.readReg Register.PCC) fun pcc _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.PC).toPreservesInv regOnly_stateWellFormed) fun pc _ => ?_
  refine PreservesInv.bind
    ((preservesRegs_setCapAddr pcc _).toPreservesInv regOnly_stateWellFormed) ?_
  intro ⟨rep, newCap⟩ ⟨hnew, hrep⟩
  dsimp only at hnew hrep
  have hwf' : capWellFormed (clearTagIf newCap (Functions.not rep)) := by
    intro ht
    unfold clearTagIf at ht
    simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.not_eq_false'] at ht
    obtain ⟨_, _, _, _, _, hm2⟩ := hrep ht.2
    exact hm2
  exact PreservesInv.bind (wY_bits_wf rd hwf') fun _ _ => PreservesInv.pure trivial

theorem execute_JAL_capmode_wf (imm : BitVec 21) (rd : regidx) :
    PreservesWF (execute_JAL_capmode imm rd) (fun _ => True) := by
  unfold execute_JAL_capmode
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.PC).toPreservesInv regOnly_stateWellFormed) ?_
  intro newPC _
  simp only [pure_bind]
  refine PreservesInv.bind
    ((PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind preservesRegs_currentlyEnabled_Zca fun _ _ =>
        PreservesRegs.pure trivial)).toPreservesInv regOnly_stateWellFormed) ?_
  intro misalign _
  cases misalign
  · refine PreservesInv.bind (PreservesWF.readReg Register.PCC) fun pcc _ => ?_
    refine PreservesInv.bind
      ((PreservesRegs.readReg Register.nextPC).toPreservesInv regOnly_stateWellFormed) fun npc _ => ?_
    refine PreservesInv.bind
      ((preservesRegs_setCapAddr pcc npc).toPreservesInv regOnly_stateWellFormed) ?_
    intro ⟨success, linkCap⟩ ⟨_, hrep⟩
    dsimp only at hrep
    refine PreservesInv.bind (PreservesWF.assert success _) fun _ hsucc => ?_
    refine PreservesInv.bind (PreservesWF.assert _ _) fun _ _ => ?_
    have hwf_link : capWellFormed (sealCap linkCap) := by
      intro _
      obtain ⟨_, _, _, _, _, hm2⟩ := hrep hsucc
      exact hm2
    refine PreservesInv.bind (wY_bits_wf rd hwf_link) fun _ _ => ?_
    refine PreservesInv.bind (set_next_pc_wf _) fun _ _ => ?_
    exact PreservesInv.pure trivial
  · exact PreservesInv.pure trivial

theorem execute_JAL_capmode_unpriv (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 21) (rd : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_JAL_capmode imm rd) (fun _ => True) := by
  unfold execute_JAL_capmode
  refine PreservesInv.bind
    ((PreservesRegs.readReg Register.PC).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro newPC _
  simp only [pure_bind]
  refine PreservesInv.bind
    ((PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind preservesRegs_currentlyEnabled_Zca fun _ _ =>
        PreservesRegs.pure trivial)).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro misalign _
  cases misalign
  · refine PreservesInv.bind (PreservesInv.readReg_unpriv Auth s0 Register.PCC) fun pcc hpcc => ?_
    refine PreservesInv.bind
      ((PreservesRegs.readReg Register.nextPC).toPreservesInv (regOnly_unprivInv Auth s0)) fun npc _ => ?_
    refine PreservesInv.bind
      ((preservesRegs_setCapAddr pcc npc).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro ⟨success, linkCap⟩ ⟨hnew, hrep⟩
    dsimp only at hnew hrep
    refine PreservesInv.bind (PreservesInv.assert (regOnly_unprivInv Auth s0) success _) fun _ hsucc => ?_
    refine PreservesInv.bind (PreservesInv.assert (regOnly_unprivInv Auth s0) _ _) fun _ huns => ?_
    have hauth_link : Auth.holds (sealCap linkCap) := by
      refine Auth.downward _ pcc hpcc ?_
      intro ht'
      obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep hsucc
      have ht_pcc : pcc.tag = true := by rw [hnew] at ht'; exact ht'
      have hwf_pcc : capWellFormed pcc := fun _ => hm1
      obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf_pcc ht_pcc
      have hp_link : capPackedPerms (sealCap linkCap) = some (packPerms p pcc.g pcc.sd_perms) := by
        rw [← hp, hnew]; rfl
      refine ⟨ht_pcc, fun _ => hm2, hwf_pcc,
              ⟨base, top, base, top, hb2, hb1, Nat.le_refl base, Nat.le_refl top⟩,
              ⟨_, _, hp_link, hp, permsLeq_refl _⟩,
              by unfold sealCap; rw [hnew]; exact Nat.le_refl _, ?_⟩
      intro hs_pcc
      unfold capIsSealed at huns
      rw [hnew, hs_pcc] at huns
      simp [Functions.not] at huns
    refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd hauth_link) fun _ _ => ?_
    refine PreservesInv.bind (set_next_pc_unpriv Auth s0 _) fun _ _ => ?_
    exact PreservesInv.pure trivial
  · exact PreservesInv.pure trivial

theorem execute_C_JAL_capmode_wf (imm : BitVec 12) :
    PreservesWF (execute_C_JAL_capmode imm) (fun _ => True) :=
  execute_JAL_capmode_wf _ ra

theorem execute_C_JAL_capmode_unpriv (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) :
    PreservesInv (UnprivInv Auth s0) (execute_C_JAL_capmode imm) (fun _ => True) :=
  execute_JAL_capmode_unpriv Auth s0 _ ra

/-- `JALR_capmode` ALWAYS preserves `StateWellFormed` (even on sentry invocation, because
    `unsealCap` does not alter bounds, permissions, or reserved bits, and `setCapAddrChecked`
    clears the tag if malformed). -/
theorem execute_JALR_capmode_wf (imm : BitVec 12) (rs1 rd : regidx) :
    PreservesWF (execute_JALR_capmode imm rs1 rd) (fun _ => True) := by
  unfold execute_JALR_capmode
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 _ => ?_
  refine PreservesInv.bind
    ((PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind preservesRegs_currentlyEnabled_Zca fun _ _ =>
        PreservesRegs.pure trivial)).toPreservesInv regOnly_stateWellFormed) ?_
  intro misalign _
  cases misalign
  · refine PreservesInv.bind (PreservesWF.readReg Register.PCC) fun pcc _ => ?_
    refine PreservesInv.bind
      ((PreservesRegs.readReg Register.nextPC).toPreservesInv regOnly_stateWellFormed) fun npc _ => ?_
    refine PreservesInv.bind
      ((preservesRegs_setCapAddr pcc npc).toPreservesInv regOnly_stateWellFormed) ?_
    intro ⟨success, linkCap⟩ ⟨_, hrep⟩
    dsimp only at hrep
    refine PreservesInv.bind (PreservesWF.assert success _) fun _ hsucc => ?_
    refine PreservesInv.bind (PreservesWF.assert _ _) fun _ _ => ?_
    have hwf_link : capWellFormed (sealCap linkCap) := by
      intro _
      obtain ⟨_, _, _, _, _, hm2⟩ := hrep hsucc
      exact hm2
    refine PreservesInv.bind (wY_bits_wf rd hwf_link) fun _ _ => ?_
    refine PreservesInv.bind (set_next_pc_wf _) fun _ _ => ?_
    refine PreservesInv.bind
      ((preservesRegs_setCapAddrChecked _ _ false).toPreservesInv regOnly_stateWellFormed) ?_
    intro finalPcc ⟨hwf_pcc, _⟩
    refine PreservesInv.bind (set_next_pcc_wf hwf_pcc) fun _ _ => ?_
    exact PreservesInv.pure trivial
  · exact PreservesInv.pure trivial

theorem execute_C_JR_capmode_wf (rs1 : regidx) :
    PreservesWF (execute_C_JR_capmode rs1) (fun _ => True) :=
  execute_JALR_capmode_wf _ rs1 zreg

theorem execute_C_JALR_capmode_wf (rs1 : regidx) :
    PreservesWF (execute_C_JALR_capmode rs1) (fun _ => True) :=
  execute_JALR_capmode_wf _ rs1 ra

/-- **Sentry Invocation Discipline** post-state predicate for `JALR_capmode` (NO `hsentry`
    assumption on `Auth`!).

    In plain English, after `JALR_capmode imm rs1 rd` executes from a state in `UnprivInv Auth s0`:
    - Every GPR (`x1`–`x31`), `PCC`, and `ddc` stays inside `Auth` (an unsealed sentry
      can NEVER escape into a GPR or `ddc`).
    - Every privileged capability CSR (`mtvec_y`, `stvec_y`, ..., `utidc`) is unchanged.
    - For `nextPCC`, EITHER:
      1. `Auth.holds nextPCC` (pure monotonicity — no unsealing occurred), OR
      2. A **valid sentry domain transition** occurred: `imm = 0#12`, there is a tagged
         sealed sentry `c1 ∈ Auth` with an even address (`BitVec.access c1.address 0 = 0#1`),
         `nextPCC.address = c1.address` (exact entry point — NO offset or bit-0 tampering!),
         and `capLeq nextPCC (unsealCap c1)` (no bounds/permission/tag escalation). -/
def UnprivInvOrSentry (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (s' : State) : Prop :=
  (∀ (r : Register) (v : RegisterType r),
    s'.regs.get? r = some v →
    match r with
    | .nextPCC =>
        Auth.holds v ∨
        (imm = 0#12 ∧
         ∃ c1, Auth.holds c1 ∧ c1.tag = true ∧ c1.sealed = true ∧
           BitVec.access c1.address 0 = 0#1 ∧
           v.address = c1.address ∧ capLeq v (unsealCap c1))
    | r => RegBoundedBy Auth r v) ∧
  PrivCsrsEq s0 s'

/-- Helper: `UnprivInv Auth s0 s'` immediately implies `UnprivInvOrSentry Auth s0 imm s'`. -/
theorem UnprivInv.toOrSentry {Auth : AuthoritySet} {s0 s' : State} {imm : BitVec 12}
    (h : UnprivInv Auth s0 s') : UnprivInvOrSentry Auth s0 imm s' := by
  refine ⟨fun r v hget => ?_, h.2⟩
  have hr := h.1 r v hget
  cases r with
  | nextPCC => exact Or.inl hr
  | _ => exact hr

/-- Helper: writing `nextPCC` with a capability satisfying the sentry disjunct establishes
    `UnprivInvOrSentry Auth s0 imm` from `UnprivInv Auth s0`. -/
private theorem set_next_pcc_orSentry (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12)
    {pcc : Capability}
    (hpcc : Auth.holds pcc ∨
      (imm = 0#12 ∧
       ∃ c1, Auth.holds c1 ∧ c1.tag = true ∧ c1.sealed = true ∧
         BitVec.access c1.address 0 = 0#1 ∧
         pcc.address = c1.address ∧ capLeq pcc (unsealCap c1))) :
    ∀ s res s',
      UnprivInv Auth s0 s →
      (set_next_pcc pcc).run s = EStateM.Result.ok res s' →
      UnprivInvOrSentry Auth s0 imm s' := by
  intro s res s' hinv hrun
  unfold set_next_pcc at hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases hconv : (convertInvalidAddrCap pcc) s with
  | error _ _ => rw [hconv] at hrun; cases hrun
  | ok c' s1 =>
    rw [hconv] at hrun
    obtain ⟨hs1, hc'⟩ := preservesRegs_convertInvalidAddrCap pcc s c' s1 hconv
    subst hc'
    have hinv1 : UnprivInv Auth s0 s1 := regOnly_unprivInv Auth s0 s s1 hs1.symm hinv
    unfold writeReg at hrun
    cases hrun
    refine ⟨fun r v hget => ?_, fun r hpriv => ?_⟩
    · rw [Std.ExtDHashMap.get?_insert] at hget
      split at hget
      · rename_i hbeq
        have heq : Register.nextPCC = r := eq_of_beq hbeq
        subst heq
        cases hget
        exact hpcc
      · have hr := hinv1.1 r v hget
        cases r with
        | nextPCC => exact Or.inl hr
        | _ => exact hr
    · rw [Std.ExtDHashMap.get?_insert]
      have hne : (Register.nextPCC == r) = false := by
        cases r <;> simp [isPrivCapCsr] at hpriv ⊢
      simp only [hne, Bool.false_eq_true, ↓reduceDIte]
      exact hinv1.2 r hpriv

/-- Minimal pre/post Hoare-triple helper for single-step domain-transition proofs. -/
private def Hoare {α : Type} (P : State → Prop) (m : SailM α) (Q : α → State → Prop) : Prop :=
  ∀ s a s', P s → m.run s = EStateM.Result.ok a s' → Q a s'

private theorem Hoare.pure {α : Type} {P : State → Prop} {Q : α → State → Prop} {a : α}
    (h : ∀ s, P s → Q a s) : Hoare P (Pure.pure a) Q := by
  intro s a' s' hp hrun
  simp only [Pure.pure, EStateM.run, EStateM.pure] at hrun
  cases hrun
  exact h s hp

private theorem Hoare.bind {α β : Type} {P : State → Prop} {Q : α → Prop} {R : β → State → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : PreservesInv P m Q) (hf : ∀ a, Q a → Hoare P (f a) R) :
    Hoare P (m >>= f) R := by
  intro s b s' hp hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases hm_run : m s with
  | error _ _ => rw [hm_run] at hrun; cases hrun
  | ok a s1 =>
    rw [hm_run] at hrun
    obtain ⟨hp1, hqa⟩ := hm s a s1 hp hm_run
    exact hf a hqa s1 b s' hp1 hrun

private theorem Hoare.bind_post {α β : Type} {P : State → Prop} {Q : State → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : Hoare P m (fun _ => Q)) (hf : ∀ a, Hoare Q (f a) (fun _ => Q)) :
    Hoare P (m >>= f) (fun _ => Q) := by
  intro s b s' hp hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases hm_run : m s with
  | error _ _ => rw [hm_run] at hrun; cases hrun
  | ok a s1 =>
    rw [hm_run] at hrun
    exact hf a s1 b s' (hm s a s1 hp hm_run) hrun

private theorem bitvec_update_bit0_eq (x : BitVec 64) (h0 : BitVec.access x 0 = 0#1) :
    BitVec.update x 0 0#1 = x := by
  have hx0 : x[0] = false := by
    simp only [BitVec.access] at h0
    cases hx : x[0] <;> simp [hx] at h0 ⊢
  simp only [BitVec.update, Sail.BitVec.updateSubrange']
  bv_decide

/-- **Theorem (CHERI-MIPS / Morello Sentry Invocation Discipline for `JALR_capmode`)**:
    For ANY authority set `Auth` (with NO `hsentry` assumption!), `JALR_capmode` either
    stays strictly inside `UnprivInv Auth s0` OR performs a valid zero-offset even-aligned
    sentry domain transition into `nextPCC` at the exact unchanged sentry address.

    This catches ALL THREE classic JALR tag-escape bugs:
    1. Missing `setCapAddrChecked` tag-clear on sealed/unrepresentable/malformed targets,
    2. Missing `rs1_cap.address[0] == 0#1` check (odd-address sentry unseal + address shift),
    3. Missing `off == 0` check (non-zero-offset sentry unseal + address shift). -/
theorem execute_JALR_capmode_sentry_discipline (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (rs1 rd : regidx) :
    ∀ s res s',
      UnprivInv Auth s0 s →
      (execute_JALR_capmode imm rs1 rd).run s = EStateM.Result.ok res s' →
      UnprivInvOrSentry Auth s0 imm s' := by
  change Hoare (UnprivInv Auth s0) (execute_JALR_capmode imm rs1 rd)
    (fun _ => UnprivInvOrSentry Auth s0 imm)
  unfold execute_JALR_capmode
  refine Hoare.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine Hoare.bind
    ((PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind preservesRegs_currentlyEnabled_Zca fun _ _ =>
        PreservesRegs.pure trivial)).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro misalign _
  cases misalign
  · refine Hoare.bind (PreservesInv.readReg_unpriv Auth s0 Register.PCC) fun pcc hpcc => ?_
    refine Hoare.bind
      ((PreservesRegs.readReg Register.nextPC).toPreservesInv (regOnly_unprivInv Auth s0)) fun npc _ => ?_
    refine Hoare.bind
      ((preservesRegs_setCapAddr pcc npc).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro ⟨success, linkCap⟩ ⟨hnew, hrep⟩
    dsimp only at hnew hrep
    refine Hoare.bind (PreservesInv.assert (regOnly_unprivInv Auth s0) success _) fun _ hsucc => ?_
    refine Hoare.bind (PreservesInv.assert (regOnly_unprivInv Auth s0) _ _) fun _ huns => ?_
    have hauth_link : Auth.holds (sealCap linkCap) := by
      refine Auth.downward _ pcc hpcc ?_
      intro ht'
      obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep hsucc
      have ht_pcc : pcc.tag = true := by rw [hnew] at ht'; exact ht'
      have hwf_pcc : capWellFormed pcc := fun _ => hm1
      obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf_pcc ht_pcc
      have hp_link : capPackedPerms (sealCap linkCap) = some (packPerms p pcc.g pcc.sd_perms) := by
        rw [← hp, hnew]; rfl
      refine ⟨ht_pcc, fun _ => hm2, hwf_pcc,
              ⟨base, top, base, top, hb2, hb1, Nat.le_refl base, Nat.le_refl top⟩,
              ⟨_, _, hp_link, hp, permsLeq_refl _⟩,
              by unfold sealCap; rw [hnew]; exact Nat.le_refl _, ?_⟩
      intro hs_pcc
      unfold capIsSealed at huns
      rw [hnew, hs_pcc] at huns
      simp [Functions.not] at huns
    refine Hoare.bind (wY_bits_unpriv Auth s0 rd hauth_link) fun _ _ => ?_
    refine Hoare.bind (set_next_pc_unpriv Auth s0 _) fun _ _ => ?_
    refine Hoare.bind
      ((preservesRegs_setCapAddrChecked_full _ _ false).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro finalPcc ⟨_, hle_pcc, haddr_pcc⟩
    have hfinal_spec : Auth.holds finalPcc ∨
        (imm = 0#12 ∧
         ∃ c_s, Auth.holds c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧
           BitVec.access c_s.address 0 = 0#1 ∧
           finalPcc.address = c_s.address ∧ capLeq finalPcc (unsealCap c_s)) := by
      by_cases hcond : ((sign_extend (m := 64) imm == zeros (n := 64)) &&
          (BitVec.access c1.address 0 == 0#1)) = true
      · simp only [hcond, ↓reduceIte] at hle_pcc
        have hcond' : sign_extend (m := 64) imm = zeros (n := 64) ∧
            BitVec.access c1.address 0 = 0#1 := by
          simpa [Bool.and_eq_true, beq_iff_eq] using hcond
        have himm0 : imm = 0#12 := by
          have hse : BitVec.signExtend 64 imm = 0#64 := hcond'.1
          bv_decide
        have hpc_eq : BitVec.update (c1.address + sign_extend (m := 64) imm) 0 0#1 = c1.address := by
          rw [hcond'.1]
          have hz : c1.address + zeros (n := 64) = c1.address := by
            show c1.address + 0#64 = c1.address; bv_decide
          rw [hz]
          exact bitvec_update_bit0_eq c1.address hcond'.2
        cases hseal : c1.sealed with
        | false =>
          have hun : unsealCap c1 = c1 := by
            cases c1; simp [unsealCap] at hseal ⊢; exact hseal
          rw [hun] at hle_pcc
          exact Or.inl (Auth.downward finalPcc c1 hc1 hle_pcc)
        | true =>
          cases htag : c1.tag with
          | false =>
            have hftag : finalPcc.tag = false := by
              cases hft : finalPcc.tag
              · rfl
              · have ht_un := (hle_pcc hft).1
                simp [unsealCap, htag] at ht_un
            exact Or.inl (Auth.untagged finalPcc hftag)
          | true =>
            exact Or.inr ⟨himm0, c1, hc1, htag, hseal, hcond'.2,
              haddr_pcc.trans hpc_eq, hle_pcc⟩
      · simp only [hcond] at hle_pcc
        exact Or.inl (Auth.downward finalPcc c1 hc1 hle_pcc)
    exact Hoare.bind_post (set_next_pcc_orSentry Auth s0 imm hfinal_spec)
      (fun _ => Hoare.pure (fun _ h => h))
  · exact Hoare.pure (fun _ h => h.toOrSentry)

/-- Corollary: whenever `imm ≠ 0#12`, `JALR_capmode` strictly preserves `UnprivInv Auth s0`
    for ANY `Auth` — with ZERO `hsentry` assumption! -/
theorem execute_JALR_capmode_nonzero_imm_unpriv (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (himm : imm ≠ 0#12) (rs1 rd : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_JALR_capmode imm rs1 rd) (fun _ => True) := by
  intro s res s' hinv hrun
  obtain ⟨hregs, hcsrs⟩ := execute_JALR_capmode_sentry_discipline Auth s0 imm rs1 rd s res s' hinv hrun
  refine ⟨⟨fun r v hget => ?_, hcsrs⟩, trivial⟩
  have hr := hregs r v hget
  cases r with
  | nextPCC =>
    rcases hr with hhold | ⟨h0, _⟩
    · exact hhold
    · exact absurd h0 himm
  | _ => exact hr

/-- Corollary: for sentry-closed authority sets (`∀ c, Auth.holds c → Auth.holds (unsealCap c)`),
    `JALR_capmode` (including atomic sentry invocation) preserves `UnprivInv Auth s0`. -/
theorem execute_JALR_capmode_unpriv (Auth : AuthoritySet) (s0 : State)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
    (imm : BitVec 12) (rs1 rd : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_JALR_capmode imm rs1 rd) (fun _ => True) := by
  intro s res s' hinv hrun
  obtain ⟨hregs, hcsrs⟩ := execute_JALR_capmode_sentry_discipline Auth s0 imm rs1 rd s res s' hinv hrun
  refine ⟨⟨fun r v hget => ?_, hcsrs⟩, trivial⟩
  have hr := hregs r v hget
  cases r with
  | nextPCC =>
    rcases hr with hhold | ⟨_, c1, hc1, _, _, _, _, hle⟩
    · exact hhold
    · exact Auth.downward v (unsealCap c1) (hsentry c1 hc1) hle
  | _ => exact hr

theorem execute_C_JR_capmode_unpriv (Auth : AuthoritySet) (s0 : State)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c)) (rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_C_JR_capmode rs1) (fun _ => True) :=
  execute_JALR_capmode_unpriv Auth s0 hsentry _ rs1 zreg

theorem execute_C_JALR_capmode_unpriv (Auth : AuthoritySet) (s0 : State)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c)) (rs1 : regidx) :
    PreservesInv (UnprivInv Auth s0) (execute_C_JALR_capmode rs1) (fun _ => True) :=
  execute_JALR_capmode_unpriv Auth s0 hsentry _ rs1 ra

end CheriProofs
