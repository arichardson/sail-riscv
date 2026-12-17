import CheriProofs.MemorySafety

/-!
# Reachable Capability Monotonicity & System Register Isolation (Properties 2 & 3)

This module proves **Property 2 (Reachable Capability Monotonicity)** and
**Property 3 (System Register Isolation)** from CHERI-MIPS (IEEE S&P 2020) and
Arm Morello (ESOP 2022, `CHERI_Monotonicity`) for every unprivileged CHERI
instruction in the CHERI-Alliance Sail RISC-V (RV64D) model (`LeanRV64D.RiscvInstsEnd`):

- **Group A — Inspection & untagged construction (12)**:
  `YTYPER`, `YTOPR`, `YTAGR`, `YSS`, `YPERMR`, `YMODER`, `YLENR`, `YHIR`,
  `YEQ`, `YBASER`, `YAMASK`, `YHIW`
- **Group B — Copy & address manipulation (9)**:
  `YMV`, `C_YMV`, `YADDRW`, `YADDI`, `C_ADDI4SPN_capmode`, `C_ADDI16SP_capmode`,
  `YADD`, `ZBA_Y_RTYPE`, `ZBA_Y_RTYPEUW`
- **Group C — Sealing, building, unsealing (3)**: `YSEALE`, `YBLD`, `YUNSEALS`
- **Group D — Mode & permission narrowing (3)**: `YMODEW`, `YMODESW`, `YPERMC`
- **Group E — Bounds narrowing (3)**: `YBNDSWI`, `YBNDSW`, `YBNDSRW`
- **Group F — Control-flow & PC-relative (6)**:
  `AUIPC_capmode`, `JAL_capmode`, `C_JAL_capmode`, `JALR_capmode`,
  `C_JR_capmode`, `C_JALR_capmode`

Each instruction is proved **once** generically over `U : UnprivCapInv`, yielding
both `*_wf` (`StateWellFormed`) and `*_unpriv` (`UnprivInv Auth s0`) as one-line corollaries.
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
    unfold getArchPermsLegalized; simp only [bind_assoc]
    refine PreservesRegs.bind (preservesRegs_getArchPerms c) fun optP hoptP => ?_
    cases optP with
    | none => simp only [pure_bind]; exact PreservesRegs.pure fun _ => by rw [hoptP] at hm; cases hm
    | some _ => simp only [pure_bind]; exact PreservesRegs.pure fun _ => hoptP.2
  · simp only [↓reduceIte]; exact PreservesRegs.pure fun h => by cases h

private theorem preservesRegs_getCapLength (c : Capability) :
    PreservesRegs (getCapLength c) (fun _ => True) := by
  unfold getCapLength
  refine PreservesRegs.bind (preservesRegs_getCapBounds c) fun b _ => ?_
  cases b with
  | none => exact PreservesRegs.pure trivial
  | some _ => exact PreservesRegs.bind (PreservesRegs.assert _ _) fun _ _ => PreservesRegs.pure trivial

private theorem preservesRegs_getRepresentableAlignmentMask (len : BitVec 64) :
    PreservesRegs (getRepresentableAlignmentMask len) (fun _ => True) := by
  unfold getRepresentableAlignmentMask; dsimp only; split
  · exact PreservesRegs.bind (PreservesRegs.assert _ _) fun _ _ => PreservesRegs.pure trivial
  · exact PreservesRegs.pure trivial

private theorem preservesRegs_encdec_ybndsw_imm_forwards (uimm9 : BitVec 9) :
    PreservesRegs (encdec_ybndsw_imm_forwards uimm9) (fun _ => True) := by
  unfold encdec_ybndsw_imm_forwards; dsimp only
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

private theorem preservesRegs_currentlyEnabled_Zca :
    PreservesRegs (currentlyEnabled extension.Ext_Zca) (fun _ => True) := by
  have hC : PreservesRegs (currentlyEnabled extension.Ext_C) (fun _ => True) := by
    rw [currentlyEnabled.eq_def]
    exact PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind (PreservesRegs.readReg _) fun _ _ => PreservesRegs.pure trivial)
  rw [currentlyEnabled.eq_def]
  exact PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind hC fun _ _ => PreservesRegs.pure trivial)

/-- Bitwise-ANDing a packed permission word with any mask and unpacking yields
    componentwise subset architectural permissions, `G` bit, and `sd_perms`. -/
theorem unpackPerms_and_sub (p : ArchPerms) (g : BitVec 1) (sd : BitVec 4) (mask : BitVec 64) :
    let (p', g', sd') := unpackPerms (packPerms p g sd &&& mask)
    archPermsLeq p' p = true ∧ (g' &&& g) = g' ∧ (sd' &&& sd) = sd' ∧ g'.toNat ≤ g.toNat := by
  have hsdp : ∀ v : BitVec 64, _get_BitPerms_SDP v = BitVec.extractLsb' 6 4 v := fun _ => rfl
  rw [packPerms_eq_bv]
  rcases p with ⟨r, w, c, x, lm, sl, lg, asr⟩
  dsimp only [unpackPerms, archPermsLeq]; rw [hsdp]
  dsimp only [_get_BitPerms_ASR, _get_BitPerms_X, _get_BitPerms_R,
              _get_BitPerms_W, _get_BitPerms_C, _get_BitPerms_LM, _get_BitPerms_SL,
              _get_BitPerms_LG, _get_BitPerms_G, Sail.BitVec.extractLsb, BitVec.extractLsb]
  have h1 : ∀ (a b : BitVec 1), (a &&& b) = a → a.toNat ≤ b.toNat := by decide
  have hbb : ∀ (x : BitVec 1), bool_bits_backwards x = (x == 1#1) := by decide
  refine ⟨by simp only [hbb]; bv_decide, by bv_decide, by bv_decide, h1 _ _ (by bv_decide)⟩

/-- Sealing a capability (`sealCap`) never increases authority (`capLeq (sealCap c) c`). -/
theorem capLeq_sealCap {c : Capability} (hwf : capWellFormed c)
    (hb : c.tag = true → ∃ b t, capBounds c = some (b, t)) :
    capLeq (sealCap c) c := by
  intro ht
  obtain ⟨b, t, hbt⟩ := hb ht
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  exact ⟨ht, fun ht' => hwf ht', hwf,
         ⟨b, t, b, t, hbt, hbt, Nat.le_refl b, Nat.le_refl t⟩,
         ⟨_, _, hp, hp, permsLeq_refl _⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩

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
  exact fun _ => ⟨ht1, fun _ => hm0, fun _ => hm1,
    ⟨b0, t0, b1, t1, hb0, hb1, hbl, htu⟩, ⟨p0, p1, hp0, hp1, hpleq⟩,
    hgle, fun hs1 => by rw [huns1] at hs1; cases hs1⟩

/-- Helper: sealing a representable unsealed `setCapAddr pcc npc` result satisfies `U.cap`. -/
private theorem cap_sealCap_linkCap (U : UnprivCapInv) {pcc linkCap : Capability} {addr : BitVec 64}
    (hpcc : U.cap pcc)
    (hnew : linkCap = { pcc with address := addr })
    (hrep : ∃ base top, capBounds pcc = some (base, top) ∧ capBounds linkCap = some (base, top) ∧
      capIsMalformed pcc = false ∧ capIsMalformed linkCap = false)
    (huns : Functions.not (capIsSealed linkCap) = true) :
    U.cap (sealCap linkCap) := by
  obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep
  refine U.downward hpcc (fun _ => hm2) fun ht' => ?_
  have ht_pcc : pcc.tag = true := by rw [hnew] at ht'; exact ht'
  have hwf_pcc : capWellFormed pcc := fun _ => hm1
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf_pcc ht_pcc
  have hp_link : capPackedPerms (sealCap linkCap) = some (packPerms p pcc.g pcc.sd_perms) := by
    rw [← hp, hnew]; rfl
  refine ⟨ht_pcc, fun _ => hm2, hwf_pcc,
          ⟨base, top, base, top, hb2, hb1, Nat.le_refl base, Nat.le_refl top⟩,
          ⟨_, _, hp_link, hp, permsLeq_refl _⟩,
          by unfold sealCap; rw [hnew]; exact Nat.le_refl _, fun hs_pcc => ?_⟩
  unfold capIsSealed at huns; rw [hnew, hs_pcc] at huns; simp [Functions.not] at huns

/-! ### 2. Group A: Inspection & Untagged Construction Instructions (12 instructions) -/

private theorem execute_YTYPER_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YTYPER rd rs1) (fun _ => True) := by
  unfold execute_YTYPER
  exact PreservesInv.bind (U.rY_bits rs1) fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YTAGR_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YTAGR rd rs1) (fun _ => True) := by
  unfold execute_YTAGR
  exact PreservesInv.bind (U.rY_bits rs1) fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YHIR_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YHIR rd rs1) (fun _ => True) := by
  unfold execute_YHIR
  exact PreservesInv.bind (U.rY_bits rs1) fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YEQ_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YEQ rd rs1 rs2) (fun _ => True) := by
  unfold execute_YEQ
  exact PreservesInv.bind (U.rY_bits rs1) fun _ _ =>
    PreservesInv.bind (U.rY_bits rs2) fun _ _ => PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YTOPR_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YTOPR rd rs1) (fun _ => True) := by
  unfold execute_YTOPR
  refine PreservesInv.bind (U.rY_bits rs1) fun c _ => ?_
  refine PreservesInv.bind (U.lift (PreservesRegs.bind (preservesRegs_getCapBounds c) fun b _ =>
    by cases b <;> exact PreservesRegs.pure (Q := fun _ => True) trivial)) fun _ _ => ?_
  exact PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YSS_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YSS rd rs1 rs2) (fun _ => True) := by
  unfold execute_YSS
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 _ => PreservesInv.bind (U.rY_bits rs2) fun c2 _ => ?_
  refine PreservesInv.bind (U.lift (PreservesRegs.andM (PreservesRegs.pure trivial)
    ((preservesRegs_capIsSubset c2 c1).weaken fun _ _ => trivial))) fun _ _ => ?_
  exact PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YPERMR_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YPERMR rd rs1) (fun _ => True) := by
  unfold execute_YPERMR
  exact PreservesInv.bind (U.rY_bits rs1) fun c _ =>
    PreservesInv.bind (U.lift (preservesRegs_getCapPermsLegalized c)) fun _ _ =>
      PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YMODER_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YMODER rd rs1) (fun _ => True) := by
  unfold execute_YMODER
  exact PreservesInv.bind (U.rY_bits rs1) fun c _ =>
    PreservesInv.bind (U.lift (preservesRegs_getCapMode c)) fun _ _ =>
      PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YLENR_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YLENR rd rs1) (fun _ => True) := by
  unfold execute_YLENR
  exact PreservesInv.bind (U.rY_bits rs1) fun c _ =>
    PreservesInv.bind (U.lift (preservesRegs_getCapLength c)) fun _ _ =>
      PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YBASER_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YBASER rd rs1) (fun _ => True) := by
  unfold execute_YBASER
  refine PreservesInv.bind (U.rY_bits rs1) fun c _ => ?_
  refine PreservesInv.bind (U.lift (PreservesRegs.bind (preservesRegs_getCapBoundsBits c) fun b _ =>
    by cases b <;> exact PreservesRegs.pure (Q := fun _ => True) trivial)) fun _ _ => ?_
  exact PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YAMASK_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YAMASK rd rs1) (fun _ => True) := by
  unfold execute_YAMASK
  exact PreservesInv.bind (U.lift (preservesRegs_rX_bits rs1)) fun len _ =>
    PreservesInv.bind (U.lift (preservesRegs_getRepresentableAlignmentMask len)) fun _ _ =>
      PreservesInv.bind (U.wX_bits rd _) fun _ _ => PreservesInv.pure trivial

private theorem execute_YHIW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YHIW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YHIW
  exact PreservesInv.bind (U.lift (preservesRegs_rX_bits rs1)) fun _ _ =>
    PreservesInv.bind (U.lift (preservesRegs_rX_bits rs2)) fun _ _ =>
      PreservesInv.bind (U.wY_bits rd (U.untagged _ rfl)) fun _ _ => PreservesInv.pure trivial

theorem execute_YTYPER_wf (rd rs1 : regidx) : PreservesWF (execute_YTYPER rd rs1) (fun _ => True) := execute_YTYPER_inv .wf rd rs1
theorem execute_YTYPER_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YTYPER rd rs1) (fun _ => True) := execute_YTYPER_inv (.unpriv Auth s0) rd rs1
theorem execute_YTAGR_wf (rd rs1 : regidx) : PreservesWF (execute_YTAGR rd rs1) (fun _ => True) := execute_YTAGR_inv .wf rd rs1
theorem execute_YTAGR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YTAGR rd rs1) (fun _ => True) := execute_YTAGR_inv (.unpriv Auth s0) rd rs1
theorem execute_YHIR_wf (rd rs1 : regidx) : PreservesWF (execute_YHIR rd rs1) (fun _ => True) := execute_YHIR_inv .wf rd rs1
theorem execute_YHIR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YHIR rd rs1) (fun _ => True) := execute_YHIR_inv (.unpriv Auth s0) rd rs1
theorem execute_YEQ_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YEQ rd rs1 rs2) (fun _ => True) := execute_YEQ_inv .wf rd rs1 rs2
theorem execute_YEQ_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YEQ rd rs1 rs2) (fun _ => True) := execute_YEQ_inv (.unpriv Auth s0) rd rs1 rs2
theorem execute_YTOPR_wf (rd rs1 : regidx) : PreservesWF (execute_YTOPR rd rs1) (fun _ => True) := execute_YTOPR_inv .wf rd rs1
theorem execute_YTOPR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YTOPR rd rs1) (fun _ => True) := execute_YTOPR_inv (.unpriv Auth s0) rd rs1
theorem execute_YSS_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YSS rd rs1 rs2) (fun _ => True) := execute_YSS_inv .wf rd rs1 rs2
theorem execute_YSS_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YSS rd rs1 rs2) (fun _ => True) := execute_YSS_inv (.unpriv Auth s0) rd rs1 rs2
theorem execute_YPERMR_wf (rd rs1 : regidx) : PreservesWF (execute_YPERMR rd rs1) (fun _ => True) := execute_YPERMR_inv .wf rd rs1
theorem execute_YPERMR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YPERMR rd rs1) (fun _ => True) := execute_YPERMR_inv (.unpriv Auth s0) rd rs1
theorem execute_YMODER_wf (rd rs1 : regidx) : PreservesWF (execute_YMODER rd rs1) (fun _ => True) := execute_YMODER_inv .wf rd rs1
theorem execute_YMODER_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YMODER rd rs1) (fun _ => True) := execute_YMODER_inv (.unpriv Auth s0) rd rs1
theorem execute_YLENR_wf (rd rs1 : regidx) : PreservesWF (execute_YLENR rd rs1) (fun _ => True) := execute_YLENR_inv .wf rd rs1
theorem execute_YLENR_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YLENR rd rs1) (fun _ => True) := execute_YLENR_inv (.unpriv Auth s0) rd rs1
theorem execute_YBASER_wf (rd rs1 : regidx) : PreservesWF (execute_YBASER rd rs1) (fun _ => True) := execute_YBASER_inv .wf rd rs1
theorem execute_YBASER_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YBASER rd rs1) (fun _ => True) := execute_YBASER_inv (.unpriv Auth s0) rd rs1
theorem execute_YAMASK_wf (rd rs1 : regidx) : PreservesWF (execute_YAMASK rd rs1) (fun _ => True) := execute_YAMASK_inv .wf rd rs1
theorem execute_YAMASK_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YAMASK rd rs1) (fun _ => True) := execute_YAMASK_inv (.unpriv Auth s0) rd rs1
theorem execute_YHIW_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YHIW rd rs1 rs2) (fun _ => True) := execute_YHIW_inv .wf rd rs1 rs2
theorem execute_YHIW_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YHIW rd rs1 rs2) (fun _ => True) := execute_YHIW_inv (.unpriv Auth s0) rd rs1 rs2

/-! ### 3. Group B: Copy & Address Manipulation (9 instructions) -/

private theorem execute_YMV_inv (U : UnprivCapInv) (rd rs1 : regidx) :
    PreservesInv U.inv (execute_YMV rd rs1) (fun _ => True) := by
  unfold execute_YMV
  exact PreservesInv.bind (U.rY_bits rs1) fun _ hc => PreservesInv.bind (U.wY_bits rd hc) fun _ _ => PreservesInv.pure trivial

private theorem execute_YADDRW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YADDRW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YADDRW
  exact PreservesInv.bind (U.rY_bits rs1) fun c hc =>
    PreservesInv.bind (U.lift (preservesRegs_rX_bits rs2)) fun addr _ =>
      PreservesInv.bind (U.lift (preservesRegs_setCapAddrChecked c addr false)) fun _ ⟨hwf, hle⟩ =>
        PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hle)) fun _ _ => PreservesInv.pure trivial

private theorem execute_YADDI_inv (U : UnprivCapInv) (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesInv U.inv (execute_YADDI rd rs1 imm) (fun _ => True) := by
  unfold execute_YADDI
  exact PreservesInv.bind (U.rY_bits rs1) fun c hc =>
    PreservesInv.bind (U.lift (preservesRegs_incCapAddrChecked c _)) fun _ ⟨hwf, hle⟩ =>
      PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hle)) fun _ _ => PreservesInv.pure trivial

private theorem execute_YADD_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YADD rd rs1 rs2) (fun _ => True) := by
  unfold execute_YADD
  exact PreservesInv.bind (U.rY_bits rs1) fun c hc =>
    PreservesInv.bind (U.lift (preservesRegs_rX_bits rs2)) fun delta _ =>
      PreservesInv.bind (U.lift (preservesRegs_incCapAddrChecked c delta)) fun _ ⟨hwf, hle⟩ =>
        PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hle)) fun _ _ => PreservesInv.pure trivial

private theorem execute_ZBA_Y_RTYPE_inv (U : UnprivCapInv) (rs2 rs1 rd : regidx) (op : brop_zba_y) :
    PreservesInv U.inv (execute_ZBA_Y_RTYPE rs2 rs1 rd op) (fun _ => True) := by
  unfold execute_ZBA_Y_RTYPE
  exact PreservesInv.bind (U.lift (preservesRegs_rX_bits rs1)) fun _ _ =>
    PreservesInv.bind (U.rY_bits rs2) fun c hc =>
      PreservesInv.bind (U.lift (preservesRegs_incCapAddrChecked c _)) fun _ ⟨hwf, hle⟩ =>
        PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hle)) fun _ _ => PreservesInv.pure trivial

private theorem execute_ZBA_Y_RTYPEUW_inv (U : UnprivCapInv) (rs2 rs1 rd : regidx) (op : bropw_zba_y) :
    PreservesInv U.inv (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op) (fun _ => True) := by
  unfold execute_ZBA_Y_RTYPEUW
  exact PreservesInv.bind (U.lift (preservesRegs_rX_bits rs1)) fun _ _ =>
    PreservesInv.bind (U.rY_bits rs2) fun c hc =>
      PreservesInv.bind (U.lift (preservesRegs_incCapAddrChecked c _)) fun _ ⟨hwf, hle⟩ =>
        PreservesInv.bind (U.wY_bits rd (U.downward hc hwf hle)) fun _ _ => PreservesInv.pure trivial

theorem execute_YMV_wf (rd rs1 : regidx) : PreservesWF (execute_YMV rd rs1) (fun _ => True) := execute_YMV_inv .wf rd rs1
theorem execute_YMV_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YMV rd rs1) (fun _ => True) := execute_YMV_inv (.unpriv Auth s0) rd rs1
theorem execute_C_YMV_wf (rd rs2 : regidx) : PreservesWF (execute_C_YMV rd rs2) (fun _ => True) := execute_YMV_wf rd rs2
theorem execute_C_YMV_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_C_YMV rd rs2) (fun _ => True) := execute_YMV_unpriv Auth s0 rd rs2
theorem execute_YADDRW_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YADDRW rd rs1 rs2) (fun _ => True) := execute_YADDRW_inv .wf rd rs1 rs2
theorem execute_YADDRW_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YADDRW rd rs1 rs2) (fun _ => True) := execute_YADDRW_inv (.unpriv Auth s0) rd rs1 rs2
theorem execute_YADDI_wf (rd rs1 : regidx) (imm : BitVec 12) : PreservesWF (execute_YADDI rd rs1 imm) (fun _ => True) := execute_YADDI_inv .wf rd rs1 imm
theorem execute_YADDI_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 : regidx) (imm : BitVec 12) : PreservesInv (UnprivInv Auth s0) (execute_YADDI rd rs1 imm) (fun _ => True) := execute_YADDI_inv (.unpriv Auth s0) rd rs1 imm
theorem execute_C_ADDI4SPN_capmode_wf (rdc : cregidx) (nzuimm : BitVec 10) : PreservesWF (execute_C_ADDI4SPN_capmode rdc nzuimm) (fun _ => True) := execute_YADDI_wf _ sp _
theorem execute_C_ADDI4SPN_capmode_unpriv (Auth : AuthoritySet) (s0 : State) (rdc : cregidx) (nzuimm : BitVec 10) : PreservesInv (UnprivInv Auth s0) (execute_C_ADDI4SPN_capmode rdc nzuimm) (fun _ => True) := execute_YADDI_unpriv Auth s0 _ sp _
theorem execute_C_ADDI16SP_capmode_wf (nzimm : BitVec 10) : PreservesWF (execute_C_ADDI16SP_capmode nzimm) (fun _ => True) := execute_YADDI_wf sp sp _
theorem execute_C_ADDI16SP_capmode_unpriv (Auth : AuthoritySet) (s0 : State) (nzimm : BitVec 10) : PreservesInv (UnprivInv Auth s0) (execute_C_ADDI16SP_capmode nzimm) (fun _ => True) := execute_YADDI_unpriv Auth s0 sp sp _
theorem execute_YADD_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YADD rd rs1 rs2) (fun _ => True) := execute_YADD_inv .wf rd rs1 rs2
theorem execute_YADD_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YADD rd rs1 rs2) (fun _ => True) := execute_YADD_inv (.unpriv Auth s0) rd rs1 rs2
theorem execute_ZBA_Y_RTYPE_wf (rs2 rs1 rd : regidx) (op : brop_zba_y) : PreservesWF (execute_ZBA_Y_RTYPE rs2 rs1 rd op) (fun _ => True) := execute_ZBA_Y_RTYPE_inv .wf rs2 rs1 rd op
theorem execute_ZBA_Y_RTYPE_unpriv (Auth : AuthoritySet) (s0 : State) (rs2 rs1 rd : regidx) (op : brop_zba_y) : PreservesInv (UnprivInv Auth s0) (execute_ZBA_Y_RTYPE rs2 rs1 rd op) (fun _ => True) := execute_ZBA_Y_RTYPE_inv (.unpriv Auth s0) rs2 rs1 rd op
theorem execute_ZBA_Y_RTYPEUW_wf (rs2 rs1 rd : regidx) (op : bropw_zba_y) : PreservesWF (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op) (fun _ => True) := execute_ZBA_Y_RTYPEUW_inv .wf rs2 rs1 rd op
theorem execute_ZBA_Y_RTYPEUW_unpriv (Auth : AuthoritySet) (s0 : State) (rs2 rs1 rd : regidx) (op : bropw_zba_y) : PreservesInv (UnprivInv Auth s0) (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op) (fun _ => True) := execute_ZBA_Y_RTYPEUW_inv (.unpriv Auth s0) rs2 rs1 rd op

/-! ### 4. Group C: Sealing, Building, and Unsealing (`YSEALE`, `YBLD`, `YUNSEALS`) -/

private theorem execute_YSEALE_inv (U : UnprivCapInv) (rd rs2 : regidx) :
    PreservesInv U.inv (execute_YSEALE rd rs2) (fun _ => True) := by
  unfold execute_YSEALE
  refine PreservesInv.bind (U.rY_bits rs2) fun c hc => ?_
  have hc' : U.cap (sealCap (clearTagIf c (capIsSealed c || capIsMalformed c))) := by
    cases hcond : (capIsSealed c || capIsMalformed c)
    · have h1 : clearTagIf c false = c := by simp [clearTagIf, Functions.not]
      rw [h1]
      exact U.downwardOf _ c hc (fun hwf => hwf) fun hwf hb => capLeq_sealCap hwf hb
    · exact U.untagged _ (by simp [sealCap, clearTagIf, Functions.not])
  exact PreservesInv.bind (U.wY_bits rd hc') fun _ _ => PreservesInv.pure trivial

private theorem execute_YBLD_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YBLD rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBLD
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 => PreservesInv.bind (U.rY_bits rs2) fun c2 _ => ?_
  refine PreservesInv.bind (U.lift (PreservesRegs.andM_both (PreservesRegs.pure id) fun _ =>
    PreservesRegs.andM_both (PreservesRegs.pure id) fun _ => preservesRegs_capIsSubset c2 c1)) fun tag htag => ?_
  have hc' : U.cap { c2 with tag := tag } := by
    cases tag
    · exact U.untagged _ rfl
    · obtain ⟨ht1, huns1, hsub⟩ := htag rfl
      have huns1' : c1.sealed = false := by unfold capIsSealed at huns1; simpa [Functions.not] using huns1
      exact U.downward hc1 (fun _ => hsub.1) (capLeq_of_capIsSubset ht1 huns1' hsub)
  exact PreservesInv.bind (U.wY_bits rd hc') fun _ _ => PreservesInv.pure trivial

private theorem execute_YUNSEALS_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YUNSEALS rd rs1 rs2) (fun _ => True) := by
  unfold execute_YUNSEALS
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 => PreservesInv.bind (U.rY_bits rs2) fun c2 _ => ?_
  refine PreservesInv.bind (U.lift (PreservesRegs.andM_both (PreservesRegs.pure id) fun _ =>
    PreservesRegs.andM_both (PreservesRegs.pure id) fun _ =>
    PreservesRegs.andM_both (PreservesRegs.pure id) fun _ =>
    PreservesRegs.andM_both (PreservesRegs.pure id) fun _ =>
      preservesRegs_capIsSubset { c2 with sealed := false } c1)) fun tag htag => ?_
  have hc' : U.cap { { c2 with sealed := false } with tag := tag } := by
    cases tag
    · exact U.untagged _ rfl
    · obtain ⟨ht1, _, huns1, _, hsub⟩ := htag rfl
      have huns1' : c1.sealed = false := by unfold capIsSealed at huns1; simpa [Functions.not] using huns1
      exact U.downward hc1 (fun _ => hsub.1) (capLeq_of_capIsSubset ht1 huns1' hsub)
  exact PreservesInv.bind (U.wY_bits rd hc') fun _ _ => PreservesInv.pure trivial

theorem execute_YSEALE_wf (rd rs2 : regidx) : PreservesWF (execute_YSEALE rd rs2) (fun _ => True) := execute_YSEALE_inv .wf rd rs2
theorem execute_YSEALE_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YSEALE rd rs2) (fun _ => True) := execute_YSEALE_inv (.unpriv Auth s0) rd rs2
theorem execute_YBLD_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YBLD rd rs1 rs2) (fun _ => True) := execute_YBLD_inv .wf rd rs1 rs2
theorem execute_YBLD_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YBLD rd rs1 rs2) (fun _ => True) := execute_YBLD_inv (.unpriv Auth s0) rd rs1 rs2
theorem execute_YUNSEALS_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YUNSEALS rd rs1 rs2) (fun _ => True) := execute_YUNSEALS_inv .wf rd rs1 rs2
theorem execute_YUNSEALS_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YUNSEALS rd rs1 rs2) (fun _ => True) := execute_YUNSEALS_inv (.unpriv Auth s0) rd rs1 rs2

/-! ### 5. Group D: Mode & Permission Narrowing (`YMODEW`, `YMODESW`, `YPERMC`) -/

private theorem execute_YMODEW_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YMODEW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YMODEW
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind (U.lift (preservesRegs_rX_bits rs2)) fun _ _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (U.lift (preservesRegs_canX _)) fun _ _ => ?_
  have hc1' := U.clearTagIf_cap hc1 (capIsSealed c1 || capIsMalformed c1)
  split
  · refine PreservesInv.bind (U.lift (preservesRegs_setCapMode _ _)) fun newCap ⟨hwf_imp, hle_imp⟩ => ?_
    exact PreservesInv.bind (U.wY_bits rd (U.downwardOf newCap _ hc1' hwf_imp hle_imp)) fun _ _ => PreservesInv.pure trivial
  · exact PreservesInv.bind (U.wY_bits rd hc1') fun _ _ => PreservesInv.pure trivial

private theorem execute_YMODESW_inv (U : UnprivCapInv) (mode : PointerMode) :
    PreservesInv U.inv (execute_YMODESW mode) (fun _ => True) := by
  unfold execute_YMODESW; simp only [bind_assoc]
  refine PreservesInv.bind U.readPCC fun pcc _ => ?_
  refine PreservesInv.bind (U.lift (preservesRegs_getCapMode pcc)) fun _ _ => ?_
  split
  · simp only [bind_assoc]
    refine PreservesInv.bind U.readPCC fun pcc2 hpcc2 => ?_
    refine PreservesInv.bind (U.lift (preservesRegs_setCapMode pcc2 mode)) fun newPcc ⟨hwf_imp, hle_imp⟩ => ?_
    exact PreservesInv.bind (U.set_next_pcc (U.downwardOf newPcc pcc2 hpcc2 hwf_imp hle_imp)) fun _ _ => PreservesInv.pure trivial
  · simp only [pure_bind]; exact PreservesInv.pure trivial

/-- `YPERMC` clears permission bits via `old_perms &&& ~~~rs2_val`, which is strictly
    authority-reducing and preserves well-formedness. -/
private theorem execute_YPERMC_inv (U : UnprivCapInv) (rd rs1 rs2 : regidx) :
    PreservesInv U.inv (execute_YPERMC rd rs1 rs2) (fun _ => True) := by
  unfold execute_YPERMC
  refine PreservesInv.bind (U.rY_bits rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind (U.lift (preservesRegs_rX_bits rs2)) fun mask _ => ?_
  refine PreservesInv.bind (U.lift (preservesRegs_getCapPermsLegalized c1)) fun oldPerms holdPerms => ?_
  unfold setArchPerms; simp only [bind_assoc]
  refine PreservesInv.bind (U.lift (preservesRegs_getCapMode c1)) fun mode _ => ?_
  refine PreservesInv.bind (U.lift (preservesRegs_setCapPermsAndMode c1 _ mode)) fun c' ⟨heq, _, hwf_imp, hpack'⟩ => ?_
  simp only [pure_bind]
  let new_ap := (unpackPerms (oldPerms &&& Complement.complement mask)).1
  let new_g := (unpackPerms (oldPerms &&& Complement.complement mask)).2.1
  let new_sd := (unpackPerms (oldPerms &&& Complement.complement mask)).2.2
  let finalCap := clearTagIf { c' with g := new_g, sd_perms := new_sd }
    ((capIsSealed c1 && ((c'.ap_p != c1.ap_p) || (new_sd != c1.sd_perms))) || capIsMalformed c1)
  have hcap' : U.cap finalCap := by
    refine U.downwardOf finalCap c1 hc1 (fun _ ht' => ?_) (fun _ hb ht' => ?_)
    · unfold finalCap clearTagIf at ht'
      simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht'
      exact hwf_imp (fun _ => ht'.2.2) ht'.1
    · unfold finalCap clearTagIf at ht'
      simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht'
      obtain ⟨ht_c', _, hm1⟩ := ht'
      have ht1 : c1.tag = true := by rw [heq] at ht_c'; exact ht_c'
      have hwf1 : capWellFormed c1 := fun _ => hm1
      have hm_c' : capIsMalformed c' = false := hwf_imp hwf1 ht_c'
      obtain ⟨b, t, hbt⟩ := hb ht1
      obtain ⟨p1, hp1, _⟩ := capPackedPerms_some_of_wf hwf1 ht1
      have hold_eq : oldPerms = packPerms p1 c1.g c1.sd_perms := by
        have h1 := holdPerms hm1; rw [hp1] at h1; exact (Option.some.inj h1).symm
      have hsub := unpackPerms_and_sub p1 c1.g c1.sd_perms (Complement.complement mask)
      rw [← hold_eq] at hsub
      obtain ⟨hp_sub, hg_sub, hsd_sub, hgle⟩ := hsub
      have hbt' : capBounds c' = some (b, t) := by
        rw [heq, capBounds_with_ap_p c1 c'.ap_p hm1 (by rwa [← heq]), hbt]
      have htrans : ∀ {a b c : ArchPerms}, archPermsLeq a b = true → archPermsLeq b c = true → archPermsLeq a c = true := by
        intro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩; simp only [archPermsLeq]; bv_decide
      have hp_final : capPackedPerms finalCap = some (packPerms (legalizePermsAndMode new_ap mode).1 new_g new_sd) := by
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
              dsimp only at hpc'; rw [show c'.g = c1.g by rw [heq], show c'.sd_perms = c1.sd_perms by rw [heq]] at hpc'
              exact packPerms_inj (Option.some.inj hpc')
            rw [hp_eq] at hget
            change (match (getArchPerms c').run default with | .ok (some p) _ => some (packPerms p new_g new_sd) | _ => none) = _
            rw [hget]
      exact ⟨ht1, fun _ => hm_c', hwf1, ⟨b, t, b, t, hbt', hbt, Nat.le_refl b, Nat.le_refl t⟩,
             ⟨_, _, hp_final, hp1, permsLeq_packPerms (htrans (legalizePermsAndMode_sub new_ap mode) hp_sub) hg_sub hsd_sub⟩,
             hgle, fun hs1 => by unfold finalCap clearTagIf; dsimp only; rw [heq]; exact ⟨hs1, rfl⟩⟩
  exact PreservesInv.bind (U.wY_bits rd hcap') fun _ _ => PreservesInv.pure trivial

theorem execute_YMODEW_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YMODEW rd rs1 rs2) (fun _ => True) := execute_YMODEW_inv .wf rd rs1 rs2
theorem execute_YMODEW_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YMODEW rd rs1 rs2) (fun _ => True) := execute_YMODEW_inv (.unpriv Auth s0) rd rs1 rs2
theorem execute_YMODESW_wf (mode : PointerMode) : PreservesWF (execute_YMODESW mode) (fun _ => True) := execute_YMODESW_inv .wf mode
theorem execute_YMODESW_unpriv (Auth : AuthoritySet) (s0 : State) (mode : PointerMode) : PreservesInv (UnprivInv Auth s0) (execute_YMODESW mode) (fun _ => True) := execute_YMODESW_inv (.unpriv Auth s0) mode
theorem execute_YPERMC_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YPERMC rd rs1 rs2) (fun _ => True) := execute_YPERMC_inv .wf rd rs1 rs2
theorem execute_YPERMC_unpriv (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YPERMC rd rs1 rs2) (fun _ => True) := execute_YPERMC_inv (.unpriv Auth s0) rd rs1 rs2

/-! ### 6. Group E: Bounds Narrowing (`YBNDSWI`, `YBNDSW`, `YBNDSRW`) -/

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
    simp only [hm_c, show capIsMalformed (clearTagIf newCap _) = false from hm_new,
               Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure] at hget ⊢
    rw [show (clearTagIf newCap _).ap_p = c.ap_p from hfields.2.1,
        show (clearTagIf newCap _).g = c.g from hfields.2.2.1,
        show (clearTagIf newCap _).sd_perms = c.sd_perms from hfields.2.2.2.1]
    cases hdec : (ap_p_decode c.ap_p) default with
    | error _ _ => rw [hdec] at hget; cases hget
    | ok _ _ => rw [hdec] at hget; cases hget; rfl
  refine ⟨ht_c, fun _ => hm_new, hwf_c, ⟨b1, t1, b2, t2, hb1, hb2, hbl, htu⟩,
          ⟨_, _, hp_new, hp, permsLeq_refl _⟩, by unfold clearTagIf; rw [hfields.2.2.1]; exact Nat.le_refl _,
          fun hs_c => by unfold capIsSealed at huns_new; rw [hfields.2.2.2.2, hs_c] at huns_new; cases huns_new⟩

private theorem setCapBounds_fields (c : Capability) (base : BitVec 64) (top : BitVec 65) :
    let newCap := (setCapBounds c base top).2
    newCap.tag = c.tag ∧ newCap.ap_p = c.ap_p ∧ newCap.g = c.g ∧
    newCap.sd_perms = c.sd_perms ∧ newCap.sealed = c.sealed :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem inCapBoundsNoWrap_unpriv (Auth : AuthoritySet) (s0 : State)
    (c1 : Capability) (len : Nat) :
    PreservesInv (UnprivInv Auth s0) (inCapBoundsNoWrap c1 c1.address len)
      (fun inB => inB = true → ∃ s s',
        (inCapBoundsNoWrap c1 c1.address len).run s = EStateM.Result.ok true s') :=
  fun s a s' hinv hrun =>
    ⟨regOnly_unprivInv Auth s0 s s' (preservesRegs_inCapBoundsNoWrap c1 _ _ s a s' hrun).1.symm hinv,
     fun ha => ⟨s, s', ha ▸ hrun⟩⟩

theorem execute_YBNDSRW_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YBNDSRW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBNDSRW
  exact PreservesInv.bind (rY_bits_wf rs1) fun c1 _ =>
    PreservesInv.bind (UnprivCapInv.wf.lift (preservesRegs_rX_bits rs2)) fun _ _ =>
      PreservesInv.bind (PreservesWF.assert _ _) fun _ _ =>
        PreservesInv.bind (UnprivCapInv.wf.lift (preservesRegs_inCapBoundsNoWrap c1 _ _)) fun _ _ =>
          PreservesInv.bind (wY_bits_wf rd (capWellFormed_clearTagIf_malformed_mid _ _ _)) fun _ _ => PreservesInv.pure trivial

theorem execute_YBNDSRW_unpriv (Auth : AuthoritySet) (s0 : State) (hcomp : CheriCompressionProps)
    (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YBNDSRW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBNDSRW
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind ((UnprivCapInv.unpriv Auth s0).lift (preservesRegs_rX_bits rs2)) fun len _ => ?_
  refine PreservesInv.bind (PreservesInv.assert (regOnly_unprivInv Auth s0) _ _) fun _ _ => ?_
  refine PreservesInv.bind (inCapBoundsNoWrap_unpriv Auth s0 c1 _) fun inB hinB => ?_
  refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd ?_) fun _ _ => PreservesInv.pure trivial
  cases inB
  · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
  · obtain ⟨s1, s2, hrun⟩ := hinB rfl
    exact Auth.downward _ c1 hc1 (capLeq_setCapBounds_checked
      (fun hwf ht hm => hcomp.setCapBounds_monotonic c1 _ c1.address len _ s1 s2 hwf ht hrun rfl hm)
      (setCapBounds_fields c1 _ _) (Auth.wellFormed c1 hc1) _)

theorem execute_YBNDSW_wf (rd rs1 rs2 : regidx) : PreservesWF (execute_YBNDSW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBNDSW
  exact PreservesInv.bind (rY_bits_wf rs1) fun c1 _ =>
    PreservesInv.bind (UnprivCapInv.wf.lift (preservesRegs_rX_bits rs2)) fun _ _ =>
      PreservesInv.bind (PreservesWF.assert _ _) fun _ _ =>
        PreservesInv.bind (UnprivCapInv.wf.lift (preservesRegs_inCapBoundsNoWrap c1 _ _)) fun _ _ =>
          PreservesInv.bind (wY_bits_wf rd (capWellFormed_clearTagIf_malformed_mid _ _ _)) fun _ _ => PreservesInv.pure trivial

theorem execute_YBNDSW_unpriv (Auth : AuthoritySet) (s0 : State) (hcomp : CheriCompressionProps)
    (rd rs1 rs2 : regidx) : PreservesInv (UnprivInv Auth s0) (execute_YBNDSW rd rs1 rs2) (fun _ => True) := by
  unfold execute_YBNDSW
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind ((UnprivCapInv.unpriv Auth s0).lift (preservesRegs_rX_bits rs2)) fun len _ => ?_
  refine PreservesInv.bind (PreservesInv.assert (regOnly_unprivInv Auth s0) _ _) fun _ _ => ?_
  refine PreservesInv.bind (inCapBoundsNoWrap_unpriv Auth s0 c1 _) fun inB hinB => ?_
  refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd ?_) fun _ _ => PreservesInv.pure trivial
  cases inB
  · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
  · obtain ⟨s1, s2, hrun⟩ := hinB rfl
    exact Auth.downward _ c1 hc1 (capLeq_setCapBounds_checked
      (fun hwf ht hm => hcomp.setCapBounds_monotonic c1 _ c1.address len _ s1 s2 hwf ht hrun rfl hm)
      (setCapBounds_fields c1 _ _) (Auth.wellFormed c1 hc1) _)

theorem execute_YBNDSWI_wf (rd rs1 : regidx) (uimm9 : BitVec 9) :
    PreservesWF (execute_YBNDSWI rd rs1 uimm9) (fun _ => True) := by
  unfold execute_YBNDSWI
  refine PreservesInv.bind (rY_bits_wf rs1) fun c1 _ => ?_
  refine PreservesInv.bind (UnprivCapInv.wf.lift (PreservesRegs.bind (preservesRegs_encdec_ybndsw_imm_forwards uimm9)
    fun _ _ => PreservesRegs.pure (Q := fun _ => True) trivial)) fun _ _ => ?_
  refine PreservesInv.bind (UnprivCapInv.wf.lift (preservesRegs_inCapBoundsNoWrap c1 _ _)) fun _ _ => ?_
  refine PreservesInv.bind (wY_bits_wf rd fun ht => ?_) fun _ _ => PreservesInv.pure trivial
  unfold clearTagIf at ht
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.or_eq_false_iff] at ht
  exact ht.2.2.2.1

theorem execute_YBNDSWI_unpriv (Auth : AuthoritySet) (s0 : State) (hcomp : CheriCompressionProps)
    (rd rs1 : regidx) (uimm9 : BitVec 9) :
    PreservesInv (UnprivInv Auth s0) (execute_YBNDSWI rd rs1 uimm9) (fun _ => True) := by
  unfold execute_YBNDSWI
  refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine PreservesInv.bind ((UnprivCapInv.unpriv Auth s0).lift (PreservesRegs.bind (preservesRegs_encdec_ybndsw_imm_forwards uimm9)
    fun _ _ => PreservesRegs.pure (Q := fun _ => True) trivial)) fun len _ => ?_
  refine PreservesInv.bind (inCapBoundsNoWrap_unpriv Auth s0 c1 _) fun inB hinB => ?_
  refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd ?_) fun _ _ => PreservesInv.pure trivial
  cases inB
  · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
  · obtain ⟨s1, s2, hrun⟩ := hinB rfl
    have heq_cond : ∀ (a b c : Bool), (a || (b || c)) = ((a || b) || c) := by decide
    rw [heq_cond]
    exact Auth.downward _ c1 hc1 (capLeq_setCapBounds_checked
      (fun hwf ht hm => hcomp.setCapBounds_imm_monotonic c1 _ c1.address len _ s1 s2 hwf ht hrun rfl hm)
      (setCapBounds_fields c1 _ _) (Auth.wellFormed c1 hc1) _)

/-! ### 7. Group F: Control-Flow & PC-Relative Capmode Instructions (6 instructions) -/

theorem execute_AUIPC_capmode_wf (imm : BitVec 20) (rd : regidx) :
    PreservesWF (execute_AUIPC_capmode imm rd) (fun _ => True) := by
  unfold execute_AUIPC_capmode
  refine PreservesInv.bind (PreservesWF.readReg Register.PCC) fun pcc _ => ?_
  refine PreservesInv.bind (UnprivCapInv.wf.lift (PreservesRegs.readReg Register.PC)) fun _ _ => ?_
  refine PreservesInv.bind (UnprivCapInv.wf.lift (preservesRegs_setCapAddr pcc _)) fun ⟨rep, newCap⟩ ⟨_, hrep⟩ => ?_
  refine PreservesInv.bind (wY_bits_wf rd fun ht => ?_) fun _ _ => PreservesInv.pure trivial
  unfold clearTagIf at ht
  simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true', Bool.not_eq_false'] at ht
  obtain ⟨_, _, _, _, _, hm2⟩ := hrep ht.2; exact hm2

private theorem execute_JAL_capmode_inv (U : UnprivCapInv) (imm : BitVec 21) (rd : regidx) :
    PreservesInv U.inv (execute_JAL_capmode imm rd) (fun _ => True) := by
  unfold execute_JAL_capmode
  refine PreservesInv.bind (U.lift (PreservesRegs.readReg Register.PC)) fun _ _ => ?_
  simp only [pure_bind]
  refine PreservesInv.bind (U.lift (PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind preservesRegs_currentlyEnabled_Zca fun _ _ => PreservesRegs.pure trivial))) fun misalign _ => ?_
  cases misalign
  · refine PreservesInv.bind U.readPCC fun pcc hpcc => ?_
    refine PreservesInv.bind (U.lift (PreservesRegs.readReg Register.nextPC)) fun npc _ => ?_
    refine PreservesInv.bind (U.lift (preservesRegs_setCapAddr pcc npc)) fun ⟨success, linkCap⟩ ⟨hnew, hrep⟩ => ?_
    refine PreservesInv.bind (PreservesInv.assert U.regOnly success _) fun _ hsucc => ?_
    refine PreservesInv.bind (PreservesInv.assert U.regOnly _ _) fun _ huns => ?_
    refine PreservesInv.bind (U.wY_bits rd (cap_sealCap_linkCap U hpcc hnew (hrep hsucc) huns)) fun _ _ => ?_
    exact PreservesInv.bind (U.set_next_pc _) fun _ _ => PreservesInv.pure trivial
  · exact PreservesInv.pure trivial

theorem execute_JAL_capmode_wf (imm : BitVec 21) (rd : regidx) : PreservesWF (execute_JAL_capmode imm rd) (fun _ => True) := execute_JAL_capmode_inv .wf imm rd
theorem execute_JAL_capmode_unpriv (Auth : AuthoritySet) (s0 : State) (imm : BitVec 21) (rd : regidx) : PreservesInv (UnprivInv Auth s0) (execute_JAL_capmode imm rd) (fun _ => True) := execute_JAL_capmode_inv (.unpriv Auth s0) imm rd
theorem execute_C_JAL_capmode_wf (imm : BitVec 12) : PreservesWF (execute_C_JAL_capmode imm) (fun _ => True) := execute_JAL_capmode_wf _ ra
theorem execute_C_JAL_capmode_unpriv (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) : PreservesInv (UnprivInv Auth s0) (execute_C_JAL_capmode imm) (fun _ => True) := execute_JAL_capmode_unpriv Auth s0 _ ra

/-- `JALR_capmode` ALWAYS preserves `StateWellFormed` (even on sentry invocation). -/
theorem execute_JALR_capmode_wf (imm : BitVec 12) (rs1 rd : regidx) :
    PreservesWF (execute_JALR_capmode imm rs1 rd) (fun _ => True) := by
  unfold execute_JALR_capmode
  refine PreservesInv.bind (rY_bits_wf rs1) fun _ _ => ?_
  refine PreservesInv.bind (UnprivCapInv.wf.lift (PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind preservesRegs_currentlyEnabled_Zca fun _ _ => PreservesRegs.pure trivial))) fun misalign _ => ?_
  cases misalign
  · refine PreservesInv.bind (PreservesWF.readReg Register.PCC) fun pcc hpcc => ?_
    refine PreservesInv.bind (UnprivCapInv.wf.lift (PreservesRegs.readReg Register.nextPC)) fun npc _ => ?_
    refine PreservesInv.bind (UnprivCapInv.wf.lift (preservesRegs_setCapAddr pcc npc)) fun ⟨success, linkCap⟩ ⟨hnew, hrep⟩ => ?_
    refine PreservesInv.bind (PreservesWF.assert success _) fun _ hsucc => ?_
    refine PreservesInv.bind (PreservesWF.assert _ _) fun _ huns => ?_
    refine PreservesInv.bind (wY_bits_wf rd (cap_sealCap_linkCap .wf hpcc hnew (hrep hsucc) huns)) fun _ _ => ?_
    refine PreservesInv.bind (set_next_pc_wf _) fun _ _ => ?_
    refine PreservesInv.bind (UnprivCapInv.wf.lift (preservesRegs_setCapAddrChecked _ _ false)) fun _ ⟨hwf_pcc, _⟩ => ?_
    exact PreservesInv.bind (set_next_pcc_wf hwf_pcc) fun _ _ => PreservesInv.pure trivial
  · exact PreservesInv.pure trivial

theorem execute_C_JR_capmode_wf (rs1 : regidx) : PreservesWF (execute_C_JR_capmode rs1) (fun _ => True) := execute_JALR_capmode_wf _ rs1 zreg
theorem execute_C_JALR_capmode_wf (rs1 : regidx) : PreservesWF (execute_C_JALR_capmode rs1) (fun _ => True) := execute_JALR_capmode_wf _ rs1 ra

/-- **Sentry Invocation Discipline** post-state predicate for `JALR_capmode` (NO `hsentry`
    assumption on `Auth`!). -/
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

theorem UnprivInv.toOrSentry {Auth : AuthoritySet} {s0 s' : State} {imm : BitVec 12}
    (h : UnprivInv Auth s0 s') : UnprivInvOrSentry Auth s0 imm s' :=
  ⟨fun r v hget => by
    have hr := h.1 r v hget
    cases r with
    | nextPCC => exact Or.inl hr
    | _ => exact hr, h.2⟩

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
  obtain ⟨c', s1, hconv, hwr⟩ := bind_ok_elim hrun
  obtain ⟨hs1, rfl⟩ := preservesRegs_convertInvalidAddrCap pcc s c' s1 hconv
  have hinv1 := regOnly_unprivInv Auth s0 s s1 hs1.symm hinv
  simp only [writeReg, PreSail.writeReg, EStateM.run, modify, modifyGet,
             MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hwr
  cases hwr
  refine ⟨fun r v hget => ?_, fun r hpriv => ?_⟩
  · rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i hbeq; have heq : Register.nextPCC = r := eq_of_beq hbeq; subst heq; cases hget; exact hpcc
    · have hr := hinv1.1 r v hget; cases r with | nextPCC => exact Or.inl hr | _ => exact hr
  · rw [Std.ExtDHashMap.get?_insert]
    have hne : (Register.nextPCC == r) = false := by cases r <;> simp [isPrivCapCsr] at hpriv ⊢
    simp only [hne, Bool.false_eq_true, ↓reduceDIte]; exact hinv1.2 r hpriv

private def Hoare {α : Type} (P : State → Prop) (m : SailM α) (Q : α → State → Prop) : Prop :=
  ∀ s a s', P s → m.run s = EStateM.Result.ok a s' → Q a s'

private theorem Hoare.pure {α : Type} {P : State → Prop} {Q : α → State → Prop} {a : α}
    (h : ∀ s, P s → Q a s) : Hoare P (Pure.pure a) Q := by
  intro s _ s' hp hrun; obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hrun; exact h s hp

private theorem Hoare.bind {α β : Type} {P : State → Prop} {Q : α → Prop} {R : β → State → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : PreservesInv P m Q) (hf : ∀ a, Q a → Hoare P (f a) R) : Hoare P (m >>= f) R := by
  intro s b s' hp hrun; sail_step hrun => a, s1, h1
  obtain ⟨hp1, hqa⟩ := hm s a s1 hp h1; exact hf a hqa s1 b s' hp1 hrun

private theorem Hoare.bind_post {α β : Type} {P Q : State → Prop} {m : SailM α} {f : α → SailM β}
    (hm : Hoare P m (fun _ => Q)) (hf : ∀ a, Hoare Q (f a) (fun _ => Q)) : Hoare P (m >>= f) (fun _ => Q) := by
  intro s b s' hp hrun; sail_step hrun => a, s1, h1; exact hf a s1 b s' (hm s a s1 hp h1) hrun

private theorem bitvec_update_bit0_eq (x : BitVec 64) (h0 : BitVec.access x 0 = 0#1) :
    BitVec.update x 0 0#1 = x := by
  have hx0 : x[0] = false := by simp only [BitVec.access] at h0; cases hx : x[0] <;> simp [hx] at h0 ⊢
  simp only [BitVec.update, Sail.BitVec.updateSubrange']; bv_decide

/-- **Theorem (CHERI-MIPS / Morello Sentry Invocation Discipline for `JALR_capmode`)**:
    For ANY authority set `Auth` (with NO `hsentry` assumption!), `JALR_capmode` either
    stays strictly inside `UnprivInv Auth s0` OR performs a valid zero-offset even-aligned
    sentry domain transition into `nextPCC` at the exact unchanged sentry address. -/
theorem execute_JALR_capmode_sentry_discipline (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (rs1 rd : regidx) :
    ∀ s res s',
      UnprivInv Auth s0 s →
      (execute_JALR_capmode imm rs1 rd).run s = EStateM.Result.ok res s' →
      UnprivInvOrSentry Auth s0 imm s' := by
  change Hoare (UnprivInv Auth s0) (execute_JALR_capmode imm rs1 rd) (fun _ => UnprivInvOrSentry Auth s0 imm)
  let U := UnprivCapInv.unpriv Auth s0
  unfold execute_JALR_capmode
  refine Hoare.bind (U.rY_bits rs1) fun c1 hc1 => ?_
  refine Hoare.bind (U.lift (PreservesRegs.andM (PreservesRegs.pure trivial)
    (PreservesRegs.bind preservesRegs_currentlyEnabled_Zca fun _ _ => PreservesRegs.pure trivial))) fun misalign _ => ?_
  cases misalign
  · refine Hoare.bind U.readPCC fun pcc hpcc => ?_
    refine Hoare.bind (U.lift (PreservesRegs.readReg Register.nextPC)) fun npc _ => ?_
    refine Hoare.bind (U.lift (preservesRegs_setCapAddr pcc npc)) fun ⟨success, linkCap⟩ ⟨hnew, hrep⟩ => ?_
    refine Hoare.bind (PreservesInv.assert U.regOnly success _) fun _ hsucc => ?_
    refine Hoare.bind (PreservesInv.assert U.regOnly _ _) fun _ huns => ?_
    refine Hoare.bind (U.wY_bits rd (cap_sealCap_linkCap U hpcc hnew (hrep hsucc) huns)) fun _ _ => ?_
    refine Hoare.bind (U.set_next_pc _) fun _ _ => ?_
    refine Hoare.bind (U.lift (preservesRegs_setCapAddrChecked_full _ _ false)) fun finalPcc ⟨_, hle_pcc, haddr_pcc⟩ => ?_
    have hfinal_spec : Auth.holds finalPcc ∨
        (imm = 0#12 ∧ ∃ c_s, Auth.holds c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧
          BitVec.access c_s.address 0 = 0#1 ∧ finalPcc.address = c_s.address ∧ capLeq finalPcc (unsealCap c_s)) := by
      by_cases hcond : ((sign_extend (m := 64) imm == zeros (n := 64)) && (BitVec.access c1.address 0 == 0#1)) = true
      · simp only [hcond, ↓reduceIte] at hle_pcc
        have ⟨hse_z, hbit0⟩ : sign_extend (m := 64) imm = zeros (n := 64) ∧ BitVec.access c1.address 0 = 0#1 := by
          simpa [Bool.and_eq_true, beq_iff_eq] using hcond
        have himm0 : imm = 0#12 := by have hse : BitVec.signExtend 64 imm = 0#64 := hse_z; bv_decide
        have hpc_eq : BitVec.update (c1.address + sign_extend (m := 64) imm) 0 0#1 = c1.address := by
          rw [hse_z, show c1.address + zeros (n := 64) = c1.address by show c1.address + 0#64 = c1.address; bv_decide]
          exact bitvec_update_bit0_eq c1.address hbit0
        cases hseal : c1.sealed with
        | false =>
          rw [show unsealCap c1 = c1 by cases c1; simp [unsealCap] at hseal ⊢; exact hseal] at hle_pcc
          exact Or.inl (Auth.downward finalPcc c1 hc1 hle_pcc)
        | true =>
          cases htag : c1.tag with
          | false =>
            exact Or.inl (Auth.untagged finalPcc (by
              cases hft : finalPcc.tag
              · rfl
              · have := (hle_pcc hft).1; simp [unsealCap, htag] at this))
          | true => exact Or.inr ⟨himm0, c1, hc1, htag, hseal, hbit0, haddr_pcc.trans hpc_eq, hle_pcc⟩
      · simp only [hcond] at hle_pcc; exact Or.inl (Auth.downward finalPcc c1 hc1 hle_pcc)
    exact Hoare.bind_post (set_next_pcc_orSentry Auth s0 imm hfinal_spec) (fun _ => Hoare.pure fun _ h => h)
  · exact Hoare.pure fun _ h => h.toOrSentry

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
    `JALR_capmode` preserves `UnprivInv Auth s0`. -/
theorem execute_JALR_capmode_unpriv (Auth : AuthoritySet) (s0 : State)
    (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c)) (imm : BitVec 12) (rs1 rd : regidx) :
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
