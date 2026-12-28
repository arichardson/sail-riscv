/-
  CheriProofs.Totality
  ====================
  No-`internal_error` totality proofs using `TotalHoare`, `NoError`, `wpTotal`, and
  `AllRegsPresent` from `CheriProofs.Basic`.

  Unlike partial-correctness `Hoare` triples (which hold vacuously when Sail
  calls `internal_error`, `sail_assert false`, or reads an uninitialized
  register), `NoError P m` proves that for every state `s` satisfying `P s`,
  there exist `a` and `s'` such that `m.run s = .ok a s'`.

  Headline theorems:
    1. `execute_MRET_total`        — `NoError`: `execute_MRET` succeeds under
                                     `AllRegsPresent`, `AllCapsNonNegE`, and `ValidMstatusMpp`.
    2. `execute_SRET_total`        — `NoError`: `execute_SRET` succeeds under
                                     `AllRegsPresent` and `AllCapsNonNegE`.
    3. `doCSR_denied_total`        — `TotalHoare`: denied CSR accesses retire as
                                     `Illegal_Instruction` without error.
    4. `doCSR_ylen_total`          — `NoError`: YLEN CSR accesses never hit
                                     `read_ylen_csr` / `write_ylen_csr*`
                                     `internal_error` defaults when `debug_mode_active = false`.
    5. `translateAddr_svade_total` — `NoInternalError`: `translateAddr` under Svade
                                     avoids internal errors/assertions for all
                                     non-`Cache` accesses under `AllRegsPresent`,
                                     `ValidMstatusMpp`, `ValidSatpForVmem`,
                                     `ValidPmpConfig`, and `TlbValidPbmt`.
-/

import CheriProofs.Basic
import CheriProofs.AsrEnforcement
import CheriProofs.VmemAndPte
import CheriProofs.RvyGatingAndExactSpecs

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege PointerMode ExecutionResult

/-! ### 1. Architectural Totality Preconditions -/

/-- Every stored capability register has `c.E ≥ 0`.
    Sail erases `range(-2, 52)` to `Int`, so `boundsMalformed c = false` alone does not
    rule out `c.E < 0` when `internal_exponent = false`, and `getCapBoundsBits` asserts
    `c.E ≥ 0` on non-malformed capabilities. -/
def AllCapsNonNegE (s : State) : Prop :=
  RegPredInv (RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0)) s

theorem AllCapsNonNegE.insert {s : State} (h : AllCapsNonNegE s) (r : Register)
    (v : RegisterType r)
    (hv : RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r v) :
    AllCapsNonNegE { s with regs := s.regs.insert r v } := fun r' v' hg => by
  dsimp only at hg
  rw [Std.ExtDHashMap.get?_insert] at hg
  by_cases heq : (r == r') = true
  · have hreq : r = r' := eq_of_beq heq
    subst hreq
    simp only [BEq.rfl, ↓reduceDIte, Option.some.injEq] at hg
    cases hg
    exact hv
  · simp only [heq, Bool.false_eq_true, ↓reduceDIte] at hg
    exact h r' v' hg

/-- `mstatus.MPP` is not the reserved encoding `0b10`. -/
def ValidMstatusMpp (s : State) : Prop :=
  ∀ ms, s.regs.get? Register.mstatus = some ms → _get_Mstatus_MPP ms ≠ 2#2

/-- Both `mtvec_y` and `stvec_y` hold valid trap vector modes (`!= TV_Reserved`). -/
def ValidTvecMode (s : State) : Prop :=
  (∀ c, s.regs.get? Register.mtvec_y = some c →
    _get_Mtvec_Mode c.address ≠ 2#2 ∧ _get_Mtvec_Mode c.address ≠ 3#2) ∧
  (∀ c, s.regs.get? Register.stvec_y = some c →
    _get_Mtvec_Mode c.address ≠ 2#2 ∧ _get_Mtvec_Mode c.address ≠ 3#2)

/-- Either PMP grain is `< 1` (so `NA4` is legal) or no PMP entry selects `NA4` (`A = 0b10`). -/
def ValidPmpConfig (s : State) : Prop :=
  Functions.sys_pmp_grain < 1 ∨
  ∀ cfgs, s.regs.get? Register.pmpcfg_n = some cfgs →
    ∀ i : Nat, i < 64 → _get_Pmpcfg_ent_A (GetElem?.getElem! cfgs i) ≠ 2#2

/-- `mstatus.SXL` encodes RV32 or RV64 and `satp.MODE` is valid for that architecture. -/
def ValidSatpForVmem (s : State) : Prop :=
  ∀ ms satp_v,
    s.regs.get? Register.mstatus = some ms →
    s.regs.get? Register.satp = some satp_v →
    (_get_Mstatus_SXL ms = 2#2 ∧
      (satpMode_of_bits .RV64 (_get_Satp64_Mode satp_v)).isSome = true) ∨
    (_get_Mstatus_SXL ms = 1#2 ∧
      (satpMode_of_bits .RV32 (0#3 +++ _get_Satp32_Mode (Mk_Satp32 (Sail.BitVec.extractLsb satp_v 31 0)))).isSome = true)

/-- Every cached 64-bit TLB entry has a non-reserved `PBMT` encoding (`!= 0b11`). -/
def TlbValidPbmt (s : State) : Prop :=
  ∀ tbl, s.regs.get? Register.tlb = some tbl →
    ∀ i : Nat, i < 64 →
    ∀ ent, GetElem?.getElem! tbl i = some ent →
      _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb (tlb_get_pte 8 ent) 63 54)) ≠ 3#2

/-! ### 2. Small `wpTotal` Helpers for Register-Only Sail Functions -/

private theorem wpTotal_of_stateEq_eq {α : Type} {m : SailM α} {s : State}
    (h : wpTotal m (fun _ s' => s' = s) s) :
    ∃ a, m.run s = .ok a s := by
  obtain ⟨a, s', hr, hs'⟩ := h
  exact ⟨a, hs' ▸ hr⟩

private theorem wpTotal_bind_ok {α β : Type} {m : SailM α} {f : α → SailM β}
    {Q : β → State → Prop} {s s1 : State} {a : α}
    (hm : m.run s = .ok a s1) (hf : wpTotal (f a) Q s1) :
    wpTotal (m >>= f) Q s := by
  rw [wpTotal_bind]
  exact ⟨a, s1, hm, hf⟩

private theorem wpTotal_readReg_eq {r : Register} {s : State} (hp : AllRegsPresent s) :
    wpTotal (LeanRV64D.readReg r) (fun _ s' => s' = s) s :=
  let ⟨v, hv⟩ := hp.get? r
  ⟨v, s, readReg_eval hv, rfl⟩

private theorem wpTotal_pure_eq {α : Type} (a : α) (s : State) :
    wpTotal (Pure.pure a : SailM α) (fun _ s' => s' = s) s :=
  ⟨a, s, rfl, rfl⟩

private theorem wpTotal_andM_eq {m1 m2 : SailM Bool} {s : State}
    (h1 : wpTotal m1 (fun _ s' => s' = s) s)
    (h2 : wpTotal m2 (fun _ s' => s' = s) s) :
    wpTotal (m1 <&&> m2) (fun _ s' => s' = s) s := by
  rw [wpTotal_andM]
  obtain ⟨b1, s1, hr1, rfl⟩ := h1
  refine ⟨b1, s1, hr1, ?_⟩
  cases b1
  · exact rfl
  · exact h2

private theorem wpTotal_orM_eq {m1 m2 : SailM Bool} {s : State}
    (h1 : wpTotal m1 (fun _ s' => s' = s) s)
    (h2 : wpTotal m2 (fun _ s' => s' = s) s) :
    wpTotal (m1 <||> m2) (fun _ s' => s' = s) s := by
  rw [wpTotal_orM]
  obtain ⟨b1, s1, hr1, rfl⟩ := h1
  refine ⟨b1, s1, hr1, ?_⟩
  cases b1
  · exact h2
  · exact rfl

private theorem wpTotal_bind_eq {α β : Type} {m : SailM α} {f : α → SailM β} {s : State}
    (hm : wpTotal m (fun _ s' => s' = s) s)
    (hf : ∀ a, wpTotal (f a) (fun _ s' => s' = s) s) :
    wpTotal (m >>= f) (fun _ s' => s' = s) s := by
  rw [wpTotal_bind]
  exact wpTotal_mono hm fun a s1 hs1 => hs1 ▸ hf a

private theorem wpTotal_ite_eq {α : Type} {c : Prop} [Decidable c] {t e : SailM α} {s : State}
    (ht : wpTotal t (fun _ s' => s' = s) s) (he : wpTotal e (fun _ s' => s' = s) s) :
    wpTotal (if c then t else e) (fun _ s' => s' = s) s := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem wpTotal_bind_readReg_eq {β : Type} {r : Register} {f : RegisterType r → SailM β}
    {s : State} (hp : AllRegsPresent s)
    (hf : ∀ a, wpTotal (f a) (fun _ s' => s' = s) s) :
    wpTotal (LeanRV64D.readReg r >>= f) (fun _ s' => s' = s) s :=
  wpTotal_bind_eq (wpTotal_readReg_eq hp) hf

private theorem wpTotal_bind_pure_eq {α β : Type} (a : α) {f : α → SailM β} {s : State}
    (hf : wpTotal (f a) (fun _ s' => s' = s) s) :
    wpTotal ((Pure.pure a : SailM α) >>= f) (fun _ s' => s' = s) s :=
  wpTotal_bind_ok rfl hf

private theorem wpTotal_cur_privilege {s : State} (hp : AllRegsPresent s) :
    wpTotal (cur_privilege ()) (fun _ s' => s' = s) s := by
  unfold cur_privilege
  refine wpTotal_bind_readReg_eq hp fun dbg => ?_
  cases dbg
  · exact wpTotal_readReg_eq hp
  · exact wpTotal_pure_eq Privilege.Machine s

private theorem wpTotal_currentlyEnabled {s : State} (hp : AllRegsPresent s) (ext : extension) :
    wpTotal (currentlyEnabled ext) (fun _ s' => s' = s) s := by
  have h_zicsr : wpTotal (currentlyEnabled .Ext_Zicsr) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_pure_eq _ s
  have h_s : wpTotal (currentlyEnabled .Ext_S) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s)
      (wpTotal_bind_readReg_eq hp fun _ => wpTotal_andM_eq (wpTotal_pure_eq _ s) h_zicsr)
  have h_sv32 : wpTotal (currentlyEnabled .Ext_Sv32) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_s
  have h_sv39 : wpTotal (currentlyEnabled .Ext_Sv39) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_s
  have h_sv48 : wpTotal (currentlyEnabled .Ext_Sv48) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_s
  have h_sv57 : wpTotal (currentlyEnabled .Ext_Sv57) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_s
  have h_vm : wpTotal (virtual_memory_supported ()) (fun _ s' => s' = s) s := by
    unfold virtual_memory_supported
    exact wpTotal_orM_eq h_sv32 (wpTotal_orM_eq h_sv39 (wpTotal_orM_eq h_sv48 h_sv57))
  have h_c : wpTotal (currentlyEnabled .Ext_C) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)
  have h_zca : wpTotal (currentlyEnabled .Ext_Zca) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_eq h_c fun _ => wpTotal_pure_eq _ s)
  have h_f : wpTotal (currentlyEnabled .Ext_F) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s)
      (wpTotal_bind_readReg_eq hp fun _ => wpTotal_andM_eq (wpTotal_pure_eq _ s)
        (wpTotal_bind_readReg_eq hp fun _ => wpTotal_andM_eq (wpTotal_pure_eq _ s) h_zicsr))
  have h_d : wpTotal (currentlyEnabled .Ext_D) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s)
      (wpTotal_bind_readReg_eq hp fun _ => wpTotal_andM_eq (wpTotal_pure_eq _ s)
        (wpTotal_bind_readReg_eq hp fun _ => wpTotal_andM_eq (wpTotal_pure_eq _ s)
          (wpTotal_andM_eq (wpTotal_pure_eq _ s) h_zicsr)))
  have h_v : wpTotal (currentlyEnabled .Ext_V) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s)
      (wpTotal_bind_readReg_eq hp fun _ => wpTotal_andM_eq (wpTotal_pure_eq _ s)
        (wpTotal_bind_readReg_eq hp fun _ => wpTotal_andM_eq (wpTotal_pure_eq _ s) h_zicsr))
  have h_a : wpTotal (currentlyEnabled .Ext_A) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)
  have h_m : wpTotal (currentlyEnabled .Ext_M) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)
  have h_b : wpTotal (currentlyEnabled .Ext_B) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)
  have h_zihpm : wpTotal (currentlyEnabled .Ext_Zihpm) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_zicsr
  have h_zicntr : wpTotal (currentlyEnabled .Ext_Zicntr) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_zicsr
  have h_zfh : wpTotal (currentlyEnabled .Ext_Zfh) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_f
  have h_zfinx : wpTotal (currentlyEnabled .Ext_Zfinx) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_zicsr
  have h_zhinx : wpTotal (currentlyEnabled .Ext_Zhinx) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_zfinx
  have h_zaamo : wpTotal (currentlyEnabled .Ext_Zaamo) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_orM_eq (wpTotal_pure_eq _ s) h_a
  have h_zvbb : wpTotal (currentlyEnabled .Ext_Zvbb) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_v
  have h_y : wpTotal (currentlyEnabled .Ext_Y) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled
    exact wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)
  have h_zylg : wpTotal (currentlyEnabled .Ext_Zylg) (fun _ s' => s' = s) s := by
    unfold currentlyEnabled; exact wpTotal_andM_eq (wpTotal_pure_eq _ s) h_y
  cases ext <;> first
    | exact h_zicsr | exact h_s | exact h_sv32 | exact h_sv39 | exact h_sv48 | exact h_sv57
    | exact h_c | exact h_zca | exact h_f | exact h_d | exact h_v
    | exact h_a | exact h_m | exact h_b | exact h_zihpm | exact h_zicntr | exact h_zfh
    | exact h_zfinx | exact h_zhinx | exact h_zaamo | exact h_zvbb | exact h_y | exact h_zylg
    | (unfold currentlyEnabled; repeat first
        | exact h_zicsr | exact h_s | exact h_sv32 | exact h_sv39 | exact h_sv48 | exact h_sv57
        | exact h_vm | exact h_c | exact h_zca | exact h_f | exact h_d | exact h_v
        | exact h_a | exact h_m | exact h_b | exact h_zihpm | exact h_zicntr | exact h_zfh
        | exact h_zfinx | exact h_zhinx | exact h_zaamo | exact h_zvbb
        | exact wpTotal_pure_eq _ s
        | exact wpTotal_readReg_eq hp
        | apply wpTotal_andM_eq
        | apply wpTotal_orM_eq
        | (apply wpTotal_bind_readReg_eq hp; intro _)
        | (apply wpTotal_bind_eq h_c; intro _))

private theorem wpTotal_feature_enabled_for_priv {s : State} (hp : AllRegsPresent s)
    (p : Privilege) (mb sb : BitVec 1) :
    wpTotal (feature_enabled_for_priv p mb sb) (fun _ s' => s' = s) s := by
  unfold feature_enabled_for_priv
  cases p
  · exact wpTotal_andM_eq (wpTotal_pure_eq _ s)
      (wpTotal_bind_eq (wpTotal_currentlyEnabled hp .Ext_S) fun _ => wpTotal_pure_eq _ s)
  · exact wpTotal_pure_eq _ s
  · exact wpTotal_pure_eq _ s

private theorem wpTotal_cheri_registers_enabled {s : State} (hp : AllRegsPresent s) :
    wpTotal (cheri_registers_enabled ()) (fun _ s' => s' = s) s := by
  unfold cheri_registers_enabled
  refine wpTotal_bind_readReg_eq hp fun dbg => ?_
  cases dbg
  · refine wpTotal_andM_eq (wpTotal_currentlyEnabled hp .Ext_Y) ?_
    refine wpTotal_bind_eq (wpTotal_cur_privilege hp) fun p => ?_
    refine wpTotal_bind_readReg_eq hp fun _ => ?_
    refine wpTotal_bind_readReg_eq hp fun _ => ?_
    exact wpTotal_feature_enabled_for_priv hp p _ _
  · exact wpTotal_pure_eq true s

private theorem ap_p_valid_decodes_bv :
    ∀ (ap : BitVec 9), ap_p_encdec_64_forwards_matches ap = true →
      (match (ap_p_encdec_64_forwards ap).run default with
       | EStateM.Result.ok _ _ => true
       | EStateM.Result.error _ _ => false) = true := by decide

private theorem ap_p_encdec_64_forwards_indep (ap : BitVec 9) (s : State) :
    (ap_p_encdec_64_forwards ap).run s =
      match (ap_p_encdec_64_forwards ap).run default with
      | .ok a _ => .ok a s
      | .error e _ => .error e s := by
  have h : ∀ (o : Option (ArchPerms × PointerMode)),
      (match o with
       | some result => (pure result : SailM (ArchPerms × PointerMode))
       | _ => do sail_assert false "Pattern match failure at unknown location"; throw Error.Exit).run s =
      match (match o with
             | some result => (pure result : SailM (ArchPerms × PointerMode))
             | _ => do sail_assert false "Pattern match failure at unknown location"; throw Error.Exit).run default with
      | .ok a _ => .ok a s
      | .error e _ => .error e s := fun o => by cases o <;> rfl
  unfold ap_p_encdec_64_forwards
  exact h _

private theorem wpTotal_ap_p_decode {ap : BitVec 9} (hm : ap_p_encdec_64_forwards_matches ap = true)
    (s : State) :
    wpTotal (ap_p_decode ap) (fun _ s' => s' = s) s := by
  have hd := ap_p_valid_decodes_bv ap hm
  unfold ap_p_decode
  dsimp only
  change wpTotal (ap_p_encdec_64_forwards ap) (fun _ s' => s' = s) s
  rw [wpTotal, ap_p_encdec_64_forwards_indep]
  cases h : (ap_p_encdec_64_forwards ap).run default with
  | ok a _ => exact ⟨a, s, rfl, rfl⟩
  | error _ _ => simp [h] at hd

private theorem wpTotal_getCapPermsAndMode (c : Capability) (s : State) :
    wpTotal (getCapPermsAndMode c) (fun _ s' => s' = s) s := by
  unfold getCapPermsAndMode
  cases hm : capIsMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hvalid : ap_p_encdec_64_forwards_matches c.ap_p = true := by
      unfold capIsMalformed permsMalformed ap_p_valid_bits at hm
      cases h : ap_p_encdec_64_forwards_matches c.ap_p <;> simp [h, Functions.not] at hm ⊢
    exact wpTotal_bind_eq (wpTotal_ap_p_decode hvalid s) fun _ => wpTotal_pure_eq _ s
  · simp only [↓reduceIte]
    exact wpTotal_pure_eq none s

private theorem wpTotal_getArchPerms (c : Capability) (s : State) :
    wpTotal (getArchPerms c) (fun _ s' => s' = s) s := by
  unfold getArchPerms
  refine wpTotal_bind_eq (wpTotal_getCapPermsAndMode c s) fun opt => ?_
  cases opt <;> exact wpTotal_pure_eq _ s

private theorem wpTotal_getArchPermsLegalized (c : Capability) (s : State) :
    wpTotal (getArchPermsLegalized c) (fun _ s' => s' = s) s := by
  unfold getArchPermsLegalized
  refine wpTotal_bind_eq (wpTotal_getArchPerms c s) fun opt => ?_
  cases opt <;> exact wpTotal_pure_eq _ s

private theorem wpTotal_getCapMode (c : Capability) (s : State) :
    wpTotal (getCapMode c) (fun _ s' => s' = s) s := by
  unfold getCapMode
  refine wpTotal_bind_eq (wpTotal_getCapPermsAndMode c s) fun opt => ?_
  cases opt <;> exact wpTotal_pure_eq _ s

private theorem wpTotal_canASR (c : Capability) (s : State) :
    wpTotal (canASR c) (fun _ s' => s' = s) s := by
  unfold canASR
  exact wpTotal_bind_eq (wpTotal_getArchPermsLegalized c s) fun _ => wpTotal_pure_eq _ s

private theorem wpTotal_effective_cheri_mode {s : State} (hp : AllRegsPresent s) :
    wpTotal (effective_cheri_mode ()) (fun _ s' => s' = s) s := by
  unfold effective_cheri_mode
  refine wpTotal_bind_eq (wpTotal_cheri_registers_enabled hp) fun en => ?_
  cases en
  · exact wpTotal_pure_eq PointerMode.IntPtrMode s
  · refine wpTotal_bind_readReg_eq hp fun pcc => wpTotal_getCapMode pcc s

private theorem wpTotal_pcc_access_system_regs {s : State} (hp : AllRegsPresent s) :
    wpTotal (pcc_access_system_regs ()) (fun _ s' => s' = s) s := by
  unfold pcc_access_system_regs
  refine wpTotal_bind_readReg_eq hp fun pcc => wpTotal_canASR pcc s

private theorem wpTotal_ext_check_system_priv {s : State} (hp : AllRegsPresent s) :
    wpTotal (ext_check_system_priv ()) (fun _ s' => s' = s) s := by
  unfold ext_check_system_priv
  exact wpTotal_pcc_access_system_regs hp

private theorem wpTotal_getCapBoundsBits (c : Capability) (hE : c.E ≥ 0) (s : State) :
    wpTotal (getCapBoundsBits c) (fun _ s' => s' = s) s := by
  unfold getCapBoundsBits
  cases capBoundsCheckMalformed c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hge : (c.E ≥b 0) = true := decide_eq_true hE
    have hass : (sail_assert (c.E ≥b 0) "Cap is malformed if E<0").run s = .ok () s := by
      simp only [sail_assert, PreSail.sail_assert, hge, ↓reduceIte]; rfl
    exact wpTotal_bind_ok hass (wpTotal_pure_eq _ s)
  · simp only [↓reduceIte]; exact wpTotal_pure_eq none s

private theorem wpTotal_getCapBounds (c : Capability) (hE : c.E ≥ 0) (s : State) :
    wpTotal (getCapBounds c) (fun _ s' => s' = s) s := by
  unfold getCapBounds
  refine wpTotal_bind_eq (wpTotal_getCapBoundsBits c hE s) fun opt => ?_
  cases opt <;> exact wpTotal_pure_eq _ s

private theorem wpTotal_capBoundsEqual (c1 c2 : Capability) (hE1 : c1.E ≥ 0) (hE2 : c2.E ≥ 0)
    (s : State) :
    wpTotal (capBoundsEqual c1 c2) (fun _ s' => s' = s) s := by
  unfold capBoundsEqual
  refine wpTotal_bind_eq (wpTotal_getCapBounds c1 hE1 s) fun b1 => ?_
  refine wpTotal_bind_eq (wpTotal_getCapBounds c2 hE2 s) fun b2 => ?_
  cases b1 <;> cases b2 <;> exact wpTotal_pure_eq _ s

private theorem wpTotal_capBoundsInfinite (c : Capability) (hE : c.E ≥ 0) (s : State) :
    wpTotal (capBoundsInfinite c) (fun _ s' => s' = s) s := by
  unfold capBoundsInfinite
  refine wpTotal_bind_eq (wpTotal_getCapBounds c hE s) fun opt => ?_
  cases opt <;> exact wpTotal_pure_eq _ s

private theorem wpTotal_setCapAddr (c : Capability) (addr : BitVec 64) (hE : c.E ≥ 0) (s : State) :
    wpTotal (setCapAddr c addr) (fun r s' => s' = s ∧ r.2.E = c.E) s := by
  unfold setCapAddr
  obtain ⟨rep, hrep⟩ := wpTotal_of_stateEq_eq (wpTotal_capBoundsEqual c { c with address := addr } hE hE s)
  exact ⟨(rep, { c with address := addr }), s, by rw [esm_bind_ok hrep]; rfl, rfl, rfl⟩

private theorem wpTotal_setCapAddrChecked (c : Capability) (addr : BitVec 64) (allow : Bool)
    (hE : c.E ≥ 0) (s : State) :
    wpTotal (setCapAddrChecked c addr allow) (fun r s' => s' = s ∧ r.E = c.E) s := by
  unfold setCapAddrChecked
  obtain ⟨⟨rep, nc⟩, s1, h1, hs1, hncE⟩ := wpTotal_setCapAddr c addr hE s
  subst s1
  refine ⟨_, s, by rw [esm_bind_ok h1]; rfl, rfl, ?_⟩
  unfold clearTagIf
  exact hncE

private theorem wpTotal_setCapCSRAddr (c : Capability) (addr : BitVec 64) (hE : c.E ≥ 0) (s : State) :
    wpTotal (setCapCSRAddr c addr) (fun r s' => s' = s ∧ r.E = c.E) s := by
  unfold setCapCSRAddr
  obtain ⟨nc, s1, h1, hs1, hncE⟩ := wpTotal_setCapAddrChecked c addr false hE s
  subst s1
  have hinf : wpTotal (capBoundsInfinite nc) (fun _ s' => s' = s) s :=
    wpTotal_capBoundsInfinite nc (hncE ▸ hE) s
  obtain ⟨b, hb⟩ := wpTotal_of_stateEq_eq (wpTotal_orM_eq (wpTotal_pure_eq (validAddr nc.address) s) hinf)
  refine ⟨clearTagIf nc (Functions.not b), s, by rw [esm_bind_ok h1, esm_bind_ok hb]; rfl, rfl, ?_⟩
  unfold clearTagIf
  exact hncE

private theorem wpTotal_convertInvalidAddrCap (c : Capability) (hE : c.E ≥ 0) (s : State) :
    wpTotal (convertInvalidAddrCap c) (fun r s' => s' = s ∧ r.E = c.E) s := by
  unfold convertInvalidAddrCap; dsimp only
  obtain ⟨b, hb⟩ := wpTotal_of_stateEq_eq (wpTotal_andM_eq (wpTotal_pure_eq _ s)
    (wpTotal_bind_eq (wpTotal_capBoundsInfinite c hE s) fun _ => wpTotal_pure_eq _ s))
  exact wpTotal_bind_ok hb ⟨_, s, rfl, rfl, rfl⟩

private theorem wpTotal_privLevel_of_bits {b : BitVec 2} (hb : b ≠ 2#2) (s : State) :
    wpTotal (privLevel_of_bits b) (fun _ s' => s' = s) s := by
  have hcases : b = 0#2 ∨ b = 1#2 ∨ b = 3#2 := by bv_decide
  rcases hcases with rfl | rfl | rfl <;>
    exact ⟨_, s, by unfold privLevel_of_bits privLevel_bits_backwards; rfl, rfl⟩

private theorem wpTotal_align_pc {s : State} (hp : AllRegsPresent s) (addr : BitVec 64) :
    wpTotal (align_pc addr) (fun _ s' => s' = s) s := by
  unfold align_pc
  refine wpTotal_bind_eq (wpTotal_currentlyEnabled hp .Ext_Zca) fun b => ?_
  cases b <;> exact wpTotal_pure_eq _ s

/-! ### 3. Totality of `execute_MRET` and `execute_SRET` -/

private theorem wpTotal_set_next_pcc_pres {s : State} (hp : AllRegsPresent s) (c : Capability)
    (hE : c.E ≥ 0) :
    wpTotal (set_next_pcc c) (fun _ s' => AllRegsPresent s') s := by
  unfold set_next_pcc
  obtain ⟨nc, s1, h1, hs1, _⟩ := wpTotal_convertInvalidAddrCap c hE s
  subst s1
  exact wpTotal_bind_ok h1 (by sail_wp; exact hp.insert _ _)

private theorem wpTotal_set_cur_privilege {s : State} (hp : AllRegsPresent s) (p : Privilege) :
    wpTotal (set_cur_privilege p) (fun _ s' => AllRegsPresent s') s := by
  unfold set_cur_privilege
  sail_wp
  exact hp.insert _ _

private theorem wpTotal_get_mepc_y {s : State} (hp : AllRegsPresent s) (he : AllCapsNonNegE s) :
    wpTotal (get_mepc_y ()) (fun r s' => s' = s ∧ r.E ≥ 0) s := by
  unfold get_mepc_y
  obtain ⟨c, hc⟩ := hp.get? Register.mepc_y
  have hcE : c.E ≥ 0 := he Register.mepc_y c hc
  obtain ⟨a, ha⟩ := wpTotal_of_stateEq_eq (wpTotal_align_pc hp c.address)
  obtain ⟨res, s1, hres, hs1, hrE⟩ := wpTotal_setCapAddrChecked c a true hcE s
  subst s1
  refine ⟨res, s, ?_, rfl, hrE ▸ hcE⟩
  rw [esm_bind_ok (readReg_eval hc), esm_bind_ok (readReg_eval hc), esm_bind_ok ha]
  exact hres

private theorem wpTotal_get_sepc_y {s : State} (hp : AllRegsPresent s) (he : AllCapsNonNegE s) :
    wpTotal (get_sepc_y ()) (fun r s' => s' = s ∧ r.E ≥ 0) s := by
  unfold get_sepc_y
  obtain ⟨c, hc⟩ := hp.get? Register.sepc_y
  have hcE : c.E ≥ 0 := he Register.sepc_y c hc
  obtain ⟨a, ha⟩ := wpTotal_of_stateEq_eq (wpTotal_align_pc hp c.address)
  obtain ⟨res, s1, hres, hs1, hrE⟩ := wpTotal_setCapAddrChecked c a true hcE s
  subst s1
  refine ⟨res, s, ?_, rfl, hrE ▸ hcE⟩
  rw [esm_bind_ok (readReg_eval hc), esm_bind_ok (readReg_eval hc), esm_bind_ok ha]
  exact hres

private theorem wpTotal_prepare_xret_target {s : State} (hp : AllRegsPresent s) (he : AllCapsNonNegE s)
    (p : Privilege) (hpPriv : p = .Machine ∨ p = .Supervisor) :
    wpTotal (prepare_xret_target p) (fun _ s' => AllRegsPresent s') s := by
  unfold prepare_xret_target
  have hget : wpTotal (match p with
    | .Machine => get_mepc_y ()
    | .Supervisor => get_sepc_y ()
    | .User => internal_error "cheri/cheri_sys_exceptions.sail" 70 "Invalid privilege level")
      (fun r s' => s' = s ∧ r.E ≥ 0) s := by
    rcases hpPriv with rfl | rfl
    · exact wpTotal_get_mepc_y hp he
    · exact wpTotal_get_sepc_y hp he
  obtain ⟨c, s1, hc, hs1, hcE⟩ := hget
  subst s1
  refine wpTotal_bind_ok hc ?_
  have hunE : (unsealCap c).E ≥ 0 := by unfold unsealCap; exact hcE
  obtain ⟨_, s2, hsn, hp2⟩ := wpTotal_set_next_pcc_pres hp (unsealCap c) hunE
  refine wpTotal_bind_ok hsn ?_
  sail_wp
  exact hp2

private theorem wpTotal_xret_tail {s : State} (hp : AllRegsPresent s) (he : AllCapsNonNegE s)
    (prev_priv : Privilege) (srcPriv : Privilege) (hpPriv : srcPriv = .Machine ∨ srcPriv = .Supervisor)
    (k : BitVec 64 → SailM ExecutionResult)
    (hk : ∀ tg s_end, AllRegsPresent s_end → wpTotal (k tg) (fun _ _ => True) s_end) :
    wpTotal (do
      let _ ← (do if bne (← cur_privilege ()) Privilege.Machine then
                    writeReg Register.mstatus (Sail.BitVec.updateSubrange (← readReg Register.mstatus) 17 17 0#1)
                  else pure ())
      long_csr_write_callback "mstatus" "mstatush" (← readReg Register.mstatus)
      let _ ← (do if get_config_print_platform () then
                    pure (print_endline
                      ("ret-ing from " ++ (privLevel_to_str prev_priv ++ (" to " ++ privLevel_to_str (← cur_privilege ())))))
                  else pure ())
      let tg ← prepare_xret_target srcPriv
      k tg) (fun _ _ => True) s := by
  obtain ⟨p2, hp2_r⟩ := wpTotal_of_stateEq_eq (wpTotal_cur_privilege hp)
  have hst1 : ∃ s1, ((do
      if bne (← cur_privilege ()) Privilege.Machine then
        writeReg Register.mstatus (Sail.BitVec.updateSubrange (← readReg Register.mstatus) 17 17 0#1)
      else pure ()) : SailM Unit).run s = .ok () s1 ∧ AllRegsPresent s1 ∧ AllCapsNonNegE s1 := by
    rw [esm_bind_ok hp2_r]
    by_cases h2 : bne p2 Privilege.Machine = true
    · obtain ⟨mst, hmst⟩ := hp.get? Register.mstatus
      exact ⟨_, by simp only [h2, ↓reduceIte, esm_bind_ok (readReg_eval hmst)]; rfl, hp.insert _ _,
        he.insert Register.mstatus _ trivial⟩
    · exact ⟨s, by simp [h2], hp, he⟩
  obtain ⟨s1, hs1, hp1, he1⟩ := hst1
  refine wpTotal_bind_ok hs1 ?_
  obtain ⟨msf, hmsf⟩ := hp1.get? Register.mstatus
  refine wpTotal_bind_ok (readReg_eval hmsf) ?_
  refine wpTotal_bind_ok (by rfl : (long_csr_write_callback "mstatus" "mstatush" msf).run s1 = .ok () s1) ?_
  have hpr : ∃ u, ((do
      if get_config_print_platform () then
        pure (print_endline
          ("ret-ing from " ++ (privLevel_to_str prev_priv ++ (" to " ++ privLevel_to_str (← cur_privilege ())))))
      else pure ()) : SailM Unit).run s1 = .ok u s1 := by
    by_cases hcfg : get_config_print_platform () = true
    · obtain ⟨p3, hp3_r⟩ := wpTotal_of_stateEq_eq (wpTotal_cur_privilege hp1)
      refine ⟨(), ?_⟩
      simp only [hcfg, ↓reduceIte]
      rw [esm_bind_ok hp3_r]
      rfl
    · exact ⟨(), by simp [hcfg]⟩
  obtain ⟨u, hu⟩ := hpr
  refine wpTotal_bind_ok hu ?_
  obtain ⟨tg, s_end, htg, hp_end⟩ := wpTotal_prepare_xret_target hp1 he1 srcPriv hpPriv
  exact wpTotal_bind_ok htg (hk tg s_end hp_end)

/-- **Totality of `execute_MRET`**:
    Under `AllRegsPresent`, `AllCapsNonNegE`, and `ValidMstatusMpp` (`mstatus.MPP ≠ 0b10`),
    `execute_MRET` never triggers `internal_error`, assertion failure, or missing-register error. -/
theorem execute_MRET_total :
    NoError (fun s => AllRegsPresent s ∧ AllCapsNonNegE s ∧ ValidMstatusMpp s) (execute_MRET ()) := by
  intro s ⟨hp, he, hmpp⟩
  unfold execute_MRET
  obtain ⟨p, hp_r⟩ := wpTotal_of_stateEq_eq (wpTotal_cur_privilege hp)
  refine wpTotal_bind_ok hp_r ?_
  have hcond_raw : wpTotal ((pure (bne p Privilege.Machine) : SailM Bool) <||>
      (do pure (Functions.not (← ext_check_system_priv ())))) (fun _ s' => s' = s) s :=
    wpTotal_orM_eq (wpTotal_pure_eq _ s)
      (wpTotal_bind_eq (wpTotal_ext_check_system_priv hp) fun _ => wpTotal_pure_eq _ s)
  rw [wpTotal_bind]
  refine wpTotal_mono hcond_raw fun b s0 hs0 => ?_
  subst s0
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨pc, hpc⟩ := hp.get? Register.PC
    obtain ⟨ms, hms⟩ := hp.get? Register.mstatus
    refine wpTotal_bind_ok hp_r ?_
    refine wpTotal_bind_ok (readReg_eval hpc) ?_
    simp only [exception_handler, bind_assoc]
    refine wpTotal_bind_ok hp_r ?_
    let ms1 := Sail.BitVec.updateSubrange ms 3 3 (_get_Mstatus_MPIE ms)
    let ms2 := Sail.BitVec.updateSubrange ms1 7 7 1#1
    let s_m0 : State := { s with regs := s.regs.insert Register.mstatus ms1 }
    let s_m1 : State := { s_m0 with regs := s_m0.regs.insert Register.mstatus ms2 }
    have hp_m1 : AllRegsPresent s_m1 := (hp.insert _ _).insert _ _
    have he_m1 : AllCapsNonNegE s_m1 := (he.insert Register.mstatus _ trivial).insert Register.mstatus _ trivial
    have hms_m0 : s_m0.regs.get? Register.mstatus = some ms1 := by
      simp [s_m0]
    have hms_m1 : s_m1.regs.get? Register.mstatus = some ms2 := by
      simp [s_m1]
    have hmpp_m1 : _get_Mstatus_MPP ms2 ≠ 2#2 := by
      have hkeep : ∀ (m : BitVec 64),
          _get_Mstatus_MPP (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange m 3 3 (_get_Mstatus_MPIE m)) 7 7 1#1) =
            _get_Mstatus_MPP m := fun m => by
        dsimp only [_get_Mstatus_MPP, _get_Mstatus_MPIE, Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange]
        simp only [BitVec.updateSubrange', BitVec.allOnes]
        bv_decide
      rw [show _get_Mstatus_MPP ms2 = _get_Mstatus_MPP ms from hkeep ms]
      exact hmpp ms hms
    refine wpTotal_bind_ok (readReg_eval hms) ?_
    refine wpTotal_bind_ok (readReg_eval hms) ?_
    refine wpTotal_bind_ok (rfl : (writeReg Register.mstatus ms1).run s = .ok () s_m0) ?_
    refine wpTotal_bind_ok (readReg_eval hms_m0) ?_
    refine wpTotal_bind_ok (rfl : (writeReg Register.mstatus ms2).run s_m0 = .ok () s_m1) ?_
    obtain ⟨newP, hnewP⟩ := wpTotal_of_stateEq_eq (wpTotal_privLevel_of_bits hmpp_m1 s_m1)
    refine wpTotal_bind_ok (readReg_eval hms_m1) ?_
    refine wpTotal_bind_ok hnewP ?_
    obtain ⟨_, s_cp, hcp, hp_cp⟩ := wpTotal_set_cur_privilege hp_m1 newP
    have he_cp : AllCapsNonNegE s_cp := by
      unfold set_cur_privilege at hcp
      cases hcp; exact he_m1.insert Register.true_cur_privilege _ trivial
    refine wpTotal_bind_ok hcp ?_
    obtain ⟨ms3, hms3⟩ := hp_cp.get? Register.mstatus
    obtain ⟨eu, heu⟩ := wpTotal_of_stateEq_eq (wpTotal_currentlyEnabled hp_cp .Ext_U)
    refine wpTotal_bind_ok (readReg_eval hms3) ?_
    refine wpTotal_bind_ok heu ?_
    let ms4 := Sail.BitVec.updateSubrange ms3 12 11
      (privLevel_to_bits (if eu then Privilege.User else Privilege.Machine))
    let s_m2 : State := { s_cp with regs := s_cp.regs.insert Register.mstatus ms4 }
    have hms4 : (writeReg Register.mstatus ms4).run s_cp = .ok () s_m2 := rfl
    refine wpTotal_bind_ok (by cases eu <;> rfl :
      (if eu = true then (pure Privilege.User : SailM Privilege) else pure Privilege.Machine).run s_cp =
        .ok (if eu then Privilege.User else Privilege.Machine) s_cp) ?_
    refine wpTotal_bind_ok hms4 ?_
    have htail := wpTotal_xret_tail (hp_cp.insert Register.mstatus ms4) (he_cp.insert Register.mstatus ms4 trivial) p .Machine (Or.inl rfl)
      (fun tg => do set_next_pc tg; pure RETIRE_SUCCESS)
      (fun tg s_end hp_end => by unfold set_next_pc; sail_wp)
    simpa only [bind_assoc] using htail
  · simp only [↓reduceIte]; sail_wp

/-- **Totality of `execute_SRET`**:
    Under `AllRegsPresent` and `AllCapsNonNegE`, `execute_SRET` never triggers
    `internal_error`, assertion failure, or missing-register error. -/
theorem execute_SRET_total :
    NoError (fun s => AllRegsPresent s ∧ AllCapsNonNegE s) (execute_SRET ()) := by
  intro s ⟨hp, he⟩
  unfold execute_SRET
  obtain ⟨p, hp_r⟩ := wpTotal_of_stateEq_eq (wpTotal_cur_privilege hp)
  have hcond : wpTotal ((do
      match (← cur_privilege ()) with
      | .User => pure true
      | .Supervisor => do
        let en ← currentlyEnabled .Ext_S
        pure (Functions.not en) <||> do
          let ms ← readReg Register.mstatus
          pure (_get_Mstatus_TSR ms == 1#1)
      | .Machine => pure (Functions.not (← currentlyEnabled .Ext_S))) <||>
      (do pure (Functions.not (← ext_check_system_priv ())))) (fun _ s' => s' = s) s := by
    refine wpTotal_orM_eq ?_ (wpTotal_bind_eq (wpTotal_ext_check_system_priv hp) fun _ => wpTotal_pure_eq _ s)
    refine wpTotal_bind_eq (wpTotal_cur_privilege hp) fun pr => ?_
    cases pr
    · exact wpTotal_pure_eq true s
    · exact wpTotal_bind_eq (wpTotal_currentlyEnabled hp .Ext_S) fun _ =>
        wpTotal_orM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)
    · exact wpTotal_bind_eq (wpTotal_currentlyEnabled hp .Ext_S) fun _ => wpTotal_pure_eq _ s
  obtain ⟨ill, hill⟩ := wpTotal_of_stateEq_eq hcond
  refine wpTotal_bind_ok hill ?_
  cases ill
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨pc, hpc⟩ := hp.get? Register.PC
    obtain ⟨ms, hms⟩ := hp.get? Register.mstatus
    refine wpTotal_bind_ok hp_r ?_
    refine wpTotal_bind_ok (readReg_eval hpc) ?_
    simp only [exception_handler, bind_assoc]
    refine wpTotal_bind_ok hp_r ?_
    let ms1 := Sail.BitVec.updateSubrange ms 1 1 (_get_Mstatus_SPIE ms)
    let ms2 := Sail.BitVec.updateSubrange ms1 5 5 1#1
    let s_m0 : State := { s with regs := s.regs.insert Register.mstatus ms1 }
    let s_m1 : State := { s_m0 with regs := s_m0.regs.insert Register.mstatus ms2 }
    have hp_m1 : AllRegsPresent s_m1 := (hp.insert _ _).insert _ _
    have he_m1 : AllCapsNonNegE s_m1 := (he.insert Register.mstatus _ trivial).insert Register.mstatus _ trivial
    have hms_m0 : s_m0.regs.get? Register.mstatus = some ms1 := by simp [s_m0]
    have hms_m1 : s_m1.regs.get? Register.mstatus = some ms2 := by simp [s_m1]
    refine wpTotal_bind_ok (readReg_eval hms) ?_
    refine wpTotal_bind_ok (readReg_eval hms) ?_
    refine wpTotal_bind_ok (rfl : (writeReg Register.mstatus ms1).run s = .ok () s_m0) ?_
    refine wpTotal_bind_ok (readReg_eval hms_m0) ?_
    refine wpTotal_bind_ok (rfl : (writeReg Register.mstatus ms2).run s_m0 = .ok () s_m1) ?_
    let newP : Privilege := if _get_Mstatus_SPP ms2 == 1#1 then Privilege.Supervisor else Privilege.User
    obtain ⟨_, s_cp, hcp, hp_cp⟩ := wpTotal_set_cur_privilege hp_m1 newP
    have he_cp : AllCapsNonNegE s_cp := by
      unfold set_cur_privilege at hcp
      cases hcp; exact he_m1.insert Register.true_cur_privilege _ trivial
    refine wpTotal_bind_ok (readReg_eval hms_m1) ?_
    refine wpTotal_bind_ok (by by_cases hs : (_get_Mstatus_SPP ms2 == 1#1) = true <;> simp [newP, hs] :
      (if (_get_Mstatus_SPP ms2 == 1#1) = true then (pure Privilege.Supervisor : SailM Privilege) else pure Privilege.User).run s_m1 =
        .ok newP s_m1) ?_
    refine wpTotal_bind_ok hcp ?_
    obtain ⟨ms3, hms3⟩ := hp_cp.get? Register.mstatus
    let s_m2 : State := { s_cp with regs := s_cp.regs.insert Register.mstatus (Sail.BitVec.updateSubrange ms3 8 8 0#1) }
    refine wpTotal_bind_ok (readReg_eval hms3) ?_
    refine wpTotal_bind_ok (rfl : (writeReg Register.mstatus (Sail.BitVec.updateSubrange ms3 8 8 0#1)).run s_cp = .ok () s_m2) ?_
    have htail := wpTotal_xret_tail (hp_cp.insert Register.mstatus (Sail.BitVec.updateSubrange ms3 8 8 0#1))
      (he_cp.insert Register.mstatus (Sail.BitVec.updateSubrange ms3 8 8 0#1) trivial) p .Supervisor (Or.inr rfl)
      (fun tg => do set_next_pc tg; pure RETIRE_SUCCESS)
      (fun tg s_end hp_end => by unfold set_next_pc; sail_wp)
    simpa only [bind_assoc] using htail
  · simp only [↓reduceIte]; sail_wp

/-! ### 4. Totality of `doCSR` (Denied & YLEN Paths) -/

/-- **Totality of denied `doCSR`**:
    Whenever `check_CSR csr p isW` returns `false`, `doCSR` succeeds without error
    and returns `Illegal_Instruction ()`. -/
theorem doCSR_denied_total (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (isW isImm : Bool) (p : Privilege) :
    TotalHoare
      (fun s => (cur_privilege ()).run s = .ok p s ∧ (check_CSR csr p isW).run s = .ok false s)
      (doCSR csr rs1 rd op isW isImm)
      (fun res _ => res = .Illegal_Instruction ()) := by
  intro s ⟨hcur, hchk⟩
  unfold doCSR
  refine wpTotal_bind_ok hcur ?_
  refine wpTotal_bind_ok hchk ?_
  simp only [Functions.not, Bool.not_false, ↓reduceIte]
  sail_wp

private theorem is_ylen_csr_cases {csr : BitVec 12} (hylen : is_ylen_csr csr = true) :
    csr = 0x7B1#12 ∨ csr = 0x7B2#12 ∨ csr = 0x7B3#12 ∨
    csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
    csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
    csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12 ∨
    csr = 0x7BE#12 ∨ csr = 0x7BF#12 ∨ csr = 0x03F#12 := by
  unfold is_ylen_csr csr_type at hylen
  split at hylen <;> simp_all
  · exact absurd hylen (by decide)

private theorem wpTotal_is_CSR_defined_ylen_impl {csr : BitVec 12} {s : State}
    (hp : AllRegsPresent s)
    (himpl : csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
             csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
             csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12) :
    wpTotal (is_CSR_defined csr) (fun _ s' => s' = s) s := by
  rcases himpl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold is_CSR_defined
     first
     | exact wpTotal_pure_eq _ s
     | exact wpTotal_currentlyEnabled hp _
     | exact wpTotal_cheri_registers_enabled hp
     | exact wpTotal_andM_eq (wpTotal_cheri_registers_enabled hp) (wpTotal_currentlyEnabled hp _))

private theorem wpTotal_check_CSR_ylen_impl {csr : BitVec 12} {s : State}
    (hp : AllRegsPresent s) (p : Privilege) (isW : Bool)
    (himpl : csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
             csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
             csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12) :
    wpTotal (check_CSR csr p isW) (fun _ s' => s' = s) s := by
  have hname : wpTotal (csr_name_map_forwards csr) (fun _ s' => s' = s) s := by
    rcases himpl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact wpTotal_pure_eq _ s
  have hzstid : wpTotal (is_zstid_csr csr) (fun _ s' => s' = s) s := by
    unfold is_zstid_csr
    exact wpTotal_bind_eq hname fun _ =>
      wpTotal_orM_eq (wpTotal_pure_eq _ s)
        (wpTotal_bind_eq hname fun _ =>
          wpTotal_orM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_eq hname fun _ => wpTotal_pure_eq _ s))
  have hasr : wpTotal (check_CSR_ASR csr isW) (fun _ s' => s' = s) s := by
    unfold check_CSR_ASR
    refine wpTotal_bind_eq hzstid fun _ => ?_
    exact wpTotal_ite_eq
      (wpTotal_bind_pure_eq _ (wpTotal_bind_eq (wpTotal_pcc_access_system_regs hp) fun _ => wpTotal_pure_eq _ s))
      (wpTotal_bind_pure_eq _ (wpTotal_bind_eq (wpTotal_pcc_access_system_regs hp) fun _ => wpTotal_pure_eq _ s))
  have htv : wpTotal (check_TVM_SATP csr p) (fun _ s' => s' = s) s := by
    unfold check_TVM_SATP
    exact wpTotal_bind_eq (wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_andM_eq (wpTotal_pure_eq _ s)
      (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s))) fun _ => wpTotal_pure_eq _ s
  have hce : wpTotal (check_Counteren csr p) (fun _ s' => s' = s) s := by
    unfold check_Counteren
    refine wpTotal_ite_eq (wpTotal_pure_eq true s) ?_
    exact wpTotal_bind_readReg_eq hp fun _ =>
      wpTotal_bind_readReg_eq hp fun _ => wpTotal_feature_enabled_for_priv hp p _ _
  have hst : wpTotal (check_Stimecmp csr p) (fun _ s' => s' = s) s := by
    unfold check_Stimecmp
    refine wpTotal_ite_eq (wpTotal_pure_eq true s) ?_
    exact wpTotal_orM_eq (wpTotal_pure_eq _ s)
      (wpTotal_andM_eq (wpTotal_pure_eq _ s)
        (wpTotal_bind_readReg_eq hp fun _ =>
          wpTotal_andM_eq (wpTotal_pure_eq _ s)
            (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)))
  have hsd : wpTotal (check_seed_CSR csr p isW) (fun _ s' => s' = s) s := by
    unfold check_seed_CSR
    refine wpTotal_ite_eq (wpTotal_pure_eq true s) (wpTotal_ite_eq (wpTotal_pure_eq false s) ?_)
    cases p
    · exact wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s
    · exact wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s
    · exact wpTotal_pure_eq true s
  unfold check_CSR
  exact wpTotal_andM_eq (wpTotal_is_CSR_defined_ylen_impl hp himpl)
    (wpTotal_andM_eq (wpTotal_pure_eq _ s)
      (wpTotal_andM_eq (wpTotal_pure_eq _ s)
        (wpTotal_andM_eq hasr (wpTotal_andM_eq htv (wpTotal_andM_eq hce (wpTotal_andM_eq hst hsd))))))

private theorem bitvec5_cases (idx : BitVec 5) :
    idx = 0#5 ∨ idx = 1#5 ∨ idx = 2#5 ∨ idx = 3#5 ∨ idx = 4#5 ∨ idx = 5#5 ∨ idx = 6#5 ∨ idx = 7#5 ∨
    idx = 8#5 ∨ idx = 9#5 ∨ idx = 10#5 ∨ idx = 11#5 ∨ idx = 12#5 ∨ idx = 13#5 ∨ idx = 14#5 ∨ idx = 15#5 ∨
    idx = 16#5 ∨ idx = 17#5 ∨ idx = 18#5 ∨ idx = 19#5 ∨ idx = 20#5 ∨ idx = 21#5 ∨ idx = 22#5 ∨ idx = 23#5 ∨
    idx = 24#5 ∨ idx = 25#5 ∨ idx = 26#5 ∨ idx = 27#5 ∨ idx = 28#5 ∨ idx = 29#5 ∨ idx = 30#5 ∨ idx = 31#5 := by
  bv_decide

private theorem wpTotal_rX_full_eq {s : State} (hp : AllRegsPresent s) (idx : BitVec 5) :
    wpTotal (rX_full (regno.Regno (BitVec.toNatInt idx))) (fun _ s' => s' = s) s := by
  rcases bitvec5_cases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold rX_full; first | exact wpTotal_pure_eq _ s | exact wpTotal_readReg_eq hp)

private theorem wpTotal_rX_bits {s : State} (hp : AllRegsPresent s) (rs : regidx) :
    wpTotal (rX_bits rs) (fun _ s' => s' = s) s := by
  unfold rX_bits rX
  cases rs with | Regidx idx =>
  exact wpTotal_bind_eq (wpTotal_rX_full_eq hp idx) fun _ => wpTotal_pure_eq _ s

private theorem wpTotal_readReg_nonNegE {r : Register} {s : State}
    (hp : AllRegsPresent s) (he : AllCapsNonNegE s) :
    wpTotal (LeanRV64D.readReg r)
      (fun v s' => s' = s ∧ RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r v) s := by
  obtain ⟨v, hv⟩ := hp.get? r
  exact ⟨v, s, readReg_eval hv, rfl, he r v hv⟩

private theorem wpTotal_writeReg_pres {r : Register} {v : RegisterType r} {s : State}
    (hp : AllRegsPresent s) :
    wpTotal (LeanRV64D.writeReg r v) (fun _ s' => AllRegsPresent s') s := by
  rw [wpTotal_writeReg]; exact hp.insert r v

private theorem wpTotal_rY_bits {s : State} (hp : AllRegsPresent s) (he : AllCapsNonNegE s) (rs : regidx) :
    wpTotal (rY_bits rs) (fun c s' => s' = s ∧ c.E ≥ 0) s := by
  unfold rY_bits rY
  cases rs with | Regidx idx =>
  rcases bitvec5_cases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold rX_full; first
      | exact ⟨zero_reg, s, rfl, rfl, by decide⟩
      | exact wpTotal_readReg_nonNegE hp he)

private theorem wpTotal_wX_full_pres {s : State} (hp : AllRegsPresent s) (idx : BitVec 5) (c : Capability) :
    wpTotal (wX_full (regno.Regno (BitVec.toNatInt idx)) c) (fun _ s' => AllRegsPresent s') s := by
  rcases bitvec5_cases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold wX_full; first
      | exact wpTotal_mono (wpTotal_pure_eq () s) (fun _ _ h => h ▸ hp)
      | exact wpTotal_writeReg_pres hp)

private theorem wpTotal_xreg_write_callback_eq (r : regidx) (v : BitVec 64) (s : State) :
    wpTotal (xreg_write_callback r v) (fun _ s' => s' = s) s := by
  unfold xreg_write_callback reg_name_forwards
  cases r with | Regidx idx =>
  refine wpTotal_bind_eq ?_ fun _ => wpTotal_pure_eq _ s
  cases hcfg : get_config_use_abi_names ()
  · simp only [Bool.false_eq_true, ↓reduceIte, Functions.not, Bool.not_false]
    exact wpTotal_pure_eq _ s
  · simp only [↓reduceIte]
    exact wpTotal_pure_eq _ s

private theorem wpTotal_wX_bits {s : State} (hp : AllRegsPresent s) (rd : regidx) (v : BitVec 64) :
    wpTotal (wX_bits rd v) (fun _ s' => AllRegsPresent s') s := by
  unfold wX_bits wX
  cases rd with | Regidx idx =>
  obtain ⟨_, s1, h1, hp1⟩ := wpTotal_wX_full_pres hp idx (regval_into_reg v)
  refine wpTotal_bind_ok h1 ?_
  split
  · exact wpTotal_mono (wpTotal_xreg_write_callback_eq _ v s1) fun _ _ h => h ▸ hp1
  · exact wpTotal_mono (wpTotal_pure_eq () s1) fun _ _ h => h ▸ hp1

private theorem wpTotal_wY_bits {s : State} (hp : AllRegsPresent s) (rd : regidx) (c : Capability) :
    wpTotal (wY_bits rd c) (fun _ s' => AllRegsPresent s') s := by
  unfold wY_bits wY
  cases rd with | Regidx idx =>
  obtain ⟨_, s1, h1, hp1⟩ := wpTotal_wX_full_pres hp idx c
  refine wpTotal_bind_ok h1 ?_
  split
  · exact wpTotal_mono (wpTotal_xreg_write_callback_eq _ c.address s1) fun _ _ h => h ▸ hp1
  · exact wpTotal_mono (wpTotal_pure_eq () s1) fun _ _ h => h ▸ hp1

private theorem wpTotal_tvec_y_vector_range_check {s : State} (hp : AllRegsPresent s)
    (tvec : Capability) (hE : tvec.E ≥ 0)
    (hmode : _get_Mtvec_Mode tvec.address ≠ 2#2 ∧ _get_Mtvec_Mode tvec.address ≠ 3#2) :
    wpTotal (tvec_y_vector_range_check tvec) (fun _ s' => s' = s) s := by
  unfold tvec_y_vector_range_check
  have hcases : _get_Mtvec_Mode tvec.address = 0#2 ∨ _get_Mtvec_Mode tvec.address = 1#2 := by
    bv_decide
  have hbase : wpTotal (tvec_base_addr (Mk_Mtvec tvec.address)) (fun _ s' => s' = s) s := by
    unfold tvec_base_addr
    rcases hcases with hm | hm <;> simp [Mk_Mtvec, hm, trapVectorMode_bits_forwards] <;>
      exact wpTotal_pure_eq _ s
  obtain ⟨ba, hba⟩ := wpTotal_of_stateEq_eq hbase
  obtain ⟨⟨rep, _⟩, s1, hsca, hs1, _⟩ := wpTotal_setCapAddr tvec ba hE s
  subst s1
  refine wpTotal_bind_ok hba ?_
  refine wpTotal_bind_ok hsca ?_
  dsimp only [clearTagIf]
  by_cases hvec : (_get_Mtvec_Mode (Mk_Mtvec tvec.address) != trapVectorMode_bits_backwards .TV_Vector) = true
  · simp only [hvec, ↓reduceIte]; exact wpTotal_pure_eq _ s
  · simp only [hvec, Bool.false_eq_true, ↓reduceIte]
    have h1 : _get_Mtvec_Mode (Mk_Mtvec tvec.address) = 1#2 := by
      simpa [Mk_Mtvec, trapVectorMode_bits_backwards] using hvec
    have hta : ∀ (max_int : InterruptType), ∃ a, tvec_addr (Mk_Mtvec tvec.address)
        (_update_Mcause_IsInterrupt
          (_update_Mcause_Cause (Mk_Mcause (zeros (n := 64)))
            (zero_extend (m := 63) (interruptType_to_bits max_int))) 1#1) = some a := fun max_int => by
      unfold tvec_addr
      simp only [h1, trapVectorMode_bits_forwards]
      split <;> exact ⟨_, rfl⟩
    have hstep : ∀ (a : BitVec 64),
        wpTotal (do
          let y ← setCapAddr { tvec with tag := tvec.tag && Functions.not (Functions.not rep) } a
          let __do_lift ←
            pure (Functions.not y.fst) <||> do
                let __do_lift ← convertInvalidAddrCap y.snd
                pure (Functions.not __do_lift.tag)
          pure { tvec with tag := tvec.tag && Functions.not (Functions.not rep) && Functions.not __do_lift })
          (fun _ s' => s' = s) s := fun a => by
      have htE : ({ tvec with tag := tvec.tag && Functions.not (Functions.not rep) } : Capability).E ≥ 0 := hE
      obtain ⟨⟨rep2, c2⟩, s2, hsca2, hs2, hc2E⟩ := wpTotal_setCapAddr { tvec with tag := tvec.tag && Functions.not (Functions.not rep) } a htE s
      subst s2
      refine wpTotal_bind_ok hsca2 ?_
      obtain ⟨c3, s3, hci, hs3, _⟩ := wpTotal_convertInvalidAddrCap c2 (hc2E ▸ htE) s
      subst s3
      refine wpTotal_bind_eq (wpTotal_orM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_ok hci (wpTotal_pure_eq _ s))) fun _ =>
        wpTotal_pure_eq _ s
    refine wpTotal_bind_eq (wpTotal_currentlyEnabled hp .Ext_Sscofpmf) fun b => ?_
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine wpTotal_bind_pure_eq InterruptType.I_M_External ?_
      obtain ⟨a, ha⟩ := hta InterruptType.I_M_External
      rw [ha]; dsimp only
      exact wpTotal_bind_pure_eq a (hstep a)
    · simp only [↓reduceIte]
      refine wpTotal_bind_pure_eq InterruptType.Local_Counter_Overflow ?_
      obtain ⟨a, ha⟩ := hta InterruptType.Local_Counter_Overflow
      rw [ha]; dsimp only
      exact wpTotal_bind_pure_eq a (hstep a)

private theorem legalize_tvec_mode_valid (o v : BitVec 64)
    (ho : _get_Mtvec_Mode o ≠ 2#2 ∧ _get_Mtvec_Mode o ≠ 3#2) :
    _get_Mtvec_Mode (legalize_tvec o v) ≠ 2#2 ∧ _get_Mtvec_Mode (legalize_tvec o v) ≠ 3#2 := by
  have hupd_mode : ∀ (a : BitVec 64) (m : BitVec 2), _get_Mtvec_Mode (_update_Mtvec_Mode a m) = m := by
    intro a m
    unfold _get_Mtvec_Mode _update_Mtvec_Mode Sail.BitVec.extractLsb Sail.BitVec.updateSubrange
    simp only [BitVec.updateSubrange', BitVec.allOnes]
    bv_decide
  unfold legalize_tvec Mk_Mtvec
  have hv : _get_Mtvec_Mode v = 0#2 ∨ _get_Mtvec_Mode v = 1#2 ∨
            _get_Mtvec_Mode v = 2#2 ∨ _get_Mtvec_Mode v = 3#2 := by bv_decide
  rcases hv with h | h | h | h
  · simp [h, trapVectorMode_bits_forwards]
  · simp [h, trapVectorMode_bits_forwards]
  · simp [h, trapVectorMode_bits_forwards, hupd_mode]; exact ho
  · simp [h, trapVectorMode_bits_forwards, hupd_mode]; exact ho

private theorem wpTotal_read_ylen_csr_impl {csr : BitVec 12} {s : State}
    (hp : AllRegsPresent s) (he : AllCapsNonNegE s) (w : Capability)
    (himpl : csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
             csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
             csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12) :
    wpTotal (read_ylen_csr csr w) (fun _ s' => s' = s) s := by
  rcases himpl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold read_ylen_csr
    first
    | exact wpTotal_readReg_eq hp
    | exact wpTotal_mono (wpTotal_get_mepc_y hp he) (fun _ _ h => h.1)
    | exact wpTotal_mono (wpTotal_get_sepc_y hp he) (fun _ _ h => h.1)

private theorem setCapAddrChecked_address {c c' : Capability} {addr : BitVec 64} {allow : Bool}
    {s : State} (hE : c.E ≥ 0) (h : (setCapAddrChecked c addr allow).run s = .ok c' s) :
    c'.address = addr := by
  unfold setCapAddrChecked setCapAddr at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨rep, hrep⟩ := wpTotal_of_stateEq_eq (wpTotal_capBoundsEqual c { c with address := addr } hE hE s)
  rw [esm_bind_ok hrep] at h
  obtain ⟨hc', _⟩ := pure_ok_iff.mp h
  rw [← hc']
  rfl

private theorem setCapCSRAddr_address {c c' : Capability} {addr : BitVec 64}
    {s : State} (hE : c.E ≥ 0) (h : (setCapCSRAddr c addr).run s = .ok c' s) :
    c'.address = addr := by
  unfold setCapCSRAddr at h
  obtain ⟨nc, s1, h1, hs1, hncE⟩ := wpTotal_setCapAddrChecked c addr false hE s
  subst s1
  rw [esm_bind_ok h1] at h
  have ha : nc.address = addr := setCapAddrChecked_address hE h1
  obtain ⟨b, hb⟩ := wpTotal_of_stateEq_eq (wpTotal_orM_eq (wpTotal_pure_eq (validAddr nc.address) s) (wpTotal_capBoundsInfinite nc (hncE ▸ hE) s))
  rw [esm_bind_ok hb] at h
  obtain ⟨hc', _⟩ := pure_ok_iff.mp h
  rw [← hc']; exact ha

private theorem wpTotal_write_ylen_csr_impl {csr : BitVec 12} {s : State}
    (hp : AllRegsPresent s) (v : Capability) (hvE : v.E ≥ 0)
    (hmtv : ∀ c, s.regs.get? Register.mtvec_y = some c → _get_Mtvec_Mode c.address ≠ 2#2 ∧ _get_Mtvec_Mode c.address ≠ 3#2)
    (hstv : ∀ c, s.regs.get? Register.stvec_y = some c → _get_Mtvec_Mode c.address ≠ 2#2 ∧ _get_Mtvec_Mode c.address ≠ 3#2)
    (himpl : csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
             csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
             csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12) :
    wpTotal (write_ylen_csr csr v) (fun _ s' => AllRegsPresent s') s := by
  have hcb : ∀ (st : State) (c : BitVec 12) (a : BitVec 64),
      wpTotal (csr_name_map_forwards c) (fun _ s' => s' = st) st →
      wpTotal (csr_id_write_callback c a) (fun _ s' => s' = st) st := fun st c a hn => by
    unfold csr_id_write_callback; exact wpTotal_bind_eq hn fun _ => wpTotal_pure_eq _ st
  have hreg_ins : ∀ {r : Register} (v0 : RegisterType r),
      ({ s with regs := s.regs.insert r v0 } : State).regs.get? r = some v0 := fun v0 => by
    rw [Std.ExtDHashMap.get?_insert]; simp
  let v' : Capability := { v with tag := v.tag && Functions.not (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed v) }
  have hv'E : v'.E ≥ 0 := hvE
  rcases himpl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show write_ylen_csr 0x305#12 v =
        (do let res ← (do set_mtvec_y v'; readReg Register.mtvec_y); csr_id_write_callback 0x305#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.mtvec_y
    obtain ⟨vc, s1, hcv, hs1, hvcE⟩ := wpTotal_convertInvalidAddrCap v' hv'E s; subst s1
    obtain ⟨vc2, s2, hsc, hs2, hvc2E⟩ := wpTotal_setCapAddrChecked vc (legalize_tvec (Mk_Mtvec old.address) vc.address) false (hvcE ▸ hv'E) s; subst s2
    have hmode : _get_Mtvec_Mode vc2.address ≠ 2#2 ∧ _get_Mtvec_Mode vc2.address ≠ 3#2 := by
      rw [setCapAddrChecked_address (hvcE ▸ hv'E) hsc]
      exact legalize_tvec_mode_valid old.address vc.address (hmtv old hold)
    obtain ⟨vr, hvr⟩ := wpTotal_of_stateEq_eq (wpTotal_tvec_y_vector_range_check hp vc2 (hvc2E ▸ hvcE ▸ hv'E) hmode)
    let s' := { s with regs := s.regs.insert Register.mtvec_y vr }
    refine wpTotal_bind_ok (by unfold set_mtvec_y legalize_tvec_y; simp only [bind_assoc]; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hcv, esm_bind_ok hsc, esm_bind_ok hvr]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.mtvec_y) vr)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x340#12 v =
        (do let res ← (do set_mscratch_y v'; readReg Register.mscratch_y); csr_id_write_callback 0x340#12 res.address) from rfl]
    simp only [bind_assoc]
    let s' := { s with regs := s.regs.insert Register.mscratch_y v' }
    refine wpTotal_bind_ok (rfl : (set_mscratch_y v').run s = .ok () s') ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.mscratch_y) v')) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x341#12 v =
        (do let res ← (do set_mepc_y v'; readReg Register.mepc_y); csr_id_write_callback 0x341#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨vc, s1, hcv, hs1, hvcE⟩ := wpTotal_convertInvalidAddrCap v' hv'E s; subst s1
    obtain ⟨vc2, s2, hsc, hs2, _⟩ := wpTotal_setCapAddrChecked vc (legalize_xepc vc.address) true (hvcE ▸ hv'E) s; subst s2
    let s' := { s with regs := s.regs.insert Register.mepc_y vc2 }
    refine wpTotal_bind_ok (by unfold set_mepc_y legalize_epc_y; rw [esm_bind_ok hcv, esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.mepc_y) vc2)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x105#12 v =
        (do let res ← (do set_stvec_y v'; readReg Register.stvec_y); csr_id_write_callback 0x105#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.stvec_y
    obtain ⟨vc, s1, hcv, hs1, hvcE⟩ := wpTotal_convertInvalidAddrCap v' hv'E s; subst s1
    obtain ⟨vc2, s2, hsc, hs2, hvc2E⟩ := wpTotal_setCapAddrChecked vc (legalize_tvec (Mk_Mtvec old.address) vc.address) false (hvcE ▸ hv'E) s; subst s2
    have hmode : _get_Mtvec_Mode vc2.address ≠ 2#2 ∧ _get_Mtvec_Mode vc2.address ≠ 3#2 := by
      rw [setCapAddrChecked_address (hvcE ▸ hv'E) hsc]
      exact legalize_tvec_mode_valid old.address vc.address (hstv old hold)
    obtain ⟨vr, hvr⟩ := wpTotal_of_stateEq_eq (wpTotal_tvec_y_vector_range_check hp vc2 (hvc2E ▸ hvcE ▸ hv'E) hmode)
    let s' := { s with regs := s.regs.insert Register.stvec_y vr }
    refine wpTotal_bind_ok (by unfold set_stvec_y legalize_tvec_y; simp only [bind_assoc]; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hcv, esm_bind_ok hsc, esm_bind_ok hvr]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.stvec_y) vr)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x140#12 v =
        (do let res ← (do set_sscratch_y v'; readReg Register.sscratch_y); csr_id_write_callback 0x140#12 res.address) from rfl]
    simp only [bind_assoc]
    let s' := { s with regs := s.regs.insert Register.sscratch_y v' }
    refine wpTotal_bind_ok (rfl : (set_sscratch_y v').run s = .ok () s') ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.sscratch_y) v')) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x141#12 v =
        (do let res ← (do set_sepc_y v'; readReg Register.sepc_y); csr_id_write_callback 0x141#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨vc, s1, hcv, hs1, hvcE⟩ := wpTotal_convertInvalidAddrCap v' hv'E s; subst s1
    obtain ⟨vc2, s2, hsc, hs2, _⟩ := wpTotal_setCapAddrChecked vc (legalize_xepc vc.address) true (hvcE ▸ hv'E) s; subst s2
    let s' := { s with regs := s.regs.insert Register.sepc_y vc2 }
    refine wpTotal_bind_ok (by unfold set_sepc_y legalize_epc_y; rw [esm_bind_ok hcv, esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.sepc_y) vc2)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x03F#12 v =
        (do let res ← (do set_ddc v'; readReg Register.ddc); csr_id_write_callback 0x03F#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨vc, s1, hcv, hs1, _⟩ := wpTotal_convertInvalidAddrCap v' hv'E s; subst s1
    let s' := { s with regs := s.regs.insert Register.ddc vc }
    refine wpTotal_bind_ok (by unfold set_ddc; rw [esm_bind_ok hcv]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.ddc) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x37F#12 v =
        (do let res ← (do set_mtidc v'; readReg Register.mtidc); csr_id_write_callback 0x37F#12 res.address) from rfl]
    simp only [bind_assoc]
    let s' := { s with regs := s.regs.insert Register.mtidc v' }
    refine wpTotal_bind_ok (rfl : (set_mtidc v').run s = .ok () s') ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.mtidc) v')) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x17F#12 v =
        (do let res ← (do set_stidc v'; readReg Register.stidc); csr_id_write_callback 0x17F#12 res.address) from rfl]
    simp only [bind_assoc]
    let s' := { s with regs := s.regs.insert Register.stidc v' }
    refine wpTotal_bind_ok (rfl : (set_stidc v').run s = .ok () s') ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.stidc) v')) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr 0x07F#12 v =
        (do let res ← (do set_utidc v'; readReg Register.utidc); csr_id_write_callback 0x07F#12 res.address) from rfl]
    simp only [bind_assoc]
    let s' := { s with regs := s.regs.insert Register.utidc v' }
    refine wpTotal_bind_ok (rfl : (set_utidc v').run s = .ok () s') ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.utidc) v')) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _

private theorem wpTotal_write_ylen_csr_with_xlen_impl {csr : BitVec 12} {s : State}
    (hp : AllRegsPresent s) (he : AllCapsNonNegE s) (v : BitVec 64)
    (hmtv : ∀ c, s.regs.get? Register.mtvec_y = some c → _get_Mtvec_Mode c.address ≠ 2#2 ∧ _get_Mtvec_Mode c.address ≠ 3#2)
    (hstv : ∀ c, s.regs.get? Register.stvec_y = some c → _get_Mtvec_Mode c.address ≠ 2#2 ∧ _get_Mtvec_Mode c.address ≠ 3#2)
    (himpl : csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
             csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
             csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12) :
    wpTotal (write_ylen_csr_with_xlen csr v) (fun _ s' => AllRegsPresent s') s := by
  have hcb : ∀ (st : State) (c : BitVec 12) (a : BitVec 64),
      wpTotal (csr_name_map_forwards c) (fun _ s' => s' = st) st →
      wpTotal (csr_id_write_callback c a) (fun _ s' => s' = st) st := fun st c a hn => by
    unfold csr_id_write_callback; exact wpTotal_bind_eq hn fun _ => wpTotal_pure_eq _ st
  have hreg_ins : ∀ {r : Register} (v0 : RegisterType r),
      ({ s with regs := s.regs.insert r v0 } : State).regs.get? r = some v0 := fun v0 => by
    rw [Std.ExtDHashMap.get?_insert]; simp
  rcases himpl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show write_ylen_csr_with_xlen 0x305#12 v =
        (do let res ← (do set_mtvec v; readReg Register.mtvec_y); csr_id_write_callback 0x305#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.mtvec_y
    have hoE : old.E ≥ 0 := he Register.mtvec_y old hold
    let mtv := legalize_tvec (Mk_Mtvec old.address) (convertInvalidAddrBits v)
    obtain ⟨vc, s1, hsc, hs1, hvcE⟩ := wpTotal_setCapCSRAddr old mtv hoE s; subst s1
    have hmode : _get_Mtvec_Mode vc.address ≠ 2#2 ∧ _get_Mtvec_Mode vc.address ≠ 3#2 := by
      rw [setCapCSRAddr_address hoE hsc]
      exact legalize_tvec_mode_valid old.address (convertInvalidAddrBits v) (hmtv old hold)
    obtain ⟨vr, hvr⟩ := wpTotal_of_stateEq_eq (wpTotal_tvec_y_vector_range_check hp vc (hvcE ▸ hoE) hmode)
    let s' := { s with regs := s.regs.insert Register.mtvec_y vr }
    refine wpTotal_bind_ok (by unfold set_mtvec; rw [esm_bind_ok (readReg_eval hold), pure_bind, esm_bind_ok (readReg_eval hold), esm_bind_ok hsc, esm_bind_ok hvr]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.mtvec_y) vr)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x340#12 v =
        (do let res ← (do set_mscratch v; readReg Register.mscratch_y); csr_id_write_callback 0x340#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.mscratch_y
    obtain ⟨vc, s1, hsc, hs1, _⟩ := wpTotal_setCapAddrChecked old v false (he _ old hold) s; subst s1
    let s' := { s with regs := s.regs.insert Register.mscratch_y vc }
    refine wpTotal_bind_ok (by unfold set_mscratch; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.mscratch_y) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x341#12 v =
        (do let res ← (do set_mepc v; readReg Register.mepc_y); csr_id_write_callback 0x341#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.mepc_y
    obtain ⟨vc, s1, hsc, hs1, _⟩ := wpTotal_setCapCSRAddr old (legalize_xepc (convertInvalidAddrBits v)) (he _ old hold) s; subst s1
    let s' := { s with regs := s.regs.insert Register.mepc_y vc }
    refine wpTotal_bind_ok (by unfold set_mepc; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.mepc_y) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x105#12 v =
        (do let res ← (do set_stvec v; readReg Register.stvec_y); csr_id_write_callback 0x105#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.stvec_y
    have hoE : old.E ≥ 0 := he Register.stvec_y old hold
    let stv := legalize_tvec (Mk_Mtvec old.address) (convertInvalidAddrBits v)
    obtain ⟨vc, s1, hsc, hs1, hvcE⟩ := wpTotal_setCapCSRAddr old stv hoE s; subst s1
    have hmode : _get_Mtvec_Mode vc.address ≠ 2#2 ∧ _get_Mtvec_Mode vc.address ≠ 3#2 := by
      rw [setCapCSRAddr_address hoE hsc]
      exact legalize_tvec_mode_valid old.address (convertInvalidAddrBits v) (hstv old hold)
    obtain ⟨vr, hvr⟩ := wpTotal_of_stateEq_eq (wpTotal_tvec_y_vector_range_check hp vc (hvcE ▸ hoE) hmode)
    let s' := { s with regs := s.regs.insert Register.stvec_y vr }
    refine wpTotal_bind_ok (by unfold set_stvec; rw [esm_bind_ok (readReg_eval hold), pure_bind, esm_bind_ok (readReg_eval hold), esm_bind_ok hsc, esm_bind_ok hvr]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.stvec_y) vr)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x140#12 v =
        (do let res ← (do set_sscratch v; readReg Register.sscratch_y); csr_id_write_callback 0x140#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.sscratch_y
    obtain ⟨vc, s1, hsc, hs1, _⟩ := wpTotal_setCapAddrChecked old v false (he _ old hold) s; subst s1
    let s' := { s with regs := s.regs.insert Register.sscratch_y vc }
    refine wpTotal_bind_ok (by unfold set_sscratch; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.sscratch_y) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x141#12 v =
        (do let res ← (do set_sepc v; readReg Register.sepc_y); csr_id_write_callback 0x141#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.sepc_y
    obtain ⟨vc, s1, hsc, hs1, _⟩ := wpTotal_setCapCSRAddr old (legalize_xepc (convertInvalidAddrBits v)) (he _ old hold) s; subst s1
    let s' := { s with regs := s.regs.insert Register.sepc_y vc }
    refine wpTotal_bind_ok (by unfold set_sepc; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.sepc_y) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x03F#12 v =
        (do let res ← (do set_ddc_xlen v; readReg Register.ddc); csr_id_write_callback 0x03F#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.ddc
    obtain ⟨vc, s1, hsc, hs1, _⟩ := wpTotal_setCapCSRAddr old (convertInvalidAddrBits v) (he _ old hold) s; subst s1
    let s' := { s with regs := s.regs.insert Register.ddc vc }
    refine wpTotal_bind_ok (by unfold set_ddc_xlen; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.ddc) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x37F#12 v =
        (do let res ← (do set_mtidc_xlen v; readReg Register.mtidc); csr_id_write_callback 0x37F#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.mtidc
    obtain ⟨vc, s1, hsc, hs1, _⟩ := wpTotal_setCapAddrChecked old v false (he _ old hold) s; subst s1
    let s' := { s with regs := s.regs.insert Register.mtidc vc }
    refine wpTotal_bind_ok (by unfold set_mtidc_xlen; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.mtidc) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x17F#12 v =
        (do let res ← (do set_stidc_xlen v; readReg Register.stidc); csr_id_write_callback 0x17F#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.stidc
    obtain ⟨vc, s1, hsc, hs1, _⟩ := wpTotal_setCapAddrChecked old v false (he _ old hold) s; subst s1
    let s' := { s with regs := s.regs.insert Register.stidc vc }
    refine wpTotal_bind_ok (by unfold set_stidc_xlen; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.stidc) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _
  · rw [show write_ylen_csr_with_xlen 0x07F#12 v =
        (do let res ← (do set_utidc_xlen v; readReg Register.utidc); csr_id_write_callback 0x07F#12 res.address) from rfl]
    simp only [bind_assoc]
    obtain ⟨old, hold⟩ := hp.get? Register.utidc
    obtain ⟨vc, s1, hsc, hs1, _⟩ := wpTotal_setCapAddrChecked old v false (he _ old hold) s; subst s1
    let s' := { s with regs := s.regs.insert Register.utidc vc }
    refine wpTotal_bind_ok (by unfold set_utidc_xlen; rw [esm_bind_ok (readReg_eval hold), esm_bind_ok hsc]; rfl) ?_
    refine wpTotal_bind_ok (readReg_eval (hreg_ins (r := Register.utidc) vc)) ?_
    exact wpTotal_mono (hcb s' _ _ (wpTotal_pure_eq _ s')) fun _ _ h => h ▸ hp.insert _ _

/-- **Totality of YLEN `doCSR`**:
    For every YLEN CSR (`is_ylen_csr csr = true`), when all registers are present,
    all capabilities have `E ≥ 0`, `debug_mode_active = false`, and `ValidTvecMode` holds,
    `doCSR` never hits any `internal_error` (including the 5 commented-out debug CSRs
    `0x7b1..0x7b3`, `0x7be`, `0x7bf`, which `is_CSR_defined` rejects). -/
theorem doCSR_ylen_total (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (isW isImm : Bool) (hylen : is_ylen_csr csr = true) :
    NoError (fun s => AllRegsPresent s ∧ AllCapsNonNegE s ∧ ValidTvecMode s ∧
                      s.regs.get? Register.debug_mode_active = some false)
      (doCSR csr rs1 rd op isW isImm) := by
  intro s ⟨hp, he, ⟨hmtv, hstv⟩, hdbg⟩
  have himpl_or_dbg :
      (csr = 0x7B1#12 ∨ csr = 0x7B2#12 ∨ csr = 0x7B3#12 ∨ csr = 0x7BE#12 ∨ csr = 0x7BF#12) ∨
      (csr = 0x305#12 ∨ csr = 0x340#12 ∨ csr = 0x341#12 ∨
       csr = 0x105#12 ∨ csr = 0x140#12 ∨ csr = 0x141#12 ∨
       csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12) := by
    rcases is_ylen_csr_cases hylen with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  rcases himpl_or_dbg with hdbg_csr | himpl
  · obtain ⟨p, hcur⟩ := wpTotal_of_stateEq_eq (wpTotal_cur_privilege hp)
    have hdef_false : (is_CSR_defined csr).run s = .ok false s := by
      obtain ⟨ce, hce⟩ := wpTotal_of_stateEq_eq (wpTotal_cheri_registers_enabled hp)
      rcases hdbg_csr with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · unfold is_CSR_defined
        change ((cheri_registers_enabled ()) <&&> (readReg Register.debug_mode_active)).run s = .ok false s
        unfold _root_.andM; rw [esm_bind_ok hce]; cases ce <;> simp [toBool, readReg_eval hdbg]
      · unfold is_CSR_defined
        change ((cheri_registers_enabled ()) <&&> (readReg Register.debug_mode_active)).run s = .ok false s
        unfold _root_.andM; rw [esm_bind_ok hce]; cases ce <;> simp [toBool, readReg_eval hdbg]
    have hchk_false : (check_CSR csr p isW).run s = .ok false s := by
      unfold check_CSR _root_.andM; rw [esm_bind_ok hdef_false]; rfl
    exact wpTotal_mono (doCSR_denied_total csr rs1 rd op isW isImm p s ⟨hcur, hchk_false⟩) fun _ _ _ => trivial
  · unfold doCSR
    obtain ⟨p, hcur⟩ := wpTotal_of_stateEq_eq (wpTotal_cur_privilege hp)
    obtain ⟨ok, hchk⟩ := wpTotal_of_stateEq_eq (wpTotal_check_CSR_ylen_impl hp p isW himpl)
    refine wpTotal_bind_ok hcur ?_
    refine wpTotal_bind_ok hchk ?_
    cases ok
    · simp only [Functions.not, Bool.not_false, ↓reduceIte]; sail_wp
    · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold handle_csr_op
      simp only [hylen, ↓reduceIte]
      obtain ⟨em, hem⟩ := wpTotal_of_stateEq_eq (wpTotal_effective_cheri_mode hp)
      let yw : Bool := (em == PointerMode.CapPtrMode || csr_type csr == CSRLen.YlenNew) && (op == csrop.CSRRW && !isImm)
      refine wpTotal_bind_ok hem ?_
      refine wpTotal_bind_ok (rfl : (pure ((em == PointerMode.CapPtrMode || csr_type csr == CSRLen.YlenNew) && (op == csrop.CSRRW && Functions.not isImm)) : SailM Bool).run s = .ok yw s) ?_
      have hret : ∀ (s6 : State), AllRegsPresent s6 → ∀ (cv : Capability),
          wpTotal (do
            let _ ← (do
              let __do_lift ← effective_cheri_mode ()
              if (__do_lift == PointerMode.CapPtrMode || csr_type csr == CSRLen.YlenNew) = true then wY_bits rd cv
              else wX_bits rd cv.address)
            pure RETIRE_SUCCESS) (fun _ _ => True) s6 := fun s6 hp6 cv => by
        rw [wpTotal_bind]
        obtain ⟨em2, hem2⟩ := wpTotal_of_stateEq_eq (wpTotal_effective_cheri_mode hp6)
        refine wpTotal_bind_ok hem2 ?_
        by_cases hm : (em2 == PointerMode.CapPtrMode || csr_type csr == CSRLen.YlenNew) = true
        · simp only [hm, ↓reduceIte]
          exact wpTotal_mono (wpTotal_wY_bits hp6 rd cv) fun _ _ _ => ⟨RETIRE_SUCCESS, _, rfl, trivial⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact wpTotal_mono (wpTotal_wX_bits hp6 rd cv.address) fun _ _ _ => ⟨RETIRE_SUCCESS, _, rfl, trivial⟩
      have hfinish : ∀ (yw_v : Bool) (wv : Capability), wv.E ≥ 0 →
          wpTotal (if (!(op == csrop.CSRRW && rd == zreg)) = true then do
                let cv ← read_ylen_csr csr wv
                let _ ← (do
                  if isW = true then
                    if yw_v = true then write_ylen_csr csr wv
                    else write_ylen_csr_with_xlen csr (match op with | .CSRRW => wv.address | .CSRRS => cv.address ||| wv.address | .CSRRC => cv.address &&& ~~~wv.address)
                  else pure ())
                let _ ← (do
                  let __do_lift ← effective_cheri_mode ()
                  if (__do_lift == PointerMode.CapPtrMode || csr_type csr == CSRLen.YlenNew) = true then wY_bits rd cv
                  else wX_bits rd cv.address)
                pure RETIRE_SUCCESS
              else do
                let _ ← (do
                  if isW = true then
                    if yw_v = true then write_ylen_csr csr wv
                    else write_ylen_csr_with_xlen csr (match op with | .CSRRW => wv.address | .CSRRS => zero_reg.address ||| wv.address | .CSRRC => zero_reg.address &&& ~~~wv.address)
                  else pure ())
                let _ ← (do
                  let __do_lift ← effective_cheri_mode ()
                  if (__do_lift == PointerMode.CapPtrMode || csr_type csr == CSRLen.YlenNew) = true then wY_bits rd zero_reg
                  else wX_bits rd zero_reg.address)
                pure RETIRE_SUCCESS) (fun _ _ => True) s := fun yw_v wv hwvE => by
        by_cases hrd : (!(op == csrop.CSRRW && rd == zreg)) = true
        · simp only [hrd, ↓reduceIte]
          obtain ⟨cv, s1, hcvr, hs1⟩ := wpTotal_read_ylen_csr_impl hp he wv himpl
          subst s1
          refine wpTotal_bind_ok hcvr ?_
          by_cases hw : isW = true
          · simp only [hw, ↓reduceIte]
            by_cases hyw' : yw_v = true
            · simp only [hyw', ↓reduceIte]
              obtain ⟨_, s6, hwrr, hp6⟩ := wpTotal_write_ylen_csr_impl hp wv hwvE hmtv hstv himpl
              exact wpTotal_bind_ok hwrr (hret s6 hp6 cv)
            · simp only [hyw', Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, s6, hwrr, hp6⟩ := wpTotal_write_ylen_csr_with_xlen_impl hp he _ hmtv hstv himpl
              exact wpTotal_bind_ok hwrr (hret s6 hp6 cv)
          · simp only [hw, Bool.false_eq_true, ↓reduceIte, pure_bind]
            exact hret s hp cv
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
          by_cases hw : isW = true
          · simp only [hw, ↓reduceIte]
            by_cases hyw' : yw_v = true
            · simp only [hyw', ↓reduceIte]
              obtain ⟨_, s6, hwrr, hp6⟩ := wpTotal_write_ylen_csr_impl hp wv hwvE hmtv hstv himpl
              exact wpTotal_bind_ok hwrr (hret s6 hp6 zero_reg)
            · simp only [hyw', Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, s6, hwrr, hp6⟩ := wpTotal_write_ylen_csr_with_xlen_impl hp he _ hmtv hstv himpl
              exact wpTotal_bind_ok hwrr (hret s6 hp6 zero_reg)
          · simp only [hw, Bool.false_eq_true, ↓reduceIte, pure_bind]
            exact hret s hp zero_reg
      cases isImm
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hyw' : ((em == PointerMode.CapPtrMode || csr_type csr == CSRLen.YlenNew) && (op == csrop.CSRRW && Functions.not false))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨xv, hxv⟩ := wpTotal_of_stateEq_eq (wpTotal_rX_bits hp rs1)
          have hwvr : (do let __do_lift ← rX_bits rs1; pure { null_cap with address := __do_lift }).run s =
              .ok { null_cap with address := xv } s := by rw [esm_bind_ok hxv]; rfl
          exact wpTotal_bind_ok hwvr (hfinish false { null_cap with address := xv } (show null_cap.E ≥ 0 from by decide))
        · simp only [↓reduceIte]
          obtain ⟨wv, s1, hwvr, hs1, hwvE⟩ := wpTotal_rY_bits hp he rs1
          subst s1
          exact wpTotal_bind_ok hwvr (hfinish true wv hwvE)
      · simp only [↓reduceIte, pure_bind]
        exact hfinish ((em == PointerMode.CapPtrMode || csr_type csr == CSRLen.YlenNew) && (op == csrop.CSRRW && Functions.not true))
          { null_cap with address := zero_extend (m := 64) (regidx_bits rs1) } (show null_cap.E ≥ 0 from by decide)

/-! ### 5. Totality of `translateAddr` under Svade -/

/-- Like `NoError`, except it permits `Sail.Error.OutOfMemoryRange` (which `PreSail.readByte`
    raises on unmapped addresses in a finite `Std.ExtHashMap` memory). -/
def NoInternalError (P : State → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s e s', P s → m.run s = .error e s' → ∃ n, e = .OutOfMemoryRange n

/-- Weakest-precondition totality predicate permitting `OutOfMemoryRange` errors. -/
def wpTotalNoInternalErr {α : Type} (m : SailM α) (Q : α → State → Prop) (s : State) : Prop :=
  match m.run s with
  | .ok a s' => Q a s'
  | .error e _ => ∃ n, e = .OutOfMemoryRange n

private theorem wpTotal_to_wpTotalNoInternalErr {α : Type} {m : SailM α} {Q : α → State → Prop} {s : State}
    (h : wpTotal m Q s) : wpTotalNoInternalErr m Q s := by
  obtain ⟨a, s', hr, hq⟩ := h
  unfold wpTotalNoInternalErr
  rw [hr]; exact hq

private theorem wpTotalNoInternalErr_to_noInternalError {α : Type} {m : SailM α} {P : State → Prop}
    {Q : α → State → Prop} (h : ∀ s, P s → wpTotalNoInternalErr m Q s) : NoInternalError P m := by
  intro s e s' hp he
  have hw := h s hp
  unfold wpTotalNoInternalErr at hw
  rw [he] at hw
  exact hw

private theorem wpTotalNoInternalErr_mono {α : Type} {m : SailM α} {P Q : α → State → Prop} {s : State}
    (h : wpTotalNoInternalErr m P s) (him : ∀ a s', P a s' → Q a s') : wpTotalNoInternalErr m Q s := by
  unfold wpTotalNoInternalErr at h ⊢
  cases hr : m.run s with
  | ok a s' => rw [hr] at h; exact him a s' h
  | error e s' => rw [hr] at h; exact h

private theorem wpTotalNoInternalErr_pure {α : Type} (a : α) (Q : α → State → Prop) (s : State)
    (h : Q a s) : wpTotalNoInternalErr (Pure.pure a : SailM α) Q s := h

private theorem wpTotalNoInternalErr_pure_eq {α : Type} (a : α) (s : State) :
    wpTotalNoInternalErr (Pure.pure a : SailM α) (fun _ s' => s' = s) s := rfl

private theorem wpTotalNoInternalErr_bind {α β : Type} {m : SailM α} {f : α → SailM β}
    {Q : β → State → Prop} {s : State}
    (hm : wpTotalNoInternalErr m (fun a s1 => wpTotalNoInternalErr (f a) Q s1) s) :
    wpTotalNoInternalErr (m >>= f) Q s := by
  unfold wpTotalNoInternalErr at hm ⊢
  change match (do let a ← m; f a).run s with | .ok b s' => Q b s' | .error e _ => ∃ n, e = .OutOfMemoryRange n
  cases hr : m.run s with
  | ok a s1 =>
    rw [hr] at hm
    rw [esm_bind_ok hr]
    exact hm
  | error e _ =>
    rw [hr] at hm
    change match (EStateM.bind m f).run s with | .ok b s' => Q b s' | .error e _ => ∃ n, e = .OutOfMemoryRange n
    unfold EStateM.bind
    dsimp only [EStateM.run] at hr ⊢
    rw [hr]
    exact hm

private theorem wpTotalNoInternalErr_bind_eq {α β : Type} {m : SailM α} {f : α → SailM β}
    {Q : β → State → Prop} {s : State}
    (hm : wpTotalNoInternalErr m (fun _ s' => s' = s) s)
    (hf : ∀ a, wpTotalNoInternalErr (f a) Q s) :
    wpTotalNoInternalErr (m >>= f) Q s :=
  wpTotalNoInternalErr_bind (wpTotalNoInternalErr_mono hm fun a _ hs1 => hs1 ▸ hf a)

private theorem wpTotalNoInternalErr_bind_ok {α β : Type} {m : SailM α} {f : α → SailM β}
    {Q : β → State → Prop} {s s1 : State} {a : α}
    (hm : m.run s = .ok a s1) (hf : wpTotalNoInternalErr (f a) Q s1) :
    wpTotalNoInternalErr (m >>= f) Q s := by
  unfold wpTotalNoInternalErr
  rw [esm_bind_ok hm]
  exact hf

private theorem wpTotal_effectivePrivilege {s : State}
    (ac : AccessType ext_access_type) (ms : BitVec 64) (p : Privilege)
    (hmpp : _get_Mstatus_MPP ms ≠ 2#2) :
    wpTotal (effectivePrivilege ac ms p) (fun _ s' => s' = s) s := by
  unfold effectivePrivilege
  by_cases h1 : (bne ac (AccessType.InstructionFetch ()) && (_get_Mstatus_MPRV ms == 1#1)) = true
  · simp only [h1, ↓reduceIte]; exact wpTotal_privLevel_of_bits hmpp s
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact wpTotal_pure_eq _ s

private theorem wpTotal_translationMode {s : State} (hp : AllRegsPresent s)
    (hsatp : ValidSatpForVmem s) (p : Privilege) :
    wpTotal (translationMode p) (fun _ s' => s' = s) s := by
  unfold translationMode
  by_cases hpm : (p == Privilege.Machine) = true
  · simp only [hpm, ↓reduceIte]; exact wpTotal_pure_eq _ s
  · simp only [hpm, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ms, hms⟩ := hp.get? Register.mstatus
    obtain ⟨sv, hsv⟩ := hp.get? Register.satp
    refine wpTotal_bind_ok (readReg_eval hms) ?_
    rcases hsatp ms sv hms hsv with ⟨hsxl, hmode⟩ | ⟨hsxl, hmode⟩
    · have harch : (architecture_backwards (get_mstatus_SXL ms)).run s = .ok Architecture.RV64 s := by
        unfold architecture_backwards get_mstatus_SXL; rw [hsxl]; rfl
      refine wpTotal_bind_ok harch ?_
      dsimp only
      simp only [bind_assoc]
      have hxa : (Functions.xlen≥b64) = true := by decide
      refine wpTotal_bind_ok (by simp [sail_assert, PreSail.sail_assert, hxa] :
        (sail_assert (Functions.xlen≥b64) "riscv_vmem.sail:178.25-178.26").run s = .ok () s) ?_
      refine wpTotal_bind_ok (readReg_eval hsv) ?_
      simp only [pure_bind]
      dsimp only [Mk_Satp64]
      cases hsm : satpMode_of_bits Architecture.RV64 (_get_Satp64_Mode sv) with
      | none => rw [hsm] at hmode; cases hmode
      | some m => exact wpTotal_pure_eq m s
    · have harch : (architecture_backwards (get_mstatus_SXL ms)).run s = .ok Architecture.RV32 s := by
        unfold architecture_backwards get_mstatus_SXL; rw [hsxl]; rfl
      refine wpTotal_bind_ok harch ?_
      dsimp only
      simp only [bind_assoc]
      refine wpTotal_bind_ok (readReg_eval hsv) ?_
      simp only [pure_bind]
      cases hsm : satpMode_of_bits Architecture.RV32 (0#3 +++ _get_Satp32_Mode (Mk_Satp32 (Sail.BitVec.extractLsb sv 31 0))) with
      | none => rw [hsm] at hmode; cases hmode
      | some m => exact wpTotal_pure_eq m s

private def IsAlignOrAccessFault : ExceptionType → Prop
  | .E_Fetch_Access_Fault () | .E_Load_Access_Fault () | .E_SAMO_Access_Fault ()
  | .E_Fetch_Addr_Align () | .E_Load_Addr_Align () | .E_SAMO_Addr_Align () => True
  | _ => False

private def wpTotalME {ε α : Type} (m : SailME ε α)
    (QE : ε → State → Prop) (QA : α → State → Prop) (s : State) : Prop :=
  wpTotal (ExceptT.run m) (fun r s' => match r with
    | .error (.inr e) => QE e s'
    | .error (.inl _) => False
    | .ok a => QA a s') s

private theorem wpTotalME_pure {ε α : Type} (a : α) {QE : ε → State → Prop} {QA : α → State → Prop}
    {s : State} (h : QA a s) : wpTotalME (pure a) QE QA s :=
  ⟨.ok a, s, rfl, h⟩

private theorem wpTotalME_throw {ε α : Type} (e : ε) {QE : ε → State → Prop} {QA : α → State → Prop}
    {s : State} (h : QE e s) : wpTotalME (SailME.throw e) QE QA s :=
  ⟨.error (.inr e), s, rfl, h⟩

private theorem wpTotalME_bind {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    {QE : ε → State → Prop} {QB : β → State → Prop} {s : State}
    (hm : wpTotalME m QE (fun a s1 => wpTotalME (f a) QE QB s1) s) :
    wpTotalME (m >>= f) QE QB s := by
  obtain ⟨r, s1, hr, hq⟩ := hm
  unfold wpTotalME
  simp only [Bind.bind, ExceptT.bind, ExceptT.run]
  refine wpTotal_bind_ok hr ?_
  cases r with
  | error e =>
    cases e with
    | inl _ => exact False.elim hq
    | inr e' => exact ⟨.error (.inr e'), s1, rfl, hq⟩
  | ok a => exact hq

private theorem wpTotalME_bind_eq {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    {QE : ε → State → Prop} {QB : β → State → Prop} {s : State}
    (hm : wpTotalME m QE (fun _ s' => s' = s) s)
    (hf : ∀ a, wpTotalME (f a) QE QB s) :
    wpTotalME (m >>= f) QE QB s := by
  obtain ⟨r, s1, hr, hq⟩ := hm
  unfold wpTotalME
  simp only [Bind.bind, ExceptT.bind, ExceptT.run]
  refine wpTotal_bind_ok hr ?_
  cases r with
  | error e =>
    cases e with
    | inl _ => exact False.elim hq
    | inr e' => exact ⟨.error (.inr e'), s1, rfl, hq⟩
  | ok a => exact hq ▸ hf a

private theorem wpTotalME_lift_bind_eq {ε α β : Type} {m : SailM α} {f : α → SailME ε β}
    {QE : ε → State → Prop} {QB : β → State → Prop} {s : State}
    (hm : wpTotal m (fun _ s' => s' = s) s)
    (hf : ∀ a, wpTotalME (f a) QE QB s) :
    wpTotalME (liftM m >>= f) QE QB s := by
  obtain ⟨a, s1, ha, hs1⟩ := hm
  subst s1
  have hl : (ExceptT.run (liftM m : SailME ε α)).run s = .ok (.ok a) s := by
    change (do let x ← m; pure (Except.ok x)).run s = .ok (.ok a) s
    rw [esm_bind_ok ha]; rfl
  exact wpTotalME_bind ⟨.ok a, s, hl, hf a⟩

private theorem wpTotalME_lift_bind_ok {ε α β : Type} {m : SailM α} {f : α → SailME ε β}
    {QE : ε → State → Prop} {QB : β → State → Prop} {s s1 : State} {a : α}
    (hm : m.run s = .ok a s1) (hf : wpTotalME (f a) QE QB s1) :
    wpTotalME (liftM m >>= f) QE QB s := by
  have hl : (ExceptT.run (liftM m : SailME ε α)).run s = .ok (.ok a) s1 := by
    change (do let x ← m; pure (Except.ok x)).run s = .ok (.ok a) s1
    rw [esm_bind_ok hm]; rfl
  exact wpTotalME_bind ⟨.ok a, s1, hl, hf⟩

private theorem wpTotalME_ite {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    {QE : ε → State → Prop} {QA : α → State → Prop} {s : State}
    (ht : c → wpTotalME t QE QA s) (he : ¬ c → wpTotalME e QE QA s) :
    wpTotalME (if c then t else e) QE QA s := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

private theorem wpTotalME_run {α : Type} {m : SailME α α} {Q : α → State → Prop} {s : State}
    (h : wpTotalME m Q Q s) : wpTotal (SailME.run m) Q s := by
  obtain ⟨r, s', hr, hq⟩ := h
  unfold SailME.run
  refine wpTotal_bind_ok hr ?_
  cases r with
  | error e =>
    cases e with
    | inl _ => exact False.elim hq
    | inr e' => exact ⟨e', s', rfl, hq⟩
  | ok a => exact ⟨a, s', rfl, hq⟩

private theorem wpTotalME_forIn'_loop {ε β : Type} (r : _root_.IntRange)
    (f : (i : Int) → i ∈ r → β → SailME ε (ForInStep β))
    (QE : ε → State → Prop) (QB : β → State → Prop)
    (hf : ∀ i hi b s, QB b s → wpTotalME (f i hi b) QE (fun step s' =>
      match step with | .done b' => QB b' s' | .yield b' => QB b' s') s)
    (b : β) (i : Int) (hs : (i - r.start) % r.step = 0) {s : State} (hb : QB b s) :
    wpTotalME (_root_.IntRange.forIn'.loop r f b i hs) QE QB s := by
  have haux : ∀ (k : Nat) (b : β) (i : Int) (hs : (i - r.start) % r.step = 0) {s : State},
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) = k →
      QB b s → wpTotalME (_root_.IntRange.forIn'.loop r f b i hs) QE QB s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b i hs s hk hb
      unfold _root_.IntRange.forIn'.loop
      by_cases hmem : i ∈ r
      · simp only [hmem, ↓reduceDIte]
        obtain ⟨res, s1, hres, hq⟩ := hf i hmem b s hb
        refine wpTotalME_bind ⟨res, s1, hres, ?_⟩
        cases res with
        | error e =>
          cases e with
          | inl _ => exact False.elim hq
          | inr _ => exact hq
        | ok step =>
          cases step with
          | done b' => exact wpTotalME_pure b' hq
          | yield b' =>
            have hlt : (if r.step > 0 then (r.stop - (i + r.step) + 1).toNat
                        else (i + r.step - r.stop + 1).toNat) < k := by
              by_cases hp : r.step > 0
              · simp only [hp, ↓reduceIte] at hk ⊢
                have hi : r.start ≤ i ∧ i ≤ r.stop := by
                  have h := hmem.1; simp [hp] at h; exact h
                omega
              · simp only [hp, ↓reduceIte] at hk ⊢
                have hne := r.step_pos
                have hi : r.stop ≤ i ∧ i ≤ r.start := by
                  have h := hmem.1; simp [hp] at h; exact h
                omega
            exact ih _ hlt b' (i + r.step)
              (by have := r.step_pos; rw [Int.add_comm, Int.add_sub_assoc]; simp_all) rfl hq
      · simp only [hmem, ↓reduceDIte]
        exact wpTotalME_pure b hb
  exact haux _ b i hs rfl hb

private theorem wpTotalME_forIn_intRange {ε β : Type} (r : _root_.IntRange) (init : β)
    (f : Int → β → SailME ε (ForInStep β))
    (QE : ε → State → Prop) (QB : β → State → Prop)
    (hf : ∀ i, i ∈ r → ∀ b s, QB b s → wpTotalME (f i b) QE (fun step s' =>
      match step with | .done b' => QB b' s' | .yield b' => QB b' s') s)
    {s : State} (hb : QB init s) :
    wpTotalME (ForIn.forIn r init f) QE QB s :=
  wpTotalME_forIn'_loop r (fun i _ b => f i b) QE QB (fun i hi b s hbs => hf i hi b s hbs) init r.start (by simp) hb

private theorem wpTotal_pmpCheck {s : State} (hp : AllRegsPresent s) (hpmp : ValidPmpConfig s)
    (addr : physaddr) (width : Nat) (ac : AccessType ext_access_type)
    (hnc : ∀ c, ac ≠ .Cache c) (p : Privilege) :
    wpTotal (pmpCheck addr width ac p)
      (fun opt s' => s' = s ∧ match opt with | some e => IsAlignOrAccessFault e | none => True) s := by
  have hrwx : ∀ ent, wpTotal (pmpCheckRWX ent ac) (fun _ s' => s' = s) s := fun ent => by
    unfold pmpCheckRWX
    cases ac with
    | Cache c => exact absurd rfl (hnc c)
    | Read _ | Write _ | ReadWrite _ | InstructionFetch _ => exact wpTotal_pure_eq _ s
  have hfault : wpTotal (accessToFault ac) (fun e s' => s' = s ∧ IsAlignOrAccessFault e) s := by
    unfold accessToFault
    cases ac with
    | Cache c => exact absurd rfl (hnc c)
    | Read _ | Write _ | ReadWrite _ | InstructionFetch _ =>
      exact ⟨_, s, rfl, rfl, trivial⟩
  have hread_addr : ∀ n : Nat, wpTotal (pmpReadAddrReg n) (fun _ s' => s' = s) s := fun n => by
    unfold pmpReadAddrReg
    refine wpTotal_bind_readReg_eq hp fun _ => wpTotal_bind_readReg_eq hp fun _ => ?_
    dsimp only
    split
    · refine wpTotal_bind_pure_eq _ ?_; exact wpTotal_ite_eq (wpTotal_pure_eq _ s) (wpTotal_pure_eq _ s)
    · refine wpTotal_bind_pure_eq _ ?_; exact wpTotal_ite_eq (wpTotal_pure_eq _ s) (wpTotal_pure_eq _ s)
    · exact wpTotal_bind_pure_eq _ (wpTotal_pure_eq _ s)
  have hmatch : ∀ (ent : BitVec 8) (pa prev : BitVec 64),
      (Functions.sys_pmp_grain < 1 ∨ _get_Pmpcfg_ent_A ent ≠ 2#2) →
      wpTotal (pmpMatchAddr addr (to_bits (l := 64) width) ent pa prev) (fun _ s' => s' = s) s := by
    intro ent pa prev hna
    cases addr with | Physaddr a =>
    unfold pmpMatchAddr
    dsimp only
    cases ha : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A ent) with
    | OFF => exact wpTotal_pure_eq _ s
    | TOR => exact wpTotal_ite_eq (wpTotal_pure_eq _ s) (wpTotal_pure_eq _ s)
    | NAPOT => exact wpTotal_pure_eq _ s
    | NA4 =>
      rcases hna with hg | hne
      · have hlt : (Functions.sys_pmp_grain <b 1) = true := by simpa using hg
        refine wpTotal_bind_eq (by rw [wpTotal_sail_assert]; exact ⟨hlt, rfl⟩) fun _ => wpTotal_pure_eq _ s
      · exfalso
        have h4 : _get_Pmpcfg_ent_A ent = 0#2 ∨ _get_Pmpcfg_ent_A ent = 1#2 ∨
                  _get_Pmpcfg_ent_A ent = 2#2 ∨ _get_Pmpcfg_ent_A ent = 3#2 := by bv_decide
        rcases h4 with h | h | h | h
        · simp [pmpAddrMatchType_encdec_backwards, h] at ha
        · simp [pmpAddrMatchType_encdec_backwards, h] at ha
        · exact hne h
        · simp [pmpAddrMatchType_encdec_backwards, h] at ha
  unfold pmpCheck
  refine wpTotalME_run ?_
  dsimp only
  refine wpTotalME_bind_eq (wpTotalME_forIn_intRange _ () _
    (fun opt s' => s' = s ∧ match opt with | some e => IsAlignOrAccessFault e | none => True)
    (fun _ s' => s' = s)
    (fun i hi _ s0 hs0 => ?_) rfl) fun _ => ?_
  · subst s0
    have hi0 : 0 ≤ i ∧ i ≤ 63 := by simpa [Membership.mem] using hi.1
    obtain ⟨cfgs, hcfgs⟩ := hp.get? Register.pmpcfg_n
    have hna : Functions.sys_pmp_grain < 1 ∨ _get_Pmpcfg_ent_A (GetElem?.getElem! cfgs i.toNat) ≠ 2#2 :=
      hpmp.elim Or.inl fun hf => Or.inr (hf cfgs hcfgs i.toNat (by omega))
    refine wpTotalME_ite
      (fun _ => wpTotalME_lift_bind_eq (hread_addr ((i - 1).toNat)) fun prev => ?_)
      (fun _ => wpTotalME_bind_eq (wpTotalME_pure (zeros (n := 64)) rfl) fun prev => ?_)
    all_goals
      refine wpTotalME_lift_bind_ok (readReg_eval hcfgs) ?_
      simp only [pure_bind]
      refine wpTotalME_lift_bind_eq (hread_addr i.toNat) fun pa => ?_
      refine wpTotalME_lift_bind_eq (hmatch cfgs[i]! pa prev hna) fun mt => ?_
      cases mt with
      | PMP_NoMatch => exact wpTotalME_pure (ForInStep.yield ()) rfl
      | PMP_PartialMatch =>
        obtain ⟨f, s1, hf, hs1, hfa⟩ := hfault; subst s1
        refine wpTotalME_bind ?_
        exact wpTotalME_lift_bind_ok hf (wpTotalME_pure (some f) (wpTotalME_bind (wpTotalME_throw (some f) ⟨rfl, hfa⟩)))
      | PMP_Match =>
        refine wpTotalME_bind ?_
        refine wpTotalME_lift_bind_eq (hrwx cfgs[i]!) fun _ => ?_
        apply wpTotalME_ite
        · intro _; exact wpTotalME_pure none (wpTotalME_bind (wpTotalME_throw none ⟨rfl, trivial⟩))
        · intro _
          obtain ⟨f, s1, hf, hs1, hfa⟩ := hfault; subst s1
          exact wpTotalME_lift_bind_ok hf (wpTotalME_pure (some f) (wpTotalME_bind (wpTotalME_throw (some f) ⟨rfl, hfa⟩)))
  · simp only [pure_bind]
    refine wpTotalME_ite (fun _ => wpTotalME_pure none ⟨rfl, trivial⟩) fun _ => ?_
    obtain ⟨f, s1, hf, hs1, hfa⟩ := hfault; subst s1
    exact wpTotalME_lift_bind_ok hf (wpTotalME_pure (some f) ⟨rfl, hfa⟩)

private theorem wpTotal_pmaCheck {s : State} (hp : AllRegsPresent s)
    (pbmt : PBMT) (paddr : physaddr) (width : Nat)
    (ac : AccessType ext_access_type) (hnc : ∀ c, ac ≠ .Cache c) (rc : Bool) :
    wpTotal (pmaCheck pbmt paddr width ac rc)
      (fun opt s' => s' = s ∧ match opt with | some e => IsAlignOrAccessFault e | none => True) s := by
  have hacc : IsAlignOrAccessFault (accessFaultFromAccessType ac) := by
    unfold accessFaultFromAccessType
    cases ac with
    | Cache c => exact absurd rfl (hnc c)
    | Read _ | Write _ | ReadWrite _ | InstructionFetch _ => trivial
  have halign : IsAlignOrAccessFault (alignmentFaultFromAccessType ac) := by
    unfold alignmentFaultFromAccessType
    cases ac with
    | Cache c => exact absurd rfl (hnc c)
    | Read _ | Write _ | ReadWrite _ | InstructionFetch _ => trivial
  unfold pmaCheck
  obtain ⟨regs, hregs⟩ := hp.get? Register.pma_regions
  refine wpTotal_bind_ok (readReg_eval hregs) ?_
  cases matching_pma regs paddr width with
  | none => exact ⟨some _, s, rfl, rfl, hacc⟩
  | some r =>
    dsimp only
    by_cases hm1 : ((Functions.not (is_aligned_paddr paddr width)) && (resolve_pma_pbmt r.attributes pbmt).misalignmentCausesAccessFault) = true
    · simp only [hm1, ↓reduceIte]; exact ⟨some _, s, rfl, rfl, hacc⟩
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
      by_cases hm2 : ((Functions.not (is_aligned_paddr paddr width)) && (resolve_pma_pbmt r.attributes pbmt).misalignmentCausesAlignmentFault) = true
      · simp only [hm2, ↓reduceIte]; exact ⟨some _, s, rfl, rfl, halign⟩
      · simp only [hm2, Bool.false_eq_true, ↓reduceIte]
        cases ac with
        | Cache c => exact absurd rfl (hnc c)
        | InstructionFetch _ | Read _ | Write _ | ReadWrite _ =>
          dsimp only; rw [pure_bind]
          split
          · exact ⟨none, s, rfl, rfl, trivial⟩
          · exact ⟨some _, s, rfl, rfl, hacc⟩

private theorem wpTotal_within_clint {s : State} (hp : AllRegsPresent s)
    (paddr : physaddr) (width : Nat) :
    wpTotal (within_clint paddr width) (fun _ s' => s' = s) s := by
  cases paddr with | Physaddr pa =>
  unfold within_clint
  refine wpTotal_bind_readReg_eq hp fun _ => wpTotal_bind_eq (wpTotal_pure_eq _ s) fun _ => ?_
  exact wpTotal_bind_readReg_eq hp fun _ => wpTotal_bind_eq (wpTotal_pure_eq _ s) fun _ => wpTotal_pure_eq _ s

private theorem wpTotal_within_mmio_readable {s : State} (hp : AllRegsPresent s)
    (paddr : physaddr) (width : Nat) :
    wpTotal (within_mmio_readable paddr width) (fun _ s' => s' = s) s := by
  unfold within_mmio_readable
  exact wpTotal_ite_eq (wpTotal_pure_eq _ s)
    (wpTotal_bind_eq (wpTotal_within_clint hp paddr width) fun _ => wpTotal_pure_eq _ s)

private theorem wpTotal_mmio_read {s : State} (hp : AllRegsPresent s)
    (ac : AccessType ext_access_type) (paddr : physaddr) (width : Nat) :
    wpTotal (mmio_read ac paddr width) (fun _ s' => s' = s) s := by
  cases paddr with | Physaddr pa =>
  unfold mmio_read
  refine wpTotal_bind_eq (wpTotal_within_clint hp (physaddr.Physaddr pa) width) fun hc => ?_
  cases hc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold within_htif_readable htif_load
    repeat first
      | exact wpTotal_pure_eq _ s
      | exact wpTotal_readReg_eq hp
      | apply wpTotal_ite_eq
      | (apply wpTotal_bind_readReg_eq hp; intro _)
      | (apply wpTotal_bind_eq; exact wpTotal_pure_eq _ s; intro _)
      | (cases ac with | Read rt => (cases rt <;> exact wpTotal_pure_eq _ s) | _ => exact wpTotal_pure_eq _ s)
  · simp only [↓reduceIte]
    unfold clint_load
    repeat first
      | exact wpTotal_pure_eq _ s
      | exact wpTotal_readReg_eq hp
      | apply wpTotal_ite_eq
      | (apply wpTotal_bind_readReg_eq hp; intro _)
      | (apply wpTotal_bind_eq; exact wpTotal_pure_eq _ s; intro _)
      | (cases ac with | Read rt => (cases rt <;> exact wpTotal_pure_eq _ s) | _ => exact wpTotal_pure_eq _ s)

private theorem wpTotalNoInternalErr_readByte_eq (addr : Nat) (s : State) :
    wpTotalNoInternalErr (PreSail.readByte addr : SailM (BitVec 8)) (fun _ s' => s' = s) s := by
  unfold wpTotalNoInternalErr PreSail.readByte
  cases hm : s.mem.get? addr with
  | some b =>
    simp only [Bind.bind, EStateM.bind, EStateM.run, get, getThe, MonadStateOf.get,
      EStateM.get, hm, Pure.pure, EStateM.pure]
  | none =>
    simp only [Bind.bind, EStateM.bind, EStateM.run, get, getThe, MonadStateOf.get,
      EStateM.get, hm, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    exact ⟨addr, rfl⟩

private theorem wpTotalNoInternalErr_readBytes_eq (size addr : Nat) (s : State) :
    wpTotalNoInternalErr (PreSail.readBytes size addr : SailM (BitVec (8 * size) × Option Bool))
      (fun _ s' => s' = s) s := by
  induction size generalizing addr with
  | zero => exact wpTotalNoInternalErr_pure_eq _ s
  | succ n ih =>
    cases n with
    | zero =>
      unfold PreSail.readBytes
      exact wpTotalNoInternalErr_bind_eq (wpTotalNoInternalErr_readByte_eq addr s) fun _ => wpTotalNoInternalErr_pure_eq _ s
    | succ m =>
      unfold PreSail.readBytes
      exact wpTotalNoInternalErr_bind_eq (wpTotalNoInternalErr_readByte_eq addr s) fun _ =>
        wpTotalNoInternalErr_bind_eq (ih (addr + 1)) fun _ => wpTotalNoInternalErr_pure_eq _ s

private theorem wpTotal_alignmentOrAccessFaultPriority {e : ExceptionType}
    (he : IsAlignOrAccessFault e) (s : State) :
    wpTotal (alignmentOrAccessFaultPriority e) (fun _ s' => s' = s) s := by
  unfold alignmentOrAccessFaultPriority
  cases e <;> simp [IsAlignOrAccessFault] at he <;> exact wpTotal_pure_eq _ s

private theorem wpTotal_highestPriority {l r : ExceptionType}
    (hl : IsAlignOrAccessFault l) (hr : IsAlignOrAccessFault r) (s : State) :
    wpTotal (highestPriorityAlignmentOrAccessFault l r) (fun _ s' => s' = s) s := by
  unfold highestPriorityAlignmentOrAccessFault
  refine wpTotal_bind_eq (wpTotal_alignmentOrAccessFaultPriority hl s) fun _ => ?_
  refine wpTotal_bind_eq (wpTotal_alignmentOrAccessFaultPriority hr s) fun _ => ?_
  exact wpTotal_ite_eq (wpTotal_pure_eq _ s) (wpTotal_pure_eq _ s)

private theorem wpTotalNoInternalErr_read_pte {s : State} (hp : AllRegsPresent s) (hpmp : ValidPmpConfig s)
    (paddr : physaddr) (pte_size : Nat) :
    wpTotalNoInternalErr (read_pte paddr pte_size) (fun _ s' => s' = s) s := by
  have hnc : ∀ c, AccessType.Read ext_access_type.Data ≠ .Cache c := fun _ h => by cases h
  have hphys : wpTotal (phys_access_check (.Read .Data) .Supervisor .PMA paddr pte_size false)
      (fun _ s' => s' = s) s := by
    unfold phys_access_check
    obtain ⟨pmpe, s1, hpmpe, hs1, hpmpa⟩ := wpTotal_pmpCheck hp hpmp paddr pte_size (.Read .Data) hnc .Supervisor
    subst s1
    obtain ⟨pmae, s2, hpmae, hs2, hpmaa⟩ := wpTotal_pmaCheck hp .PMA paddr pte_size (.Read .Data) hnc false
    subst s2
    cases hcnt : (Functions.sys_pmp_count == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine wpTotal_bind_ok hpmpe ?_
      refine wpTotal_bind_ok hpmae ?_
      cases pmpe with
      | none => cases pmae <;> exact wpTotal_pure_eq _ s
      | some e1 =>
        cases pmae with
        | none => exact wpTotal_pure_eq _ s
        | some e2 => exact wpTotal_bind_eq (wpTotal_highestPriority hpmpa hpmaa s) fun _ => wpTotal_pure_eq _ s
    · simp only [↓reduceIte]
      refine wpTotal_bind_ok (rfl : (pure none : SailM (Option ExceptionType)).run s = .ok none s) ?_
      refine wpTotal_bind_ok hpmae ?_
      cases pmae <;> exact wpTotal_pure_eq _ s
  unfold read_pte mem_read_priv mem_read_priv_meta
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  refine wpTotalNoInternalErr_bind_eq ?_ fun _ => wpTotalNoInternalErr_pure_eq _ s
  unfold checked_mem_read
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine wpTotalNoInternalErr_bind_eq (wpTotal_to_wpTotalNoInternalErr hphys) fun eopt => ?_
  cases eopt with
  | some _ => exact wpTotalNoInternalErr_pure_eq _ s
  | none =>
    refine wpTotalNoInternalErr_bind_eq (wpTotal_to_wpTotalNoInternalErr (wpTotal_within_mmio_readable hp paddr pte_size)) fun mm => ?_
    cases mm
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ext_check_phys_mem_read (.Read .Data) paddr pte_size false false false false with
      | Ext_PhysAddr_Error _ => exact wpTotalNoInternalErr_pure_eq _ s
      | Ext_PhysAddr_OK _ =>
        cases paddr with | Physaddr pa =>
        unfold phys_mem_read read_ram read_kind_of_flags
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
        have hsmr : wpTotalNoInternalErr
            (PreSail.sail_mem_read
              ({ access_kind := .AK_explicit { variety := .AV_plain, strength := .AS_normal },
                 va := none, pa := pa, translation := (), size := pte_size, tag := false } :
                Sail.ConcurrencyInterfaceV1.Mem_read_request pte_size 64 (BitVec 64) Unit RISCV_strong_access) :
              SailM (Result (BitVec (8 * pte_size) × Option Bool) Unit))
            (fun r s' => s' = s ∧ ∃ x, r = Result.Ok x) s := by
          unfold PreSail.sail_mem_read
          exact wpTotalNoInternalErr_bind_eq (wpTotalNoInternalErr_readBytes_eq pte_size pa.toNat s) fun x =>
            wpTotalNoInternalErr_pure _ _ s ⟨rfl, x, rfl⟩
        refine wpTotalNoInternalErr_bind (wpTotalNoInternalErr_mono hsmr fun r s1 ⟨hs1, x, hr⟩ => ?_)
        subst s1; subst hr
        dsimp only
        split <;> exact wpTotalNoInternalErr_pure_eq _ s
    · simp only [↓reduceIte]
      exact wpTotalNoInternalErr_bind_eq (wpTotal_to_wpTotalNoInternalErr (wpTotal_mmio_read hp (.Read .Data) paddr pte_size)) fun _ =>
        wpTotalNoInternalErr_pure_eq _ s

private theorem wpTotal_pte_is_invalid {s : State} (hp : AllRegsPresent s)
    (fl : BitVec 8) (ext : Option (BitVec 10)) :
    wpTotal (pte_is_invalid fl ext)
      (fun b s' => s' = s ∧ (b = false → match ext with | some e => _get_PTE_Ext_PBMT e ≠ 3#2 | none => True)) s := by
  unfold pte_is_invalid
  obtain ⟨r1, hr1⟩ := wpTotal_of_stateEq_eq (wpTotal_currentlyEnabled hp .Ext_Svnapot)
  obtain ⟨r2, hr2⟩ := wpTotal_of_stateEq_eq (wpTotal_currentlyEnabled hp .Ext_Svpbmt)
  have hor_pure : ∀ (b : Bool) (m : SailM Bool) (P : Prop),
      (b = false → wpTotal m (fun r s' => s' = s ∧ (r = false → P)) s) →
      wpTotal ((pure b : SailM Bool) <||> m) (fun r s' => s' = s ∧ (r = false → P)) s := by
    intro b m P hm
    rw [wpTotal_orM, wpTotal_pure]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hm rfl
    · simp only [↓reduceIte]; exact ⟨trivial, fun h => by cases h⟩
  refine hor_pure _ _ _ fun _ => ?_
  refine hor_pure _ _ _ fun _ => ?_
  refine hor_pure _ _ _ fun _ => ?_
  refine hor_pure _ _ _ fun _ => ?_
  refine hor_pure _ _ _ fun _ => ?_
  cases ext with
  | none =>
    refine hor_pure false _ _ fun _ => ?_
    exact ⟨false, s, by unfold ext_pte_is_invalid; rfl, rfl, fun _ => trivial⟩
  | some e =>
    have hnapot : wpTotal ((pure (_get_PTE_Ext_N e != zeros) : SailM Bool) <&&>
        (do let b ← currentlyEnabled .Ext_Svnapot; pure (Functions.not b || pte_is_ptr fl)))
        (fun _ s' => s' = s) s :=
      wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_ok hr1 (wpTotal_pure_eq _ s))
    have hpbmt_m : wpTotal ((pure (_get_PTE_Ext_PBMT e != zeros) : SailM Bool) <&&>
        (do let b ← currentlyEnabled .Ext_Svpbmt; pure (Functions.not b || pte_is_ptr fl)))
        (fun _ s' => s' = s) s :=
      wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_ok hr2 (wpTotal_pure_eq _ s))
    obtain ⟨p_bad, hp_bad⟩ := wpTotal_of_stateEq_eq hpbmt_m
    have hleft : wpTotal (((pure (_get_PTE_Ext_N e != zeros) : SailM Bool) <&&>
          (do let b ← currentlyEnabled .Ext_Svnapot; pure (Functions.not b || pte_is_ptr fl))) <||>
        (do
          let __do_lift ← (pure (_get_PTE_Ext_PBMT e != zeros) : SailM Bool) <&&>
            (do let b ← currentlyEnabled .Ext_Svpbmt; pure (Functions.not b || pte_is_ptr fl))
          pure (__do_lift || (_get_PTE_Ext_PBMT e == 3#2 ||
            (_get_PTE_Ext_res_hi e != zeros || _get_PTE_Ext_res_lo e != zeros)))))
        (fun r s' => s' = s ∧ (r = false → _get_PTE_Ext_PBMT e ≠ 3#2)) s := by
      rw [wpTotal_orM]
      refine wpTotal_mono hnapot fun nb s' hs' => ?_
      subst s'
      cases nb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine wpTotal_bind_ok hp_bad ?_
        exact ⟨_, s, rfl, rfl, fun hf heq => by simp [heq] at hf⟩
      · simp only [↓reduceIte]
        exact ⟨trivial, fun h => by cases h⟩
    obtain ⟨lb, s', hlb, hls, hlp⟩ := hleft
    subst s'
    rw [wpTotal_orM]
    refine ⟨lb, s, hlb, ?_⟩
    cases lb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hext_pure : wpTotal (ext_pte_is_invalid fl (some e)) (fun _ s' => s' = s) s := by
        unfold ext_pte_is_invalid
        exact wpTotal_orM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)
      exact wpTotal_mono hext_pure fun _ _ hs' => ⟨hs', fun _ => hlp rfl⟩
    · simp only [↓reduceIte]
      exact ⟨trivial, fun h => by cases h⟩

private theorem tlb_hash_lt' (sw : Nat) (vpn : BitVec (sw - 12)) :
    tlb_hash sw vpn < 64 := by
  unfold tlb_hash
  exact (Sail.BitVec.extractLsb vpn 5 0).isLt

private def wptNoIntME {ε α : Type} (m : SailME ε α)
    (QE : ε → State → Prop) (QA : α → State → Prop) (s : State) : Prop :=
  wpTotalNoInternalErr (ExceptT.run m) (fun r s' => match r with
    | .error (.inr e) => QE e s'
    | .error (.inl _) => False
    | .ok a => QA a s') s

private theorem wptNoIntME_pure {ε α : Type} (a : α) {QE : ε → State → Prop} {QA : α → State → Prop}
    {s : State} (h : QA a s) : wptNoIntME (pure a) QE QA s := h

private theorem wptNoIntME_throw {ε α : Type} (e : ε) {QE : ε → State → Prop} {QA : α → State → Prop}
    {s : State} (h : QE e s) : wptNoIntME (SailME.throw e) QE QA s := h

private theorem wptNoIntME_ite {ε α : Type} {c : Prop} [Decidable c] {t e : SailME ε α}
    {QE : ε → State → Prop} {QA : α → State → Prop} {s : State}
    (ht : c → wptNoIntME t QE QA s) (he : ¬ c → wptNoIntME e QE QA s) :
    wptNoIntME (if c then t else e) QE QA s := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

private theorem wptNoIntME_bind {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    {QE : ε → State → Prop} {QB : β → State → Prop} {s : State}
    (hm : wptNoIntME m QE (fun a s1 => wptNoIntME (f a) QE QB s1) s) :
    wptNoIntME (m >>= f) QE QB s := by
  unfold wptNoIntME at hm ⊢
  simp only [Bind.bind, ExceptT.bind, ExceptT.run]
  refine wpTotalNoInternalErr_bind (wpTotalNoInternalErr_mono hm fun r s1 hq => ?_)
  cases r with
  | error e =>
    cases e with
    | inl _ => exact False.elim hq
    | inr e' => exact hq
  | ok a => exact hq

private theorem wptNoIntME_lift_bind_eq {ε α β : Type} {m : SailM α} {f : α → SailME ε β}
    {QE : ε → State → Prop} {QB : β → State → Prop} {s : State}
    (hm : wpTotalNoInternalErr m (fun _ s' => s' = s) s)
    (hf : ∀ a, wptNoIntME (f a) QE QB s) :
    wptNoIntME (liftM m >>= f) QE QB s := by
  refine wptNoIntME_bind ?_
  unfold wptNoIntME
  change wpTotalNoInternalErr (m >>= fun x => pure (Except.ok x)) _ s
  exact wpTotalNoInternalErr_bind_eq hm fun a => wpTotalNoInternalErr_pure _ _ s (hf a)

private theorem wptNoIntME_lift_bind_ok {ε α β : Type} {m : SailM α} {f : α → SailME ε β}
    {QE : ε → State → Prop} {QB : β → State → Prop} {s s1 : State} {a : α}
    (hm : m.run s = .ok a s1) (hf : wptNoIntME (f a) QE QB s1) :
    wptNoIntME (liftM m >>= f) QE QB s := by
  refine wptNoIntME_bind ?_
  unfold wptNoIntME
  change wpTotalNoInternalErr (m >>= fun x => pure (Except.ok x)) _ s
  exact wpTotalNoInternalErr_bind_ok hm (wpTotalNoInternalErr_pure _ _ s1 hf)

private theorem wptNoIntME_lift {ε α : Type} {m : SailM α}
    {QE : ε → State → Prop} {QA : α → State → Prop} {s : State}
    (hm : wpTotalNoInternalErr m QA s) : wptNoIntME (liftM m : SailME ε α) QE QA s := by
  unfold wptNoIntME
  change wpTotalNoInternalErr (m >>= fun x => pure (Except.ok x)) _ s
  exact wpTotalNoInternalErr_bind (wpTotalNoInternalErr_mono hm fun a s1 ha => wpTotalNoInternalErr_pure _ _ s1 ha)

private theorem wptNoIntME_run {α : Type} {m : SailME α α} {Q : α → State → Prop} {s : State}
    (h : wptNoIntME m Q Q s) : wpTotalNoInternalErr (SailME.run m) Q s := by
  unfold SailME.run
  unfold wptNoIntME at h
  refine wpTotalNoInternalErr_bind (wpTotalNoInternalErr_mono h fun r s' hq => ?_)
  cases r with
  | error e =>
    cases e with
    | inl _ => exact False.elim hq
    | inr e' => exact wpTotalNoInternalErr_pure _ _ s' hq
  | ok a => exact wpTotalNoInternalErr_pure _ _ s' hq

/-- **Totality of `translateAddr` under Svade**:
    When `plat_enable_dirty_update = false` and `ac` is not a `Cache` access,
    `translateAddr` never hits `internal_error`, assertion failure, or missing-register
    error from any state satisfying `AllRegsPresent`, `ValidMstatusMpp`,
    `ValidSatpForVmem`, `ValidPmpConfig`, and `TlbValidPbmt` (only `OutOfMemoryRange`
    may occur on unmapped page-table bytes in the finite `Std.ExtHashMap` memory). -/
theorem translateAddr_svade_total
    (hSvade : Functions.plat_enable_dirty_update = false)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) (hnc : ∀ c, ac ≠ .Cache c) :
    NoInternalError
      (fun s => AllRegsPresent s ∧ ValidMstatusMpp s ∧ ValidSatpForVmem s ∧
                ValidPmpConfig s ∧ TlbValidPbmt s)
      (translateAddr vAddr ac) := by
  apply wpTotalNoInternalErr_to_noInternalError (Q := fun _ _ => True)
  intro s ⟨hp, hmpp, hsatp, hpmp, hpbmt⟩
  unfold translateAddr
  obtain ⟨ms, hms⟩ := hp.get? Register.mstatus
  obtain ⟨p, hpr⟩ := wpTotal_of_stateEq_eq (wpTotal_cur_privilege hp)
  obtain ⟨eff, heff⟩ := wpTotal_of_stateEq_eq (wpTotal_effectivePrivilege (s := s) ac ms p (hmpp ms hms))
  obtain ⟨mode, hmode⟩ := wpTotal_of_stateEq_eq (wpTotal_translationMode hp hsatp eff)
  refine wpTotalNoInternalErr_bind_ok (readReg_eval hms) ?_
  refine wpTotalNoInternalErr_bind_ok hpr ?_
  refine wpTotalNoInternalErr_bind_ok heff ?_
  refine wpTotalNoInternalErr_bind_ok hmode ?_
  have htrans_exc : ∀ f ep, wpTotal (translationException ac f ep) (fun _ s' => s' = s) s := fun f ep => by
    rcases ep with ⟨_, cpf⟩
    cases ac with
    | Cache c => exact absurd rfl (hnc c)
    | InstructionFetch _ | Read _ | Write _ | ReadWrite _ =>
      cases f <;> cases cpf <;> exact wpTotal_pure_eq _ s
  have hpbmt_ok : ∀ ext, (match ext with | some e => _get_PTE_Ext_PBMT e ≠ 3#2 | none => True) →
      wpTotal (get_pte_pbmt ext) (fun _ s' => s' = s) s := by
    intro ext he
    unfold get_pte_pbmt
    cases ext with
    | none => exact wpTotal_pure_eq _ s
    | some e =>
      have hne : (_get_PTE_Ext_PBMT e != 3#2) = true := bne_iff_ne.mpr he
      have hb : _get_PTE_Ext_PBMT e = 0#2 ∨ _get_PTE_Ext_PBMT e = 1#2 ∨ _get_PTE_Ext_PBMT e = 2#2 := by
        bv_decide
      refine wpTotal_bind_eq (by rw [wpTotal_sail_assert]; exact ⟨hne, rfl⟩) fun _ => ?_
      rcases hb with hb | hb | hb <;> rw [hb] <;> exact wpTotal_pure_eq _ s
  have hupd_svade : ∀ pw pa pte ep, pw = 4 ∨ pw = 8 →
      wpTotal (update_pte pw pa pte ac ep) (fun r s' => s' = s ∧ ∀ p', r.1 ≠ .Ok (some p')) s := by
    intro pw pa pte ep hpw
    unfold update_pte
    simp only [hSvade, Functions.not, Bool.not_false, ↓reduceIte]
    have hupd_pure : wpTotal (updated_pte_bits pte ac) (fun _ s' => s' = s) s := by
      unfold updated_pte_bits
      cases ac with
      | Cache c => exact absurd rfl (hnc c)
      | InstructionFetch _ | Read _ | Write _ | ReadWrite _ =>
        simp only [pure_bind]; exact wpTotal_ite_eq (wpTotal_pure_eq _ s) (wpTotal_pure_eq _ s)
    have hch_pure : ∀ (q : BitVec (pw * 8)), wpTotal (updated_cheri_pte_bits q ac) (fun _ s' => s' = s) s := by
      intro q
      rcases hpw with rfl | rfl
      · unfold updated_cheri_pte_bits ext_bits_of_PTE
        simp only [Sail.BitVec.length, show (4 * 8 == 64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact wpTotal_pure_eq _ s
      · unfold updated_cheri_pte_bits
        cases ext_bits_of_PTE q with
        | none => exact wpTotal_pure_eq _ s
        | some e =>
          refine wpTotal_bind_eq (wpTotal_andM_eq (wpTotal_pure_eq _ s) (wpTotal_bind_readReg_eq hp fun _ => wpTotal_pure_eq _ s)) fun b => ?_
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact wpTotal_pure_eq _ s
          · simp only [↓reduceIte]
            refine wpTotal_bind_eq (by rw [wpTotal_sail_assert]; exact ⟨show (Sail.BitVec.length q == 64) = true from by simp [Sail.BitVec.length], rfl⟩) fun _ => wpTotal_pure_eq _ s
    obtain ⟨u, hu⟩ := wpTotal_of_stateEq_eq hupd_pure
    refine wpTotalME_run ?_
    refine wpTotalME_bind_eq ?_ fun _ => wpTotalME_pure _ ⟨rfl, fun _ h => by cases h⟩
    refine wpTotalME_lift_bind_ok hu ?_
    cases u with
    | none =>
      obtain ⟨ch, hch⟩ := wpTotal_of_stateEq_eq (hch_pure pte)
      refine wpTotalME_lift_bind_ok hch ?_
      cases ch with
      | none => exact wpTotalME_throw _ ⟨rfl, fun _ h => by cases h⟩
      | some q => exact wpTotalME_pure (q, some CheriPageAccess.CheriPage_St) rfl
    | some q1 =>
      obtain ⟨ch, hch⟩ := wpTotal_of_stateEq_eq (hch_pure q1)
      refine wpTotalME_lift_bind_ok hch ?_
      cases ch with
      | none => exact wpTotalME_pure (q1, none) rfl
      | some q2 => exact wpTotalME_pure (q2, some CheriPageAccess.CheriPage_St) rfl
  cases mode with
  | Bare => exact wpTotalNoInternalErr_pure _ _ s trivial
  | Sv32 | Sv39 | Sv48 | Sv57 =>
    have heff_ns : eff = .User ∨ eff = .Supervisor := by
      cases eff with
      | Machine =>
        unfold translationMode at hmode
        rw [show (Privilege.Machine == Privilege.Machine) = true from rfl, ite_eq_left rfl] at hmode
        obtain ⟨hbare, _⟩ := pure_ok_iff.mp hmode
        cases hbare
      | User => exact Or.inl rfl
      | Supervisor => exact Or.inr rfl
    have hpte_perm : ∀ mxr do_sum fl ext ep,
        wpTotal (pte_permission_ok ac eff mxr do_sum fl ext ep) (fun _ s' => s' = s) s := by
      intro mxr do_sum fl ext ep
      unfold pte_permission_ok
      simp only [pure_bind, bind_assoc]
      refine wpTotal_bind_eq ?_ fun _ => ?_
      · unfold pte_rwxu_permission_ok
        cases ac with
        | Cache c => exact absurd rfl (hnc c)
        | Read _ | Write _ | ReadWrite _ | InstructionFetch _ =>
          rcases heff_ns with rfl | rfl <;> exact wpTotal_pure_eq _ s
      · refine wpTotal_bind_eq ?_ fun _ => ?_
        · rcases heff_ns with rfl | rfl
          · exact wpTotal_pure_eq _ s
          · cases ac with
            | Cache c => exact absurd rfl (hnc c)
            | Read _ | Write _ | ReadWrite _ | InstructionFetch _ => exact wpTotal_pure_eq _ s
        · refine wpTotal_bind_eq ?_ fun _ => wpTotal_pure_eq _ s
          cases ext with
          | none => exact wpTotal_pure_eq _ s
          | some e =>
            dsimp only
            refine wpTotal_bind_readReg_eq hp fun _ => ?_
            refine wpTotal_bind_eq ?_ fun _ => wpTotal_pure_eq _ s
            refine wpTotal_ite_eq (wpTotal_pure_eq _ s) ?_
            refine wpTotal_bind_eq (wpTotal_ite_eq ?_ (wpTotal_pure_eq _ s)) fun _ => wpTotal_pure_eq _ s
            split
            · exact wpTotal_pure_eq _ s
            · exact wpTotal_pure_eq _ s
            · refine wpTotal_ite_eq
                (wpTotal_bind_readReg_eq hp fun _ => wpTotal_ite_eq (wpTotal_pure_eq _ s) (wpTotal_pure_eq _ s))
                (wpTotal_bind_readReg_eq hp fun _ => wpTotal_ite_eq (wpTotal_pure_eq _ s) (wpTotal_pure_eq _ s))
    have hwalk : ∀ (sw : Nat) (hsw : is_sv_mode sw) (lvl : Nat)
        (vpn : BitVec (sw - 12))
        (base : BitVec (if (sw = 32 : Bool) then 22 else 44))
        (g : Bool) (ep : ext_ptw),
        wpTotalNoInternalErr (pt_walk sw vpn ac eff (_get_Mstatus_MXR ms == 1#1) (_get_Mstatus_SUM ms == 1#1) base lvl g ep)
          (fun r s' => s' = s ∧ match r with
            | .Ok (ent, _) => match ext_bits_of_PTE ent.pte with | some e => _get_PTE_Ext_PBMT e ≠ 3#2 | none => True
            | .Err _ => True) s := by
      intro sw hsw lvl
      have hpb_leaf : ∀ (p : BitVec (8 * (2 ^ (if (sw == 32) = true then 2 else 3)).toNat)),
          (match ext_bits_of_PTE p with | some e => _get_PTE_Ext_PBMT e ≠ 3#2 | none => True) →
          (match ext_bits_of_PTE (BitVec.setWidth (if decide (sw = 32) = true then 32 else 64) p) with
            | some e => _get_PTE_Ext_PBMT e ≠ 3#2 | none => True) := by
        intro p hp_in
        by_cases h32 : sw = 32
        · subst h32; simp [ext_bits_of_PTE, Sail.BitVec.length]
        · have hne : (sw == 32) = false := beq_false_of_ne h32
          have hd : decide (sw = 32) = false := decide_eq_false h32
          revert p hp_in
          rw [hne, hd]
          exact fun _ h => h
      induction lvl with
      | zero =>
        intro vpn base g ep
        unfold pt_walk
        have hxa : (sw == 32 || Functions.xlen == 64) = true := by simp [Functions.xlen]
        refine wptNoIntME_run ?_
        refine wptNoIntME_lift_bind_eq (wpTotal_to_wpTotalNoInternalErr (by rw [wpTotal_sail_assert]; exact ⟨hxa, rfl⟩)) fun _ => ?_
        refine wptNoIntME_lift_bind_eq (wpTotalNoInternalErr_read_pte hp hpmp _ _) fun rr => ?_
        cases rr with
        | Err _ => exact wptNoIntME_pure _ ⟨rfl, trivial⟩
        | Ok pte =>
          obtain ⟨inv, s1, hinv, hs1, hpb⟩ := wpTotal_pte_is_invalid hp (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) (ext_bits_of_PTE pte)
          subst s1
          refine wptNoIntME_lift_bind_ok hinv ?_
          cases inv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0))
            · refine wptNoIntME_lift_bind_eq (wpTotal_to_wpTotalNoInternalErr (hpte_perm (_get_Mstatus_MXR ms == 1#1) (_get_Mstatus_SUM ms == 1#1) _ _ ep)) fun pr => ?_
              cases pr.1
              · exact wptNoIntME_pure _ ⟨rfl, trivial⟩
              · exact wptNoIntME_pure _ ⟨rfl, hpb_leaf pte (hpb rfl)⟩
            · exact wptNoIntME_pure _ ⟨rfl, trivial⟩
          · exact wptNoIntME_pure _ ⟨rfl, trivial⟩
      | succ l ih =>
        intro vpn base g ep
        unfold pt_walk
        have hxa : (sw == 32 || Functions.xlen == 64) = true := by simp [Functions.xlen]
        refine wptNoIntME_run ?_
        refine wptNoIntME_lift_bind_eq (wpTotal_to_wpTotalNoInternalErr (by rw [wpTotal_sail_assert]; exact ⟨hxa, rfl⟩)) fun _ => ?_
        refine wptNoIntME_lift_bind_eq (wpTotalNoInternalErr_read_pte hp hpmp _ _) fun rr => ?_
        cases rr with
        | Err _ => exact wptNoIntME_pure _ ⟨rfl, trivial⟩
        | Ok pte =>
          obtain ⟨inv, s1, hinv, hs1, hpb⟩ := wpTotal_pte_is_invalid hp (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) (ext_bits_of_PTE pte)
          subst s1
          refine wptNoIntME_lift_bind_ok hinv ?_
          cases inv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0))
            · refine wptNoIntME_bind ?_
              apply wptNoIntME_ite
              · intro _
                apply wptNoIntME_ite
                · intro _; exact wptNoIntME_throw _ (And.intro rfl trivial)
                · intro _
                  refine wptNoIntME_pure () ?_
                  refine wptNoIntME_lift_bind_eq (wpTotal_to_wpTotalNoInternalErr (hpte_perm (_get_Mstatus_MXR ms == 1#1) (_get_Mstatus_SUM ms == 1#1) _ _ ep)) fun pr => ?_
                  cases pr.1
                  · exact wptNoIntME_pure _ ⟨rfl, trivial⟩
                  · exact wptNoIntME_pure _ ⟨rfl, hpb_leaf pte (hpb rfl)⟩
              · intro _
                refine wptNoIntME_pure () ?_
                refine wptNoIntME_lift_bind_eq (wpTotal_to_wpTotalNoInternalErr (hpte_perm (_get_Mstatus_MXR ms == 1#1) (_get_Mstatus_SUM ms == 1#1) _ _ ep)) fun pr => ?_
                cases pr.1
                · exact wptNoIntME_pure _ ⟨rfl, trivial⟩
                · exact wptNoIntME_pure _ ⟨rfl, hpb_leaf pte (hpb rfl)⟩
            · simpa [show (l + 1 - Int.toNat 1).toNat = l from by simp] using
                wptNoIntME_lift (ih vpn (BitVec.setWidth (if decide (sw = 32) = true then 22 else 44) (PPN_of_PTE pte)) _ ep)
          · exact wptNoIntME_pure _ ⟨rfl, trivial⟩
    have htranslate : ∀ (sw : Nat) (hsw : is_sv_mode sw)
        (asid : BitVec 16) (base : BitVec (if (sw = 32 : Bool) then 22 else 44)) (vpn : BitVec (sw - 12)),
        wpTotalNoInternalErr (translate sw asid base vpn ac eff (_get_Mstatus_MXR ms == 1#1) (_get_Mstatus_SUM ms == 1#1) init_ext_ptw)
          (fun _ s' => s' = s) s := by
      intro sw hsw asid base vpn
      unfold translate
      obtain ⟨tbl, htbl⟩ := hp.get? Register.tlb
      have hlk : wpTotal (lookup_TLB sw asid vpn)
          (fun r s' => s' = s ∧ match r with | some (idx, ent) => idx < 64 ∧ GetElem?.getElem! tbl idx = some ent | none => True) s := by
        unfold lookup_TLB
        refine wpTotal_bind_ok (readReg_eval htbl) ?_
        have hlt := tlb_hash_lt' sw vpn
        cases he : GetElem?.getElem! tbl (tlb_hash sw vpn) with
        | none => exact ⟨none, s, rfl, rfl, trivial⟩
        | some ent =>
          by_cases hm : match_TLB_Entry ent asid (sign_extend vpn) = true
          · exact ⟨some (tlb_hash sw vpn, ent), s, by simp [hm], rfl, hlt, he⟩
          · exact ⟨none, s, by simp [hm], rfl, trivial⟩
      obtain ⟨lk, s1, hlk_r, hs1, hlk_ok⟩ := hlk; subst s1
      refine wpTotalNoInternalErr_bind_ok hlk_r ?_
      cases lk with
      | some pair =>
        rcases pair with ⟨idx, ent⟩
        obtain ⟨hidx, hent⟩ := hlk_ok
        unfold translate_TLB_hit
        have hpb_hit : match ext_bits_of_PTE (tlb_get_pte (if sw == 32 then 4 else 8) ent) with
            | some e => _get_PTE_Ext_PBMT e ≠ 3#2 | none => True := by
          by_cases h32 : sw = 32
          · subst h32; simp [ext_bits_of_PTE, Sail.BitVec.length]
          · have hne : (sw == 32) = false := beq_false_of_ne h32
            have hw8 : (if (sw == 32) = true then 4 else 8) = 8 := by simp [hne]
            rw [hw8]
            simp only [ext_bits_of_PTE, Sail.BitVec.length, show (8 * 8 == 64) = true from rfl, ↓reduceIte]
            exact hpbmt tbl htbl idx hidx ent hent
        refine wpTotalNoInternalErr_bind_eq (wpTotal_to_wpTotalNoInternalErr (hpbmt_ok _ hpb_hit)) fun _ => ?_
        refine wpTotalNoInternalErr_bind_eq (wpTotal_to_wpTotalNoInternalErr (hpte_perm (_get_Mstatus_MXR ms == 1#1) (_get_Mstatus_SUM ms == 1#1) _ _ init_ext_ptw)) fun ⟨ok, ep'⟩ => ?_
        cases ok
        · exact wpTotalNoInternalErr_pure_eq _ s
        · refine wpTotalNoInternalErr_bind (wpTotalNoInternalErr_mono (wpTotal_to_wpTotalNoInternalErr (hupd_svade (if sw == 32 then 4 else 8) ent.pteAddr _ ep' (by by_cases h : sw = 32 <;> simp [h]))) fun ⟨up, ep''⟩ s' ⟨hs', hno_some⟩ => ?_)
          subst s'
          cases up with
          | Err _ => exact wpTotalNoInternalErr_pure_eq _ s
          | Ok o =>
            cases o with
            | none => exact wpTotalNoInternalErr_pure_eq _ s
            | some p' => exact absurd rfl (hno_some p')
      | none =>
        unfold translate_TLB_miss
        exact wpTotalNoInternalErr_bind (wpTotalNoInternalErr_mono (hwalk sw hsw _ vpn base false init_ext_ptw) fun wr' s' ⟨hs', hpb_w⟩ => by
          subst s'
          cases wr' with
          | Err _ => exact wpTotalNoInternalErr_pure_eq _ s
          | Ok pair' =>
            exact wpTotalNoInternalErr_bind_eq (wpTotal_to_wpTotalNoInternalErr (hpbmt_ok _ hpb_w)) fun _ =>
              wpTotalNoInternalErr_bind (wpTotalNoInternalErr_mono (wpTotal_to_wpTotalNoInternalErr (hupd_svade (if sw == 32 then 4 else 8) pair'.1.pteAddr _ pair'.2 (by by_cases h : sw = 32 <;> simp [h]))) fun ⟨up, ep''⟩ s'' ⟨hs'', hno_some⟩ => by
                subst s''
                cases up with
                | Err _ => exact wpTotalNoInternalErr_pure_eq _ s
                | Ok o =>
                  cases o with
                  | none => exact wpTotalNoInternalErr_pure_eq _ s
                  | some p' => exact absurd rfl (hno_some p')))
    obtain ⟨sv, hsv⟩ := hp.get? Register.satp
    simp only [satp_mode_width_forwards, pure_bind]
    refine wpTotalNoInternalErr_bind_ok (by
      simp [get_satp, readReg_eval hsv, sail_assert, PreSail.sail_assert, Functions.xlen]
      first | exact ⟨rfl, rfl⟩ | (rw [show ∀ (f : BitVec 64 → BitVec 32), f <$> readReg Register.satp = (readReg Register.satp >>= fun a => pure (f a)) from fun _ => rfl, esm_bind_ok (readReg_eval hsv)]; rfl)) ?_
    refine wpTotalNoInternalErr_bind_ok (by simp [sail_assert, PreSail.sail_assert, Functions.xlen]; exact ⟨rfl, rfl⟩) ?_
    split
    · exact wpTotal_to_wpTotalNoInternalErr (wpTotal_mono (wpTotal_bind_eq (htrans_exc _ _) fun _ => wpTotal_pure_eq _ s) fun _ _ _ => trivial)
    · refine wpTotalNoInternalErr_bind_ok (readReg_eval hms) ?_
      refine wpTotalNoInternalErr_bind_ok (readReg_eval hms) ?_
      refine wpTotalNoInternalErr_mono (wpTotalNoInternalErr_bind_eq (htranslate _ (by decide) _ _ _) fun r => by
        cases r with
        | Ok _ => exact wpTotalNoInternalErr_pure_eq _ s
        | Err _ => exact wpTotal_to_wpTotalNoInternalErr (wpTotal_bind_eq (htrans_exc _ _) fun _ => wpTotal_pure_eq _ s)) fun _ _ _ => trivial

end CheriProofs
