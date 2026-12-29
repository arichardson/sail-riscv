/-
  Tests.TestVmemCapLoadStorePmp
  =============================
  Concrete witnesses for `CheriProofs.VmemCapLoadStorePmp`:
  1. `ext_pma_check_rejects_untaggable_tagged_write`: tagged write to a
     non-taggable PMA with `taggableAccessFaults = true` returns `false`, while
     a plain data write to the same region returns `true`.
  2. `pmpCheck_all_off_denies_user_permits_machine`: with all 64 PMP entries
     `OFF`, a User data load returns `some (E_Load_Access_Fault ())` while a
     Machine data load returns `none`.
  3. `load_res_cap_clear_and_trap_witnesses`: direct instantiations showing
     `execute_LoadResCap` clears the tag on `CapLoadClear` and `execute_LoadCapImm`
     raises `Translate_Exception` with `CapCheckType_Pte CheriPage_Ld` on
     `CapLoadTrap` with a tagged memory capability.
-/

import CheriProofs.VmemCapLoadStorePmp
import CheriProofs.ResetBaseCase
import TestCommon

namespace CheriProofs.Tests

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege AccessType CapLoadBehaviour CapCheckType CheriPageAccess
open ExceptionType ExecutionResult

/-- Witness 1: Non-taggable PMA with `taggableAccessFaults = true` rejects
    tagged writes (`Write Tagged` and `ReadWrite (_, Tagged)`), while permitting
    plain data writes (`Write Data`). -/
theorem ext_pma_check_rejects_untaggable_tagged_write (base : LeanRV64D.PMA)
    (hnt : base.taggable = false) (hf : base.taggableAccessFaults = true) :
    ext_pma_check (.Write .Tagged) base = false ∧
    ext_pma_check (.ReadWrite (.Data, .Tagged)) base = false ∧
    ext_pma_check (.Write .Data) base = true ∧
    ext_pma_check (.Read .Tagged) base = true := by
  have h1 : ext_pma_check (.Write .Tagged) base = false :=
    (ext_pma_check_spec (.Write .Tagged) base).mpr ⟨hnt, hf, rfl⟩
  have h2 : ext_pma_check (.ReadWrite (.Data, .Tagged)) base = false :=
    (ext_pma_check_spec (.ReadWrite (.Data, .Tagged)) base).mpr ⟨hnt, hf, rfl⟩
  have h3 : ext_pma_check (.Write .Data) base = true := by
    cases hb : ext_pma_check (.Write .Data) base
    · have := ((ext_pma_check_spec (.Write .Data) base).mp hb).2.2
      cases this
    · rfl
  have h4 : ext_pma_check (.Read .Tagged) base = true := by
    cases hb : ext_pma_check (.Read .Tagged) base
    · have := ((ext_pma_check_spec (.Read .Tagged) base).mp hb).2.2
      cases this
    · rfl
  exact ⟨h1, h2, h3, h4⟩

/-- Witness 2: When all 64 PMP entries are `OFF` (`0#8`), a User load returns
    `some (E_Load_Access_Fault ())` while a Machine load returns `none`. -/
theorem pmpCheck_all_off_denies_user_permits_machine (addr : physaddr) :
    let s0 := setReg (default : State) Register.pmpcfg_n (Vector.replicate 64 0#8)
    let s := setReg s0 Register.pmpaddr_n (Vector.replicate 64 0#64)
    (∀ res s', (pmpCheck addr 16 (.Read .Data) .User).run s = .ok res s' →
      s' = s ∧ res = some (E_Load_Access_Fault ())) ∧
    (∀ res s', (pmpCheck addr 16 (.Read .Data) .Machine).run s = .ok res s' →
      s' = s ∧ res = none) := by
  intro s0 s
  have hcfg : s.regs.get? Register.pmpcfg_n = some (Vector.replicate 64 0#8) := by
    unfold s s0; rw [setReg_get?_ne _ _ (by decide)]; exact setReg_get?_eq _ _ _
  have haddr : s.regs.get? Register.pmpaddr_n = some (Vector.replicate 64 0#64) :=
    setReg_get?_eq _ _ _
  have hread_pa : ∀ n, n < 64 → (pmpReadAddrReg n).run s = .ok 0#64 s := by
    intro n hn
    unfold pmpReadAddrReg
    rw [esm_bind_ok (readReg_eval hcfg)]
    simp only [pure_bind]
    rw [esm_bind_ok (readReg_eval haddr)]
    have helem_cfg : (Vector.replicate 64 0#8)[n]! = 0#8 := by
      simp [getElem!_pos, hn]
    have helem_addr : (Vector.replicate 64 0#64)[n]! = 0#64 := by
      simp [getElem!_pos, hn]
    rw [helem_cfg, helem_addr]
    have hacc0 : BitVec.access (_get_Pmpcfg_ent_A 0#8) 1 = 0#1 := by decide
    simp only [hacc0]
    cases hG : (Functions.sys_pmp_grain ≥b 1) <;> rfl
  have hall : ∀ (priv : Privilege) j, j < 64 →
      pmpEntryMatches addr 16 (.Read .Data) priv j s none := by
    intro priv j hj
    refine ⟨0#64, 0#64, Vector.replicate 64 0#8, .PMP_NoMatch, ?_, hcfg, hread_pa j hj, ?_, rfl⟩
    · split
      · exact hread_pa (j - 1) (by omega)
      · rfl
    · have helem_cfg : (Vector.replicate 64 0#8)[j]! = 0#8 := by simp [getElem!_pos, hj]
      rw [helem_cfg]
      unfold pmpMatchAddr
      simp [show pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A 0#8) = .OFF from rfl]
  constructor
  · intro res s' hrun
    have ⟨hs', f, hf, hres⟩ := pmpCheck_no_match_denies_non_machine addr 16 (.Read .Data) .User s res s'
      (by intro h; cases h) (hall .User) hrun
    have hfeq : f = E_Load_Access_Fault () := (pure_ok_iff.mp hf).1.symm
    exact ⟨hs', hfeq ▸ hres⟩
  · intro res s' hrun
    have ⟨hs', hcases⟩ := pmpCheck_first_match_sound addr 16 (.Read .Data) .Machine s res s' hrun
    refine ⟨hs', ?_⟩
    rcases hcases with ⟨i, hi, _, hm⟩ | ⟨_, hdef⟩
    · rcases hall .Machine i hi with ⟨p1, pa1, a1, m1, hp1, ha1, hpa1, hmt1, h1⟩
      rcases hm with ⟨p2, pa2, a2, m2, hp2, ha2, hpa2, hmt2, h2⟩
      rw [hp1] at hp2; cases hp2
      rw [ha1] at ha2; cases ha2
      rw [hpa1] at hpa2; cases hpa2
      rw [hmt1] at hmt2; cases hmt2
      cases m1 <;> simp at h1 h2
    · rcases hdef with ⟨_, hr⟩ | ⟨hbad, _⟩
      · exact hr
      · exact absurd rfl hbad

/-- Witness 3: Concrete `CapLoadClear` clears the tag on `LR.Y` and
    `CapLoadTrap` rejects a tagged capability on `LY` with
    `CapCheckType_Pte CheriPage_Ld`. -/
theorem load_res_cap_clear_and_trap_witnesses :
    (∀ (rd rs1 : regidx) (aq rl : Bool) (s s' : State)
       (auth_val : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT)
       (ptw : ext_ptw) (s1 s2 s3 : State),
       (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1 →
       (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2 →
       (canC auth_val).run s2 = .ok bC s2 →
       (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
         .ok (.Ok (addr, pbmt, ptw)) s3 →
       ptw.cap_load_behaviour = CapLoadClear →
       (execute_LoadResCap rd rs1 aq rl).run s = .ok RETIRE_SUCCESS s' →
       ∀ out s'', (rY_bits rd).run s' = .ok out s'' → out.tag = false) ∧
    (∀ (rd rs1 : regidx) (imm : BitVec 12) (s : State) (res : ExecutionResult) (s' : State)
       (auth_val v : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT)
       (ptw : ext_ptw) (s1 s2 s3 s4 : State),
       (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1 →
       (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2 →
       (canC auth_val).run s2 = .ok bC s2 →
       (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
         .ok (.Ok (addr, pbmt, ptw)) s3 →
       (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt false false false).run s3 =
         .ok (.Ok v) s4 →
       ptw.cap_load_behaviour = CapLoadTrap →
       v.tag = true →
       (execute_LoadCapImm rd rs1 imm).run s = .ok res s' →
       res = Translate_Exception (vaddr, E_Extension (ext_exc_type.EXC_CHERI (CapCheckType_Pte CheriPage_Ld)), ptw) ∧
       s' = s4) :=
  ⟨execute_LoadResCap_CapLoadClear_no_tag, execute_LoadCapImm_CapLoadTrap_rejects_tagged⟩

end CheriProofs.Tests
