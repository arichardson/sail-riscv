/-
  CheriProofs.CheriExceptions
  ===========================
  Formal verification of CHERI exception priority and trap-CSR exactness:

  1. **`cap_mem_standard_errors_priority`**:
     - CHERI authorization failure strictly takes precedence over 16-byte alignment
       (`is_aligned_vaddr`), returning `some (.CHERI_Exception (cause, vaddr))`
       (`CapCheckType_Ld` for `.Cap_Read`, `CapCheckType_St` for
       `.Cap_Write`/`.Cap_ReadWrite`).
     - Authorized-but-unaligned returns `some (.Memory_Exception (vaddr, fault))`
       (`E_Load_Access_Fault` / `E_SAMO_Access_Fault`).
     - Authorized-and-aligned returns `none`.

  2. **`ext_data_get_addr_error_exact`**:
     - On failure for every valid `AccessType`, proves exact `cause`
       (`CapCheckType_Ld` for `.Read .Data`, `CapCheckType_St` for
       `.Write`/`.ReadWrite`/`.Cache`) and exact `addr` (`Virtaddr (base + offset)`
       for loads/stores/AMOs, `Virtaddr base` — offset stripped — for all three
       CBO cache operations).

  3. **`handle_cheri_exception_exact` & `ext_handle_fetch_check_error_exact`**:
     - End-to-end through `handle_cheri_exception` → `exception_handler` →
       `trap_handler` → `handle_trap_extension` for both `Machine` and
       `Supervisor` delegation:
       - Exact `mcause`/`scause` (interrupt bit `0`, code `32..36` matching
         `CapCheckType`).
       - Exact `mtval`/`stval = convertInvalidAddrBits addr` (pure 64-bit integer
         address, zero capability metadata or tag leakage; `0#64` for
         `ext_handle_fetch_check_error`).
       - All GPRs (`x1`–`x31`) and `ddc` are completely untouched.
-/

import CheriProofs.CsrAndTraps
import CheriProofs.MemAndFetchSafety
import CheriProofs.ResetBaseCase

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege CapAccessType CapCheckType ExceptionType ExecutionResult

/-- Expected `CapCheckType` for a capability memory access. -/
def expectedCapMemCause (acc_type : CapAccessType) : CapCheckType :=
  match acc_type with
  | .Cap_Read => .CapCheckType_Ld ()
  | .Cap_Write => .CapCheckType_St ()
  | .Cap_ReadWrite => .CapCheckType_St ()

/-- Expected alignment fault `ExceptionType` for an authorized-but-unaligned
    capability memory access. -/
def expectedCapAlignFault (acc_type : CapAccessType) : ExceptionType :=
  match acc_type with
  | .Cap_Read => .E_Load_Access_Fault ()
  | .Cap_Write => .E_SAMO_Access_Fault ()
  | .Cap_ReadWrite => .E_SAMO_Access_Fault ()

/-- **Capability Memory Error Priority**:
    CHERI authorization failure strictly takes precedence over 16-byte alignment
    (`is_aligned_vaddr`). Authorized-but-unaligned accesses raise
    `Memory_Exception` (`E_Load_Access_Fault` / `E_SAMO_Access_Fault`);
    authorized-and-aligned accesses return `none`. -/
theorem cap_mem_standard_errors_priority (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) (auth : Bool) (s : State)
    (hauth : (cap_mem_access_authorised auth_val vaddr acc_type).run s = .ok auth s) :
    (cap_mem_standard_errors auth_val vaddr acc_type).run s =
      .ok (if !auth then
             some (ExecutionResult.CHERI_Exception (expectedCapMemCause acc_type, vaddr))
           else if !is_aligned_vaddr vaddr Functions.cap_size.toNat then
             some (ExecutionResult.Memory_Exception (vaddr, expectedCapAlignFault acc_type))
           else none) s := by
  unfold cap_mem_standard_errors
  rw [esm_bind_ok hauth]
  cases auth with
  | false =>
    cases acc_type <;> rfl
  | true =>
    cases ha : is_aligned_vaddr vaddr Functions.cap_size.toNat <;> cases acc_type <;>
      simp [expectedCapAlignFault, Functions.not]

/-- Expected `CapCheckType` and faulting virtual address for `ext_data_get_addr`. -/
def expectedDataErr (acc : AccessType ext_access_type) (base offset : BitVec 64) : ExtDataErr :=
  match acc with
  | .Read .Data => { cause := .CapCheckType_Ld (), addr := .Virtaddr (base + offset) }
  | .Cache _ => { cause := .CapCheckType_St (), addr := .Virtaddr base }
  | _ => { cause := .CapCheckType_St (), addr := .Virtaddr (base + offset) }

/-- **Exact `ext_data_get_addr` Error Cause & Address**:
    Whenever `ext_data_get_addr` fails on a valid data/cache access type, the
    returned `ExtDataErr` has the exact spec-mandated `cause` (`CapCheckType_Ld`
    for `.Read .Data`, `CapCheckType_St` for `.Write`/`.ReadWrite`/`.Cache`) and
    exact faulting virtual address (`base + offset` for loads/stores/AMOs,
    `base` — offset stripped — for all three CBO cache operations). -/
theorem ext_data_get_addr_error_exact (base_reg : regidx) (offset : BitVec 64)
    (acc : AccessType ext_access_type) (width : Nat)
    (auth_val : Capability) (base : BitVec 64) (err : ExtDataErr) (s s' : State)
    (hvalid : isValidDataAccessType acc)
    (hga : (get_cheri_mode_cap_addr base_reg offset).run s = .ok (auth_val, .Virtaddr (base + offset)) s)
    (hrun : (ext_data_get_addr base_reg offset acc width).run s = .ok (.Ext_DataAddr_Error err) s') :
    s' = s ∧ err = expectedDataErr acc base offset := by
  have h4096 : (4096 ≤b Functions.cap_max_len) = true := by
    unfold Functions.cap_max_len; decide
  have hse_check : ∀ (l w : Bool) (anyB : Bool),
      StateEq ((pure (capTaggedAndNotMalformed auth_val) : SailM Bool) <&&>
               (pure (Functions.not (capIsSealed auth_val)) <&&>
                (pure l <&&>
                 (pure w <&&>
                  ((pure (validAddrRange (base + offset) width) <||> capBoundsInfinite auth_val) <&&>
                   (anyByteInCapBounds auth_val (base + offset) width <&&>
                    (pure anyB <||> inCapBounds auth_val (base + offset) width))))))) :=
    fun l w anyB =>
      StateEq.andM (StateEq.pure _) (StateEq.andM (StateEq.pure _)
        (StateEq.andM (StateEq.pure _) (StateEq.andM (StateEq.pure _)
          (StateEq.andM (StateEq.orM (StateEq.pure _) (pureSail_capBoundsInfinite auth_val).toStateEq)
            (StateEq.andM (pureSail_anyByteInCapBounds auth_val (base + offset) width).toStateEq
              (StateEq.orM (StateEq.pure _) (pureSail_inCapBounds auth_val (base + offset) width).toStateEq))))))
  have hfinish : ∀ (cause : CapCheckType) (exc_addr : BitVec 64) (l w anyB : Bool),
      (do
        let ok ← (pure (capTaggedAndNotMalformed auth_val) : SailM Bool) <&&>
                 (pure (Functions.not (capIsSealed auth_val)) <&&>
                  (pure l <&&>
                   (pure w <&&>
                    ((pure (validAddrRange (base + offset) width) <||> capBoundsInfinite auth_val) <&&>
                     (anyByteInCapBounds auth_val (base + offset) width <&&>
                      (pure anyB <||> inCapBounds auth_val (base + offset) width))))))
        if ok then pure (Ext_DataAddr_Check.Ext_DataAddr_OK (virtaddr.Virtaddr (base + offset)))
        else pure (Ext_DataAddr_Check.Ext_DataAddr_Error ({ cause := cause, addr := virtaddr.Virtaddr exc_addr } : ExtDataErr))).run s =
        .ok (Ext_DataAddr_Check.Ext_DataAddr_Error err) s' →
      s' = s ∧ err = ({ cause := cause, addr := virtaddr.Virtaddr exc_addr } : ExtDataErr) := by
    intro cause exc_addr l w anyB h
    sail_step h => okb, st, hok
    have hst := hse_check l w anyB s okb st hok
    subst st
    cases okb with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨hres, _⟩ := pure_ok_iff.mp h
      cases hres
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hres, hs'⟩ := pure_ok_iff.mp h
      injection hres with herr
      exact ⟨hs'.symm, herr.symm⟩
  unfold ext_data_get_addr at hrun
  rw [esm_bind_ok (by rw [h4096]; rfl : (sail_assert (4096 ≤b Functions.cap_max_len) _).run s = .ok () s)] at hrun
  dsimp only at hrun
  rw [esm_bind_ok hga] at hrun
  dsimp only at hrun
  cases acc with
  | Read r =>
    cases r with
    | Data =>
      dsimp only [bits_of_virtaddr] at hrun
      simp only [bind_assoc, pure_bind] at hrun
      sail_step hrun => hr, sr, hrr
      have hsr := (pureSail_canR auth_val).toStateEq s hr sr hrr; subst sr
      exact hfinish _ _ hr true false hrun
    | Tagged => cases hvalid
  | Write w =>
    cases w with
    | Data =>
      dsimp only [bits_of_virtaddr] at hrun
      simp only [bind_assoc, pure_bind] at hrun
      sail_step hrun => hw, sw, hwr
      have hsw := (pureSail_canW auth_val).toStateEq s hw sw hwr; subst sw
      exact hfinish _ _ true hw false hrun
    | Tagged => cases hvalid
  | ReadWrite rw =>
    rcases rw with ⟨r, w⟩
    cases r <;> cases w <;> (try cases hvalid)
    dsimp only [bits_of_virtaddr] at hrun
    simp only [bind_assoc, pure_bind] at hrun
    sail_step hrun => hr, sr, hrr
    have hsr := (pureSail_canR auth_val).toStateEq s hr sr hrr; subst sr
    sail_step hrun => hw, sw, hwr
    have hsw := (pureSail_canW auth_val).toStateEq s hw sw hwr; subst sw
    exact hfinish _ _ hr hw false hrun
  | Cache c =>
    cases c with
    | CleanFlush =>
      dsimp only [bits_of_virtaddr] at hrun
      simp only [bind_assoc, pure_bind] at hrun
      sail_step hrun => hr, sr, hrr
      have hsr := (pureSail_canR auth_val).toStateEq s hr sr hrr; subst sr
      sail_step hrun => hw, sw, hwr
      have hsw := (pureSail_canW auth_val).toStateEq s hw sw hwr; subst sw
      have := hfinish _ (base + offset - offset) hr hw true hrun
      simpa [expectedDataErr, BitVec.add_sub_cancel] using this
    | Inval =>
      dsimp only [bits_of_virtaddr] at hrun
      simp only [bind_assoc, pure_bind] at hrun
      sail_step hrun => hr, sr, hrr
      have hsr := (pureSail_canR auth_val).toStateEq s hr sr hrr; subst sr
      sail_step hrun => hw, sw, hwr
      have hsw := (pureSail_canW auth_val).toStateEq s hw sw hwr; subst sw
      have := hfinish _ (base + offset - offset) hr hw false hrun
      simpa [expectedDataErr, BitVec.add_sub_cancel] using this
    | Zero =>
      dsimp only [bits_of_virtaddr] at hrun
      simp only [bind_assoc, pure_bind] at hrun
      sail_step hrun => hw, sw, hwr
      have hsw := (pureSail_canW auth_val).toStateEq s hw sw hwr; subst sw
      have := hfinish _ (base + offset - offset) true hw false hrun
      simpa [expectedDataErr, BitVec.add_sub_cancel] using this
  | InstructionFetch _ => cases hvalid

/-- Predicate asserting a register is a GPR (`x1`–`x31`) or `ddc`. -/
def isGprOrDdc (r : Register) : Prop :=
  (match r with
    | .x1 | .x2 | .x3 | .x4 | .x5 | .x6 | .x7 | .x8
    | .x9 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16
    | .x17 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24
    | .x25 | .x26 | .x27 | .x28 | .x29 | .x30 | .x31 | .ddc => True
    | _ => False)

private theorem isGprOrDdc_ne {r r0 : Register} (hr : isGprOrDdc r) (h0 : ¬ isGprOrDdc r0) :
    r ≠ r0 :=
  fun h => h0 (h ▸ hr)

/-- Registers preserved across CHERI exception handling: all GPRs, `ddc`, and trap cause/tval CSRs. -/
private def TrapPres (st st' : State) : Prop :=
  (∀ r, isGprOrDdc r → st'.regs.get? r = st.regs.get? r) ∧
  st'.regs.get? .mcause = st.regs.get? .mcause ∧
  st'.regs.get? .mtval = st.regs.get? .mtval ∧
  st'.regs.get? .scause = st.regs.get? .scause ∧
  st'.regs.get? .stval = st.regs.get? .stval

private theorem TrapPres.refl (st : State) : TrapPres st st :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

private theorem TrapPres.trans {s1 s2 s3 : State} (h12 : TrapPres s1 s2) (h23 : TrapPres s2 s3) :
    TrapPres s1 s3 :=
  ⟨fun r hr => (h23.1 r hr).trans (h12.1 r hr),
   h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.trans h12.2.2.2.2⟩

private theorem trapPres_setReg (st : State) (r0 : Register) (v : RegisterType r0)
    (h0 : ¬ isGprOrDdc r0)
    (hmc : r0 ≠ Register.mcause) (hmt : r0 ≠ Register.mtval)
    (hsc : r0 ≠ Register.scause) (hst : r0 ≠ Register.stval) :
    TrapPres st (setReg st r0 v) :=
  ⟨fun _r hr => setReg_get?_ne st v (isGprOrDdc_ne hr h0),
   setReg_get?_ne st v (Ne.symm hmc),
   setReg_get?_ne st v (Ne.symm hmt),
   setReg_get?_ne st v (Ne.symm hsc),
   setReg_get?_ne st v (Ne.symm hst)⟩

private theorem cause_bits_exact (old : BitVec 64) (code : BitVec 8) :
    let c1 := Sail.BitVec.updateSubrange old 63 63 0#1
    let c2 := Sail.BitVec.updateSubrange c1 62 0 (zero_extend (m := 63) code)
    Sail.BitVec.extractLsb c2 63 63 = 0#1 ∧
    Sail.BitVec.extractLsb c2 62 0 = zero_extend (m := 63) code := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold Sail.BitVec.extractLsb Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    simp
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hlt63 : k < 63 := by omega
    unfold Sail.BitVec.extractLsb Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    have htb : (9223372036854775808#64).getLsbD k = false := by
      show (2 ^ 63 : Nat).testBit k = false
      rw [Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    have hlt64 : (k <b 64) = true := decide_eq_true (by omega)
    simp [hlt63, htb, hlt64]

private theorem set_mepc_pres (p_val : BitVec 64) (st st' : State)
    (h : (set_mepc p_val).run st = .ok () st') : TrapPres st st' := by
  unfold set_mepc at h
  sail_step h => v, s1, hv
  obtain ⟨_, hs1⟩ := readReg_ok_elim hv; subst s1
  sail_step h => nv, s2, hnv
  have hs2 := (pureSail_setCapCSRAddr v _).toStateEq st nv s2 hnv; subst s2
  rw [writeReg_ok_setReg h]
  exact trapPres_setReg st .mepc_y nv (by simp [isGprOrDdc]) (by decide) (by decide) (by decide) (by decide)

private theorem set_sepc_pres (p_val : BitVec 64) (st st' : State)
    (h : (set_sepc p_val).run st = .ok () st') : TrapPres st st' := by
  unfold set_sepc at h
  sail_step h => v, s1, hv
  obtain ⟨_, hs1⟩ := readReg_ok_elim hv; subst s1
  sail_step h => nv, s2, hnv
  have hs2 := (pureSail_setCapCSRAddr v _).toStateEq st nv s2 hnv; subst s2
  rw [writeReg_ok_setReg h]
  exact trapPres_setReg st .sepc_y nv (by simp [isGprOrDdc]) (by decide) (by decide) (by decide) (by decide)

private theorem set_cur_privilege_pres (p : Privilege) (st st' : State)
    (h : (set_cur_privilege p).run st = .ok () st') : TrapPres st st' := by
  unfold set_cur_privilege at h
  rw [writeReg_ok_setReg h]
  exact trapPres_setReg st .true_cur_privilege p (by simp [isGprOrDdc]) (by decide) (by decide) (by decide) (by decide)

private theorem track_trap_stateEq (p : Privilege) : StateEq (track_trap p) := by
  intro s _ s' hrun
  unfold track_trap long_csr_write_callback csr_name_write_callback at hrun
  simp only [bind_assoc, pure_bind] at hrun
  sail_step hrun => _, s1, h1; have hs1 := (readReg_ok_elim h1).2; subst s1
  rw [esm_bind_ok (show (csr_name_map_backwards "mstatus").run s = .ok _ s from rfl)] at hrun
  cases p with
  | Machine =>
    sail_step hrun => _, s2, h2; have hs2 := (readReg_ok_elim h2).2; subst s2
    rw [esm_bind_ok (show (csr_name_map_backwards "mcause").run s = .ok _ s from rfl)] at hrun
    sail_step hrun => _, s3, h3; have hs3 := (readReg_ok_elim h3).2; subst s3
    rw [esm_bind_ok (show (csr_name_map_backwards "mtval").run s = .ok _ s from rfl)] at hrun
    sail_step hrun => _, s4, h4; have hs4 := (readReg_ok_elim h4).2; subst s4
    rw [esm_bind_ok (show (csr_name_map_backwards "mepc").run s = .ok _ s from rfl)] at hrun
    exact (pure_ok_iff.mp hrun).2.symm
  | Supervisor =>
    sail_step hrun => _, s2, h2; have hs2 := (readReg_ok_elim h2).2; subst s2
    rw [esm_bind_ok (show (csr_name_map_backwards "scause").run s = .ok _ s from rfl)] at hrun
    sail_step hrun => _, s3, h3; have hs3 := (readReg_ok_elim h3).2; subst s3
    rw [esm_bind_ok (show (csr_name_map_backwards "stval").run s = .ok _ s from rfl)] at hrun
    sail_step hrun => _, s4, h4; have hs4 := (readReg_ok_elim h4).2; subst s4
    rw [esm_bind_ok (show (csr_name_map_backwards "sepc").run s = .ok _ s from rfl)] at hrun
    exact (pure_ok_iff.mp hrun).2.symm
  | User => unfold internal_error at hrun; cases hrun

private theorem prepare_trap_vector_pres (p : Privilege) (cv npc : BitVec 64) (st st' : State)
    (h : (prepare_trap_vector p cv).run st = .ok npc st') : TrapPres st st' := by
  unfold prepare_trap_vector at h
  sail_step h => tv, s0, htv
  have hs0 : s0 = st := by
    cases p with
    | Machine => exact (readReg_ok_elim htv).2
    | Supervisor => exact (readReg_ok_elim htv).2
    | User => unfold internal_error at htv; cases htv
  subst s0
  cases hta : tvec_addr (Mk_Mtvec tv.address) cv with
  | none => simp only [hta] at h; unfold internal_error at h; cases h
  | some a =>
    simp only [hta] at h
    sail_step h => _, s1, h1
    have hp1 : TrapPres st s1 := by
      sail_step h1 => dbg, sd, hd
      obtain ⟨_, hsd⟩ := readReg_ok_elim hd; subst sd
      cases dbg with
      | true =>
        simp only [Functions.not] at h1
        obtain ⟨_, hs1eq⟩ := pure_ok_iff.mp h1; subst hs1eq
        exact TrapPres.refl st
      | false =>
        simp only [Functions.not] at h1
        unfold set_next_pcc at h1
        sail_step h1 => nc, sn, hn
        have hsn := (pureSail_convertInvalidAddrCap _).toStateEq st nc sn hn; subst sn
        rw [writeReg_ok_setReg h1]
        exact trapPres_setReg st .nextPCC nc (by simp [isGprOrDdc]) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨_, hst'⟩ := pure_ok_iff.mp h; subst hst'
    exact hp1

private theorem handle_trap_extension_pres (p : Privilege) (pc : BitVec 64) (st st' : State)
    (h : (handle_trap_extension p pc).run st = .ok () st') : TrapPres st st' := by
  unfold handle_trap_extension at h
  sail_step h => dbg, s0, hdbg
  obtain ⟨_, hs0⟩ := readReg_ok_elim hdbg; subst s0
  cases dbg with
  | true =>
    simp only [Functions.not] at h
    obtain ⟨_, hst'⟩ := pure_ok_iff.mp h; subst hst'
    exact TrapPres.refl st
  | false =>
    simp only [Functions.not] at h
    sail_step h => pcc, s1, hpcc; obtain ⟨_, hs1⟩ := readReg_ok_elim hpcc; subst s1
    sail_step h => pr, s2, hpr; have hs2 := (pureSail_setCapAddr pcc pc).toStateEq st pr s2 hpr; subst s2
    cases p with
    | User => unfold internal_error at h; cases h
    | Machine =>
      unfold set_mepc_y at h
      sail_step h => c1, s3, hc1; have hs3 := (pureSail_convertInvalidAddrCap pr.2).toStateEq st c1 s3 hc1; subst s3
      sail_step h => c2, s4, hc2
      have hs4 : s4 = st := by
        unfold legalize_epc_y at hc2
        exact (pureSail_setCapAddrChecked c1 _ true).toStateEq st c2 s4 hc2
      subst s4
      rw [writeReg_ok_setReg h]
      exact trapPres_setReg st .mepc_y c2 (by simp [isGprOrDdc]) (by decide) (by decide) (by decide) (by decide)
    | Supervisor =>
      unfold set_sepc_y at h
      sail_step h => c1, s3, hc1; have hs3 := (pureSail_convertInvalidAddrCap pr.2).toStateEq st c1 s3 hc1; subst s3
      sail_step h => c2, s4, hc2
      have hs4 : s4 = st := by
        unfold legalize_epc_y at hc2
        exact (pureSail_setCapAddrChecked c1 _ true).toStateEq st c2 s4 hc2
      subst s4
      rw [writeReg_ok_setReg h]
      exact trapPres_setReg st .sepc_y c2 (by simp [isGprOrDdc]) (by decide) (by decide) (by decide) (by decide)

/-- **End-to-End CHERI Exception Exactness**:
    Whenever `handle_cheri_exception cc (.Virtaddr addr)` executes from a state
    with current privilege `cur_priv`, `PC = pc`, and delegates to `del_priv`
    (`Machine` or `Supervisor`):
    1. `mcause` (or `scause`) has interrupt bit `0` and exception code
       `num_of_ext_exc_type (.EXC_CHERI cc)` (i.e. `32..36`).
    2. `mtval` (or `stval`) equals `convertInvalidAddrBits addr` (a pure 64-bit
       integer address — zero capability tag or metadata leak).
    3. All GPRs (`x1`–`x31`) and `ddc` are completely untouched. -/
theorem handle_cheri_exception_exact (cc : CapCheckType) (addr pc : BitVec 64)
    (cur_priv del_priv : Privilege) (s s' : State)
    (hcp : (cur_privilege ()).run s = .ok cur_priv s)
    (hpc : s.regs.get? Register.PC = some pc)
    (hdel : (exception_delegatee (.E_Extension (.EXC_CHERI cc)) cur_priv).run s = .ok del_priv s)
    (hrun : (handle_cheri_exception cc (.Virtaddr addr)).run s = .ok () s') :
    (del_priv = .Machine →
      (∃ c, s'.regs.get? Register.mcause = some c ∧
        Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
        Sail.BitVec.extractLsb c 62 0 =
          zero_extend (m := 63) (to_bits (l := 8) (num_of_ext_exc_type (.EXC_CHERI cc)))) ∧
      s'.regs.get? Register.mtval = some (convertInvalidAddrBits addr)) ∧
    (del_priv = .Supervisor →
      (∃ c, s'.regs.get? Register.scause = some c ∧
        Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
        Sail.BitVec.extractLsb c 62 0 =
          zero_extend (m := 63) (to_bits (l := 8) (num_of_ext_exc_type (.EXC_CHERI cc)))) ∧
      s'.regs.get? Register.stval = some (convertInvalidAddrBits addr)) ∧
    (∀ r, isGprOrDdc r → s'.regs.get? r = s.regs.get? r) := by
  have hext : exceptionType_to_bits (.E_Extension (.EXC_CHERI cc)) =
      to_bits (l := 8) (num_of_ext_exc_type (.EXC_CHERI cc)) := rfl
  unfold handle_cheri_exception exception_handler at hrun
  rw [esm_bind_ok hcp, esm_bind_ok (readReg_eval hpc)] at hrun
  dsimp only at hrun
  simp only [bind_assoc] at hrun
  rw [esm_bind_ok hdel] at hrun
  sail_step hrun => newPc, s_th, hth
  have hs'_eq : s' = setReg s_th Register.nextPC (convertInvalidAddrBits newPc) := by
    unfold set_next_pc at hrun
    exact writeReg_ok_setReg hrun
  subst hs'_eq
  have hnpc : TrapPres s_th (setReg s_th .nextPC (convertInvalidAddrBits newPc)) :=
    trapPres_setReg s_th .nextPC _ (by simp [isGprOrDdc]) (by decide) (by decide) (by decide) (by decide)
  unfold trap_handler at hth
  dsimp only [tval, bool_to_bits] at hth
  rw [hext] at hth
  cases del_priv with
  | User => unfold internal_error at hth; cases hth
  | Machine =>
    dsimp only at hth
    simp only [bind_assoc] at hth
    sail_step hth => m0, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; subst s1
    sail_step hth => _, s2, h2; rw [writeReg_ok_setReg h2] at hth
    sail_step hth => m1, s3, h3; obtain ⟨hm1, hs3⟩ := readReg_ok_elim h3; subst s3
    rw [setReg_get?_eq] at hm1; cases hm1
    sail_step hth => _, s4, h4; rw [writeReg_ok_setReg h4] at hth
    sail_step hth => ms0, s5, h5; obtain ⟨_, hs5⟩ := readReg_ok_elim h5; subst s5
    sail_step hth => ms1, s6, h6; obtain ⟨_, hs6⟩ := readReg_ok_elim h6; subst s6
    sail_step hth => _, s7, h7; rw [writeReg_ok_setReg h7] at hth
    sail_step hth => ms2, s8, h8; obtain ⟨_, hs8⟩ := readReg_ok_elim h8; subst s8
    sail_step hth => _, s9, h9; rw [writeReg_ok_setReg h9] at hth
    sail_step hth => ms3, s10, h10; obtain ⟨_, hs10⟩ := readReg_ok_elim h10; subst s10
    sail_step hth => cp1, s11, h11; have hs11 := stateEq_cur_privilege _ cp1 s11 h11; subst s11
    sail_step hth => _, s12, h12; rw [writeReg_ok_setReg h12] at hth
    sail_step hth => _, s13, h13; rw [writeReg_ok_setReg h13] at hth
    sail_step hth => _, s14, h14
    have hp14 := set_mepc_pres pc _ s14 h14
    sail_step hth => _, s15, h15
    have hp15 := set_cur_privilege_pres .Machine s14 s15 h15
    sail_step hth => _, s16, h16
    have hs16 := track_trap_stateEq .Machine s15 () s16 h16; subst s16
    sail_step hth => mc_r, s17, h17; obtain ⟨_, hs17⟩ := readReg_ok_elim h17; subst s17
    sail_step hth => npc1, s18, h18
    have hp18 := prepare_trap_vector_pres .Machine mc_r npc1 s15 s18 h18
    sail_step hth => _, s19, h19
    have hp19 := handle_trap_extension_pres .Machine pc s18 s19 h19
    obtain ⟨_, hs_th⟩ := pure_ok_iff.mp hth; subst hs_th
    have htail := (((hp14.trans hp15).trans hp18).trans hp19).trans hnpc
    refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by cases h), ?_⟩
    · refine ⟨_, ?_, cause_bits_exact m0 (to_bits (l := 8) (num_of_ext_exc_type (.EXC_CHERI cc)))⟩
      rw [htail.2.1]
      repeat rw [setReg_get?_ne _ _ (by decide)]
      exact setReg_get?_eq _ _ _
    · rw [htail.2.2.1]
      exact setReg_get?_eq _ _ _
    · intro r hgr
      rw [htail.1 r hgr]
      repeat rw [setReg_get?_ne _ _ (isGprOrDdc_ne hgr (by simp [isGprOrDdc]))]
  | Supervisor =>
    dsimp only at hth
    simp only [bind_assoc] at hth
    sail_step hth => enS, s0, h0; have hs0 := (stateEq_currentlyEnabled .Ext_S) s enS s0 h0; subst s0
    sail_step hth => _, sa, ha; rw [(sail_assert_ok_elim ha).2] at hth
    sail_step hth => m0, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; subst s1
    sail_step hth => _, s2, h2; rw [writeReg_ok_setReg h2] at hth
    sail_step hth => m1, s3, h3; obtain ⟨hm1, hs3⟩ := readReg_ok_elim h3; subst s3
    rw [setReg_get?_eq] at hm1; cases hm1
    sail_step hth => _, s4, h4; rw [writeReg_ok_setReg h4] at hth
    sail_step hth => ms0, s5, h5; obtain ⟨_, hs5⟩ := readReg_ok_elim h5; subst s5
    sail_step hth => ms1, s6, h6; obtain ⟨_, hs6⟩ := readReg_ok_elim h6; subst s6
    sail_step hth => _, s7, h7; rw [writeReg_ok_setReg h7] at hth
    sail_step hth => ms2, s8, h8; obtain ⟨_, hs8⟩ := readReg_ok_elim h8; subst s8
    sail_step hth => _, s9, h9; rw [writeReg_ok_setReg h9] at hth
    sail_step hth => ms3, s10, h10; obtain ⟨_, hs10⟩ := readReg_ok_elim h10
    sail_step hth => cp1, s11, h11; have hs11 := stateEq_cur_privilege _ cp1 s11 h11; subst s11
    sail_step hth => spp, s11b, h11b
    have hs11b : s11b = s10 := by
      cases cp1 with
      | User => exact (pure_ok_iff.mp h11b).2.symm
      | Supervisor => exact (pure_ok_iff.mp h11b).2.symm
      | Machine => unfold internal_error at h11b; cases h11b
    subst s11b; subst s10
    sail_step hth => _, s12, h12; rw [writeReg_ok_setReg h12] at hth
    sail_step hth => _, s13, h13; rw [writeReg_ok_setReg h13] at hth
    sail_step hth => _, s14, h14
    have hp14 := set_sepc_pres pc _ s14 h14
    sail_step hth => _, s15, h15
    have hp15 := set_cur_privilege_pres .Supervisor s14 s15 h15
    sail_step hth => _, s16, h16
    have hs16 := track_trap_stateEq .Supervisor s15 () s16 h16; subst s16
    sail_step hth => sc_r, s17, h17; obtain ⟨_, hs17⟩ := readReg_ok_elim h17; subst s17
    sail_step hth => npc1, s18, h18
    have hp18 := prepare_trap_vector_pres .Supervisor sc_r npc1 s15 s18 h18
    sail_step hth => _, s19, h19
    have hp19 := handle_trap_extension_pres .Supervisor pc s18 s19 h19
    obtain ⟨_, hs_th⟩ := pure_ok_iff.mp hth; subst hs_th
    have htail := (((hp14.trans hp15).trans hp18).trans hp19).trans hnpc
    refine ⟨(fun h => by cases h), fun _ => ⟨?_, ?_⟩, ?_⟩
    · refine ⟨_, ?_, cause_bits_exact m0 (to_bits (l := 8) (num_of_ext_exc_type (.EXC_CHERI cc)))⟩
      rw [htail.2.2.2.1]
      repeat rw [setReg_get?_ne _ _ (by decide)]
      exact setReg_get?_eq _ _ _
    · rw [htail.2.2.2.2]
      exact setReg_get?_eq _ _ _
    · intro r hgr
      rw [htail.1 r hgr]
      repeat rw [setReg_get?_ne _ _ (isGprOrDdc_ne hgr (by simp [isGprOrDdc]))]

/-- **Fetch CHERI Fault Exactness**: `ext_handle_fetch_check_error` always raises
    `CapCheckType_Inst` (code `32`), sets `mtval`/`stval = 0#64`, and leaves all
    GPRs and `ddc` untouched. -/
theorem ext_handle_fetch_check_error_exact (pc : BitVec 64) (cur_priv del_priv : Privilege)
    (s s' : State)
    (hcp : (cur_privilege ()).run s = .ok cur_priv s)
    (hpc : s.regs.get? Register.PC = some pc)
    (hdel : (exception_delegatee (.E_Extension (.EXC_CHERI (.CapCheckType_Inst ()))) cur_priv).run s = .ok del_priv s)
    (hrun : (ext_handle_fetch_check_error ()).run s = .ok () s') :
    (del_priv = .Machine →
      (∃ c, s'.regs.get? Register.mcause = some c ∧
        Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
        Sail.BitVec.extractLsb c 62 0 = zero_extend (m := 63) (to_bits (l := 8) 32)) ∧
      s'.regs.get? Register.mtval = some 0#64) ∧
    (del_priv = .Supervisor →
      (∃ c, s'.regs.get? Register.scause = some c ∧
        Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
        Sail.BitVec.extractLsb c 62 0 = zero_extend (m := 63) (to_bits (l := 8) 32)) ∧
      s'.regs.get? Register.stval = some 0#64) ∧
    (∀ r, isGprOrDdc r → s'.regs.get? r = s.regs.get? r) := by
  have h := handle_cheri_exception_exact (.CapCheckType_Inst ()) 0#64 pc cur_priv del_priv s s' hcp hpc hdel hrun
  have hv0 : validAddr 0#64 = true := by
    unfold validAddr
    cases sys_invalid_addr_conversion <;> cases hartSupports extension.Ext_Sv57 <;>
      cases hartSupports extension.Ext_Sv48 <;> cases hartSupports extension.Ext_Sv39 <;>
      simp [Functions.not] <;> decide
  have hz : convertInvalidAddrBits (0#64) = 0#64 :=
    validAddr_convertInvalidAddrBits_eq 0#64 hv0
  have hcode : num_of_ext_exc_type (.EXC_CHERI (.CapCheckType_Inst ())) = 32 := rfl
  simpa only [hz, hcode] using h

end CheriProofs
