module

public import EvmComputer.Gas.AmsterdamTable
public import EvmComputer.Gas.Costs.Fixed
public import EvmComputer.Gas.Costs.Memory
public import EvmComputer.Gas.Costs.Refund

/-!
# Gas at Glamsterdam

Proofs that EthLib's interpreter takes the execution gas, refund and state gas at Glamsterdam of each
opcode that starts no child (`executionCost_means`).
-/

@[expose] public section

namespace EvmComputer.Gas.Amsterdam

open EthLib.Base (Fork U256 Address toAddressMasked bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (OPCODE_COPY_PER_WORD)
open StateCosts (original current value popWord_frame bind_error mapError_state)

/-- The frame of Glamsterdam, with both kinds of gas. -/
abbrev Frame := Evm .glamsterdam StateGasMeter

/-! ## Meters -/

theorem chargeGas_ok {evm after : Frame} {n : Nat} (h : chargeGas evm n = .ok after) :
    ∃ gas, after = { evm with gas } ∧ (gas.gasHeld : Int) = evm.gas.gasHeld - n ∧
      gas.stateGasUsed = evm.gas.stateGasUsed := by
  obtain ⟨gas, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨gas, rfl, ExactGasMeter.held h1, ExactGasMeter.used h1⟩

theorem chargeStateGas_ok {evm after : Frame} {n : Nat} (h : chargeStateGas evm n = .ok after) :
    ∃ gas, after = { evm with gas } ∧ gas.gasHeld = evm.gas.gasHeld ∧
      gas.stateGasUsed = evm.gas.stateGasUsed + n := by
  obtain ⟨gas, h1, h⟩ := bind_ok_iff.mp h
  cases h
  refine ⟨gas, rfl, ?_⟩
  simp only [GasMeter.chargeState, StateGasMeter.chargeState] at h1
  split at h1
  · cases h1
    refine ⟨rfl, ?_⟩
    simp only [StateGasMeter.stateGasUsed]; omega
  · split at h1
    · cases h1
      simp only [StateGasMeter.gasHeld, StateGasMeter.stateGasUsed]; omega
    · cases h1

theorem refill_held (m : StateGasMeter) (n : Nat) : (m.refill n).gasHeld = m.gasHeld := by
  simp only [StateGasMeter.gasHeld, StateGasMeter.refill]; omega

theorem refill_used (m : StateGasMeter) (n : Nat) :
    (m.refill n).stateGasUsed = m.stateGasUsed - n := by
  simp only [StateGasMeter.stateGasUsed, StateGasMeter.refill]; omega

theorem chargeGas_error {evm : Frame} {n : Nat} {e : EvmError} (h : chargeGas evm n = .error e) :
    e = .outOfGas := by
  rcases bind_error h with h | ⟨_, -, h⟩
  · exact LawfulGasMeter.charge_error h
  · cases h

theorem chargeStateGas_error {evm : Frame} {n : Nat} {e : EvmError}
    (h : chargeStateGas evm n = .error e) : e = .outOfGas := by
  rcases bind_error h with h | ⟨_, -, h⟩
  · exact LawfulGasMeter.chargeState_error h
  · cases h

/-! ## Instructions -/

/-- A cost at Glamsterdam: execution gas, refund and state gas of an opcode that starts no child. -/
structure Own where
  execution : Expr
  refund : Expr := .num 0
  state : Expr := .num 0

/-- The three gases that a run takes, on each run that does not halt exceptionally. -/
def Takes (op : Op) (run : Frame → Except EvmError Frame) (c : Own) : Prop :=
  (∀ evm after, evm.memory.size % 32 = 0 → run evm = .ok after →
    (after.error = none ∨ after.error = some .revert) →
    (heldOf after : Int) = heldOf evm - c.execution.eval (envOf (addressOperand op) evm 0)) ∧
  ∀ evm after, run evm = .ok after → (after.error = none ∨ after.error = some .revert) →
    refundOf after = refundOf evm + c.refund.eval (envOf (addressOperand op) evm 0) ∧
    stateGasOf after = stateGasOf evm + c.state.eval (envOf (addressOperand op) evm 0)

/-- An opcode whose instruction is `run` starts no child, so it uses the state gas that `run` does. -/
theorem state_of_run {op : Op} {s : StateGas} {run : Frame → Except EvmError Frame}
    (hrun : instruction .glamsterdam op = some run)
    (hc : ∀ evm after, run evm = .ok after → (after.error = none ∨ after.error = some .revert) →
      stateGasOf after = stateGasOf evm + s.eval (envOf (addressOperand op) evm 0) 0 false) :
    StateExactly .glamsterdam op s := by
  refine ⟨?_, ?_⟩
  · intro evm after hpc hop hstep herr
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a =>
      simp only [hr, Functor.map, Except.map] at hstep
      cases hstep
      exact hc evm _ hr herr
  · intro evm caller message resume hpc hop hstep
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a => simp only [hr, Functor.map, Except.map] at hstep; cases hstep

/-- An opcode whose instruction is `run` starts no child, so its step takes what `run` does. -/
theorem means_of_takes {op : Op} {c : Own} {run : Frame → Except EvmError Frame}
    (since : op.since ≤ .glamsterdam) (hrun : instruction .glamsterdam op = some run)
    (hc : Takes op run c) :
    Means .glamsterdam op c.execution StateGasMeter ∧
      RefundsExactly .glamsterdam op (.own c.refund) StateGasMeter ∧
      StateExactly .glamsterdam op (.own c.state) := by
  refine ⟨⟨since, ?_, ?_⟩, Refunds.refunds_of_run hrun fun evm after h herr => (hc.2 evm after h herr).1,
    state_of_run hrun fun evm after h herr => (hc.2 evm after h herr).2⟩
  · intro evm after hpc hop hm hstep herr
    have hb : burned (stepWithCharges .glamsterdam evm).2 = 0 := by
      simp only [stepWithCharges, stepWith, hpc, dite_true, hop, hrun]; rfl
    rw [hb]
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a =>
      simp only [hr, Functor.map, Except.map] at hstep
      cases hstep
      exact hc.1 evm _ hm hr herr
  · intro evm caller message resume hpc hop _ hstep
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a => simp only [hr, Functor.map, Except.map] at hstep; cases hstep

theorem coldSlot_eq (evm : Frame) (k : EthLib.Base.Bytes32) :
    accessStorageKey evm evm.message.currentTarget k =
      (decide (k ∉ evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅),
        { evm with substate := { evm.substate with
          accessedStorageKeys := evm.substate.accessedStorageKeys.insert evm.message.currentTarget
            ((evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅).insert k) } }) := by
  have h : Fork.glamsterdam ≥ .berlin := by decide
  simp [accessStorageKey, h]

theorem popped {evm e1 : Frame} {w : U256} (h : popWord evm = .ok (w, e1)) :
    ∃ s, e1 = { evm with stack := s } ∧ evm.stack.val = w :: s.val := popWord_frame h

/-! ### SSTORE -/

section
variable {evm : Frame} {word new : U256} {rest : List U256}

/-- The facts that the formulas of SSTORE read, for words `o`, `c` and `n` of the slot. -/
private theorem toNat_eq (x y : U256) : ((x.toNat : Int) = y.toNat) = (x = y) := by
  rw [Int.ofNat_inj, BitVec.toNat_inj]

private theorem toNat_zero (x : U256) : ((x.toNat : Int) = 0) = (x = 0) :=
  propext (Int.natCast_eq_zero.trans (StateCosts.toNat_eq_zero_iff x))

private theorem ofBool_ne (p : Prop) [Decidable p] : (ofBool (decide p) = 0) = ¬p := by
  by_cases h : p <;> simp [h, ofBool]

private theorem bit_eq (b : Bool) : (((bit b : Nat) : Int) = 0) = (b = false) := by
  cases b <;> simp [bit]

theorem sstore_eval (hs : evm.stack.val = word :: new :: rest) :
    let o := evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes
    let c := evm.state.getStorage evm.message.currentTarget word.toBeBytes
    let env := envOf (addressOperand .sstore) evm 0
    sstoreExecution.eval env = (sstoreCost .glamsterdam o c new
      (decide (word.toBeBytes ∉
        evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)) : Int) ∧
    Amsterdam.sstoreRefund.eval env = EthLib.Execution.Evm.sstoreRefund .glamsterdam o c new ∧
    sstoreState.eval env =
      (sstoreStateGas .glamsterdam o c new : Int) - sstoreStateRefill .glamsterdam o c new := by
  intro o c env
  have ho : env (.app .original (.operand 0)) = o.toNat := by
    simp [env, envOf, Term.value, Fn.value, addressOperand, hs, StateCosts.keyOf_toNat, o]
  have hc : env (.app .current (.operand 0)) = c.toNat := by
    simp [env, envOf, Term.value, Fn.value, addressOperand, hs, StateCosts.keyOf_toNat, c]
  have hn : env (.operand 1) = new.toNat := by
    simp [env, envOf, Term.value, addressOperand, hs]
  have hk : env (.app2 .coldSlot .this (.operand 0)) = bit (decide (word.toBeBytes ∉
      evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)) := by
    simp [env, envOf, Term.value, Fn.value, addressOperand, hs, StateCosts.keyOf_toNat,
      StateCosts.addressOf_this]
  generalize decide (word.toBeBytes ∉
      evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅) = cold at hk ⊢
  clear_value o c env
  have hi : Fork.istanbul ≤ Fork.glamsterdam := by decide
  have hg : Fork.glamsterdam ≤ Fork.glamsterdam := by decide
  have clear : (storageClearRefund .glamsterdam : Int) = 11616 := by decide
  simp only [sstoreExecution, Amsterdam.sstoreRefund, sstoreState, sstoreFill, Expr.eval, ho, hc, hn, hk,
    sstoreCost, EthLib.Execution.Evm.sstoreRefund, sstoreStateGas, sstoreStateRefill, sstoreCase, clear, ge_iff_le, hi, hg,
    true_and, ↓reduceIte, ne_eq, ofBool_ne, bit_eq, toNat_eq, Int.ofNat_zero, toNat_zero, not_not,
    GasCosts.STORAGE_WRITE, GasCosts.COLD_STORAGE_ACCESS, GasCosts.WARM_ACCESS,
    GasCosts.STORAGE_SET_STATE_GAS, GasCosts.STATE_BYTES_PER_STORAGE_SET, GasCosts.CPSB]
  refine ⟨?_, ?_, ?_⟩ <;> cases cold <;> by_cases h1 : o = 0 <;> by_cases h2 : c = 0 <;>
    by_cases h3 : new = 0 <;> by_cases h4 : o = c <;> by_cases h5 : c = new <;>
    by_cases h6 : o = new <;> simp_all

theorem sstoreFill_eval (hs : evm.stack.val = word :: new :: rest) :
    sstoreFill.eval (envOf (addressOperand .sstore) evm 0) = (sstoreStateGas .glamsterdam
      (evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes)
      (evm.state.getStorage evm.message.currentTarget word.toBeBytes) new : Int) := by
  have ho : envOf (addressOperand .sstore) evm 0 (.app .original (.operand 0)) =
      (evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes).toNat := by
    simp [envOf, Term.value, Fn.value, addressOperand, hs, StateCosts.keyOf_toNat]
  have hc : envOf (addressOperand .sstore) evm 0 (.app .current (.operand 0)) =
      (evm.state.getStorage evm.message.currentTarget word.toBeBytes).toNat := by
    simp [envOf, Term.value, Fn.value, addressOperand, hs, StateCosts.keyOf_toNat]
  have hn : envOf (addressOperand .sstore) evm 0 (.operand 1) = new.toNat := by
    simp [envOf, Term.value, addressOperand, hs]
  generalize evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes = o at ho ⊢
  generalize evm.state.getStorage evm.message.currentTarget word.toBeBytes = c at hc ⊢
  have hi : Fork.istanbul ≤ Fork.glamsterdam := by decide
  have hg : Fork.glamsterdam ≤ Fork.glamsterdam := by decide
  simp only [sstoreFill, Expr.eval, ho, hc, hn, sstoreStateGas, sstoreCase, ge_iff_le, hi, hg, true_and,
    ↓reduceIte, ne_eq, ofBool_ne, Int.ofNat_zero, toNat_zero, not_not,
    GasCosts.STORAGE_SET_STATE_GAS, GasCosts.STATE_BYTES_PER_STORAGE_SET, GasCosts.CPSB]
  by_cases h1 : o = 0 <;> by_cases h2 : c = 0 <;> by_cases h3 : new = 0 <;> by_cases h4 : o = c <;>
    by_cases h5 : c = new <;> by_cases h6 : o = new <;> simp_all
end

theorem sstore_takes : Takes .sstore sstoreStep
    { execution := sstoreExecution, refund := Amsterdam.sstoreRefund, state := sstoreState } := by
  have all : ∀ evm after : Frame, sstoreStep evm = .ok after →
      (after.error = none ∨ after.error = some .revert) →
      (heldOf after : Int) = heldOf evm -
        sstoreExecution.eval (envOf (addressOperand .sstore) evm 0) ∧
      refundOf after = refundOf evm +
        Amsterdam.sstoreRefund.eval (envOf (addressOperand .sstore) evm 0) ∧
      stateGasOf after = stateGasOf evm +
        sstoreState.eval (envOf (addressOperand .sstore) evm 0) := by
    intro evm after h hok
    unfold sstoreStep at h
    split at h
    · cases h
    obtain ⟨⟨word, e1⟩, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨s1, rfl, hs1⟩ := popped h1
    obtain ⟨⟨new, e2⟩, h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨s2, rfl, hs2⟩ := popped h2
    clear h1 h2
    dsimp only at hs2 h
    split at h
    · cases h
    obtain ⟨x, r, s⟩ := sstore_eval (evm := evm) (by rw [hs1, hs2])
    rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
    · obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
      obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
      split at h
      · cases h
      obtain ⟨state, -, h⟩ := bind_ok_iff.mp h
      cases h
      have key := coldSlot_eq { evm with stack := s2 } word.toBeBytes
      dsimp only at key
      rw [key] at h4
      obtain ⟨g4, rfl, held4, used4⟩ := chargeGas_ok h4
      obtain ⟨g5, rfl, held5, used5⟩ := chargeStateGas_ok h5
      rw [x, r, s]
      simp only [recordStorageRead, refillStateGas] at held4 used4 held5 used5
      rw [show GasMeter.refill (Meter := StateGasMeter) = StateGasMeter.refill from rfl,
        refill_held] at held4
      rw [show GasMeter.refill (Meter := StateGasMeter) = StateGasMeter.refill from rfl,
        refill_used] at used4
      refine ⟨?_, rfl, ?_⟩
      · show (g5.gasHeld : Int) = evm.gas.gasHeld - _
        omega
      · show g5.stateGasUsed = evm.gas.stateGasUsed + _
        omega
    · simp only [id, exceptionalHalt, reduceCtorEq, Option.some.injEq, false_or] at hok
      subst hok
      rcases bind_error he with he | ⟨_, -, he⟩
      · exact absurd (chargeGas_error he) (by decide)
      rcases bind_error he with he | ⟨_, -, he⟩
      · exact absurd (chargeStateGas_error he) (by decide)
      split at he
      · cases he
      rcases bind_error he with he | ⟨_, -, he⟩
      · exact absurd rfl (mapError_state he)
      · cases he
  exact ⟨fun evm after _ h hok => (all evm after h hok).1,
    fun evm after h hok => (all evm after h hok).2⟩

/-! ### Accesses to accounts -/

theorem coldAccount_eq (evm : Frame) (a : Address) :
    accessAddress evm a = (decide (a ∉ evm.substate.accessedAddresses),
      { evm with substate := { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert a } }) := by
  have h : Fork.glamsterdam ≥ .berlin := by decide
  simp [accessAddress, h]

theorem cold_env {evm : Frame} {addr : Nat → Bool} (ha : addr 0 = true) {w : U256} {rest : List U256}
    (hs : evm.stack.val = w :: rest) :
    envOf addr evm 0 (.app .cold (.operand 0)) =
      bit (decide (toAddressMasked w ∉ evm.substate.accessedAddresses)) := by
  simp only [envOf, Term.value, Fn.value, ha, hs, List.getD_cons_zero, ↓reduceIte,
    StateCosts.addressOf_mod, StateCosts.addressOf_toNat]

theorem accountAccess_eval {evm : Frame} {addr : Nat → Bool} (ha : addr 0 = true) {w : U256}
    {rest : List U256} (hs : evm.stack.val = w :: rest) :
    accountAccess.eval (envOf addr evm 0) = accountAccessCost .glamsterdam
      (decide (toAddressMasked w ∉ evm.substate.accessedAddresses)) := by
  simp only [accountAccess, Expr.eval, cold_env ha hs]
  cases decide (toAddressMasked w ∉ evm.substate.accessedAddresses) <;> decide

theorem codeAccess_eval {evm : Frame} {addr : Nat → Bool} (ha : addr 0 = true) {w : U256}
    {rest : List U256} (hs : evm.stack.val = w :: rest) :
    codeAccess.eval (envOf addr evm 0) = externalBaseCost .glamsterdam
      (decide (toAddressMasked w ∉ evm.substate.accessedAddresses)) := by
  simp only [codeAccess, Expr.eval, cold_env ha hs]
  cases decide (toAddressMasked w ∉ evm.substate.accessedAddresses) <;> decide

theorem pushed {evm after : Frame} {x : U256} (h : pushWord evm x = .ok after) :
    ∃ s, after = { evm with stack := s } := by
  obtain ⟨s, -, h⟩ := bind_ok_iff.mp h
  cases h; exact ⟨s, rfl⟩

theorem balance_run {evm after : Frame} (h : balanceStep evm = .ok after) :
    (heldOf after : Int) = heldOf evm - accountAccess.eval (envOf (addressOperand .balance) evm 0) ∧
      refundOf after = refundOf evm ∧ stateGasOf after = stateGasOf evm := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popped h1
  simp only [coldAccount_eq] at h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨g, rfl, held, used⟩ := chargeGas_ok h2
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨t, rfl⟩ := pushed h3
  cases h
  rw [accountAccess_eval rfl hs]
  exact ⟨held, rfl, used⟩

theorem extcodehash_run {evm after : Frame} (h : extcodehashStep evm = .ok after) :
    (heldOf after : Int) =
        heldOf evm - accountAccess.eval (envOf (addressOperand .extcodehash) evm 0) ∧
      refundOf after = refundOf evm ∧ stateGasOf after = stateGasOf evm := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popped h1
  simp only [coldAccount_eq] at h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨g, rfl, held, used⟩ := chargeGas_ok h2
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨t, rfl⟩ := pushed h3
  cases h
  rw [accountAccess_eval rfl hs]
  exact ⟨held, rfl, used⟩

theorem extcodesize_run {evm after : Frame} (h : extcodesizeStep evm = .ok after) :
    (heldOf after : Int) =
        heldOf evm - codeAccess.eval (envOf (addressOperand .extcodesize) evm 0) ∧
      refundOf after = refundOf evm ∧ stateGasOf after = stateGasOf evm := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popped h1
  simp only [coldAccount_eq] at h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨g, rfl, held, used⟩ := chargeGas_ok h2
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨t, rfl⟩ := pushed h3
  cases h
  rw [codeAccess_eval rfl hs]
  exact ⟨held, rfl, used⟩

theorem sload_eval {evm : Frame} {w : U256} {rest : List U256} (hs : evm.stack.val = w :: rest) :
    sloadExecution.eval (envOf (addressOperand .sload) evm 0) =
      sloadCost .glamsterdam (decide (w.toBeBytes ∉
        evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)) := by
  have hk : envOf (addressOperand .sload) evm 0 (.app2 .coldSlot .this (.operand 0)) =
      bit (decide (w.toBeBytes ∉
        evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)) := by
    simp [envOf, Term.value, Fn.value, addressOperand, hs, StateCosts.keyOf_toNat,
      StateCosts.addressOf_this]
  simp only [sloadExecution, StateCosts.slotAccess, Expr.eval, hk]
  cases decide (w.toBeBytes ∉
    evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅) <;> decide

theorem sload_run {evm after : Frame} (h : sloadStep evm = .ok after) :
    (heldOf after : Int) = heldOf evm - sloadExecution.eval (envOf (addressOperand .sload) evm 0) ∧
      refundOf after = refundOf evm ∧ stateGasOf after = stateGasOf evm := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popped h1
  have key := coldSlot_eq { evm with stack := s } w.toBeBytes
  dsimp only at key
  dsimp only at h
  rw [key] at h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨g, rfl, held, used⟩ := chargeGas_ok h2
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨t, rfl⟩ := pushed h3
  cases h
  rw [sload_eval hs]
  exact ⟨held, rfl, used⟩

theorem extcodecopy_eval {evm : Frame} {w start offset size : U256} {rest : List U256}
    (hm : evm.memory.size % 32 = 0) (hs : evm.stack.val = w :: start :: offset :: size :: rest) :
    extcodecopyExecution.eval (envOf (addressOperand .extcodecopy) evm 0) =
      ((externalBaseCost .glamsterdam
          (decide (toAddressMasked w ∉ evm.substate.accessedAddresses)) +
        OPCODE_COPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost : Nat) : Int) := by
  have hmem := StateCosts.mem_one (envOf (addressOperand .extcodecopy) evm 0) (.operand 1)
    (.operand 3) start size (by simp [envOf, Term.value, addressOperand, hs])
    (by simp [envOf, Term.value, addressOperand, hs]) hm
  have hsize : (Expr.term (.operand 3)).eval (envOf (addressOperand .extcodecopy) evm 0) =
      size.toNat := by simp [Expr.eval, envOf, Term.value, addressOperand, hs]
  show (codeAccess.eval _ + 3 * -(-(Expr.term (.operand 3)).eval _ / 32)) + Expr.eval _ _ = _
  rw [codeAccess_eval rfl hs, hsize, StateCosts.copy_eval, hmem]
  push_cast
  rfl

theorem extcodecopy_run {evm after : Frame} (hm : evm.memory.size % 32 = 0)
    (h : extcodecopyStep evm = .ok after) :
    (heldOf after : Int) =
        heldOf evm - extcodecopyExecution.eval (envOf (addressOperand .extcodecopy) evm 0) ∧
      refundOf after = refundOf evm ∧ stateGasOf after = stateGasOf evm := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s1, rfl, hs1⟩ := popped h1
  obtain ⟨⟨start, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨s2, rfl, hs2⟩ := popped h2
  obtain ⟨⟨offset, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨s3, rfl, hs3⟩ := popped h3
  obtain ⟨⟨size, e4⟩, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨s4, rfl, hs4⟩ := popped h4
  clear h1 h2 h3 h4
  dsimp only at hs2 hs3 hs4
  simp only [coldAccount_eq] at h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨e6, h6, h⟩ := bind_ok_iff.mp h5
  cases h
  obtain ⟨g, rfl, held, used⟩ := chargeGas_ok h6
  have hs : evm.stack.val = w :: start :: offset :: size :: s4.val := by rw [hs1, hs2, hs3, hs4]
  rw [extcodecopy_eval hm hs]
  exact ⟨held, rfl, used⟩

theorem extcodecopy_kept {evm after : Frame} (h : extcodecopyStep evm = .ok after) :
    stateGasOf after = stateGasOf evm := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, rfl, -⟩ := popped h1
  obtain ⟨⟨start, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, rfl, -⟩ := popped h2
  obtain ⟨⟨offset, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, rfl, -⟩ := popped h3
  obtain ⟨⟨size, e4⟩, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, rfl, -⟩ := popped h4
  simp only [coldAccount_eq] at h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨e6, h6, h⟩ := bind_ok_iff.mp h5
  cases h
  obtain ⟨g, rfl, -, used⟩ := chargeGas_ok h6
  exact used

/-! ### SELFDESTRUCT -/

theorem selfdestruct_eval {evm : Frame} {w : U256} {rest : List U256}
    (hs : evm.stack.val = w :: rest) :
    let creates := selfdestructCreatesAccount .glamsterdam evm.state evm.message.currentTarget
      (toAddressMasked w)
    let env := envOf (addressOperand .selfdestruct) evm 0
    selfdestructExecution.eval env = (selfdestructCost .glamsterdam
      (decide (toAddressMasked w ∉ evm.substate.accessedAddresses)) creates : Int) ∧
    selfdestructState.eval env = (selfdestructStateGas .glamsterdam creates : Int) := by
  intro creates env
  have hk : env (.app .cold (.operand 0)) = _ := cold_env (addr := addressOperand .selfdestruct) rfl hs
  have hd : env (.app .dead (.operand 0)) = bit (!evm.state.isAccountAlive (toAddressMasked w)) := by
    simp only [env, envOf, Term.value, Fn.value, addressOperand, hs, List.getD_cons_zero,
      beq_self_eq_true, ↓reduceIte, StateCosts.addressOf_mod, StateCosts.addressOf_toNat]
  have hb : env (.app .balance .this) =
      (evm.state.getAccount evm.message.currentTarget).balance.toNat := by
    simp only [env, envOf, Term.value, Fn.value, StateCosts.addressOf_this]
  have hc : creates = (!evm.state.isAccountAlive (toAddressMasked w) &&
      (evm.state.getAccount evm.message.currentTarget).balance != 0) := by
    have h : Fork.glamsterdam ≥ .spuriousDragon := by decide
    simp only [creates, selfdestructCreatesAccount, h, ↓reduceIte]
  have hadd : (addsBeneficiary.eval env = 0) = (creates = false) := by
    rw [hc]
    simp only [Expr.eval, hd, hb, ne_eq, ofBool_ne, bit_eq, Int.ofNat_zero, toNat_zero]
    cases evm.state.isAccountAlive (toAddressMasked w) <;>
      by_cases hz : (evm.state.getAccount evm.message.currentTarget).balance = 0 <;> simp [hz]
  clear_value creates
  have ite_eval : ∀ n : Nat, (Expr.ite (.num n) addsBeneficiary).eval env =
      if creates then (n : Int) else 0 := by
    intro n
    have := hadd
    simp only [Expr.eval.eq_def env (.ite _ _), ne_eq, this]
    cases creates <;> simp [Expr.eval]
  constructor
  · rw [selfdestructExecution, Expr.eval, ite_eval]
    simp only [Expr.eval, hk]
    cases decide (toAddressMasked w ∉ evm.substate.accessedAddresses) <;> cases creates <;> decide
  · rw [selfdestructState, ite_eval]
    cases creates <;> decide

theorem selfdestruct_takes : Takes .selfdestruct (selfdestructStep .glamsterdam)
    { execution := selfdestructExecution, state := selfdestructState } := by
  have all : ∀ evm after : Frame, selfdestructStep .glamsterdam evm = .ok after →
      (after.error = none ∨ after.error = some .revert) →
      (heldOf after : Int) = heldOf evm -
        selfdestructExecution.eval (envOf (addressOperand .selfdestruct) evm 0) ∧
      refundOf after = refundOf evm + 0 ∧
      stateGasOf after = stateGasOf evm +
        selfdestructState.eval (envOf (addressOperand .selfdestruct) evm 0) := by
    intro evm after h hok
    unfold selfdestructStep at h
    split at h
    · cases h
    obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨s, rfl, hs⟩ := popped h1
    clear h1
    simp only [coldAccount_eq] at h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨x, u⟩ := selfdestruct_eval hs
    rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
    · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
      obtain ⟨g2, rfl, held2, used2⟩ := chargeGas_ok h2
      obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
      obtain ⟨g3, rfl, held3, used3⟩ := chargeStateGas_ok h3
      unfold finishSelfdestruct at h
      split at h
      · cases h
      obtain ⟨st, -, h⟩ := bind_ok_iff.mp h
      cases h
      have none : (selfdestructRefund .glamsterdam) = 0 := by decide
      simp only [recordAccountRead, StateCosts.selfdestructCreatesAccount_record] at held2 used2 held3 used3
      rw [x, u]
      refine ⟨?_, ?_, ?_⟩
      · show (g3.gasHeld : Int) = evm.gas.gasHeld - _
        rw [held3, held2]
      · simp [refundOf, recordAccountRead, none]
      · show g3.stateGasUsed = evm.gas.stateGasUsed + _
        rw [used3, used2]
    · simp only [id, exceptionalHalt, reduceCtorEq, Option.some.injEq, false_or] at hok
      subst hok
      rcases bind_error he with he | ⟨_, -, he⟩
      · exact absurd (chargeGas_error he) (by decide)
      rcases bind_error he with he | ⟨_, -, he⟩
      · exact absurd (chargeStateGas_error he) (by decide)
      unfold finishSelfdestruct at he
      split at he
      · cases he
      rcases bind_error he with he | ⟨_, -, he⟩
      · exact absurd rfl (mapError_state he)
      · cases he
  exact ⟨fun evm after _ h hok => (all evm after h hok).1,
    fun evm after h hok => (all evm after h hok).2⟩

/-! ## Instructions that use no state gas

Only SSTORE, SELFDESTRUCT, the calls and the creations do. -/

section Kept

variable {fork : Fork}

/-- The frame `after` has used as much state gas as `evm`. -/
abbrev Kept (evm after : Evm fork StateGasMeter) : Prop := stateGasOf after = stateGasOf evm

theorem kept_popWord {evm after : Evm fork StateGasMeter} {x : U256}
    (h : popWord evm = .ok (x, after)) : Kept evm after := by
  simp only [Kept, stateGasOf, popWord_gas h]

theorem kept_pushWord {evm after : Evm fork StateGasMeter} {x : U256}
    (h : pushWord evm x = .ok after) : Kept evm after := by
  simp only [Kept, stateGasOf, pushWord_gas h]

theorem kept_chargeGas {evm after : Evm fork StateGasMeter} {n : Nat}
    (h : chargeGas evm n = .ok after) : Kept evm after :=
  ExactGasMeter.used (chargeGas_gas h)

theorem kept_chargeGasAndMemory {evm after : Evm fork StateGasMeter} {n : Nat} {ranges}
    (h : chargeGasAndMemory evm n ranges = .ok after) : Kept evm after := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  have := kept_chargeGas h1
  exact this

theorem kept_popTopics {evm after : Evm fork StateGasMeter} {n : Nat} {topics}
    (h : popTopics evm n = .ok (topics, after)) : Kept evm after := by
  simp only [Kept, stateGasOf, (popTopics_frame h).1]

/-- A run that keeps the state gas used. -/
abbrev Keeps (run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)) : Prop :=
  ∀ evm after, run evm = .ok after → Kept evm after

/-- Follows a run through its pops, charges and pushes, each of which keeps the state gas used. -/
local macro "keeps_gas" : tactic => `(tactic| (
  intro evm after h
  have k : Kept evm evm := rfl
  try dsimp only at h
  repeat' first
    | (cases h; have t := k; exact t)
    | (cases h; done)
    | (obtain ⟨⟨_, _⟩, h1, h2⟩ := bind_ok_iff.mp h
       first
         | replace k := (kept_popWord h1).trans k
         | replace k := (kept_popTopics h1).trans k
       clear h h1; have h := h2; clear h2; try dsimp only at h)
    | (obtain ⟨_, h1, h2⟩ := bind_ok_iff.mp h
       first
         | replace k := (kept_chargeGas h1).trans k
         | replace k := (kept_chargeGasAndMemory h1).trans k
         | replace k := (kept_pushWord h1).trans k
       clear h h1; have h := h2; clear h2; try dsimp only at h)
    | split at h))

theorem keeps_unaryOp {n f} : Keeps (unaryOp (fork := fork) n f) := by unfold unaryOp; keeps_gas
theorem keeps_binaryOp {n f} : Keeps (binaryOp (fork := fork) n f) := by unfold binaryOp; keeps_gas
theorem keeps_ternaryOp {n f} : Keeps (ternaryOp (fork := fork) n f) := by
  unfold ternaryOp; keeps_gas
theorem keeps_expStep : Keeps (expStep fork) := by unfold expStep; keeps_gas
theorem keeps_keccak256Step : Keeps (keccak256Step (fork := fork)) := by
  unfold keccak256Step; keeps_gas
theorem keeps_popStep : Keeps (popStep (fork := fork)) := by unfold popStep; keeps_gas
theorem keeps_pushN {n} : Keeps (pushN (fork := fork) n) := by unfold pushN; keeps_gas
theorem keeps_dupN {n} : Keeps (dupN (fork := fork) n) := by unfold dupN; keeps_gas
theorem keeps_swapN {n} : Keeps (swapN (fork := fork) n) := by unfold swapN; keeps_gas
theorem keeps_dupnStep : Keeps (dupnStep (fork := fork)) := by unfold dupnStep; keeps_gas
theorem keeps_swapnStep : Keeps (swapnStep (fork := fork)) := by unfold swapnStep; keeps_gas
theorem keeps_exchangeStep : Keeps (exchangeStep (fork := fork)) := by unfold exchangeStep; keeps_gas
theorem keeps_stopStep : Keeps (stopStep (fork := fork)) := by unfold stopStep; keeps_gas
theorem keeps_jumpStep : Keeps (jumpStep (fork := fork)) := by unfold jumpStep; keeps_gas
theorem keeps_jumpiStep : Keeps (jumpiStep (fork := fork)) := by unfold jumpiStep; keeps_gas
theorem keeps_jumpdestStep : Keeps (jumpdestStep (fork := fork)) := by unfold jumpdestStep; keeps_gas
theorem keeps_readFrame {n v} : Keeps (readFrame (fork := fork) n v) := by unfold readFrame; keeps_gas
theorem keeps_readNumber {n v} : Keeps (readNumber (fork := fork) n v) := by
  intro evm after h
  unfold readNumber at h
  split at h
  · exact keeps_readFrame _ _ h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h; cases h
theorem keeps_mloadStep : Keeps (mloadStep (fork := fork)) := by unfold mloadStep; keeps_gas
theorem keeps_mstoreStep : Keeps (mstoreStep (fork := fork)) := by unfold mstoreStep; keeps_gas
theorem keeps_mstore8Step : Keeps (mstore8Step (fork := fork)) := by unfold mstore8Step; keeps_gas
theorem keeps_mcopyStep : Keeps (mcopyStep (fork := fork)) := by unfold mcopyStep; keeps_gas
theorem keeps_calldataloadStep : Keeps (calldataloadStep (fork := fork)) := by
  unfold calldataloadStep; keeps_gas
theorem keeps_copyToMemory {n b} : Keeps (copyToMemory (fork := fork) n b) := by
  unfold copyToMemory; keeps_gas
theorem keeps_returndatacopyStep : Keeps (returndatacopyStep (fork := fork)) := by
  unfold returndatacopyStep; keeps_gas
theorem keeps_haltWithOutput : Keeps (haltWithOutput (fork := fork)) := by
  unfold haltWithOutput; keeps_gas
theorem keeps_revertStep : Keeps (revertStep (fork := fork)) := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact keeps_haltWithOutput evm e1 h1
theorem keeps_blockhashStep : Keeps (blockhashStep (fork := fork)) := by unfold blockhashStep; keeps_gas
theorem keeps_blobhashStep {h} : Keeps (blobhashStep (fork := fork) h) := by
  unfold blobhashStep; keeps_gas
theorem keeps_tloadStep : Keeps (tloadStep (fork := fork)) := by unfold tloadStep; keeps_gas
theorem keeps_tstoreStep : Keeps (tstoreStep (fork := fork)) := by unfold tstoreStep; keeps_gas
theorem keeps_logStep {n} : Keeps (logStep (fork := fork) n) := by unfold logStep; keeps_gas

end Kept

/-- An instruction of Glamsterdam other than SSTORE and SELFDESTRUCT uses no state gas. -/
theorem instruction_kept {op : Op} {run : Frame → Except EvmError Frame}
    (hs : op ≠ .sstore) (hd : op ≠ .selfdestruct) (hrun : instruction .glamsterdam op = some run) :
    Keeps run := by
  cases op <;> cases hrun
  case sstore => exact absurd rfl hs
  case selfdestruct => exact absurd rfl hd
  case balance => exact fun _ _ h => (balance_run h).2.2
  case extcodehash => exact fun _ _ h => (extcodehash_run h).2.2
  case extcodesize => exact fun _ _ h => (extcodesize_run h).2.2
  case extcodecopy => exact fun _ _ h => extcodecopy_kept h
  case sload => exact fun _ _ h => (sload_run h).2.2
  case selfbalance =>
    exact fun evm _ h => keeps_readFrame (recordAccountRead evm evm.message.currentTarget) _ h
  case calldatacopy => exact fun evm _ h => keeps_copyToMemory evm _ h
  case codecopy => exact fun evm _ h => keeps_copyToMemory evm _ h
  case blobhash => exact keeps_blobhashStep
  case «return» => exact keeps_haltWithOutput
  all_goals with_reducible first
    | exact keeps_binaryOp | exact keeps_readFrame | exact keeps_readNumber
    | exact keeps_unaryOp | exact keeps_ternaryOp
    | exact keeps_pushN | exact keeps_dupN | exact keeps_swapN | exact keeps_popStep
    | exact keeps_expStep | exact keeps_keccak256Step
    | exact keeps_dupnStep | exact keeps_swapnStep | exact keeps_exchangeStep
    | exact keeps_stopStep | exact keeps_jumpStep | exact keeps_jumpiStep | exact keeps_jumpdestStep
    | exact keeps_mloadStep | exact keeps_mstoreStep | exact keeps_mstore8Step
    | exact keeps_mcopyStep | exact keeps_calldataloadStep | exact keeps_returndatacopyStep
    | exact keeps_revertStep | exact keeps_blockhashStep
    | exact keeps_tloadStep | exact keeps_tstoreStep | exact keeps_logStep

/-! ## The opcodes that Glamsterdam adds -/

theorem dupnStep_takes : TakesExactly (dupnStep (fork := .glamsterdam) (Meter := StateGasMeter)) 3 := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
    · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
      cases h
      rw [show (advance e2 2).gas = e2.gas from rfl, pushWord_gas h2, chargeGas_held h1]; rfl
  · cases h

theorem swapnStep_takes : TakesExactly (swapnStep (fork := .glamsterdam) (Meter := StateGasMeter)) 3 := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · split at h
    · cases h; have t := chargeGas_held h1; exact t
    · cases h
  · cases h

theorem exchangeStep_takes :
    TakesExactly (exchangeStep (fork := .glamsterdam) (Meter := StateGasMeter)) 3 := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · split at h
    · cases h; have t := chargeGas_held h1; exact t
    · cases h
  · cases h

/-! ## The table -/

/-- Glamsterdam has every opcode. -/
theorem since_le (op : Op) : op.since ≤ .glamsterdam := by
  cases op <;> first | decide | (rename_i n; revert n; decide)

/-- EthLib's interpreter takes the three gases of each opcode of the table at Glamsterdam. -/
theorem executionCost_means {op : Op} {e : Expr} (h : executionCost op = some e) :
    Means .glamsterdam op e StateGasMeter ∧
      RefundsExactly .glamsterdam op (.own (refund op)) StateGasMeter ∧
      StateExactly .glamsterdam op (.own (stateGas op)) := by
  have since := since_le op
  by_cases hs : op = .sstore
  · subst hs; cases h
    exact means_of_takes since rfl sstore_takes
  by_cases hd : op = .selfdestruct
  · subst hd; cases h
    exact means_of_takes since rfl selfdestruct_takes
  have means : Means .glamsterdam op e StateGasMeter := by
    have table (h : ((fixedCost .glamsterdam op).orElse fun _ => memoryCost op) = some e) :
        Means .glamsterdam op e StateGasMeter := by
      cases hf : fixedCost .glamsterdam op with
      | some f =>
        rw [hf] at h
        cases h
        exact fixedCost_means since hf
      | none =>
        rw [hf] at h
        exact memoryCost_means since h
    cases op
    case sstore => exact absurd rfl hs
    case selfdestruct => exact absurd rfl hd
    case balance =>
      cases h; exact means_of_instruction since ⟨_, rfl, fun _ _ h => (balance_run h).1⟩
    case extcodehash =>
      cases h; exact means_of_instruction since ⟨_, rfl, fun _ _ h => (extcodehash_run h).1⟩
    case extcodesize =>
      cases h; exact means_of_instruction since ⟨_, rfl, fun _ _ h => (extcodesize_run h).1⟩
    case extcodecopy =>
      cases h; exact means_of_aligned since ⟨_, rfl, fun _ _ hm h => (extcodecopy_run hm h).1⟩
    case sload =>
      cases h; exact means_of_instruction since ⟨_, rfl, fun _ _ h => (sload_run h).1⟩
    case slotnum => cases h; exact means_of_instruction since ⟨_, rfl, readFrame_takes⟩
    case dupn => cases h; exact means_of_instruction since ⟨_, rfl, dupnStep_takes⟩
    case swapn => cases h; exact means_of_instruction since ⟨_, rfl, swapnStep_takes⟩
    case exchange => cases h; exact means_of_instruction since ⟨_, rfl, exchangeStep_takes⟩
    all_goals exact table h
  obtain ⟨run, hrun⟩ : ∃ run, instruction (Meter := StateGasMeter) .glamsterdam op = some run := by
    cases op <;> first | exact ⟨_, rfl⟩ | cases h
  have zero : refund op = .num 0 ∧ stateGas op = .num 0 := by
    cases op <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hs | exact absurd rfl hd
  rw [zero.1, zero.2]
  exact ⟨means,
    Refunds.refunds_of_run hrun fun evm after h _ =>
      (Refunds.instruction_refund hs hd hrun h).trans (Int.add_zero _).symm,
    state_of_run hrun fun evm after h _ =>
      (instruction_kept hs hd hrun evm after h).trans (Int.add_zero _).symm⟩

end EvmComputer.Gas.Amsterdam
