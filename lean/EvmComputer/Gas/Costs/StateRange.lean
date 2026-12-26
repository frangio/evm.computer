module

public import EvmComputer.Gas.Costs.State
public import EvmComputer.Gas.Range

/-!
# Least and greatest gas of the costs that read accounts and storage

Each opcode of `stateCost` takes its warm price at least, in a frame that has already accessed its
account or slot, and at most its cold price with every surcharge that can hold:

* BALANCE, EXTCODESIZE and EXTCODEHASH: a warm access, 100, to a cold one, 2600;
* SLOAD: 100 to 2100;
* SSTORE: a warm write that changes nothing, 100, to a cold write of a new value to an empty
  slot, 2100 + 20000;
* SELFDESTRUCT: 5000 with a warm beneficiary, to 5000 + 2600 + 25000 for a cold dead beneficiary
  of a contract that holds ether;
* EXTCODECOPY: 100 to copy nothing from a warm account, and more than 2^64 to copy 2^70 bytes.

The witness frames are frames of `frame` with a state and a substate of our own; the kernel runs
their steps, which `decide +kernel` checks, so their steps succeed and abort nothing.
-/

public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (Account TransactionState)

namespace StateRanges

open StateCosts

/-! ## Witness frames -/

/-- An account with nonce 1 and balance 1: it is alive, and a SELFDESTRUCT of it sends ether. -/
@[expose] def richAccount : Account := { nonce := 1, balance := 1, codeHash := default }

/-- `baseState` with `richAccount` at the address 0, the running contract of `frame`: SSTORE needs
an account to write, and SELFDESTRUCT a balance to send. -/
@[expose] def richState : TransactionState :=
  { baseState with
    accountWrites :=
      (∅ : Std.ExtTreeMap Address (Option Account)).insert default (some richAccount) }

/-- `baseSubstate` that has accessed the address 0, and the slot 0 of the address 0. -/
@[expose] def warmSubstate : Substate :=
  { baseSubstate with
    accessedAddresses := (∅ : Std.ExtTreeSet Address).insert default
    accessedStorageKeys := (∅ : Std.ExtTreeMap Address (Std.ExtTreeSet EthLib.Base.Bytes32)).insert
      default ((∅ : Std.ExtTreeSet EthLib.Base.Bytes32).insert (U256.toBeBytes 0)) }

/-- The frame of `frame` with a state and a substate of our own. -/
def stateFrame (op : Op) (stack : List U256) (gas : Nat) (state : TransactionState)
    (substate : Substate) : Evm gasFork Nat :=
  { frame op.toByte stack gas with state, substate }

/-- A frame of `stateFrame` whose step runs to the end charges something, when its gas covers the
cost and its condition does not hold. Each hypothesis is a closed fact that the kernel checks. -/
theorem charges_stateFrame {op : Op} {need cond : Expr}
    {run : Evm gasFork Nat → Except EvmError (Evm gasFork Nat)}
    (hhalt : stateHalt gasFork op = some (need, cond))
    (hrun : instruction (Meter := Nat) gasFork op = some run)
    {stack : List U256} {gas : Nat} {state : TransactionState} {substate : Substate}
    (hop : Op.ofByte gasFork op.toByte = some op) {k l : Nat}
    (hw : op.stackWords (immediateByte ⟨#[op.toByte]⟩ 0) = some (k, l))
    (hlen : stack.length ≤ 1024) (hk : k ≤ stack.length) (hl : stack.length - k + l ≤ 1024)
    (hok : (run (stateFrame op stack gas state substate)).toBool = true)
    (hneed : need.eval (envOf (addressOperand op) (stateFrame op stack gas state substate) 0) ≤
      gas)
    (hcond : cond.eval (envOf (addressOperand op) (stateFrame op stack gas state substate) 0) =
      0) :
    ∃ c, Charges gasFork op (stateFrame op stack gas state substate) c := by
  have hs : (stateFrame op stack gas state substate).stack.val = stack :=
    List.take_of_length_le hlen
  refine charges_of_haltsIff_instruction hrun (stateHalt_iff (since_of_ofByte hop) hhalt) Nat.zero_lt_one hop rfl rfl
    ⟨k, l, hw, by rw [hs]; exact hk, by rw [hs]; exact hl⟩ ?_ hneed hcond
  intro e he
  rw [he] at hok
  cases hok

private theorem from_berlin : .berlin ≤ gasFork := by decide

/-! ## Bounds on the formulas -/

theorem accountAccess_bounds (env : Env) :
    100 ≤ accountAccess.eval env ∧ accountAccess.eval env ≤ 2600 := by
  simp only [accountAccess, Expr.eval]
  split_ifs <;> omega

theorem slotAccess_bounds (env : Env) :
    100 ≤ slotAccess.eval env ∧ slotAccess.eval env ≤ 2100 := by
  simp only [slotAccess, Expr.eval]
  split_ifs <;> omega

theorem sstoreExpr_bounds (env : Env) :
    100 ≤ (sstoreExpr gasFork).eval env ∧ (sstoreExpr gasFork).eval env ≤ 22100 := by
  simp only [sstoreExpr, from_berlin, ↓reduceIte, Expr.eval, ofBool]
  -- The set surcharge needs `original(key) = 0`, the reset surcharge `original(key) ≠ 0`.
  by_cases h0 : env (.app .original (.operand 0)) = 0 <;> simp [h0] <;> split_ifs <;> omega

theorem selfdestructExpr_bounds (env : Env) :
    5000 ≤ (selfdestructExpr gasFork).eval env ∧ (selfdestructExpr gasFork).eval env ≤ 32600 := by
  simp only [selfdestructExpr, from_berlin, show .spuriousDragon ≤ gasFork by decide, ↓reduceIte,
    Expr.eval]
  split_ifs <;> omega

theorem extcodecopyExpr_lower (evm : Evm gasFork Nat) (c : Int)
    (h : Charges gasFork .extcodecopy evm c) :
    100 ≤ (extcodecopyExpr gasFork).eval (envOf (addressOperand .extcodecopy) evm 0) := by
  obtain ⟨-, -, hm, -⟩ := h
  have h3 : (0 : Int) ≤ 3 * -(-((evm.stack.val.getD 3 0).toNat : Int) / 32) := by omega
  have hmem : (0 : Int) ≤
      (Expr.mem [(.term (.operand 1), .term (.operand 3))]).eval
        (envOf (addressOperand .extcodecopy) evm 0) := by
    rw [mem_one _ _ _ (evm.stack.val.getD 1 0) (evm.stack.val.getD 3 0)
      (by simp [envOf, Term.value, addressOperand])
      (by simp [envOf, Term.value, addressOperand]) hm]
    omega
  have hacc := (accountAccess_bounds (envOf (addressOperand .extcodecopy) evm 0)).1
  have : (extcodecopyExpr gasFork).eval (envOf (addressOperand .extcodecopy) evm 0) =
      accountAccess.eval (envOf (addressOperand .extcodecopy) evm 0) +
        3 * -(-((evm.stack.val.getD 3 0).toNat : Int) / 32) +
        (Expr.mem [(.term (.operand 1), .term (.operand 3))]).eval
          (envOf (addressOperand .extcodecopy) evm 0) := by
    simp only [extcodecopyExpr, Expr.eval, envOf, Term.value, addressOperand]
    rfl
  omega

/-- A step of an opcode of `stateCost` charges its formula. -/
theorem charges_eq_state {op : Op} {e : Expr}
    {run : Evm gasFork Nat → Except EvmError (Evm gasFork Nat)}
    (hcost : stateCost gasFork op = some e) (hrun : instruction (Meter := Nat) gasFork op = some run)
    {evm : Evm gasFork Nat} {c : Int} (h : Charges gasFork op evm c) :
    c = e.eval (envOf (addressOperand op) evm 0) :=
  charges_eq_of_instruction hrun
    (stateCost_means (since_of_ofByte (h.choose_spec.1)) hcost) h

private theorem baseState_code (a : Address) : baseState.getAccountCode a = .ok .empty := by
  have : baseState.getAccountOptional a = none := by
    simp [baseState, EthLib.Execution.State.TransactionState.ofBlock,
      EthLib.Execution.State.TransactionState.getAccountOptional,
      EthLib.Execution.State.State.getAccountOptional]
  simp [EthLib.Execution.State.TransactionState.getAccountCode,
    EthLib.Execution.State.TransactionState.getCode,
    EthLib.Execution.State.TransactionState.getAccount, this, EthLib.Execution.State.EMPTY_ACCOUNT]

private theorem toBool_of_ok {ε α : Type} {x : Except ε α} (h : ∃ a, x = .ok a) :
    x.toBool = true := by
  obtain ⟨a, rfl⟩ := h; rfl

private theorem getAccountCode_recordAccountRead (e : Evm .fusaka Nat) (a b : Address) :
    (recordAccountRead e a).state.getAccountCode b = e.state.getAccountCode b := rfl

private theorem balanceStep_ok {evm : Evm .fusaka Nat} (ht : 1 ≤ evm.stack.val.length)
    (hneed : accountAccess.eval (envOf (addressOperand .balance) evm 0) ≤ evm.gas) :
    ∃ a, balanceStep evm = .ok a := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  rw [show accountAccess = accountPrice .fusaka (balanceCost .fusaka) from rfl,
    accountPrice_eval rfl balanceCost_berlin hs] at hneed
  unfold balanceStep
  rw [h1]
  simp only [ok_bind, accessAddress_eq]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind]
  rw [pushWord_ok (pop_lt hs)]
  exact ⟨_, rfl⟩

private theorem extcodesizeStep_ok {evm : Evm .fusaka Nat} (ht : 1 ≤ evm.stack.val.length)
    (hst : evm.state = baseState)
    (hneed : accountAccess.eval (envOf (addressOperand .extcodesize) evm 0) ≤ evm.gas) :
    ∃ a, extcodesizeStep evm = .ok a := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  rw [show accountAccess = accountPrice .fusaka (externalBaseCost .fusaka) from rfl,
    accountPrice_eval rfl externalBaseCost_berlin hs] at hneed
  unfold extcodesizeStep
  rw [h1]
  simp only [ok_bind, accessAddress_eq]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind]
  rw [getAccountCode_recordAccountRead]
  simp only [hst, baseState_code, Except.mapError, ok_bind]
  rw [pushWord_ok (pop_lt hs)]
  exact ⟨_, rfl⟩

private theorem extcodehashStep_ok {evm : Evm .fusaka Nat} (ht : 1 ≤ evm.stack.val.length)
    (hneed : accountAccess.eval (envOf (addressOperand .extcodehash) evm 0) ≤ evm.gas) :
    ∃ a, extcodehashStep evm = .ok a := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  rw [show accountAccess = accountPrice .fusaka (extcodehashCost .fusaka) from rfl,
    accountPrice_eval rfl extcodehashCost_berlin hs] at hneed
  unfold extcodehashStep
  rw [h1]
  simp only [ok_bind, accessAddress_eq]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind]
  rw [pushWord_ok (pop_lt hs)]
  exact ⟨_, rfl⟩

private theorem sloadStep_ok {evm : Evm .fusaka Nat} (ht : 1 ≤ evm.stack.val.length)
    (hneed : slotAccess.eval (envOf (addressOperand .sload) evm 0) ≤ evm.gas) :
    ∃ a, sloadStep evm = .ok a := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  rw [show slotAccess = slotPrice .fusaka from rfl, slotPrice_eval hs] at hneed
  unfold sloadStep
  rw [h1]
  simp only [ok_bind, accessStorageKey_eq]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind]
  rw [pushWord_ok (pop_lt hs)]
  exact ⟨_, rfl⟩

private theorem extcodecopyStep_ok {evm : Evm .fusaka Nat} (ht : 4 ≤ evm.stack.val.length)
    (hm : evm.memory.size % 32 = 0) (hst : evm.state = baseState)
    (hneed : (extcodecopyExpr gasFork).eval (envOf (addressOperand .extcodecopy) evm 0) ≤ evm.gas) :
    ∃ a, extcodecopyStep evm = .ok a := by
  obtain ⟨w, s1, hs1, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  obtain ⟨start, s2, hs2, h2⟩ := popWord_of_pos (evm := { evm with stack := s1 })
    (by simp only [hs1, List.length_cons] at ht ⊢; omega)
  dsimp only at hs2
  obtain ⟨offset, s3, hs3, h3⟩ := popWord_of_pos (evm := { evm with stack := s2 })
    (by simp only [hs1, hs2, List.length_cons] at ht ⊢; omega)
  dsimp only at hs3
  obtain ⟨size, s4, hs4, h4⟩ := popWord_of_pos (evm := { evm with stack := s3 })
    (by simp only [hs1, hs2, hs3, List.length_cons] at ht ⊢; omega)
  dsimp only at hs4 h2 h3 h4
  rw [show extcodecopyExpr gasFork = extcodecopyExpr .fusaka from rfl,
    extcodecopy_eval hm (by rw [hs1, hs2, hs3, hs4])] at hneed
  unfold extcodecopyStep
  rw [h1]; simp only [ok_bind]
  rw [h2]; simp only [ok_bind]
  rw [h3]; simp only [ok_bind]
  rw [h4]; simp only [ok_bind, accessAddress_eq, chargeGasAndMemory]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind, pure, Except.pure]
  rw [getAccountCode_recordAccountRead]
  simp only [hst, baseState_code, Except.mapError, ok_bind]
  exact ⟨_, rfl⟩

private theorem toAddressMasked_zero : EthLib.Base.toAddressMasked 0 = (default : Address) := rfl

private theorem accountAccess_warm {op : Op} (ha : addressOperand op 0 = true) (gas : Nat) :
    accountAccess.eval (envOf (addressOperand op)
      (stateFrame op [0] gas baseState warmSubstate) 0) = 100 := by
  refine (accountPrice_eval (fork := gasFork) (price := balanceCost gasFork) (evm := stateFrame op [0] gas baseState warmSubstate) ha balanceCost_berlin
    (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, warmSubstate, toAddressMasked_zero, Std.ExtTreeSet.mem_insert_self,
    not_true_eq_false, and_false, decide_false]
  rfl

private theorem accountAccess_cold {op : Op} (ha : addressOperand op 0 = true) (gas : Nat) :
    accountAccess.eval (envOf (addressOperand op)
      (stateFrame op [0] gas baseState baseSubstate) 0) = 2600 := by
  refine (accountPrice_eval (fork := gasFork) (price := balanceCost gasFork) (evm := stateFrame op [0] gas baseState baseSubstate) ha balanceCost_berlin
    (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, baseSubstate, Std.ExtTreeSet.not_mem_empty, not_false_eq_true, and_true, from_berlin, decide_true]
  rfl

private theorem slotAccess_warm (gas : Nat) :
    slotAccess.eval (envOf (addressOperand .sload)
      (stateFrame .sload [0] gas baseState warmSubstate) 0) = 100 := by
  refine (slotPrice_eval (fork := gasFork) (evm := stateFrame .sload [0] gas baseState warmSubstate)
    (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, frame, baseMessage, warmSubstate,
    Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_insert_self,
    Option.getD_some, Std.ExtTreeSet.mem_insert_self, not_true_eq_false, and_false, decide_false]
  rfl

private theorem slotAccess_cold (gas : Nat) :
    slotAccess.eval (envOf (addressOperand .sload)
      (stateFrame .sload [0] gas baseState baseSubstate) 0) = 2100 := by
  refine (slotPrice_eval (fork := gasFork) (evm := stateFrame .sload [0] gas baseState baseSubstate)
    (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, frame, baseMessage, baseSubstate,
    Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_empty,
    Option.getD_none, Std.ExtTreeSet.not_mem_empty, not_false_eq_true, and_true, from_berlin, decide_true]
  rfl

private theorem extcodecopy_warm :
    (extcodecopyExpr gasFork).eval (envOf (addressOperand .extcodecopy)
      (stateFrame .extcodecopy [0, 0, 0, 0] 100 baseState warmSubstate) 0) = 100 := by
  refine (extcodecopy_eval (fork := gasFork) (evm := stateFrame .extcodecopy [0, 0, 0, 0] 100 baseState warmSubstate)
    rfl (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, frame, warmSubstate, toAddressMasked_zero, Std.ExtTreeSet.mem_insert_self,
    not_true_eq_false, and_false, decide_false]
  rfl

private theorem extcodecopy_cold_eval :
    (extcodecopyExpr gasFork).eval (envOf (addressOperand .extcodecopy)
      (stateFrame .extcodecopy [0, 0, 0, 2 ^ 70] (2 ^ 200) baseState baseSubstate) 0) =
    (accountAccessCost .fusaka true +
      GasCosts.OPCODE_COPY_PER_WORD * wordCount (2 ^ 70 : U256).toNat +
      (extendMemory 0 [(0, 2 ^ 70)]).cost : Nat) := by
  refine (extcodecopy_eval (fork := gasFork) (evm := stateFrame .extcodecopy [0, 0, 0, 2 ^ 70] (2 ^ 200) baseState baseSubstate)
    rfl (List.take_of_length_le (by decide))).trans ?_
  rw [externalBaseCost_berlin from_berlin]
  simp only [coldAccount, stateFrame, frame, baseSubstate, Std.ExtTreeSet.not_mem_empty,
    not_false_eq_true, and_true, from_berlin, decide_true, show ByteArray.empty.size = 0 from rfl,
    gasFork, show Fork.berlin ≤ Fork.fusaka by decide]

private theorem extcodecopy_cold_ge :
    2 ^ 64 ≤ (accountAccessCost .fusaka true +
      GasCosts.OPCODE_COPY_PER_WORD * wordCount (2 ^ 70 : U256).toNat +
      (extendMemory 0 [(0, 2 ^ 70)]).cost : Nat) := by decide +kernel

private theorem extcodecopy_cold_le :
    (accountAccessCost .fusaka true +
      GasCosts.OPCODE_COPY_PER_WORD * wordCount (2 ^ 70 : U256).toNat +
      (extendMemory 0 [(0, 2 ^ 70)]).cost : Nat) ≤ 2 ^ 200 := by decide +kernel

private theorem richState_getStorageOriginal (k : EthLib.Base.Bytes32) :
    richState.getStorageOriginal default k = 0 := by
  simp [richState, baseState, EthLib.Execution.State.TransactionState.getStorageOriginal,
    EthLib.Execution.State.TransactionState.ofBlock,
    EthLib.Execution.State.State.getStorage, EthLib.Execution.State.StorageMap.slot]

private theorem richState_getStorage (k : EthLib.Base.Bytes32) :
    richState.getStorage default k = 0 := by
  simp [richState, baseState, EthLib.Execution.State.TransactionState.getStorage,
    EthLib.Execution.State.TransactionState.ofBlock,
    EthLib.Execution.State.State.getStorage, EthLib.Execution.State.StorageMap.slot]

private theorem sstore_warm :
    (sstoreExpr gasFork).eval (envOf (addressOperand .sstore)
      (stateFrame .sstore [0, 0] 2301 richState warmSubstate) 0) = 100 := by
  refine (sstore_eval (fork := gasFork) (evm := stateFrame .sstore [0, 0] 2301 richState warmSubstate)
    (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, frame, baseMessage, warmSubstate, richState_getStorageOriginal,
    richState_getStorage, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_insert_self,
    Option.getD_some, Std.ExtTreeSet.mem_insert_self, not_true_eq_false, and_false, decide_false]
  rfl

private theorem sstore_cold :
    (sstoreExpr gasFork).eval (envOf (addressOperand .sstore)
      (stateFrame .sstore [0, 1] 22100 richState baseSubstate) 0) = 22100 := by
  refine (sstore_eval (fork := gasFork) (evm := stateFrame .sstore [0, 1] 22100 richState baseSubstate)
    (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, frame, baseMessage, baseSubstate, richState_getStorageOriginal,
    richState_getStorage, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_empty,
    Option.getD_none, Std.ExtTreeSet.not_mem_empty, not_false_eq_true, and_true, from_berlin, decide_true]
  rfl

private theorem richState_getAccount_default :
    richState.getAccount default = richAccount := by
  simp [richState, EthLib.Execution.State.TransactionState.getAccount,
    EthLib.Execution.State.TransactionState.getAccountOptional]

private theorem richState_isAccountAlive_default :
    richState.isAccountAlive default = true := by
  simp [EthLib.Execution.State.TransactionState.isAccountAlive,
    EthLib.Execution.State.TransactionState.getAccountOptional, richState, richAccount,
    EthLib.Execution.State.EMPTY_ACCOUNT]

private theorem richState_isAccountAlive_one :
    richState.isAccountAlive (EthLib.Base.toAddressMasked 1) = false := by
  have hne : (default : Address) ≠ EthLib.Base.toAddressMasked 1#256 := by decide
  simp [EthLib.Execution.State.TransactionState.isAccountAlive,
    EthLib.Execution.State.TransactionState.getAccountOptional, richState, baseState,
    EthLib.Execution.State.TransactionState.ofBlock,
    EthLib.Execution.State.State.getAccountOptional, hne]

private theorem selfdestruct_warm :
    (selfdestructExpr gasFork).eval (envOf (addressOperand .selfdestruct)
      (stateFrame .selfdestruct [0] 5000 richState warmSubstate) 0) = 5000 := by
  refine (selfdestruct_eval (fork := gasFork) (evm := stateFrame .selfdestruct [0] 5000 richState warmSubstate)
    (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, frame, baseMessage, warmSubstate, toAddressMasked_zero,
    Std.ExtTreeSet.mem_insert_self, not_true_eq_false, and_false, decide_false,
    selfdestructCreatesAccount, richState_getAccount_default, richState_isAccountAlive_default]
  rfl

private theorem selfdestruct_cold :
    (selfdestructExpr gasFork).eval (envOf (addressOperand .selfdestruct)
      (stateFrame .selfdestruct [1] 32600 richState baseSubstate) 0) = 32600 := by
  refine (selfdestruct_eval (fork := gasFork) (evm := stateFrame .selfdestruct [1] 32600 richState baseSubstate)
    (List.take_of_length_le (by decide))).trans ?_
  simp only [stateFrame, frame, baseMessage, baseSubstate,
    Std.ExtTreeSet.not_mem_empty, not_false_eq_true, and_true, from_berlin, decide_true,
    selfdestructCreatesAccount, richState_getAccount_default, richState_isAccountAlive_one]
  rfl

end StateRanges

/-! ## The ranges -/

open StateRanges StateCosts

/-- Each range of `stateRange` is the least and greatest gas that EthLib's interpreter takes at
`gasFork`, not counting child gas. -/
theorem stateRange_gasRange {op : Op} {lo : Nat} {hi : Option Nat}
    (h : stateRange op = some (lo, hi)) : GasRange gasFork op lo hi := by
  cases op <;> simp only [stateRange, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  case balance =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc)
      (fun _ _ _ => (accountAccess_bounds _).1) ?_ ⟨fun _ _ _ => (accountAccess_bounds _).2, ?_⟩
    · have hv := accountAccess_warm (op := .balance) rfl 100
      exact ⟨stateFrame .balance [0] 100 baseState warmSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (balanceStep_ok (by decide) hv.le)) hv.le rfl, hv⟩
    · have hv := accountAccess_cold (op := .balance) rfl 2600
      exact ⟨stateFrame .balance [0] 2600 baseState baseSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (balanceStep_ok (by decide) hv.le)) hv.le rfl, hv⟩
  case extcodesize =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc)
      (fun _ _ _ => (accountAccess_bounds _).1) ?_ ⟨fun _ _ _ => (accountAccess_bounds _).2, ?_⟩
    · have hv := accountAccess_warm (op := .extcodesize) rfl 100
      exact ⟨stateFrame .extcodesize [0] 100 baseState warmSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (extcodesizeStep_ok (by decide) rfl hv.le)) hv.le rfl, hv⟩
    · have hv := accountAccess_cold (op := .extcodesize) rfl 2600
      exact ⟨stateFrame .extcodesize [0] 2600 baseState baseSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (extcodesizeStep_ok (by decide) rfl hv.le)) hv.le rfl, hv⟩
  case extcodehash =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc)
      (fun _ _ _ => (accountAccess_bounds _).1) ?_ ⟨fun _ _ _ => (accountAccess_bounds _).2, ?_⟩
    · have hv := accountAccess_warm (op := .extcodehash) rfl 100
      exact ⟨stateFrame .extcodehash [0] 100 baseState warmSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (extcodehashStep_ok (by decide) hv.le)) hv.le rfl, hv⟩
    · have hv := accountAccess_cold (op := .extcodehash) rfl 2600
      exact ⟨stateFrame .extcodehash [0] 2600 baseState baseSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (extcodehashStep_ok (by decide) hv.le)) hv.le rfl, hv⟩
  case sload =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc)
      (fun _ _ _ => (slotAccess_bounds _).1) ?_ ⟨fun _ _ _ => (slotAccess_bounds _).2, ?_⟩
    · have hv := slotAccess_warm 100
      exact ⟨stateFrame .sload [0] 100 baseState warmSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (sloadStep_ok (by decide) hv.le)) hv.le rfl, hv⟩
    · have hv := slotAccess_cold 2100
      exact ⟨stateFrame .sload [0] 2100 baseState baseSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (sloadStep_ok (by decide) hv.le)) hv.le rfl, hv⟩
  case sstore =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc)
      (fun _ _ _ => (sstoreExpr_bounds _).1) ?_ ⟨fun _ _ _ => (sstoreExpr_bounds _).2, ?_⟩
    · have hv := sstore_warm
      exact ⟨stateFrame .sstore [0, 0] 2301 richState warmSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (by decide +kernel) (by rw [hv]; decide)
          (sstoreCond_eval _ |>.mpr ⟨fun _ => show 2300 < 2301 by omega, rfl⟩), hv⟩
    · have hv := sstore_cold
      exact ⟨stateFrame .sstore [0, 1] 22100 richState baseSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (by decide +kernel) hv.le
          (sstoreCond_eval _ |>.mpr ⟨fun _ => show 2300 < 22100 by omega, rfl⟩), hv⟩
  case selfdestruct =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc)
      (fun _ _ _ => (selfdestructExpr_bounds _).1) ?_ ⟨fun _ _ _ => (selfdestructExpr_bounds _).2, ?_⟩
    · have hv := selfdestruct_warm
      exact ⟨stateFrame .selfdestruct [0] 5000 richState warmSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (by decide +kernel) hv.le rfl, hv⟩
    · have hv := selfdestruct_cold
      exact ⟨stateFrame .selfdestruct [1] 32600 richState baseSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (by decide +kernel) hv.le rfl, hv⟩
  case extcodecopy =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc) extcodecopyExpr_lower ?_ ?_
    · have hv := extcodecopy_warm
      exact ⟨stateFrame .extcodecopy [0, 0, 0, 0] 100 baseState warmSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (extcodecopyStep_ok (by decide) rfl rfl hv.le)) hv.le rfl, hv⟩
    · have hv := extcodecopy_cold_eval
      have hle : (extcodecopyExpr gasFork).eval (envOf (addressOperand .extcodecopy)
          (stateFrame .extcodecopy [0, 0, 0, 2 ^ 70] (2 ^ 200) baseState baseSubstate) 0) ≤
          (2 ^ 200 : Nat) := by rw [hv]; exact_mod_cast extcodecopy_cold_le
      exact ⟨stateFrame .extcodecopy [0, 0, 0, 2 ^ 70] (2 ^ 200) baseState baseSubstate,
        charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
          (toBool_of_ok (extcodecopyStep_ok (by decide) rfl rfl hle)) hle rfl,
        by rw [hv]; exact_mod_cast extcodecopy_cold_ge⟩

end EvmComputer.Gas
