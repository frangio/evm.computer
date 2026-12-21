import EvmComputer.Gas.Costs.State
import EvmComputer.Gas.Range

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

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (Account TransactionState)

namespace StateRanges

open StateCosts

/-! ## Witness frames -/

/-- An account with nonce 1 and balance 1: it is alive, and a SELFDESTRUCT of it sends ether. -/
def richAccount : Account := { nonce := 1, balance := 1, codeHash := default }

/-- `baseState` with `richAccount` at the address 0, the running contract of `frame`: SSTORE needs
an account to write, and SELFDESTRUCT a balance to send. -/
def richState : TransactionState :=
  { baseState with
    accountWrites :=
      (∅ : Std.ExtTreeMap Address (Option Account)).insert default (some richAccount) }

/-- `baseSubstate` that has accessed the address 0, and the slot 0 of the address 0. -/
def warmSubstate : Substate :=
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
    (hhalt : stateHalt op = some (need, cond))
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
  refine charges_of_haltsIff_instruction hrun (stateHalt_iff hhalt) Nat.zero_lt_one hop rfl rfl
    ⟨k, l, hw, by rw [hs]; exact hk, by rw [hs]; exact hl⟩ ?_ hneed hcond
  intro e he
  rw [he] at hok
  cases hok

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
    100 ≤ sstoreExpr.eval env ∧ sstoreExpr.eval env ≤ 22100 := by
  simp only [sstoreExpr, Expr.eval, ofBool]
  -- The set surcharge needs `original(key) = 0`, the reset surcharge `original(key) ≠ 0`.
  by_cases h0 : env (.app .original (.operand 0)) = 0 <;> simp [h0] <;> split_ifs <;> omega

theorem selfdestructExpr_bounds (env : Env) :
    5000 ≤ selfdestructExpr.eval env ∧ selfdestructExpr.eval env ≤ 32600 := by
  simp only [selfdestructExpr, Expr.eval]
  split_ifs <;> omega

theorem extcodecopyExpr_lower (evm : Evm gasFork Nat) (c : Int)
    (h : Charges gasFork .extcodecopy evm c) :
    100 ≤ extcodecopyExpr.eval (envOf (addressOperand .extcodecopy) evm 0) := by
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
  have : extcodecopyExpr.eval (envOf (addressOperand .extcodecopy) evm 0) =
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
    (hcost : stateCost op = some e) (hrun : instruction (Meter := Nat) gasFork op = some run)
    {evm : Evm gasFork Nat} {c : Int} (h : Charges gasFork op evm c) :
    c = e.eval (envOf (addressOperand op) evm 0) :=
  charges_eq_of_instruction hrun (stateCost_means hcost) h

/-- A frame of `stateFrame` that charges, with a closed fact about its formula: the kernel runs
its step and evaluates the formula. -/
macro "state_witness" stack:term:max gas:term:max state:term:max substate:term:max : term =>
  `(⟨stateFrame _ $stack $gas $state $substate,
      charges_stateFrame rfl rfl (by decide) rfl (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel),
      by decide +kernel⟩)

end StateRanges

/-! ## The ranges -/

open StateRanges

/-- The least and greatest gas at `gasFork` of each opcode of `stateCost`, and none for the other
opcodes. EXTCODECOPY grows with the size it copies, so it has no useful greatest gas. -/
def stateRange : Op → Option (Nat × Option Nat)
  | .balance | .extcodesize | .extcodehash => some (100, some 2600)
  | .extcodecopy => some (100, none)
  | .sload => some (100, some 2100)
  | .sstore => some (100, some 22100)
  | .selfdestruct => some (5000, some 32600)
  | _ => none

/-- Each range of `stateRange` is the least and greatest gas that EthLib's interpreter takes at
`gasFork`, not counting child gas. -/
theorem stateRange_gasRange {op : Op} {lo : Nat} {hi : Option Nat}
    (h : stateRange op = some (lo, hi)) : GasRange gasFork op lo hi := by
  cases op <;> simp only [stateRange, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  case balance | extcodesize | extcodehash =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc) ?_ ?_ ?_
    · exact fun _ _ _ => (accountAccess_bounds _).1
    · exact state_witness [0] 100 baseState warmSubstate
    · exact ⟨fun _ _ _ => (accountAccess_bounds _).2, state_witness [0] 2600 baseState baseSubstate⟩
  case sload =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc) ?_ ?_ ?_
    · exact fun _ _ _ => (slotAccess_bounds _).1
    · exact state_witness [0] 100 baseState warmSubstate
    · exact ⟨fun _ _ _ => (slotAccess_bounds _).2, state_witness [0] 2100 baseState baseSubstate⟩
  case sstore =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc) ?_ ?_ ?_
    · exact fun _ _ _ => (sstoreExpr_bounds _).1
    · exact state_witness [0, 0] 2301 richState warmSubstate
    · exact ⟨fun _ _ _ => (sstoreExpr_bounds _).2,
        state_witness [0, 1] 22100 richState baseSubstate⟩
  case selfdestruct =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc) ?_ ?_ ?_
    · exact fun _ _ _ => (selfdestructExpr_bounds _).1
    · exact state_witness [0] 5000 richState warmSubstate
    · exact ⟨fun _ _ _ => (selfdestructExpr_bounds _).2,
        state_witness [1] 32600 richState baseSubstate⟩
  case extcodecopy =>
    refine gasRange_of_sound (fun _ _ hc => charges_eq_state rfl rfl hc) ?_ ?_ ?_
    · exact extcodecopyExpr_lower
    · exact state_witness [0, 0, 0, 0] 100 baseState warmSubstate
    · exact state_witness [0, 0, 0, 2 ^ 70] (2 ^ 200) baseState baseSubstate

end EvmComputer.Gas
