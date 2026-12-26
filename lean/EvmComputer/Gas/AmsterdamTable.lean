module

public import EvmComputer.Gas.Table

/-!
# Gas tables at Glamsterdam

The gas formulas and error conditions of each opcode at Glamsterdam, the execution layer's Amsterdam,
and then those of every fork (`costAt`, `haltAt`, `rangeAt`).

EIP-8037 meters the state that a step adds apart from its execution, and EIP-8038 changes the price of
each access and write. `Gas/Amsterdam.lean` proves the formulas.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork)
open EthLib.Execution.Evm

namespace Amsterdam

open StateCosts (original current value)
open Calls (opd addressT callRanges)

/-! ## Accounts and storage -/

/-- `100 + (2900 if cold(address))`, the price of an access to the account of the top operand. -/
def accountAccess : Expr :=
  .add (.num 100) (.ite (.num 2900) (.term (.app .cold (.operand 0))))

/-- `200 + (2900 if cold(address))`: an opcode that reads code pays a second, warm access. -/
def codeAccess : Expr :=
  .add (.num 200) (.ite (.num 2900) (.term (.app .cold (.operand 0))))

/-- `current(key) ≠ value`, on a slot that holds the value from the start of the transaction. -/
abbrev firstWrite : Expr := .and (.eq original current) (.ne current value)

/-- `100 + (2000 if cold(this, key)) + (10000 if original(key) = current(key) ∧ current(key) ≠ value)`.
The first write that changes a slot costs the same whatever the slot holds. -/
def sstoreExecution : Expr :=
  .add (.add (.num 100) (.ite (.num 2000) (.term (.app2 .coldSlot .this (.operand 0)))))
    (.ite (.num 10000) firstWrite)

/-- The refund of SSTORE: 11616 to clear a slot that had a value when the transaction started, taken
back when the slot gets a value again, and the 10000 of the first write when a write restores the
value from the start. -/
def sstoreRefund : Expr :=
  .sub (.add
      (.ite (.num 11616)
        (.and (.and (.ne original (.num 0)) (.ne current (.num 0))) (.eq value (.num 0))))
      (.ite (.num 10000) (.and (.eq original value) (.ne current value))))
    (.ite (.num 11616)
      (.and (.and (.ne original (.num 0)) (.eq current (.num 0))) (.ne value (.num 0))))

/-- The state gas that SSTORE pays: 97920, for 64 bytes, to fill a slot that was empty when the
transaction started. -/
def sstoreFill : Expr :=
  .ite (.num 97920) (.and (.and (.eq original (.num 0)) (.eq current (.num 0))) (.ne value (.num 0)))

/-- The state gas of SSTORE: what it pays to fill a slot, given back when the transaction empties the
slot again. -/
def sstoreState : Expr :=
  .sub sstoreFill
    (.ite (.num 97920)
      (.and (.and (.eq original (.num 0)) (.ne current (.num 0))) (.eq value (.num 0))))

/-- `dead(beneficiary) ∧ balance(this) ≠ 0`: SELFDESTRUCT adds the account of its beneficiary. -/
abbrev addsBeneficiary : Expr :=
  .and (.term (.app .dead (.operand 0))) (.ne (.term (.app .balance .this)) (.num 0))

/-- The execution gas of SELFDESTRUCT. -/
def selfdestructExecution : Expr :=
  .add (.add (.num 5000) (.ite (.num 3000) (.term (.app .cold (.operand 0)))))
    (.ite (.num 9000) addsBeneficiary)

/-- The state gas of SELFDESTRUCT: 183600, for the 120 bytes of a new account. -/
def selfdestructState : Expr := .ite (.num 183600) addsBeneficiary

/-- `100 + (2000 if cold(this, key))`, the price of SLOAD, as from Berlin. -/
abbrev sloadExecution : Expr := StateCosts.slotAccess

/-- The execution gas of EXTCODECOPY: the access, the words that it copies, and memory. -/
def extcodecopyExecution : Expr :=
  .add (.add codeAccess (.mul (.num 3) (.divCeil (.term (.operand 3)) (.num 32))))
    (.mem [(.term (.operand 1), .term (.operand 3))])

/-! ## Calls -/

/-- What a call of kind `kind` pays besides the gas of its callee: the access, the value, the access
to a delegate, and memory. The 11300 of the value holds the 2300 that the callee gets. -/
def callPrice (kind : CallKind) : Expr :=
  let access : Expr := .add (.num 100) (.ite (.num 2900) (.term (.app .cold addressT)))
  let base : Expr :=
    if kind.sendsValue then .add access (.ite (.num 11300) (.ne (opd 2) (.num 0))) else access
  let delegated : Expr := .term (.app .delegated addressT)
  .add (.add (.add base (.ite (.num 100) delegated))
      (.ite (.num 2900) (.and (.and delegated (.term (.app .cold (.app .delegate addressT))))
        (.ne (.term (.app .delegate addressT)) (.term addressT)))))
    (.mem (callRanges kind))

/-- The execution gas of a call: its price and what its callee used, without the stipend. -/
def callExecution (kind : CallKind) : Expr :=
  let total : Expr := .add (callPrice kind) (.term .used)
  if kind.sendsValue then .sub total (.ite (.num 2300) (.ne (opd 2) (.num 0))) else total

/-- The state gas that a call pays before its callee runs: 183600 for the account that a CALL with
value creates. -/
def callAccount (kind : CallKind) : Expr :=
  if kind = .call then
    .ite (.num 183600) (.and (.ne (opd 2) (.num 0)) (.term (.app .dead addressT))) else .num 0

/-- The state gas of a call: what its callee uses, and that of the account that it creates, when the
callee succeeds. -/
def callState (kind : CallKind) : StateGas := .child (callAccount kind)

/-! ## Creations -/

/-- What a creation pays besides the gas of its child: 12000, the words of init code, and memory. -/
def createPrice (create2 : Bool) : Expr :=
  let words : Expr := .divCeil (opd 2) (.num 32)
  let base : Expr := .add (.num 12000) (.mul (.num 2) words)
  let base : Expr := if create2 then .add base (.mul (.num 6) words) else base
  .add base (.mem [(opd 1, opd 2)])

/-- The execution gas of a creation: its price and what its child used. -/
def createExecution (create2 : Bool) : Expr := .add (createPrice create2) (.term .used)

/-- The state gas of a creation: what its child uses, and 183600 for an account that did not exist,
when the creation succeeds. -/
def createState : StateGas := .child (.ite (.num 183600) (.term (.app .dead .created)))

/-! ## The gas left that a step needs

A step pays its execution gas out of the gas left, and then its state gas out of the reservoir and,
past it, out of the gas left. -/

/-- `execution + max(0, state − reservoir)`: the gas left that a step needs to pay `execution`, and
then `state` out of the reservoir first. -/
def withState (execution state : Expr) : Expr :=
  .add execution (.max (.num 0) (.sub state (.term .reservoir)))

/-- The gas left that SSTORE needs. A write that empties a slot gets state gas back, and pays none. -/
def sstoreNeed : Expr := withState sstoreExecution sstoreFill

/-- The gas left that SELFDESTRUCT needs. -/
def selfdestructNeed : Expr := withState selfdestructExecution selfdestructState

/-- The gas left that a call needs. Only CALL can pay state gas. -/
def callNeed (kind : CallKind) : Expr :=
  if kind = .call then withState (callPrice kind) (callAccount kind) else callPrice kind

/-- The state gas that a creation pays before its init code runs: 183600 for an account that does not
exist, when the balance, the nonce and the depth let the creation run. -/
def createAccount : Expr :=
  .ite (.num 183600)
    (.and (.and (.and (.le (opd 0) (.term (.app .balance .this)))
      (.lt (.term (.app .nonce .this)) (.num 18446744073709551615)))
      (.lt (.term .depth) (.num 1024)))
      (.term (.app .dead .created)))

/-- The gas left that a creation needs. -/
def createNeed (create2 : Bool) : Expr := withState (createPrice create2) createAccount

/-- `131072 < size ∨ static`: the init code is longer than the limit, or the frame is static. -/
def createCond : Expr := .or (.lt (.num 131072) (opd 2)) (.term .static)

/-! ## The tables -/

/-- The execution gas at Glamsterdam of an opcode that starts no child, or none for another. -/
def executionCost : Op → Option Expr
  | .slotnum => some (.num 2)
  | .dupn | .swapn | .exchange => some (.num 3)
  | .balance | .extcodehash => some accountAccess
  | .extcodesize => some codeAccess
  | .extcodecopy => some extcodecopyExecution
  | .sload => some sloadExecution
  | .sstore => some sstoreExecution
  | .selfdestruct => some selfdestructExecution
  | op => (fixedCost .glamsterdam op).orElse fun _ => memoryCost op

/-- The refund at Glamsterdam of an opcode that starts no child. -/
def refund : Op → Expr
  | .sstore => sstoreRefund
  | _ => .num 0

/-- The state gas at Glamsterdam of an opcode that starts no child. -/
def stateGas : Op → Expr
  | .sstore => sstoreState
  | .selfdestruct => selfdestructState
  | _ => .num 0

/-- The gas of an opcode at Glamsterdam, or none for an opcode that takes no step. -/
def gasCost (op : Op) : Option Cost :=
  match Calls.callKind op, Calls.createKind op with
  | some kind, _ => some { execution := callExecution kind, refund := .child, state := callState kind }
  | none, some create2 =>
    some { execution := createExecution create2, refund := .child, state := createState }
  | none, none => (executionCost op).map fun execution =>
      { execution, refund := .own (refund op), state := .own (stateGas op) }

/-- The gas left that an opcode needs at Glamsterdam to go on, and its own error condition, or none for
an opcode that takes no step. -/
def gasHalt (op : Op) : Option (Expr × Expr) :=
  match op with
  | .slotnum => some (.num 2, .num 0)
  | .dupn | .swapn | .exchange => some (.num 3, .num 0)
  | .balance | .extcodehash => some (accountAccess, .num 0)
  | .extcodesize => some (codeAccess, .num 0)
  | .extcodecopy => some (extcodecopyExecution, .num 0)
  | .sload => some (sloadExecution, .num 0)
  | .sstore => some (sstoreNeed, StateCosts.sstoreCond .glamsterdam)
  | .selfdestruct => some (selfdestructNeed, StateCosts.selfdestructCond)
  | op => match Calls.callKind op, Calls.createKind op with
    | some kind, _ => some (callNeed kind, Calls.callCond kind)
    | none, some create2 => some (createNeed create2, createCond)
    | none, none => (fixedHalt .glamsterdam op).orElse fun _ => memoryHalt op

/-- The least and greatest execution gas at Glamsterdam, not counting the gas of a child: its own for an
opcode that Glamsterdam adds or whose price it changes, and that at `gasFork` for the others. -/
def gasRange : Op → Option (Nat × Option Nat)
  | .slotnum => some (2, some 2)
  | .dupn | .swapn | .exchange => some (3, some 3)
  | .balance | .extcodehash => some (100, some 3000)
  | .extcodesize => some (200, some 3100)
  | .extcodecopy => some (200, none)
  | .sstore => some (100, some 12100)
  | .selfdestruct => some (5000, some 17000)
  | .call | .callcode | .delegatecall | .staticcall => some (100, none)
  | .create | .create2 => some (12000, none)
  | op => Gas.gasRange op

end Amsterdam

/-! ## Every fork -/

/-- The gas of an opcode at any fork, or none when the fork lacks the opcode. -/
def costAt (fork : Fork) (op : Op) : Option Cost :=
  if fork < .glamsterdam then gasCost fork op else Amsterdam.gasCost op

/-- The gas left that an opcode needs to go on at any fork, and its own error condition, or none when
the fork lacks the opcode. -/
def haltAt (fork : Fork) (op : Op) : Option (Expr × Expr) :=
  if fork < .glamsterdam then gasHalt fork op else Amsterdam.gasHalt op

/-- The least and greatest execution gas of an opcode at a fork, or none when not known: only
`gasFork` and Glamsterdam have them, for each of their opcodes. -/
def rangeAt (fork : Fork) (op : Op) : Option (Nat × Option Nat) :=
  if fork = gasFork then gasRange op
  else if fork = .glamsterdam then Amsterdam.gasRange op else none

end EvmComputer.Gas
