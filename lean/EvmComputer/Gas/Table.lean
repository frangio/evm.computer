module

public import EthLib.Execution.Evm.OpTables
public import EvmComputer.Gas.Syntax

/-!
# Gas tables

The gas formulas and error conditions of each opcode at each fork before Glamsterdam, and its gas
range at `gasFork`.

A table of one group gives the formula that the group's opcodes have at a fork, and does not check
that the fork has the opcode. `executionCost` and `gasHalt` do, and give none for a fork that lacks it.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

/-- Which operands of an opcode are addresses: EthLib reads them by their low 160 bits. -/
def addressOperand : Op → Nat → Bool
  | .balance | .extcodesize | .extcodehash | .extcodecopy | .selfdestruct => (· == 0)
  | .call | .callcode | .delegatecall | .staticcall => (· == 1)
  | _ => fun _ => false

/-- The fork whose gas costs the site shows: Fusaka, the last fork before Glamsterdam that changes
the EVM. BPO1 to BPO5 change only blob parameters. -/
def gasFork : Fork := .fusaka

/-- The fork has the opcode, and meters gas with one number: Glamsterdam adds state gas, and
`Amsterdam.gasCost` gives its formulas. -/
def Priced (fork : Fork) (op : Op) : Prop := op.since ≤ fork ∧ fork < .glamsterdam

instance (fork : Fork) (op : Op) : Decidable (Priced fork op) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## Fixed costs -/

/-- The cost of EXP at `fork`: the base price, and the price per byte of the exponent, the second
operand. -/
def expCost (fork : Fork) : Expr :=
  .add (.num OPCODE_EXP_BASE)
    (.mul (.num (expPerByteCost fork))
      (.log256 (.add (.term (.operand 1)) (.num 1))))

/-- The cost at `fork` of each opcode that pays one price, or EXP, and none for the others. -/
def fixedCost (fork : Fork) (op : Op) : Option Expr :=
  match op with
  | .stop | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .addmod | .mulmod | .signextend
  | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not | .byte
  | .shl | .shr | .sar | .clz | .address | .origin | .caller | .callvalue | .calldataload
  | .calldatasize | .codesize | .gasprice | .returndatasize | .blockhash | .coinbase
  | .timestamp | .number | .prevrandao | .gaslimit | .chainid | .selfbalance | .basefee
  | .blobhash | .blobbasefee | .pop | .jump | .jumpi | .pc | .msize | .gas | .jumpdest
  | .tload | .tstore | .push _ | .dup _ | .swap _ =>
    some (.num (op.constantGas fork))
  | .exp => some (expCost fork)
  | _ => none

/-- The error condition of each opcode of `fixedCost`: JUMP to a position that is no jump
destination, JUMPI that would jump to one, TSTORE in a static frame, and none for the others. -/
def fixedCond : Op → Expr
  | .jump => .not (.term (.app .jumpdest (.operand 0)))
  | .jumpi => .and (.ne (.term (.operand 1)) (.num 0)) (.not (.term (.app .jumpdest (.operand 0))))
  | .tstore => .term .static
  | _ => .num 0

/-- The gas that each opcode of `fixedCost` needs at `fork`, its cost, and its own error
condition, and none for the other opcodes. -/
def fixedHalt (fork : Fork) (op : Op) : Option (Expr × Expr) :=
  (fixedCost fork op).map fun need => (need, fixedCond op)

/-- The least and greatest gas at `gasFork` of each opcode of `fixedCost`, and none for the other
opcodes: its price for the opcodes that pay one, and for EXP its base price, and that plus 32
times its price per byte. -/
def fixedRange (op : Op) : Option (Nat × Option Nat) :=
  match op with
  | .exp =>
    some (OPCODE_EXP_BASE, some (OPCODE_EXP_BASE + expPerByteCost gasFork * 32))
  | _ => (fixedCost gasFork op).map fun _ => (op.constantGas gasFork, some (op.constantGas gasFork))

/-! ## Memory costs -/

/-- The `i`th operand. -/
abbrev memOpd (i : Nat) : Expr := .term (.operand i)

/-- `base + perWord × ⌈size / 32⌉`. -/
abbrev perWord (base per : Nat) (size : Expr) : Expr :=
  .add (.num base) (.mul (.num per) (.divCeil size (.num 32)))

/-- The cost of an opcode that grows memory, the same at every fork, or none for another opcode. -/
def memoryCost : Op → Option Expr
  | .keccak256 =>
    some (.add (perWord OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD (memOpd 1))
      (.mem [(memOpd 0, memOpd 1)]))
  | .mload => some (.add (.num OPCODE_MLOAD_BASE) (.mem [(memOpd 0, .num 32)]))
  | .mstore => some (.add (.num OPCODE_MSTORE_BASE) (.mem [(memOpd 0, .num 32)]))
  | .mstore8 => some (.add (.num OPCODE_MSTORE8_BASE) (.mem [(memOpd 0, .num 1)]))
  | .calldatacopy =>
    some (.add (perWord OPCODE_CALLDATACOPY_BASE OPCODE_COPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 0, memOpd 2)]))
  | .codecopy =>
    some (.add (perWord OPCODE_CODECOPY_BASE OPCODE_COPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 0, memOpd 2)]))
  | .returndatacopy =>
    some (.add (perWord OPCODE_RETURNDATACOPY_BASE OPCODE_RETURNDATACOPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 0, memOpd 2)]))
  | .mcopy =>
    -- EthLib grows memory for the source, then the destination.
    some (.add (perWord OPCODE_MCOPY_BASE OPCODE_COPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 1, memOpd 2), (memOpd 0, memOpd 2)]))
  | .log n =>
    some (.add (.add (.add (.num OPCODE_LOG_BASE) (.mul (.num OPCODE_LOG_TOPIC) (.num n.val)))
      (.mul (.num OPCODE_LOG_DATA_PER_BYTE) (memOpd 1))) (.mem [(memOpd 0, memOpd 1)]))
  | .«return» | .revert => some (.mem [(memOpd 0, memOpd 1)])
  | _ => none

/-- The need and the error condition of an opcode that grows memory, or none for another opcode.
The need is the cost: each of these instructions charges it all at once before it can go on. -/
def memoryHalt (op : Op) : Option (Expr × Expr) :=
  (memoryCost op).map fun need => (need, match op with
    | .log _ => .term .static
    | .returndatacopy => .lt (.term .returndatasize) (.add (memOpd 1) (memOpd 2))
    | _ => .num 0)

/-- The least and greatest gas at `gasFork` of each opcode of `memoryCost`, and none for the other
opcodes: its constant price, and no useful greatest gas. -/
def memoryRange (op : Op) : Option (Nat × Option Nat) :=
  (memoryCost op).map fun _ => (op.constantGas gasFork, none)

/-! ## State costs -/

namespace StateCosts

/-- `100 + (2500 if cold(address))`, the price from Berlin of an access to the account of the top
operand. -/
def accountAccess : Expr :=
  .add (.num 100) (.ite (.num 2500) (.term (.app .cold (.operand 0))))

/-- The price of an access to the account of the top operand: `accountAccess` from Berlin, and
before it `price false`, EthLib's price of an access that is not cold, as none is then. -/
def accountPrice (fork : Fork) (price : Bool → Nat) : Expr :=
  if .berlin ≤ fork then accountAccess else .num (price false)

/-- `100 + (2000 if cold(this, key))`, the price of SLOAD from Berlin. -/
def slotAccess : Expr :=
  .add (.num 100) (.ite (.num 2000) (.term (.app2 .coldSlot .this (.operand 0))))

/-- The price of SLOAD at `fork`: `slotAccess` from Berlin, and one price before it. -/
def slotPrice (fork : Fork) : Expr :=
  if .berlin ≤ fork then slotAccess else .num (sloadCost fork false)

/-- `original(key)`, `current(key)` and `value` of SSTORE. -/
abbrev original : Expr := .term (.app .original (.operand 0))
abbrev current : Expr := .term (.app .current (.operand 0))
abbrev value : Expr := .term (.operand 1)

/-- `original(key) = 0 ∧ current(key) = 0 ∧ value ≠ 0`: from Istanbul, the write fills a slot that
the transaction found empty. -/
abbrev fillsSlot : Expr :=
  .and (.and (.eq original (.num 0)) (.eq current (.num 0))) (.ne value (.num 0))

/-- `original(key) ≠ 0 ∧ original(key) = current(key) ∧ current(key) ≠ value`: from Istanbul, the
write is the first that changes a slot with a value. -/
abbrev changesSlot : Expr :=
  .and (.and (.ne original (.num 0)) (.eq original current)) (.ne current value)

/-- The price of SSTORE at `fork`.

Before Istanbul, `5000 + (15000 if current(key) = 0 ∧ value ≠ 0)`. From Istanbul, EIP-2200 prices
the write by the value that the transaction found too, and from Berlin a cold slot costs more. -/
def sstoreExpr (fork : Fork) : Expr :=
  if .berlin ≤ fork then
    .add (.add (.add (.num 100) (.ite (.num 2100) (.term (.app2 .coldSlot .this (.operand 0)))))
      (.ite (.num 19900) fillsSlot)) (.ite (.num 2800) changesSlot)
  else if .istanbul ≤ fork then
    .add (.add (.num 800) (.ite (.num 19200) fillsSlot)) (.ite (.num 4200) changesSlot)
  else .add (.num 5000) (.ite (.num 15000) (.and (.eq current (.num 0)) (.ne value (.num 0))))

/-- The price of SELFDESTRUCT at `fork`.

Nothing at first. From Tangerine Whistle, 5000, and 25000 for a beneficiary with no account; from
Spurious Dragon, for a dead beneficiary that gets ether. From Berlin, a cold one costs 2600. -/
def selfdestructExpr (fork : Fork) : Expr :=
  if .spuriousDragon ≤ fork then
    .add (if .berlin ≤ fork then
        .add (.num 5000) (.ite (.num 2600) (.term (.app .cold (.operand 0)))) else .num 5000)
      (.ite (.num 25000) (.and (.term (.app .dead (.operand 0)))
        (.ne (.term (.app .balance .this)) (.num 0))))
  else if .tangerineWhistle ≤ fork then
    .add (.num 5000) (.ite (.num 25000) (.not (.term (.app .present (.operand 0)))))
  else .num 0

/-- `3 × ⌈size / 32⌉ + mem(destOffset, size)` on top of the price of an access to the account, the
price of EXTCODECOPY at `fork`. -/
def extcodecopyExpr (fork : Fork) : Expr :=
  .add (.add (accountPrice fork (externalBaseCost fork))
      (.mul (.num 3) (.divCeil (.term (.operand 3)) (.num 32))))
    (.mem [(.term (.operand 1), .term (.operand 3))])

/-- SSTORE's own error condition: `static`, the check of EIP-214, and from Istanbul
`gasleft ≤ 2300 ∨ static`, with the stipend check of EIP-2200. -/
def sstoreCond (fork : Fork) : Expr :=
  if .istanbul ≤ fork then .or (.le (.term .gasleft) (.num 2300)) (.term .static)
  else .term .static

/-- `static`: SELFDESTRUCT's own error condition, the static check of EIP-214. -/
def selfdestructCond : Expr := .term .static

/-- The refund of SSTORE at `fork`.

Before Istanbul, 15000 to clear a slot. From Istanbul, EIP-2200 gives it only for a slot that had a
value when the transaction started, takes it back when the slot gets a value again, and gives back
the price of the first write when a write restores the value from the start. From London, clearing a
slot gives 4800. -/
def sstoreRefundExpr (fork : Fork) : Expr :=
  let clear : Expr := .num (storageClearRefund fork)
  if .istanbul ≤ fork then
    let restore (berlin before : Nat) : Expr := .num (if .berlin ≤ fork then berlin else before)
    .sub (.add (.add
        (.ite clear (.and (.and (.ne original (.num 0)) (.ne current (.num 0))) (.eq value (.num 0))))
        (.ite (restore 19900 19200)
          (.and (.and (.eq original (.num 0)) (.ne current (.num 0))) (.eq value (.num 0)))))
        (.ite (restore 2800 4200)
          (.and (.and (.ne original (.num 0)) (.eq original value)) (.ne current value))))
      (.ite clear (.and (.and (.ne original (.num 0)) (.eq current (.num 0))) (.ne value (.num 0))))
  else .ite clear (.and (.ne current (.num 0)) (.eq value (.num 0)))

/-- The refund of SELFDESTRUCT at `fork`: 24000 for the first deletion of the account, and nothing
from London. -/
def selfdestructRefundExpr (fork : Fork) : Expr :=
  if .london ≤ fork then .num 0
  else .ite (.num 24000) (.not (.term (.app .deleted .this)))

end StateCosts

open StateCosts in
/-- The gas cost at `fork` of an opcode that reads an account or storage. -/
def stateCost (fork : Fork) : Op → Option Expr
  | .balance => some (accountPrice fork (balanceCost fork))
  | .extcodesize => some (accountPrice fork (externalBaseCost fork))
  | .extcodehash => some (accountPrice fork (extcodehashCost fork))
  | .extcodecopy => some (extcodecopyExpr fork)
  | .sload => some (slotPrice fork)
  | .sstore => some (sstoreExpr fork)
  | .selfdestruct => some (selfdestructExpr fork)
  | _ => none

open StateCosts in
/-- The gas that an opcode that reads an account or storage needs at `fork` to go on, its gas
cost, and its own error condition. -/
def stateHalt (fork : Fork) (op : Op) : Option (Expr × Expr) :=
  (stateCost fork op).map fun need => (need, match op with
    | .sstore => sstoreCond fork
    | .selfdestruct => selfdestructCond
    | _ => .num 0)

/-- The least and greatest gas at `gasFork` of each opcode of `stateCost`, and none for the other
opcodes. EXTCODECOPY grows with the size it copies, so it has no useful greatest gas. -/
def stateRange : Op → Option (Nat × Option Nat)
  | .balance | .extcodesize | .extcodehash => some (100, some 2600)
  | .extcodecopy => some (100, none)
  | .sload => some (100, some 2100)
  | .sstore => some (100, some 22100)
  | .selfdestruct => some (5000, some 32600)
  | _ => none

/-! ## Calls and creations -/

namespace Calls

/-- The `i`th operand. -/
abbrev opd (i : Nat) : Expr := .term (.operand i)

/-- The `address` operand of a call. -/
abbrev addressT : Term := .operand 1

/-- Which operands of a call are addresses: `address`, the second. -/
def callAddr : Nat → Bool := (· == 1)

/-- No operand of a creation is an address. -/
def noAddr : Nat → Bool := fun _ => false

/-- The ranges of memory of a call: the input, then the output. -/
def callRanges (kind : CallKind) : List (Expr × Expr) :=
  let i := if kind.sendsValue then 3 else 2
  [(opd i, opd (i + 1)), (opd (i + 2), opd (i + 3))]

/-- What a call of kind `kind` pays at `fork` besides the gas of its callee: the access, the value,
the account that CALL may create, the access to a delegate from Pectra, and memory. -/
def callPrice (fork : Fork) (kind : CallKind) : Expr :=
  let nz : Expr := .ne (opd 2) (.num 0)
  let base : Expr := if .berlin ≤ fork then
    .add (.num 100) (.ite (.num 2500) (.term (.app .cold addressT)))
    else .num (callBaseCost fork false)
  let base : Expr := if kind.sendsValue then .add base (.ite (.num 9000) nz) else base
  -- Before Spurious Dragon, a call to an absent account pays for it even when it sends no value.
  let base : Expr := if kind = .call then
    .add base (.ite (.num 25000) (if .spuriousDragon ≤ fork then
      .and nz (.term (.app .dead addressT)) else .not (.term (.app .present addressT)))) else base
  let delegated : Expr := .term (.app .delegated addressT)
  let base : Expr := if .pectra ≤ fork then
    .add (.add base (.ite (.num 100) delegated))
      (.ite (.num 2500) (.and (.and delegated (.term (.app .cold (.app .delegate addressT))))
        (.ne (.term (.app .delegate addressT)) (.term addressT)))) else base
  .add base (.mem (callRanges kind))

/-- What a call of kind `kind` charges at `fork` before it can go on: its price, and before
Tangerine Whistle all the gas that it asks for, which EIP-150 then caps by the gas left. -/
def callNeed (fork : Fork) (kind : CallKind) : Expr :=
  if .tangerineWhistle ≤ fork then callPrice fork kind else .add (callPrice fork kind) (opd 0)

/-- The cost of a call of kind `kind` at `fork`: its price and what its callee used, without the
stipend that the callee gets. -/
def callExpr (fork : Fork) (kind : CallKind) : Expr :=
  let total : Expr := .add (callPrice fork kind) (.term .used)
  if kind.sendsValue then .sub total (.ite (.num 2300) (.ne (opd 2) (.num 0))) else total

/-- The kind of call of an opcode. -/
def callKind : Op → Option CallKind
  | .call => some .call
  | .callcode => some .callcode
  | .delegatecall => some .delegatecall
  | .staticcall => some .staticcall
  | _ => none

/-- What a creation charges at `fork` before it can go on: its formula without `used`. The words of
init code cost 2 each from Shapella. -/
def createNeed (fork : Fork) (create2 : Bool) : Expr :=
  let words : Expr := .divCeil (opd 2) (.num 32)
  let base : Expr := .num 32000
  let base : Expr := if .shapella ≤ fork then .add base (.mul (.num 2) words) else base
  let base : Expr := if create2 then .add base (.mul (.num 6) words) else base
  .add base (.mem [(opd 1, opd 2)])

/-- The cost at `fork` of CREATE, or of CREATE2 when `create2` holds. -/
def createExpr (fork : Fork) (create2 : Bool) : Expr :=
  .add (createNeed fork create2) (.term .used)

/-- Whether an opcode is CREATE2, for the two creations. -/
def createKind : Op → Option Bool
  | .create => some false
  | .create2 => some true
  | _ => none

/-- The error condition of a call: CALL with value in a static frame. -/
def callCond (kind : CallKind) : Expr :=
  if kind = .call then .and (.term .static) (.ne (opd 2) (.num 0)) else .num 0

/-- The error condition of a creation at `fork`: a static frame, or from Shapella init code over
EIP-3860's limit. -/
def createCond (fork : Fork) : Expr :=
  if .shapella ≤ fork then .or (.lt (.num 49152) (opd 2)) (.term .static) else .term .static

end Calls

open Calls in
/-- The gas cost of a call or a creation at `fork`, or none for another opcode. -/
def callCost (fork : Fork) : Op → Option Expr
  | .call => some (callExpr fork .call)
  | .callcode => some (callExpr fork .callcode)
  | .delegatecall => some (callExpr fork .delegatecall)
  | .staticcall => some (callExpr fork .staticcall)
  | .create => some (createExpr fork false)
  | .create2 => some (createExpr fork true)
  | _ => none

open Calls in
/-- What a call or a creation needs to go on, and its own error condition, at `fork`. -/
def callHalt (fork : Fork) : Op → Option (Expr × Expr)
  | .call => some (callNeed fork .call, callCond .call)
  | .callcode => some (callNeed fork .callcode, callCond .callcode)
  | .delegatecall => some (callNeed fork .delegatecall, callCond .delegatecall)
  | .staticcall => some (callNeed fork .staticcall, callCond .staticcall)
  | .create => some (createNeed fork false, createCond fork)
  | .create2 => some (createNeed fork true, createCond fork)
  | _ => none

/-- The least and greatest gas at `gasFork` of each call and creation, not counting the gas of the
child, and none for the other opcodes: a call takes at least a warm access, a creation at least
its base price, and each takes more than 2^64 for a range of memory far enough. -/
def callRange : Op → Option (Nat × Option Nat)
  | .call | .callcode | .delegatecall | .staticcall => some (100, none)
  | .create | .create2 => some (32000, none)
  | _ => none

/-! ## Combined tables -/

/-- The refund of an opcode at `fork`: SSTORE and SELFDESTRUCT add their own, a call or a creation
adds what its child does, and no other opcode adds any. -/
def refundCost (fork : Fork) : Op → Refund
  | .sstore => .own (StateCosts.sstoreRefundExpr fork)
  | .selfdestruct => .own (StateCosts.selfdestructRefundExpr fork)
  | .call | .callcode | .delegatecall | .staticcall | .create | .create2 => .child
  | _ => .own (.num 0)

/-- The formula of the execution gas of an opcode at `fork`, from the first group that has one, or
none when the fork lacks the opcode or is not covered. -/
def executionCost (fork : Fork) (op : Op) : Option Expr :=
  if Priced fork op then
    (fixedCost fork op).orElse fun _ => (memoryCost op).orElse fun _ =>
      (stateCost fork op).orElse fun _ => callCost fork op
  else none

/-- The gas of an opcode at `fork`, both components, or none as for `executionCost`. -/
def gasCost (fork : Fork) (op : Op) : Option Cost :=
  (executionCost fork op).map ({ execution := ·, refund := refundCost fork op })

/-- The gas an opcode needs at `fork` to go on, and its own error condition, from the first group
that has them, or none as for `executionCost`. -/
def gasHalt (fork : Fork) (op : Op) : Option (Expr × Expr) :=
  if Priced fork op then
    (fixedHalt fork op).orElse fun _ => (memoryHalt op).orElse fun _ =>
      (stateHalt fork op).orElse fun _ => callHalt fork op
  else none

/-- The least and greatest gas of an opcode, from the first group that has them. -/
def gasRange (op : Op) : Option (Nat × Option Nat) :=
  (fixedRange op).orElse fun _ => (memoryRange op).orElse fun _ =>
    (stateRange op).orElse fun _ => callRange op

end EvmComputer.Gas
