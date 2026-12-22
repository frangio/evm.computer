import EthLib.Execution.Evm.OpTables
import EvmComputer.Gas.Syntax

/-!
# Gas tables

The gas formulas, error conditions, and gas ranges of each opcode at `gasFork`.
-/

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

/-! ## Fixed costs -/

/-- The cost of EXP at `fork`: the base price, and the price per byte of the exponent, the second
operand. -/
def expCost (fork : Fork) : Expr :=
  .add (.num OPCODE_EXP_BASE)
    (.mul (.num (gasSchedule fork).OPCODE_EXP_PER_BYTE)
      (.log256 (.add (.term (.operand 1)) (.num 1))))

/-- The cost at `gasFork` of each opcode that pays one price, or EXP, and none for the others. -/
def fixedCost (op : Op) : Option Expr :=
  match op with
  | .stop | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .addmod | .mulmod | .signextend
  | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not | .byte
  | .shl | .shr | .sar | .clz | .address | .origin | .caller | .callvalue | .calldataload
  | .calldatasize | .codesize | .gasprice | .returndatasize | .blockhash | .coinbase
  | .timestamp | .number | .prevrandao | .gaslimit | .chainid | .selfbalance | .basefee
  | .blobhash | .blobbasefee | .pop | .jump | .jumpi | .pc | .msize | .gas | .jumpdest
  | .tload | .tstore | .push _ | .dup _ | .swap _ =>
    some (.num (op.constantGas gasFork))
  | .exp => some (expCost gasFork)
  | _ => none

/-- The error condition of each opcode of `fixedCost`: JUMP to a position that is no jump
destination, JUMPI that would jump to one, TSTORE in a static frame, and none for the others. -/
def fixedCond : Op → Expr
  | .jump => .not (.term (.app .jumpdest (.operand 0)))
  | .jumpi => .and (.ne (.term (.operand 1)) (.num 0)) (.not (.term (.app .jumpdest (.operand 0))))
  | .tstore => .term .static
  | _ => .num 0

/-- The gas that each opcode of `fixedCost` needs at `gasFork`, its cost, and its own error
condition, and none for the other opcodes. -/
def fixedHalt (op : Op) : Option (Expr × Expr) :=
  (fixedCost op).map fun need => (need, fixedCond op)

/-- The least and greatest gas at `gasFork` of each opcode of `fixedCost`, and none for the other
opcodes: its price for the opcodes that pay one, and for EXP its base price, and that plus 32
times its price per byte. -/
def fixedRange (op : Op) : Option (Nat × Option Nat) :=
  match op with
  | .exp =>
    some (OPCODE_EXP_BASE, some (OPCODE_EXP_BASE + (gasSchedule gasFork).OPCODE_EXP_PER_BYTE * 32))
  | _ => (fixedCost op).map fun _ => (op.constantGas gasFork, some (op.constantGas gasFork))

/-! ## Memory costs -/

/-- The `i`th operand. -/
private abbrev memOpd (i : Nat) : Expr := .term (.operand i)

/-- `base + perWord × ⌈size / 32⌉`. -/
private abbrev perWord (base per : Nat) (size : Expr) : Expr :=
  .add (.num base) (.mul (.num per) (.divCeil size (.num 32)))

/-- The cost of an opcode that grows memory, or none for another opcode. -/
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

/-- `100 + (2500 if cold(address))`, the price of an access to the account of the top operand. -/
def accountAccess : Expr :=
  .add (.num 100) (.ite (.num 2500) (.term (.app .cold (.operand 0))))

/-- `100 + (2000 if cold(this, key))`, the price of SLOAD. -/
def slotAccess : Expr :=
  .add (.num 100) (.ite (.num 2000) (.term (.app2 .coldSlot .this (.operand 0))))

/-- `original(key)`, `current(key)` and `value` of SSTORE. -/
abbrev original : Expr := .term (.app .original (.operand 0))
abbrev current : Expr := .term (.app .current (.operand 0))
abbrev value : Expr := .term (.operand 1)

/-- `100 + (2100 if cold(this, key)) + (19900 if original(key) = 0 ∧ current(key) = 0 ∧
value ≠ 0) + (2800 if original(key) ≠ 0 ∧ original(key) = current(key) ∧ current(key) ≠ value)`,
the price of SSTORE at Fusaka. -/
def sstoreExpr : Expr :=
  .add (.add (.add (.num 100) (.ite (.num 2100) (.term (.app2 .coldSlot .this (.operand 0)))))
      (.ite (.num 19900) (.and (.and (.eq original (.num 0)) (.eq current (.num 0)))
        (.ne value (.num 0)))))
    (.ite (.num 2800) (.and (.and (.ne original (.num 0)) (.eq original current))
      (.ne current value)))

/-- `5000 + (2600 if cold(address)) + (25000 if dead(address) ∧ balance(this) ≠ 0)`, the price of
SELFDESTRUCT at Fusaka. -/
def selfdestructExpr : Expr :=
  .add (.add (.num 5000) (.ite (.num 2600) (.term (.app .cold (.operand 0)))))
    (.ite (.num 25000) (.and (.term (.app .dead (.operand 0)))
      (.ne (.term (.app .balance .this)) (.num 0))))

/-- `100 + (2500 if cold(address)) + 3 × ⌈size / 32⌉ + mem(destOffset, size)`, the price of
EXTCODECOPY at Fusaka. -/
def extcodecopyExpr : Expr :=
  .add (.add accountAccess (.mul (.num 3) (.divCeil (.term (.operand 3)) (.num 32))))
    (.mem [(.term (.operand 1), .term (.operand 3))])

/-- `gasleft ≤ 2300 ∨ static`: SSTORE's own error condition, the stipend check of EIP-2200 and
the static check of EIP-214. -/
def sstoreCond : Expr := .or (.le (.term .gasleft) (.num 2300)) (.term .static)

/-- `static`: SELFDESTRUCT's own error condition, the static check of EIP-214. -/
def selfdestructCond : Expr := .term .static

end StateCosts

open StateCosts in
/-- The gas cost of an opcode that reads an account or storage, at Fusaka. -/
def stateCost : Op → Option Expr
  | .balance | .extcodesize | .extcodehash => some accountAccess
  | .extcodecopy => some extcodecopyExpr
  | .sload => some slotAccess
  | .sstore => some sstoreExpr
  | .selfdestruct => some selfdestructExpr
  | _ => none

open StateCosts in
/-- The gas that an opcode that reads an account or storage needs to go on, its gas cost, and its
own error condition, at Fusaka. -/
def stateHalt : Op → Option (Expr × Expr)
  | .balance | .extcodesize | .extcodehash => some (accountAccess, .num 0)
  | .extcodecopy => some (extcodecopyExpr, .num 0)
  | .sload => some (slotAccess, .num 0)
  | .sstore => some (sstoreExpr, sstoreCond)
  | .selfdestruct => some (selfdestructExpr, selfdestructCond)
  | _ => none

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

/-- What a call of kind `kind` charges before it can go on: its formula without `used` and without
the stipend that its callee gets back. -/
def callNeed (kind : CallKind) : Expr :=
  let nz : Expr := .ne (opd 2) (.num 0)
  let base : Expr := .add (.num 100) (.ite (.num 2500) (.term (.app .cold addressT)))
  let base : Expr := if kind.sendsValue then .add base (.ite (.num 9000) nz) else base
  let base : Expr := if kind = .call then
    .add base (.ite (.num 25000) (.and nz (.term (.app .dead addressT)))) else base
  let delegated : Expr := .term (.app .delegated addressT)
  let base : Expr := .add (.add base (.ite (.num 100) delegated))
    (.ite (.num 2500) (.and (.and delegated (.term (.app .cold (.app .delegate addressT))))
      (.ne (.term (.app .delegate addressT)) (.term addressT))))
  .add base (.mem (callRanges kind))

/-- The cost of a call of kind `kind` at Fusaka. -/
def callExpr (kind : CallKind) : Expr :=
  let total : Expr := .add (callNeed kind) (.term .used)
  if kind.sendsValue then .sub total (.ite (.num 2300) (.ne (opd 2) (.num 0))) else total

/-- The kind of call of an opcode. -/
def callKind : Op → Option CallKind
  | .call => some .call
  | .callcode => some .callcode
  | .delegatecall => some .delegatecall
  | .staticcall => some .staticcall
  | _ => none

/-- What a creation charges before it can go on: its formula without `used`. -/
def createNeed (create2 : Bool) : Expr :=
  let words : Expr := .divCeil (opd 2) (.num 32)
  let base : Expr := .add (.num 32000) (.mul (.num 2) words)
  let base : Expr := if create2 then .add base (.mul (.num 6) words) else base
  .add base (.mem [(opd 1, opd 2)])

/-- The cost of CREATE, or of CREATE2 when `create2` holds, at Fusaka. -/
def createExpr (create2 : Bool) : Expr := .add (createNeed create2) (.term .used)

/-- Whether an opcode is CREATE2, for the two creations. -/
def createKind : Op → Option Bool
  | .create => some false
  | .create2 => some true
  | _ => none

/-- The error condition of a call: CALL with value in a static frame. -/
def callCond (kind : CallKind) : Expr :=
  if kind = .call then .and (.term .static) (.ne (opd 2) (.num 0)) else .num 0

/-- The error condition of a creation: init code over EIP-3860's limit, or a static frame. -/
def createCond : Expr := .or (.lt (.num 49152) (opd 2)) (.term .static)

end Calls

open Calls in
/-- The gas cost of a call or a creation at Fusaka, or none for another opcode. -/
def callCost : Op → Option Expr
  | .call => some (callExpr .call)
  | .callcode => some (callExpr .callcode)
  | .delegatecall => some (callExpr .delegatecall)
  | .staticcall => some (callExpr .staticcall)
  | .create => some (createExpr false)
  | .create2 => some (createExpr true)
  | _ => none

open Calls in
/-- What a call or a creation needs to go on, and its own error condition, at Fusaka. -/
def callHalt : Op → Option (Expr × Expr)
  | .call => some (callNeed .call, callCond .call)
  | .callcode => some (callNeed .callcode, callCond .callcode)
  | .delegatecall => some (callNeed .delegatecall, callCond .delegatecall)
  | .staticcall => some (callNeed .staticcall, callCond .staticcall)
  | .create => some (createNeed false, createCond)
  | .create2 => some (createNeed true, createCond)
  | _ => none

/-- The least and greatest gas at `gasFork` of each call and creation, not counting the gas of the
child, and none for the other opcodes: a call takes at least a warm access, a creation at least
its base price, and each takes more than 2^64 for a range of memory far enough. -/
def callRange : Op → Option (Nat × Option Nat)
  | .call | .callcode | .delegatecall | .staticcall => some (100, none)
  | .create | .create2 => some (32000, none)
  | _ => none

/-! ## Combined tables -/

/-- The gas formula of an opcode, from the first group that has one. -/
def gasCost (op : Op) : Option Expr :=
  (fixedCost op).orElse fun _ => (memoryCost op).orElse fun _ =>
    (stateCost op).orElse fun _ => callCost op

/-- The gas an opcode needs to go on, and its own error condition, from the first group that has
them. -/
def gasHalt (op : Op) : Option (Expr × Expr) :=
  (fixedHalt op).orElse fun _ => (memoryHalt op).orElse fun _ =>
    (stateHalt op).orElse fun _ => callHalt op

/-- The least and greatest gas of an opcode, from the first group that has them. -/
def gasRange (op : Op) : Option (Nat × Option Nat) :=
  (fixedRange op).orElse fun _ => (memoryRange op).orElse fun _ =>
    (stateRange op).orElse fun _ => callRange op

end EvmComputer.Gas
