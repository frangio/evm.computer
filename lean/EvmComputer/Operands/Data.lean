module

public import EthLib.Execution.Evm.Op
public import EvmComputer.Gas.Syntax

/-!
# Operand labels

The names and the limits of the immediates that each opcode reads from the code after it, the names of the words it
takes from the stack, and texts for the words it leaves, top first.
-/

@[expose] public section

namespace EvmComputer

open EthLib.Execution.Evm (Op)

/-- The names of an opcode's immediates, the values encoded in the code after its byte.

PUSH1 to PUSH32 have the word they push. EXCHANGE has two, which share one byte. -/
def immediates : Op → List String
  | .push n => if n = 0 then [] else ["value"]
  | .dupn | .swapn => ["n"]
  | .exchange => ["n", "m"]
  | _ => []

/-- The limits of the immediates of an opcode whose immediate byte does not always encode values. -/
structure ImmediateLimits where
  /-- The condition that the values meet, with the `i`th immediate as the `i`th operand. -/
  values : Gas.Expr
  /-- The first byte that encodes no values. -/
  firstInvalid : UInt8
  /-- The last byte that encodes no values. All the bytes between the two encode none either. -/
  lastInvalid : UInt8

/-- The limits of an opcode's immediates, or none when all bytes encode values, as for PUSH. -/
def immediateLimits : Op → Option ImmediateLimits
  | .dupn | .swapn => some {
      values := .and (.le (.num 17) (.term (.operand 0))) (.le (.term (.operand 0)) (.num 235))
      firstInvalid := 0x5B, lastInvalid := 0x7F }
  | .exchange => some {
      values := .and (.and (.le (.num 1) (.term (.operand 0)))
        (.lt (.term (.operand 0)) (.term (.operand 1))))
        (.le (.add (.term (.operand 0)) (.term (.operand 1))) (.num 30))
      firstInvalid := 0x52, lastInvalid := 0x7F }
  | _ => none

/-- A part of the stack in a drawing of what an opcode does to it. -/
inductive StackPart where
  /-- One word. -/
  | word (name : String)
  /-- Words that the opcode does not change: as many as the value of an expression, with the `i`th
  immediate as the `i`th operand. -/
  | kept (count : Gas.Expr)

/-- The stack before and after an opcode whose immediates say how deep its words are, top first and
without the rest of the stack. None for the other opcodes, which `inputs` and `outputs` describe. -/
def immediateStack : Op → Option (List StackPart × List StackPart)
  | .dupn => some ([.kept above, .word "a"], [.word "a", .kept above, .word "a"])
  | .swapn => some ([.word "a", .kept above, .word "b"], [.word "b", .kept above, .word "a"])
  | .exchange => some
      ([.kept n, .word "a", .kept between, .word "b"], [.kept n, .word "b", .kept between, .word "a"])
  | _ => none
where
  n := .term (.operand 0)
  above := .sub n (.num 1)
  between := .sub (.sub (.term (.operand 1)) n) (.num 1)

/-- `k` names `a`, `b`, `c`, … for the words that DUP and SWAP move. -/
def letters (k : Nat) : List String :=
  (List.range k).map fun i => String.singleton (Char.ofNat ('a'.toNat + i))

/-- The names of an opcode's operands, top first.

None for DUPN, SWAPN and EXCHANGE, whose number of operands depends on their immediate byte.
`immediateStack` describes those. -/
def inputs : Op → Option (List String)
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .lt | .gt | .slt | .sgt | .eq
  | .and | .or | .xor => some ["a", "b"]
  | .addmod | .mulmod => some ["a", "b", "N"]
  | .exp => some ["base", "exponent"]
  | .signextend => some ["b", "x"]
  | .byte => some ["i", "x"]
  | .shl | .shr | .sar => some ["shift", "value"]
  | .iszero | .not => some ["a"]
  | .clz => some ["x"]
  | .keccak256 | .«return» | .revert => some ["offset", "size"]
  | .balance | .extcodesize | .extcodehash | .selfdestruct => some ["address"]
  | .calldataload => some ["i"]
  | .blockhash => some ["blockNumber"]
  | .blobhash => some ["index"]
  | .mload => some ["offset"]
  | .sload | .tload => some ["key"]
  | .pop => some ["y"]
  | .jump => some ["counter"]
  | .jumpi => some ["counter", "b"]
  | .mstore | .mstore8 => some ["offset", "value"]
  | .sstore | .tstore => some ["key", "value"]
  | .calldatacopy | .codecopy | .returndatacopy | .mcopy => some ["destOffset", "offset", "size"]
  | .extcodecopy => some ["address", "destOffset", "offset", "size"]
  | .dup n => some (letters (n.val + 1))
  | .swap n => some (letters (n.val + 2))
  | .log n => some (["offset", "size"] ++ ["topic0", "topic1", "topic2", "topic3"].take n.val)
  | .create => some ["value", "offset", "size"]
  | .create2 => some ["value", "offset", "size", "salt"]
  | .call | .callcode =>
    some ["requested", "address", "value", "argsOffset", "argsSize", "retOffset", "retSize"]
  | .delegatecall | .staticcall =>
    some ["requested", "address", "argsOffset", "argsSize", "retOffset", "retSize"]
  | .dupn | .swapn | .exchange => none
  | .stop | .address | .origin | .caller | .callvalue | .calldatasize | .codesize | .gasprice
  | .returndatasize | .coinbase | .timestamp | .number | .prevrandao | .gaslimit | .chainid
  | .selfbalance | .basefee | .blobbasefee | .slotnum | .pc | .msize | .gas | .jumpdest
  | .push _ => some []

/-- `letter i` is the name `letters` gives the word at depth `i`. -/
def letter (i : Nat) : String := String.singleton (Char.ofNat ('a'.toNat + i))

/-- The words that an opcode leaves on the stack, top first, as text over its operands' names.

The texts are labels for the reader, as the operand names are: `a + b` stands for the sum that ADD
pushes, which wraps modulo 2²⁵⁶. None when `inputs` is none. -/
def outputs : Op → Option (List String)
  | .add => some ["a + b"]
  | .mul => some ["a × b"]
  | .sub => some ["a − b"]
  | .div | .sdiv => some ["a / b"]
  | .mod | .smod => some ["a % b"]
  | .addmod => some ["(a + b) % N"]
  | .mulmod => some ["(a × b) % N"]
  | .exp => some ["base ** exponent"]
  | .signextend | .byte => some ["y"]
  | .lt | .slt => some ["a < b"]
  | .gt | .sgt => some ["a > b"]
  | .eq => some ["a = b"]
  | .iszero => some ["a = 0"]
  | .and => some ["a & b"]
  | .or => some ["a | b"]
  | .xor => some ["a ^ b"]
  | .not => some ["~a"]
  | .shl => some ["value << shift"]
  | .shr | .sar => some ["value >> shift"]
  | .clz => some ["count"]
  | .keccak256 | .extcodehash | .blockhash | .blobhash => some ["hash"]
  | .address | .origin | .caller | .coinbase | .create | .create2 => some ["address"]
  | .balance | .selfbalance => some ["balance"]
  | .callvalue | .mload | .sload | .tload | .push _ => some ["value"]
  | .calldataload => some ["data"]
  | .calldatasize | .codesize | .extcodesize | .returndatasize | .msize => some ["size"]
  | .gasprice => some ["price"]
  | .timestamp => some ["timestamp"]
  | .number => some ["blockNumber"]
  | .prevrandao => some ["prevRandao"]
  | .gaslimit => some ["gasLimit"]
  | .chainid => some ["chainId"]
  | .basefee => some ["baseFee"]
  | .blobbasefee => some ["blobBaseFee"]
  | .slotnum => some ["slotNumber"]
  | .pc => some ["counter"]
  | .gas => some ["gas"]
  | .call | .callcode | .delegatecall | .staticcall => some ["success"]
  -- DUP(n + 1) puts a copy of the deepest operand on top of all of them.
  | .dup n => some (letter n.val :: letters (n.val + 1))
  -- SWAP(n + 1) exchanges the top operand with the deepest.
  | .swap n => some (letter (n.val + 1) :: (letters (n.val + 1)).drop 1 ++ [letter 0])
  | .dupn | .swapn | .exchange => none
  | .stop | .pop | .mstore | .mstore8 | .sstore | .jump | .jumpi | .jumpdest | .tstore
  | .calldatacopy | .codecopy | .returndatacopy | .extcodecopy | .mcopy | .log _
  | .«return» | .revert | .selfdestruct => some []

end EvmComputer
