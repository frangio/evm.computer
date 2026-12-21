import EthLib.Execution.Evm.OpTables
import EvmComputer.Gas.Expr

/-!
# Operands

The names of the words that each opcode takes from the stack, and texts for the words it leaves,
top first.

The names are ours, as the mnemonics are. `inputs_length` and `outputs_length` tie their numbers
to EthLib's `Op.stackWords`, and `inputs_wellFormed` says the inputs are distinct and hold no
space, which the text of a gas cost needs to name each operand once.
-/

namespace EvmComputer

open EthLib.Execution.Evm (Op)

/-- `k` names `a`, `b`, `c`, … for the words that DUP and SWAP move. -/
def letters (k : Nat) : List String :=
  (List.range k).map fun i => String.singleton (Char.ofNat ('a'.toNat + i))

/-- The names of an opcode's operands, top first.

None for DUPN, SWAPN and EXCHANGE, whose number of operands depends on their immediate byte. -/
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
  | .log n => some (["offset", "size"] ++ (List.range n.val).map fun i => s!"topic{i}")
  | .create => some ["value", "offset", "size"]
  | .create2 => some ["value", "offset", "size", "salt"]
  | .call | .callcode =>
    some ["gas", "address", "value", "argsOffset", "argsSize", "retOffset", "retSize"]
  | .delegatecall | .staticcall =>
    some ["gas", "address", "argsOffset", "argsSize", "retOffset", "retSize"]
  | .dupn | .swapn | .exchange => none
  | _ => some []

/-- `letter i` is the name `letters` gives the word at depth `i`. -/
def letter (i : Nat) : String := String.singleton (Char.ofNat ('a'.toNat + i))

/-- The words that an opcode leaves on the stack, top first, as text over its operands' names.

The texts are labels for the reader, as the operand names are: `a + b` stands for the sum that ADD
pushes, which wraps modulo 2²⁵⁶, and nothing proves what a text says. Only their number is proved,
by `outputs_length`. None when `inputs` is none. -/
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
  | _ => some []

/-- An opcode has one name for each word that EthLib's tables say it takes. -/
theorem inputs_length {op : Op} {names : List String} (h : inputs op = some names) (imm : UInt8) :
    ∃ leaves, op.stackWords imm = some (names.length, leaves) := by
  cases op <;> simp only [inputs, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Op.stackWords, letters] <;> omega

/-- An opcode has one text for each word that EthLib's tables say it leaves. -/
theorem outputs_length {op : Op} {texts : List String} (h : outputs op = some texts) (imm : UInt8) :
    ∃ takes, op.stackWords imm = some (takes, texts.length) := by
  cases op <;> simp only [outputs, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Op.stackWords, letters]

/-- The names of an opcode's operands are distinct, and none holds a space. -/
theorem inputs_wellFormed {op : Op} {names : List String} (h : inputs op = some names) :
    names.Nodup ∧ ∀ name ∈ names, ' ' ∉ name.toList := by
  cases op <;> simp only [inputs, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first | decide +kernel | (rename_i n; revert n; decide +kernel)

/-- Whether a name is an ASCII letter followed by ASCII letters and digits, as `Gas.IsName` asks. -/
def isName (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isAlpha && cs.all Char.isAlphanum
  | [] => false

theorem isName_spec {s : String} (h : isName s = true) : Gas.IsName s := by
  unfold isName at h
  split at h
  · rename_i c cs hs
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨c, cs, hs, h.1, h.2⟩
  · cases h

/-- The names of an opcode's operands can name operands in the text of a gas formula: they are
distinct names that are not words of the formula language. -/
theorem inputs_namesOk {op : Op} {names : List String} (h : inputs op = some names) :
    Gas.NamesOk names := by
  have all : names.all (fun n => isName n && !Gas.reserved.contains n) = true := by
    cases op <;> simp only [inputs, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      first | decide +kernel | (rename_i n; revert n; decide +kernel)
  refine ⟨(inputs_wellFormed h).1, fun n hn => ?_⟩
  have := List.all_eq_true.mp all n hn
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨isName_spec this.1, by simpa using this.2⟩

end EvmComputer
