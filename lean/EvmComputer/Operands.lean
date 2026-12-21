import EthLib.Execution.Evm.OpTables
import EvmComputer.Gas.Expr

/-!
# Operands

The names of the words that each opcode takes from the stack, top first.

The names are ours, as the mnemonics are. `inputs_length` ties their number to EthLib's
`Op.stackWords`, and `inputs_wellFormed` says they are distinct and hold no space, which the text
of a gas cost needs to name each operand once.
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

/-- An opcode has one name for each word that EthLib's tables say it takes. -/
theorem inputs_length {op : Op} {names : List String} (h : inputs op = some names) (imm : UInt8) :
    ∃ leaves, op.stackWords imm = some (names.length, leaves) := by
  cases op <;> simp only [inputs, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Op.stackWords, letters] <;> omega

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
