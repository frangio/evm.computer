module

public import EvmComputer.Operands.Data
public import EvmComputer.Gas.Expr
public import EthLib.Execution.Evm.Interpreter
public import EthLib.Base.ByteOrder

/-!
# What immediates mean

An immediate is a value that an instruction reads from the code after its own byte.

`DescribesImmediates names op` says that `names` names the immediates of `op`:

* A step of `op` that goes on moves past the opcode's byte and `immediateSize op` bytes more, unless
  it jumps (`SkipsImmediates`). An opcode with no immediates moves past its own byte only.
* Bytes that decode give one value for each name (`decodeImmediates`).
* A step of an opcode with immediates succeeds exactly when it can pay, the bytes decode and the stack
  fits, and its result is then the one that `immediateEffect` gives for the values
  (`StepsByImmediates`).

`LimitsImmediates names op limits` says which values the bytes can encode, and which bytes encode none.

`DescribesStack op parts` says that `parts` draws the stack before and after `immediateEffect`.

The statements hold at every fork and for every gas meter, as DUPN, SWAPN and EXCHANGE exist only from
Glamsterdam, which has its own meter.
-/

@[expose] public section

namespace EvmComputer

open EthLib.Base (Fork)
open EthLib.Base.ByteOrder (ofBE)
open EthLib.Execution.Evm

/-- The number of bytes that the immediates of an opcode take in the code after its byte. -/
def immediateSize : Op → Nat
  | .push n => n.val
  | .dupn | .swapn | .exchange => 1
  | _ => 0

/-- The bytes of the immediates of the opcode at `pc`. The code reads as zeros past its end. -/
def immediateBytes (op : Op) (code : ByteArray) (pc : Nat) : List UInt8 :=
  bufferRead code (pc + 1) (immediateSize op)

/-- The values that the bytes after an opcode encode, in the order of the names, or none when they
encode no values.

PUSH1 to PUSH32 read a big-endian number. The others follow EIP-8024:

* DUPN and SWAPN have no value for `90 < x < 128`, and otherwise `n = (x + 145) mod 256`.
* EXCHANGE has no values for `81 < x < 128`. Otherwise, with `k = x XOR 143`, `q = ⌊k / 16⌋` and
  `r = k mod 16`, they are `(q + 1, r + 1)` if `q < r`, and `(r + 1, 29 − q)` if not. -/
def decodeImmediates : Op → List UInt8 → Option (List Nat)
  | .push n, bytes => if n = 0 then some [] else some [ofBE bytes]
  | .dupn, [x] | .swapn, [x] =>
    if 90 < x.toNat ∧ x.toNat < 128 then none else some [(x.toNat + 145) % 256]
  | .exchange, [x] =>
    if 81 < x.toNat ∧ x.toNat < 128 then none
    else
      let k := x.toNat ^^^ 143
      let q := k / 16
      let r := k % 16
      if q < r then some [q + 1, r + 1] else some [r + 1, 29 - q]
  | .dupn, _ | .swapn, _ | .exchange, _ => none
  | _, _ => some []

/-- The stack after a step of an opcode whose immediates have the given values, or none when the stack
is too short or too full.

* PUSH1 to PUSH32 push the value.
* DUPN pushes a copy of the `n`th word, counted from 1 at the top.
* SWAPN exchanges the top word with the word `n` below it.
* EXCHANGE exchanges the words `n` and `m` below the top. -/
def immediateEffect : Op → List Nat → Stack → Option Stack
  | .push _, [value], stack => (stack.push (BitVec.ofNat 256 value)).toOption
  | .dupn, [n], stack => stack.val[n - 1]?.bind fun x => (stack.push x).toOption
  | .swapn, [n], stack => exchangeItems stack 0 n
  | .exchange, [n, m], stack => exchangeItems stack n m
  | _, _, _ => none

/-- The frame `after` a step of `op` from `evm` has stopped, or it is past the opcode's byte and its
immediates, or JUMP or JUMPI moved it to the destination on top of the stack. -/
def MovesPast {fork : Fork} {Meter : Type} (op : Op) (evm after : Evm fork Meter) : Prop :=
  after.running = true →
    after.pc = evm.pc + 1 + immediateSize op ∨
      ((op = .jump ∨ op = .jumpi) ∧
        ∃ destination, evm.stack.val.head? = some destination ∧ after.pc = destination.toNat)

/-- Every step of `op` at `fork` that goes on skips the bytes of its immediates and no others. A call or
a creation goes on from the frame that ends its child. -/
def SkipsImmediates (fork : Fork) (op : Op) : Prop :=
  ∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op →
      (∀ after, step fork evm = .ok (.next after) → MovesPast op evm after) ∧
      ∀ caller message resume, step fork evm = .ok (.child caller message resume) →
        ∀ child after, resume child = .ok after → MovesPast op evm after

/-- A step of `op` at `fork` succeeds exactly when it can pay a fixed price, the bytes after the opcode
decode to values, and the stack fits them. It then changes only the gas, the stack, as
`immediateEffect` says, and the program counter. When it can pay but the bytes encode no values, it
fails with an invalid parameter. -/
def StepsByImmediates (fork : Fork) (op : Op) : Prop :=
  ∃ price, ∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op →
      (∀ result, step fork evm = .ok result ↔
        ∃ gas values stack, GasMeter.charge evm.gas price = .ok gas ∧
          decodeImmediates op (immediateBytes op evm.code evm.pc) = some values ∧
          immediateEffect op values evm.stack = some stack ∧
          result = .next { evm with gas, stack, pc := evm.pc + 1 + immediateSize op }) ∧
      ∀ gas, GasMeter.charge evm.gas price = .ok gas →
        decodeImmediates op (immediateBytes op evm.code evm.pc) = none →
          step fork evm = .error (.invalidParameter (immediateByte evm.code evm.pc))

/-- What the names of an opcode's immediates mean: there is one for each value that the bytes after the
opcode encode, and at every fork the opcode's steps skip those bytes and have the result that the
values give. -/
def DescribesImmediates (names : List String) (op : Op) : Prop :=
  (∀ bytes values, bytes.length = immediateSize op → decodeImmediates op bytes = some values →
    values.length = names.length) ∧
    (∀ fork, SkipsImmediates fork op) ∧ (names ≠ [] → ∀ fork, StepsByImmediates fork op)

/-- The values of immediates as the operands of an expression. -/
def immediateEnv (values : List Nat) : Gas.Env
  | .operand i => values.getD i 0
  | _ => 0

/-- What the limits of an opcode's immediates mean. With no limits, all bytes encode values, and the
values are all the numbers of that many bytes. With limits, the values that some byte encodes are
exactly those that meet the condition, and the bytes that encode none are exactly those from
`firstInvalid` to `lastInvalid`. -/
def LimitsImmediates (names : List String) (op : Op) : Option ImmediateLimits → Prop
  | none =>
    (∀ bytes, bytes.length = immediateSize op → decodeImmediates op bytes ≠ none) ∧
    ∀ values, (∃ bytes, bytes.length = immediateSize op ∧ decodeImmediates op bytes = some values) ↔
      values.length = names.length ∧ ∀ value ∈ values, value < 256 ^ immediateSize op
  | some limits =>
    immediateSize op = 1 ∧ limits.values.WellFormed names.length ∧
    (∀ x, decodeImmediates op [x] = none ↔ limits.firstInvalid ≤ x ∧ x ≤ limits.lastInvalid) ∧
    ∀ values, (∃ x, decodeImmediates op [x] = some values) ↔
      values.length = names.length ∧ limits.values.eval (immediateEnv values) ≠ 0

/-- The words that parts of the stack stand for, when `words` gives the named ones and `kept` lists the
groups of unchanged ones in order. -/
def fillStack (words : String → EthLib.Base.U256) :
    List StackPart → List (List EthLib.Base.U256) → List EthLib.Base.U256
  | .word name :: parts, kept => words name :: fillStack words parts kept
  | .kept _ :: parts, group :: kept => group ++ fillStack words parts kept
  | _, _ => []

/-- The number of words in each unchanged group, in order, for the given immediates. -/
def keptCounts (values : List Nat) (parts : List StackPart) : List Int :=
  parts.filterMap fun
    | .word _ => none
    | .kept count => some (count.eval (immediateEnv values))

/-- What the drawing of an opcode's stack means. With one, whenever the opcode's effect for values that
some bytes encode gives a stack, the stacks before and after it are the two sides of the drawing over
the same rest: a name is the same word on both sides, and the `i`th unchanged group is the same words,
as many as its count says. An opcode has none when `inputs` names its operands. -/
def DescribesStack (op : Op) : Option (List StackPart × List StackPart) → Prop
  | none => (inputs op).isSome
  | some (before, after) =>
    ∀ bytes values stack result, bytes.length = immediateSize op →
      decodeImmediates op bytes = some values → immediateEffect op values stack = some result →
      ∃ words kept rest,
        kept.map (fun group => (group.length : Int)) = keptCounts values before ∧
        keptCounts values after = keptCounts values before ∧
        stack.val = fillStack words before kept ++ rest ∧
        result.val = fillStack words after kept ++ rest

end EvmComputer
