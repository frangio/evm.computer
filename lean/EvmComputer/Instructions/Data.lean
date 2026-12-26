module

meta import Lean.Elab.BuiltinNotation
public import EthLib.Execution.Evm.Op
public import EthLib.Base.Hex
public import EvmComputer.Operands.Data
public import EvmComputer.Gas.AmsterdamTable
public import EvmComputer.Precompiles.Data
public import EvmComputer.Behavior.Data

/-!
# Instruction data

The list of EVM instructions that the site shows, read from EthLib's `Op`, together with each
opcode's mnemonic, hex code, introducing fork, operands, gas formula, refund, state gas, error
condition, gas range, calculator inputs, and history; and the precompiles that the site shows, from
EthLib's table. A history is the forks that changed the gas formula, the error condition, the refund,
the state gas or the behavior.
-/

@[expose] public section

namespace EvmComputer

open EthLib.Base (Fork byteHexDigits)
open EthLib.Execution.Evm (Op)
open Gas (Expr Cost)

/-- Every opcode, in the order of its byte: each byte that EthLib decodes. -/
def all : List Op := (List.range 256).filterMap fun b => Op.decode (UInt8.ofNat b)

/-- The uppercase mnemonic of an opcode, such as `PUSH1`.

It is the name of the constructor, read when this file compiles, followed by the number that the mnemonic gives to a family:
PUSH0 to PUSH32, DUP1 to DUP16, SWAP1 to SWAP16 and LOG0 to LOG4. -/
def mnemonic (op : Op) : String :=
  -- The names of `Op`'s constructors in uppercase, in order, so `Op.«return»` gives `RETURN`.
  let names : List String := by_elab do
    let .inductInfo info ← Lean.getConstInfo ``Op | throwError "Op is not an inductive type"
    return Lean.toExpr (info.ctors.map (·.getString!.toUpper))
  let base := names.getD op.ctorIdx ""
  match op with
  | .push n => s!"{base}{n.val}"
  | .dup n => s!"{base}{n.val + 1}"
  | .swap n => s!"{base}{n.val + 1}"
  | .log n => s!"{base}{n.val}"
  | _ => base

/-- A byte as two uppercase hex digits, such as `5F`: EthLib's digits, in uppercase. -/
def hex (b : UInt8) : String := String.ofList ((byteHexDigits b).map Char.toUpper)

/-- A fork as the site shows it: EthLib's name of the fork, capitalized, such as `Shapella`. -/
def forkName (f : Fork) : String := f.name.capitalize

/-- The gas and errors of an opcode or a precompile at one fork, as the site shows them. -/
structure Rules where
  /-- The text of the formula of the execution gas, or `?` when there is none. -/
  gas : String
  /-- The text of the refund that the step adds, or none when there is no formula. -/
  refund : Option String
  /-- The text of the state gas that the step uses, or none when there is no formula. It is `0` before
  Glamsterdam. -/
  state : Option String
  /-- The inputs of the formulas, in the order their calculator function takes them, each as
  its text and whether it is a fact; none when there is no formula. -/
  calculator : Option (List (String × Bool))
  /-- The text of the gas the step needs to go on, and of the opcode's own error condition, or
  none when not described yet. A precompile has none. -/
  halts : Option (String × String)
  deriving DecidableEq

/-- The rules from one fork until the next era. -/
structure Era extends Rules where
  fork : String
  /-- What the fork changed: `introduced` alone for the first era, and otherwise `gas` for the
  formula of the execution gas, `halts` for the opcode's own error condition, `refund` for the refund
  that it adds, `state` for the state gas that it uses, and `behavior` for what it does apart from gas. -/
  changes : List String
  /-- The name of the calculator's function for this era's gas, if it has one. -/
  function : String
  /-- The least and greatest execution gas at the fork, as in `Entry`, or none when not known. -/
  gasRange : Option (Nat × Option Nat)

/-! ## History -/

/-- What the site shows of an opcode or a precompile at each fork. -/
structure Timeline where
  name : String
  /-- The names of the operands, or of the numbers that a precompile reads. -/
  operands : List String
  /-- Which operands are addresses. -/
  address : Nat → Bool
  /-- The forks that the history covers, oldest first. -/
  forks : List Fork
  /-- The fork whose rules the site shows first. -/
  current : Fork
  gas : Fork → Option Cost
  halts : Fork → Option (Expr × Expr)
  range : Fork → Option (Nat × Option Nat)
  /-- The forks that change the behavior. -/
  behavior : List Fork

namespace Timeline

variable (t : Timeline)

/-- The rules at a fork. -/
def rules (fork : Fork) : Rules :=
  { gas := ((t.gas fork).map (·.execution.text t.operands)).getD "?",
    refund := (t.gas fork).map (·.refund.text t.operands),
    state := (t.gas fork).map (·.state.text t.operands),
    calculator := (t.gas fork).map fun g =>
      (g.inputs t.address).map fun i => (i.text t.operands, i.isFact),
    halts := (t.halts fork).map fun (need, cond) => (need.text t.operands, cond.text t.operands) }

/-- What a fork changed, from the rules before it, or none for the first fork. -/
def changes (before : Option Rules) (fork : Fork) : List String :=
  match before with
  | none => ["introduced"]
  | some before =>
    (if before.gas = (t.rules fork).gas then [] else ["gas"]) ++
      (if before.halts.map (·.2) = (t.rules fork).halts.map (·.2) then [] else ["halts"]) ++
        (if before.refund = (t.rules fork).refund then [] else ["refund"]) ++
          (if before.state = (t.rules fork).state then [] else ["state"]) ++
            if fork ∈ t.behavior then ["behavior"] else []

/-- The forks of a list that start an era, with what each changed: those whose rules are not the
rules before them, or that change the behavior. -/
def erasFrom (before : Option Rules) : List Fork → List (Fork × List String)
  | [] => []
  | fork :: rest =>
    if before = some (t.rules fork) ∧ fork ∉ t.behavior then erasFrom before rest
    else (fork, t.changes before fork) :: erasFrom (some (t.rules fork)) rest

/-- The forks that start an era, oldest first, with what each changed. -/
def eras : List (Fork × List String) := t.erasFrom none t.forks

/-- Whether the gas at a fork is that at the current one: the texts and the inputs are. -/
def isCurrent (fork : Fork) : Bool :=
  (t.rules fork).gas = (t.rules t.current).gas ∧
    (t.rules fork).refund = (t.rules t.current).refund ∧
    (t.rules fork).state = (t.rules t.current).state ∧
    (t.rules fork).calculator = (t.rules t.current).calculator

/-- The name of the function of the gas at another fork, such as `SLOAD@Istanbul`. -/
def otherName (fork : Fork) : String := t.name ++ "@" ++ forkName fork

/-- The name of the calculator's function for the rules at a fork: the plain name when the
gas is that at the current fork. -/
def functionName (fork : Fork) : String :=
  if t.isCurrent fork then t.name else t.otherName fork

/-- The era that starts at a fork. -/
def era (start : Fork × List String) : Era :=
  { t.rules start.1 with
    fork := forkName start.1, changes := start.2, function := t.functionName start.1,
    gasRange := t.range start.1 }

/-- The eras, oldest first. -/
def history : List Era := t.eras.map t.era

/-- The costs of the eras whose gas is not that at the current fork, each with its name. -/
def otherFormulas : List (String × (Nat → Bool) × Cost) :=
  t.eras.filterMap fun (fork, _) =>
    if t.isCurrent fork then none
    else (t.gas fork).map (t.otherName fork, t.address, ·)

end Timeline

/-- Every fork, oldest first. -/
def forks : List Fork := (List.range (Fork.last.ctorIdx + 1)).map Fork.ofNat

/-- The forks that a history covers: from the fork that adds the opcode or the precompile to the last,
Glamsterdam. -/
def coveredForks (since : Fork) : List Fork := forks.filter (since ≤ ·)

/-- The fork whose rules the site shows first for what `since` adds: `gasFork`, or `since` for what
Glamsterdam adds. -/
def shownFork (since : Fork) : Fork := if since ≤ Gas.gasFork then Gas.gasFork else since

/-- The timeline of an opcode. -/
def opTimeline (op : Op) : Timeline :=
  { name := mnemonic op, operands := (inputs op).getD [], address := Gas.addressOperand op,
    forks := coveredForks op.since, current := shownFork op.since,
    gas := (Gas.costAt · op), halts := (Gas.haltAt · op),
    range := (Gas.rangeAt · op), behavior := Behavior.behaviorForks op }

/-! ## Entries -/

/-- One instruction as the site shows it, with each field as the JSON writes it. Its rules are those
of `shownFork`. -/
structure Entry extends Rules where
  code : String
  name : String
  fork : String
  /-- The names of the immediates, in order. -/
  immediates : List String
  /-- The condition that the immediates meet, and the first and the last byte that encode none, as hex,
  or none when all bytes encode immediates. -/
  immediateLimits : Option (String × String × String)
  /-- The names of the operands, top first, or none when their number depends on an
  immediate byte. -/
  inputs : Option (List String)
  /-- The texts of the words it leaves, top first, or none when `inputs` is none. -/
  outputs : Option (List String)
  /-- When `inputs` is none, the stack before and after, top first: each part as the name of a word, or as
  the number of words that stay as they are, with whether it is such a number. -/
  immediateStack : Option (List (String × Bool) × List (String × Bool))
  /-- At `shownFork`, the least execution gas of a step that goes on, and the greatest or none when some step takes at
  least 2^64, not counting a child's gas; none when not known yet. -/
  gasRange : Option (Nat × Option Nat)
  /-- The eras of the instruction, oldest first. -/
  history : List Era

/-- A part of the stack as its text, and whether that is a number of unchanged words. -/
def StackPart.text (names : List String) : StackPart → String × Bool
  | .word name => (name, false)
  | .kept count => (count.text names, true)

/-- The entry of an opcode: EthLib's byte and fork, the mnemonic, the rules, and the history. -/
def entry (op : Op) : Entry :=
  { (opTimeline op).rules (shownFork op.since) with
    code := hex op.toByte, name := mnemonic op, fork := forkName op.since,
    immediates := immediates op,
    immediateLimits := (immediateLimits op).map fun l =>
      (l.values.text (immediates op), hex l.firstInvalid, hex l.lastInvalid),
    inputs := inputs op, outputs := outputs op,
    immediateStack := (immediateStack op).map fun (before, after) =>
      (before.map (·.text (immediates op)), after.map (·.text (immediates op))),
    gasRange := Gas.rangeAt (shownFork op.since) op, history := (opTimeline op).history }

/-- The entries that the exporter writes, one per opcode. -/
def entries : List Entry := all.map entry

/-! ## Precompiles -/

/-- One precompile as the site shows it, with each field as the JSON writes it. Its rules are those
of `gasFork`. -/
structure PrecompileEntry extends Rules where
  /-- The address, in uppercase hex without `0x`, at least two digits, such as `0A` or `100`. -/
  code : String
  name : String
  fork : String
  /-- The names of the numbers that the gas formula reads from the call data. -/
  inputs : List String
  /-- The fields of the call data and of the output. -/
  callData : Precompiles.Layout
  output : Precompiles.Layout
  /-- The eras of the precompile, oldest first. -/
  history : List Era

/-- An address in uppercase hex, at least two digits. -/
def addressHex (a : Nat) : String :=
  let digits := (Nat.toDigits 16 a).map Char.toUpper
  String.ofList (List.replicate (2 - digits.length) '0' ++ digits)

/-- The timeline of the precompile at an address. It reads no address and adds no refund and
uses no state gas. -/
def precompileTimeline (a : Nat) : Timeline :=
  { name := Precompiles.name a, operands := Precompiles.inputs a, address := fun _ => false,
    forks := ((Precompiles.since a).map coveredForks).getD [], current := Gas.gasFork,
    gas := fun fork =>
      (Precompiles.gasCost fork a).map ({ execution := ·, refund := .own (.num 0) }),
    halts := fun _ => none, range := fun _ => none, behavior := Precompiles.behaviorForks a }

/-- The entry of the precompile at an address: its address, its EIP name, the fork that adds it,
its rules, the fields of its call data and output, and its history. -/
def precompileEntry (a : Nat) : PrecompileEntry :=
  { (precompileTimeline a).rules Gas.gasFork with
    code := addressHex a, name := Precompiles.name a,
    fork := ((Precompiles.since a).map forkName).getD "", inputs := Precompiles.inputs a,
    callData := Precompiles.callData a, output := Precompiles.output a,
    history := (precompileTimeline a).history }

/-- The precompiles that the exporter writes, one per address of EthLib's table. -/
def precompileEntries : List PrecompileEntry := Precompiles.addresses.map precompileEntry

/-! ## The calculator -/

/-- The timelines of the opcodes, then of the precompiles. -/
def timelines : List Timeline :=
  all.map opTimeline ++ Precompiles.addresses.map precompileTimeline

/-- The costs that the calculator's module compiles: each one at its current fork, named by its opcode's
mnemonic or its precompile's name, then those of the other eras. -/
def gasFormulas : List (String × (Nat → Bool) × Cost) :=
  timelines.filterMap (fun t => (t.gas t.current).map (t.name, t.address, ·)) ++
    timelines.flatMap Timeline.otherFormulas

end EvmComputer
