import Lean.Elab.BuiltinNotation
import EthLib.Execution.Evm.Op
import EthLib.Base.Hex
import EvmComputer.Operands.Data
import EvmComputer.Gas.Table
import EvmComputer.Precompiles.Data

/-!
# Instruction data

The list of EVM instructions that the site shows, read from EthLib's `Op`, together with each
opcode's mnemonic, hex code, introducing fork, operands, gas formula, error condition, gas range,
and calculator inputs; and the precompiles that the site shows, from EthLib's table.
-/

namespace EvmComputer

open EthLib.Base (Fork byteHexDigits)
open EthLib.Execution.Evm (Op)
open Gas (Expr gasCost)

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

/-- One instruction as the site shows it, with each field as the JSON writes it. -/
structure Entry where
  code : String
  name : String
  fork : String
  /-- The names of the operands, top first, or none when their number depends on an
  immediate byte. -/
  inputs : Option (List String)
  /-- The texts of the words it leaves, top first, or none when `inputs` is none. -/
  outputs : Option (List String)
  /-- The text of the gas formula, or `?` when the opcode has none yet. -/
  gas : String
  /-- The inputs of the gas formula, in the order its calculator function takes them, each as
  its text and whether it is a fact; none when the opcode has no formula. -/
  calculator : Option (List (String × Bool))
  /-- The text of the gas the step needs to go on, and of the opcode's own error condition, or
  none when not described yet. -/
  halts : Option (String × String)
  /-- The least gas of a step that goes on, and the greatest or none when some step takes at
  least 2^64, not counting a child's gas; none when not known yet. -/
  gasRange : Option (Nat × Option Nat)

/-- The inputs of a formula as the calculator asks them: each term's text, and whether it is a
fact. -/
def calculatorInputs (op : Op) (names : List String) (g : Expr) : List (String × Bool) :=
  (g.inputs (Gas.addressOperand op)).map fun i => (i.text names, i.isFact)

/-- The entry of an opcode: EthLib's byte and fork, the mnemonic, and the gas formula. -/
def entry (op : Op) : Entry :=
  let names := (inputs op).getD []
  { code := hex op.toByte, name := mnemonic op, fork := forkName op.since,
    inputs := inputs op, outputs := outputs op,
    gas := ((gasCost op).map (·.text names)).getD "?",
    calculator := (gasCost op).map (calculatorInputs op names),
    halts := (Gas.gasHalt op).map fun (need, cond) => (need.text names, cond.text names),
    gasRange := Gas.gasRange op }

/-- The entries that the exporter writes, one per opcode. -/
def entries : List Entry := all.map entry

/-! ## Precompiles -/

/-- One precompile as the site shows it, with each field as the JSON writes it. -/
structure PrecompileEntry where
  /-- The address, in uppercase hex without `0x`, at least two digits, such as `0A` or `100`. -/
  code : String
  name : String
  fork : String
  /-- The names of the numbers that the gas formula reads from the call data. -/
  inputs : List String
  /-- The text of the gas formula, or `?` when the precompile has none yet. -/
  gas : String
  /-- The inputs of the gas formula, as for an instruction; none when it has no formula. -/
  calculator : Option (List (String × Bool))
  /-- The fields of the call data and of the output. -/
  callData : Precompiles.Layout
  output : Precompiles.Layout

/-- An address in uppercase hex, at least two digits. -/
def addressHex (a : Nat) : String :=
  let digits := (Nat.toDigits 16 a).map Char.toUpper
  String.ofList (List.replicate (2 - digits.length) '0' ++ digits)

/-- The entry of the precompile at an address: its address, its EIP name, the fork that adds it,
its gas formula, and the fields of its call data and output. A precompile reads no address, so no input is an address. -/
def precompileEntry (a : Nat) : PrecompileEntry :=
  let names := Precompiles.inputs a
  { code := addressHex a, name := Precompiles.name a,
    fork := ((Precompiles.since a).map forkName).getD "", inputs := names,
    gas := ((Precompiles.gasCost a).map (·.text names)).getD "?",
    calculator := (Precompiles.gasCost a).map fun g =>
      (g.inputs fun _ => false).map fun i => (i.text names, i.isFact),
    callData := Precompiles.callData a, output := Precompiles.output a }

/-- The precompiles that the exporter writes, one per address of EthLib's table. -/
def precompileEntries : List PrecompileEntry := Precompiles.addresses.map precompileEntry

/-- The formulas that the calculator's module compiles: each opcode's, named by its mnemonic,
then each precompile's, named by its name. -/
def gasFormulas : List (String × (Nat → Bool) × Expr) :=
  all.filterMap (fun op => (gasCost op).map (mnemonic op, Gas.addressOperand op, ·)) ++
    Precompiles.addresses.filterMap fun a =>
      (Precompiles.gasCost a).map (Precompiles.name a, fun _ => false, ·)

end EvmComputer
