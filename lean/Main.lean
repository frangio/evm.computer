import Lean.Data.Json
import EvmComputer.Instructions.Data
import EvmComputer.Gas.Wasm.Emit

/-!
Writes the instruction and precompile lists as JSON: `lake exe instructions <path>`.

The proofs in `EvmComputer.Instructions` cover each field of `entries` and `precompileEntries`, and those in
`EvmComputer.Gas.Wasm` the calculator's WAT text, once `Gas.watMatches` passes.
This file only puts them in JSON.
-/

open Lean EvmComputer

/-- The inputs of a calculator function, and the function's name when it is not the mnemonic's. -/
def calculatorJson (inputs : List (String × Bool)) (function : List (String × Json)) : Json :=
  Json.mkObj (function ++ [("inputs", Json.arr
    (inputs.map fun (name, fact) => Json.mkObj [("name", name), ("fact", fact)]).toArray)])

def haltsJson (halts : Option (String × String)) : Json :=
  Lean.toJson (halts.map fun (need, cond) => Json.mkObj [("need", need), ("when", cond)])

def rangeJson (range : Option (Nat × Option Nat)) : Json :=
  Lean.toJson (range.map fun (lo, hi) => Json.mkObj [("min", lo), ("max", Lean.toJson hi)])

def Era.toJson (e : Era) : Json :=
  Json.mkObj [("fork", e.fork), ("changes", Lean.toJson e.changes), ("gas", e.gas),
    ("refund", Lean.toJson e.refund), ("state", Lean.toJson e.state),
    ("calculator", Lean.toJson (e.calculator.map (calculatorJson · [("function", e.function)]))),
    ("halts", haltsJson e.halts), ("gasRange", rangeJson e.gasRange)]

/-- The words before and after: the names, or for an opcode whose immediates say how deep its words are,
the parts of its drawing, with `kept` for a number of unchanged words. -/
def stackJson (e : Entry) : Json × Json :=
  let part : String × Bool → Json
    | (count, true) => Json.mkObj [("kept", count)]
    | (name, false) => name
  match e.immediateStack with
  | some (before, after) => (Json.arr (before.map part).toArray, Json.arr (after.map part).toArray)
  | none => (Lean.toJson e.inputs, Lean.toJson e.outputs)

/-- An entry, with its immediates and their limits when it has any. -/
def Entry.toJson (e : Entry) : Json :=
  let immediates := if e.immediates.isEmpty then [] else [("immediates", Lean.toJson e.immediates)]
  let limits := match e.immediateLimits with
    | none => []
    | some (values, first, last) => [("immediateLimits", Json.mkObj [("values", values),
        ("invalid", Json.mkObj [("first", first), ("last", last)])])]
  let fields : List (String × Json) := [("code", e.code), ("name", e.name), ("fork", e.fork),
    ("inputs", (stackJson e).1), ("outputs", (stackJson e).2),
    ("gas", e.gas), ("refund", Lean.toJson e.refund), ("state", Lean.toJson e.state),
    ("calculator", Lean.toJson (e.calculator.map (calculatorJson · []))),
    ("halts", haltsJson e.halts),
    ("gasRange", rangeJson e.gasRange),
    ("history", Json.arr (e.history.map Era.toJson).toArray)]
  Json.mkObj (fields ++ immediates ++ limits)

/-- A layout's fields, each with its size as a number of bytes or the name of a number, and with
its note when it has one; whether they repeat; and its note when it has one. -/
def layoutJson (l : Precompiles.Layout) : Json :=
  let field (f : Precompiles.Field) := Json.mkObj ([("name", Json.str f.name),
    ("size", match f.size with | .bytes n => Lean.toJson n | .named n => Json.str n)] ++
    (if f.note.isEmpty then [] else [("note", Json.str f.note)]))
  Json.mkObj ([("fields", Json.arr (l.fields.map field).toArray), ("repeated", Json.bool l.repeated)] ++
    (if l.note.isEmpty then [] else [("note", Json.str l.note)]))

def PrecompileEntry.toJson (e : PrecompileEntry) : Json :=
  Json.mkObj [("code", e.code), ("name", e.name), ("fork", e.fork),
    ("inputs", Lean.toJson e.inputs), ("gas", e.gas), ("refund", Lean.toJson e.refund), ("state", Lean.toJson e.state),
    ("calculator", Lean.toJson (e.calculator.map (calculatorJson · []))),
    ("callData", layoutJson e.callData), ("output", layoutJson e.output),
    ("history", Json.arr (e.history.map Era.toJson).toArray)]

/-- The EthLib commit that Lake pinned, from the manifest beside the lakefile. -/
def ethlibCommit : IO String := do
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let packages ← IO.ofExcept (manifest.getObjValAs? (Array Json) "packages")
  let some ethlib := packages.find? (·.getObjValAs? String "name" matches .ok "EthLib")
    | throw (IO.userError "lake-manifest.json has no EthLib package")
  IO.ofExcept (ethlib.getObjValAs? String "rev")

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: lake exe instructions <path>"; return 1
  -- The proofs cover the module that Talos's decoder reads from this text.
  unless Gas.watMatches gasFormulas do
    IO.eprintln "the WAT text does not decode to the proved module"; return 1
  let json := Json.mkObj [
    ("source", Json.mkObj [
      ("repository", "https://github.com/ethereum/EthLib"),
      ("commit", ← ethlibCommit)]),
    ("instructions", Json.arr (entries.map Entry.toJson).toArray),
    ("precompiles", Json.arr (precompileEntries.map PrecompileEntry.toJson).toArray),
    ("gas", Json.mkObj [("wat", Gas.gasWat gasFormulas)])]
  IO.FS.writeFile path (json.pretty ++ "\n")
  return 0
