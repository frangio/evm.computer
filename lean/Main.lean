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

/-- The inputs of a calculator, each with its text and whether it is a yes/no fact. -/
def calculatorJson (inputs : List (String × Bool)) : Json :=
  Json.mkObj [("inputs", Json.arr
    (inputs.map fun (name, fact) => Json.mkObj [("name", name), ("fact", fact)]).toArray)]

def Entry.toJson (e : Entry) : Json :=
  let calculator := e.calculator.map calculatorJson
  Json.mkObj [("code", e.code), ("name", e.name), ("fork", e.fork),
    ("inputs", Lean.toJson e.inputs), ("outputs", Lean.toJson e.outputs),
    ("gas", e.gas), ("calculator", Lean.toJson calculator),
    ("halts", Lean.toJson (e.halts.map fun (need, cond) =>
      Json.mkObj [("need", need), ("when", cond)])),
    ("gasRange", Lean.toJson (e.gasRange.map fun (lo, hi) =>
      Json.mkObj [("min", lo), ("max", Lean.toJson hi)]))]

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
    ("inputs", Lean.toJson e.inputs), ("gas", e.gas),
    ("calculator", Lean.toJson (e.calculator.map calculatorJson)),
    ("callData", layoutJson e.callData), ("output", layoutJson e.output)]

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
