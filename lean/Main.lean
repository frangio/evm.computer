import Lean.Data.Json
import EvmComputer.Instructions.Data
import EvmComputer.Gas.Wasm.Emit

/-!
Writes the instruction list as JSON: `lake exe instructions <path>`.

The proofs in `EvmComputer.Instructions` cover each field of `entries`, and those in
`EvmComputer.Gas.Wasm` the calculator's WAT text, once `Gas.watMatches` passes.
This file only puts them in JSON.
-/

open Lean EvmComputer

def Entry.toJson (e : Entry) : Json :=
  let calculator := e.calculator.map fun inputs => Json.mkObj [("inputs", Json.arr
    (inputs.map fun (name, fact) => Json.mkObj [("name", name), ("fact", fact)]).toArray)]
  Json.mkObj [("code", e.code), ("name", e.name), ("fork", e.fork),
    ("inputs", Lean.toJson e.inputs), ("outputs", Lean.toJson e.outputs),
    ("gas", e.gas), ("calculator", Lean.toJson calculator),
    ("halts", Lean.toJson (e.halts.map fun (need, cond) =>
      Json.mkObj [("need", need), ("when", cond)])),
    ("gasRange", Lean.toJson (e.gasRange.map fun (lo, hi) =>
      Json.mkObj [("min", lo), ("max", Lean.toJson hi)]))]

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
    ("gas", Json.mkObj [("wat", Gas.gasWat gasFormulas)])]
  IO.FS.writeFile path (json.pretty ++ "\n")
  return 0
