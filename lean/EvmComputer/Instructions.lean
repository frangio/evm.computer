import Lean.Elab.BuiltinNotation
import EthLib.Execution.Evm.Op
import EthLib.Execution.Proofs.Evm.Op
import EthLib.Base.Hex
import EvmComputer.Gas
import EvmComputer.Gas.Parse
import EvmComputer.Gas.Wasm

/-!
# Instructions

The list of EVM instructions that the site shows, read from EthLib's `Op`.

EthLib gives each opcode its byte (`Op.toByte`) and the fork that adds it (`Op.since`).
The list comes from EthLib's decoder, and the mnemonics from the names of `Op`'s constructors.

`Describes e op` says what an entry means, through EthLib's own readers of hex and fork names.
The theorems state that every entry describes an opcode, that every opcode is described by
exactly one entry, which appears once, and that the names are distinct.

This is a plain file, not a module: `names_nodup` evaluates `Nat.repr` and `String` equality
in the kernel, and a module does not see those bodies of the Lean core.
-/

namespace EvmComputer

open EthLib.Base (Fork byteHexDigits hexBytes?)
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

/-- EthLib's hex reader reads the code of a byte back as that byte,
and the code has only digits and uppercase letters. -/
theorem hex_spec (b : UInt8) :
    hexBytes? (hex b).toList = some ⟨#[b]⟩ ∧ (hex b).toList.all (fun c => c.isDigit || c.isUpper) := by
  -- Check each of the 256 bytes.
  have all : ∀ n : Fin 256, hexBytes? (hex (UInt8.ofNat n)).toList = some ⟨#[UInt8.ofNat n]⟩ ∧
      (hex (UInt8.ofNat n)).toList.all (fun c => c.isDigit || c.isUpper) := by
    decide +kernel
  simpa using all ⟨b.toNat, b.toNat_lt⟩

/-- EthLib's lookup of a fork by its name reads the shown name back, once uncapitalized. -/
theorem forkName_spec (f : Fork) : Fork.ofName? (forkName f).decapitalize = some f := by
  cases f <;> decide +kernel

/-- The list is exhaustive: it holds every opcode. -/
theorem mem_all (op : Op) : op ∈ all :=
  List.mem_filterMap.mpr ⟨op.toByte.toNat, List.mem_range.mpr op.toByte.toNat_lt,
    by simp [Op.decode_toByte]⟩

/-- The list holds each opcode once. -/
theorem all_nodup : all.Nodup := by decide +kernel

/-- What an entry's gas fields mean: either the opcode has no formula yet, shown as `?`, or the
gas is the text of a formula that EthLib's interpreter pays at `gasFork`, and the calculator asks
for that formula's inputs. The text names one formula, by `gas_names_one_formula`. -/
def DescribesGas (e : Entry) (op : Op) : Prop :=
  let names := (inputs op).getD []
  (e.gas = "?" ∧ e.calculator = none) ∨
    ∃ g : Expr, g.WellFormed names.length ∧ g.text names = e.gas ∧ Gas.Means Gas.gasFork op g ∧
      e.calculator = some (calculatorInputs op names g)

/-- What an entry's error fields mean: either not described yet, or the texts of a gas need and
a condition such that the opcode halts with an error at `gasFork` exactly when its gas left is
below the need or the condition holds. -/
def DescribesHalts (e : Entry) (op : Op) : Prop :=
  let names := (inputs op).getD []
  e.halts = none ∨
    ∃ need cond : Expr, need.WellFormed names.length ∧ cond.WellFormed names.length ∧
      e.halts = some (need.text names, cond.text names) ∧ Gas.HaltsIff Gas.gasFork op need cond

/-- What an entry's gas range means: either not known yet, or the least and greatest gas that
steps of the opcode take at `gasFork`, not counting a child's, each taken by some step. -/
def DescribesRange (e : Entry) (op : Op) : Prop :=
  e.gasRange = none ∨ ∃ lo hi, e.gasRange = some (lo, hi) ∧ Gas.GasRange Gas.gasFork op lo hi

/-- What an entry means: EthLib's readers read its code and fork back as the opcode's byte and
fork, its name is the opcode's mnemonic, its inputs and outputs are the opcode's, and its gas
fields describe a formula that holds of the opcode, as do its error fields and gas range. -/
def Describes (e : Entry) (op : Op) : Prop :=
  hexBytes? e.code.toList = some ⟨#[op.toByte]⟩ ∧ e.name = mnemonic op ∧
    Fork.ofName? e.fork.decapitalize = some op.since ∧ e.inputs = inputs op ∧
    e.outputs = outputs op ∧ DescribesGas e op ∧ DescribesHalts e op ∧ DescribesRange e op

/-- The entry of an opcode describes it. -/
theorem describes_entry (op : Op) : Describes (entry op) op := by
  refine ⟨(hex_spec op.toByte).1, rfl, forkName_spec op.since, rfl, rfl, ?gas, ?halts, ?range⟩
  case range =>
    cases h : Gas.gasRange op with
    | none => exact .inl (by simp [entry, h])
    | some p => exact .inr ⟨p.1, p.2, by simp [entry, h], Gas.gasRange_spec (by simp [h])⟩
  case halts =>
    cases h : Gas.gasHalt op with
    | none => exact .inl (by simp [entry, h])
    | some p =>
      obtain ⟨need, cond⟩ := p
      exact .inr ⟨need, cond, (Gas.gasHalt_wellFormed h).1, (Gas.gasHalt_wellFormed h).2,
        by simp [entry, h], Gas.gasHalt_iff h⟩
  case gas =>
    cases h : gasCost op with
    | none => exact .inl ⟨by simp [entry, h], by simp [entry, h]⟩
    | some g =>
      exact .inr ⟨g, Gas.gasCost_wellFormed h, by simp [entry, h], Gas.gasCost_means h,
        by simp [entry, h]⟩

/-- The gas text of an opcode names one formula, so it has one meaning. -/
theorem gas_names_one_formula {op : Op} {g h : Expr}
    (hg : g.WellFormed ((inputs op).getD []).length)
    (hh : h.WellFormed ((inputs op).getD []).length)
    (e : g.text ((inputs op).getD []) = h.text ((inputs op).getD [])) : g = h := by
  have ok : Gas.NamesOk ((inputs op).getD []) := by
    cases hi : inputs op with
    | none => exact ⟨List.nodup_nil, by simp⟩
    | some names => exact inputs_namesOk hi
  exact Expr.text_injective ok hg hh e

/-- An entry describes at most one opcode. -/
theorem Describes.unique {e : Entry} {x y : Op} (hx : Describes e x) (hy : Describes e y) :
    x = y :=
  Op.toByte_injective (by simpa using hx.1.symm.trans hy.1)

/-- Soundness: every entry describes an opcode. -/
theorem entries_sound {e : Entry} (h : e ∈ entries) : ∃ op, Describes e op := by
  obtain ⟨op, -, rfl⟩ := List.mem_map.mp h
  exact ⟨op, describes_entry op⟩

/-- Completeness: every opcode has an entry that describes it. -/
theorem entries_complete (op : Op) : ∃ e ∈ entries, Describes e op :=
  ⟨entry op, List.mem_map_of_mem (mem_all op), describes_entry op⟩

/-- Only one entry describes each opcode. -/
theorem entries_describe_once {op : Op} {a b : Entry} (ha : a ∈ entries) (hb : b ∈ entries)
    (da : Describes a op) (db : Describes b op) : a = b := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
  rw [(describes_entry x).unique da, (describes_entry y).unique db]

/-- No entry appears twice. -/
theorem entries_nodup : entries.Nodup :=
  List.Pairwise.map entry
    (fun x y ne eq => ne ((describes_entry x).unique (eq ▸ describes_entry y))) all_nodup

/-- No two entries share a name. -/
theorem names_nodup : (entries.map Entry.name).Nodup := by
  rw [entries, List.map_map]
  decide +kernel

/-! ## The calculator -/

/-- The formulas that the calculator's module compiles, each named by its opcode's mnemonic. -/
def gasFormulas : List (String × (Nat → Bool) × Expr) :=
  all.filterMap fun op => (gasCost op).map (mnemonic op, Gas.addressOperand op, ·)

/-- The calculator's module exports one function per formula, under its opcode's mnemonic. -/
theorem gasFormulas_names_nodup : (gasFormulas.map (·.1)).Nodup := by
  have names : (all.map mnemonic).Nodup := by
    have := names_nodup
    rwa [entries, List.map_map] at this
  have sub : ∀ l : List Op,
      ((l.filterMap fun op => (gasCost op).map (mnemonic op, Gas.addressOperand op, ·)).map
        (·.1)).Sublist
        (l.map mnemonic) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      cases h : gasCost a <;> simp [List.filterMap_cons, h, ih, List.Sublist.cons]
  exact names.sublist (sub all)

/-- An opcode's calculator function: the function that the module exports under the opcode's
mnemonic is the formula's compiled function, so by `Gas.gasModule_runs` and
`Gas.gasModule_returns_eval` it returns the formula's value, or traps when a value leaves
[0, 2⁶³). -/
theorem calculator_function {op : Op} {g : Expr} (h : gasCost op = some g) :
    ∃ k, gasFormulas[k]? = some (mnemonic op, Gas.addressOperand op, g) ∧
      (Gas.gasModule gasFormulas).findExport (mnemonic op) = some k := by
  have mem : (mnemonic op, Gas.addressOperand op, g) ∈ gasFormulas :=
    List.mem_filterMap.mpr ⟨op, mem_all op, by simp [h]⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨k, hk, Gas.gasModule_findExport gasFormulas_names_nodup hk⟩

end EvmComputer
