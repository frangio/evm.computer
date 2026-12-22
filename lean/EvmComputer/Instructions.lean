import Lean.Elab.BuiltinNotation
import EthLib.Execution.Evm.Op
import EthLib.Execution.Proofs.Evm.Op
import EthLib.Base.Hex
import EvmComputer.Instructions.Data
import EvmComputer.Gas
import EvmComputer.Gas.Parse
import EvmComputer.Gas.Wasm
import EvmComputer.Precompiles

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

/-- EthLib's hex reader reads the code of a byte back as that byte,
and the code has only digits and uppercase letters. -/
theorem hex_spec (b : UInt8) :
    hexBytes? (hex b).toList = some ⟨#[b]⟩ ∧ (hex b).toList.all (fun c => c.isDigit || c.isUpper) := by
  have digit_ok : ∀ n : Fin 16,
      EthLib.Base.hexValue? (EthLib.Base.hexDigitChar n).toUpper = some (UInt8.ofNat n.val) ∧
      ((EthLib.Base.hexDigitChar n).toUpper.isDigit || (EthLib.Base.hexDigitChar n).toUpper.isUpper) = true := by
    decide +kernel
  let hi : Fin 16 := ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩
  let lo : Fin 16 := ⟨b.toNat % 16, by omega⟩
  have hlist : (hex b).toList =
      [(EthLib.Base.hexDigitChar hi).toUpper, (EthLib.Base.hexDigitChar lo).toUpper] := by
    simp [hex, byteHexDigits, hi, lo]
  rw [hlist]
  have ⟨hhi_v, hhi_c⟩ := digit_ok hi
  have ⟨hlo_v, hlo_c⟩ := digit_ok lo
  refine ⟨?_, by simp only [List.all_cons, List.all_nil, Bool.and_true, hhi_c, hlo_c]⟩
  simp only [hexBytes?, EthLib.Base.hexBytesFrom?, hhi_v, hlo_v]
  change some (ByteArray.empty.push (16 * UInt8.ofNat hi.val + UInt8.ofNat lo.val)) = some ⟨#[b]⟩
  have hb : 16 * UInt8.ofNat hi.val + UInt8.ofNat lo.val = b := by
    apply UInt8.toNat_inj.mp
    change (16 * (b.toNat / 16 % 256) % 256 + b.toNat % 16 % 256) % 256 = b.toNat
    have := b.toNat_lt
    omega
  rw [hb]
  rfl

private theorem decapitalize_capitalize {s : String}
    (h : ((s.toList.head?.map fun c => c.toUpper.toLower == c).getD true) = true) :
    s.capitalize.decapitalize = s := by
  apply String.toList_inj.mp
  cases hs : s.toList with
  | nil =>
    simp only [String.capitalize, String.decapitalize, String.Pos.Raw.set, String.Pos.Raw.get,
      String.toList_ofList, hs, String.Pos.Raw.utf8SetAux]
  | cons c cs =>
    simp only [hs, List.head?_cons, Option.map_some, Option.getD_some, beq_iff_eq] at h
    simp only [String.capitalize, String.decapitalize, String.Pos.Raw.set, String.Pos.Raw.get,
      String.toList_ofList, hs, String.Pos.Raw.utf8GetAux, String.Pos.Raw.utf8SetAux,
      ↓reduceIte, h]

/-- EthLib's lookup of a fork by its name reads the shown name back, once uncapitalized. -/
theorem forkName_spec (f : Fork) : Fork.ofName? (forkName f).decapitalize = some f := by
  have hdecap : (forkName f).decapitalize = f.name :=
    decapitalize_capitalize (by cases f <;> decide +kernel)
  rw [hdecap]
  cases f <;> decide +kernel

/-- The list is exhaustive: it holds every opcode. -/
theorem mem_all (op : Op) : op ∈ all :=
  List.mem_filterMap.mpr ⟨op.toByte.toNat, List.mem_range.mpr op.toByte.toNat_lt,
    by simp [Op.decode_toByte]⟩

private theorem nodup_filterMap {α β : Type} {f : α → Option β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a₁ a₂ b, a₁ ∈ l → a₂ ∈ l → f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨hna, hnl⟩ := List.nodup_cons.mp hl
    cases hf : f a with
    | none =>
      simp only [List.filterMap_cons_none hf]
      exact ih hnl (fun a₁ a₂ b h1 h2 => hinj a₁ a₂ b (.tail _ h1) (.tail _ h2))
    | some b =>
      simp only [List.filterMap_cons_some hf, List.nodup_cons]
      refine ⟨fun hb => ?_, ih hnl (fun a₁ a₂ b' h1 h2 => hinj a₁ a₂ b' (.tail _ h1) (.tail _ h2))⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      exact hna (hinj a a' b (.head _) (.tail _ ha') hf hfa' ▸ ha')

/-- The list holds each opcode once. -/
theorem all_nodup : all.Nodup := by
  refine nodup_filterMap List.nodup_range fun a₁ a₂ op h1 h2 hd1 hd2 => ?_
  have h1' : a₁ < 256 := List.mem_range.mp h1
  have h2' : a₂ < 256 := List.mem_range.mp h2
  have heq : UInt8.ofNat a₁ = UInt8.ofNat a₂ :=
    (Op.toByte_of_decode hd1).symm.trans (Op.toByte_of_decode hd2)
  have hnat := congrArg UInt8.toNat heq
  change a₁ % 256 = a₂ % 256 at hnat
  omega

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

private inductive MnemonicTree where
  | leaf (v : Option Op)
  | node (l r : MnemonicTree)

private def MnemonicTree.get : MnemonicTree → Nat → Option Op
  | .leaf v, _ => v
  | .node l r, k => if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)

private def mnemonicHash (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun acc b => (acc * 31 + b.toNat) % 1048576) 0

private def buildMnemonicTree (mkLeaf : Lean.Expr → Lean.Expr) (mkNone : Lean.Expr)
    (mkSome : Lean.Expr → Lean.Expr) : Nat → List (Nat × Lean.Expr) → Lean.MetaM Lean.Expr
  | _, [] => return mkLeaf mkNone
  | _, [(_, e)] => return mkLeaf (mkSome e)
  | 0, _ => throwError "hash collision in mnemonic_injective"
  | fuel + 1, xs => do
    let ls := xs.filterMap fun (h, e) => if h % 2 == 0 then some (h / 2, e) else none
    let rs := xs.filterMap fun (h, e) => if h % 2 == 1 then some (h / 2, e) else none
    return Lean.mkApp2 (Lean.mkConst ``MnemonicTree.node)
      (← buildMnemonicTree mkLeaf mkNone mkSome fuel ls)
      (← buildMnemonicTree mkLeaf mkNone mkSome fuel rs)

private theorem mnemonic_injective : Function.Injective mnemonic := by
  let tree : MnemonicTree := by_elab do
    let .inductInfo info ← Lean.getConstInfo ``Op | throwError "Op is not an inductive type"
    let mut items : List (Nat × Lean.Expr) := []
    let hash (s : String) : Nat :=
      s.toByteArray.data.toList.foldl (fun acc b => (acc * 31 + b.toNat) % 1048576) 0
    let mkFin (n i : Nat) : Lean.MetaM Lean.Expr :=
      Lean.Meta.mkAppM ``Fin.ofNat #[Lean.mkNatLit n, Lean.mkNatLit i]
    for ctor in info.ctors do
      let base := ctor.getString!.toUpper
      if ctor == ``Op.push then
        for i in List.range 33 do
          let e := Lean.mkApp (Lean.mkConst ctor) (← mkFin 33 i)
          items := (hash s!"{base}{i}", e) :: items
      else if ctor == ``Op.dup then
        for i in List.range 16 do
          let e := Lean.mkApp (Lean.mkConst ctor) (← mkFin 16 i)
          items := (hash s!"{base}{i + 1}", e) :: items
      else if ctor == ``Op.swap then
        for i in List.range 16 do
          let e := Lean.mkApp (Lean.mkConst ctor) (← mkFin 16 i)
          items := (hash s!"{base}{i + 1}", e) :: items
      else if ctor == ``Op.log then
        for i in List.range 5 do
          let e := Lean.mkApp (Lean.mkConst ctor) (← mkFin 5 i)
          items := (hash s!"{base}{i}", e) :: items
      else
        items := (hash base, Lean.mkConst ctor) :: items
    let opTy := Lean.mkConst ``Op
    let mkLeaf (e : Lean.Expr) := Lean.mkApp (Lean.mkConst ``MnemonicTree.leaf) e
    let mkNone := Lean.mkApp (Lean.mkConst ``Option.none [.zero]) opTy
    let mkSome (e : Lean.Expr) := Lean.mkApp2 (Lean.mkConst ``Option.some [.zero]) opTy e
    buildMnemonicTree mkLeaf mkNone mkSome 20 items
  have inv : ∀ op : Op, tree.get (mnemonicHash (mnemonic op)) = some op := by
    intro op
    cases op <;> first | (rename_i n; revert n; decide +kernel) | decide +kernel
  intro a b h
  exact Option.some.inj (by rw [← inv a, h, inv b])

/-- No two entries share a name. -/
theorem names_nodup : (entries.map Entry.name).Nodup := by
  rw [entries, List.map_map]
  exact List.Pairwise.map mnemonic (fun _ _ ne eq => ne (mnemonic_injective eq)) all_nodup

/-! ## Precompiles -/

open EthLib.Execution.Evm.Precompiles (ADDRESSES addedAt)

/-- What a precompile entry means: EthLib's lookup of a fork by name reads its fork back as the
fork that adds the precompile at the address, its name is the address's name, its call data and
output are the address's (`Precompiles.layout_bytes` checks their sizes), and its gas
fields describe a formula on the numbers that it reads from the call data that is EthLib's price
at `gasFork` (`Precompiles.PriceIs`). The text names one formula, by
`precompile_gas_names_one_formula`. -/
def DescribesPrecompile (e : PrecompileEntry) (a : Nat) : Prop :=
  (∃ f, addedAt a = some f ∧ Fork.ofName? e.fork.decapitalize = some f) ∧
    e.name = Precompiles.name a ∧ e.inputs = Precompiles.inputs a ∧
    e.callData = Precompiles.callData a ∧ e.output = Precompiles.output a ∧
    ((e.gas = "?" ∧ e.calculator = none) ∨
      ∃ g : Expr, g.WellFormed (Precompiles.inputs a).length ∧
        g.text (Precompiles.inputs a) = e.gas ∧ Precompiles.PriceIs a g ∧
        e.calculator = some ((g.inputs fun _ => false).map
          fun i => (i.text (Precompiles.inputs a), i.isFact)))

/-- Each formula names only the numbers that its precompile reads. -/
theorem precompile_gasCost_wellFormed {a : Nat} {g : Expr} (ha : a ∈ ADDRESSES)
    (h : Precompiles.gasCost a = some g) : g.WellFormed (Precompiles.inputs a).length := by
  simp only [ADDRESSES, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [Precompiles.gasCost, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Expr.WellFormed, Gas.Term.WellFormed, Precompiles.inputs, Precompiles.wordExpr,
      Precompiles.pairExpr, Precompiles.size, Precompiles.modexpExpr, Precompiles.complexityExpr,
      Precompiles.iterationsExpr, Precompiles.blake2fExpr]

/-- The entry of each precompile of EthLib's table describes it. -/
theorem describes_precompileEntry {a : Nat} (ha : a ∈ ADDRESSES) :
    DescribesPrecompile (precompileEntry a) a := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp
    ((EthLib.Execution.Evm.Precompiles.addedAt_isSome_iff a).mpr ha)
  refine ⟨⟨f, hf, by simp [precompileEntry, Precompiles.since_eq, hf, forkName_spec]⟩, rfl, rfl, rfl, rfl, ?_⟩
  cases h : Precompiles.gasCost a with
  | none => exact .inl ⟨by simp [precompileEntry, h], by simp [precompileEntry, h]⟩
  | some g =>
    exact .inr ⟨g, precompile_gasCost_wellFormed ha h, by simp [precompileEntry, h],
      Precompiles.gasCost_priceIs ha h, by simp [precompileEntry, h]⟩

/-- Every entry describes a precompile of EthLib's table, and every precompile has one, in the
order of the table, which lists each address once (`ADDRESSES`). -/
theorem precompileEntries_describe :
    precompileEntries.length = ADDRESSES.length ∧
      ∀ (k : Nat) (h : k < ADDRESSES.length),
        DescribesPrecompile
          (precompileEntries[k]'(by simpa [precompileEntries, Precompiles.addresses_eq] using h))
          ADDRESSES[k] :=
  ⟨by simp [precompileEntries, Precompiles.addresses_eq], fun k h => by
    simpa [precompileEntries, Precompiles.addresses_eq] using
      describes_precompileEntry (List.getElem_mem h)⟩

/-- The names of the numbers that a precompile's formula reads can name operands in its text. -/
theorem precompile_inputs_namesOk {a : Nat} (ha : a ∈ ADDRESSES) :
    Gas.NamesOk (Precompiles.inputs a) := by
  have all : (Precompiles.inputs a).all (fun n => isName n && !Gas.reserved.contains n) = true ∧
      (Precompiles.inputs a).Nodup := by
    simp only [ADDRESSES, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine ⟨all.2, fun n hn => ?_⟩
  have := List.all_eq_true.mp all.1 n hn
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨isName_spec this.1, by simpa using this.2⟩

/-- The gas text of a precompile names one formula, so it has one meaning. -/
theorem precompile_gas_names_one_formula {a : Nat} (ha : a ∈ ADDRESSES) {g h : Expr}
    (hg : g.WellFormed (Precompiles.inputs a).length)
    (hh : h.WellFormed (Precompiles.inputs a).length)
    (e : g.text (Precompiles.inputs a) = h.text (Precompiles.inputs a)) : g = h :=
  Expr.text_injective (precompile_inputs_namesOk ha) hg hh e

/-- No two precompiles share a name. -/
theorem precompile_names_nodup : (precompileEntries.map PrecompileEntry.name).Nodup := by
  rw [precompileEntries, List.map_map]
  decide +kernel

/-- No opcode's mnemonic is a precompile's name, checked one opcode at a time. -/
theorem mnemonic_not_precompile_name (op : Op) :
    mnemonic op ∉ precompileEntries.map PrecompileEntry.name := by
  rw [precompileEntries, List.map_map]
  cases op <;> first | (rename_i n; revert n; decide +kernel) | decide +kernel

/-- No two entries, of instructions or of precompiles, share a name: each name is one link of
the site and one function of the calculator. -/
theorem all_names_nodup :
    (entries.map Entry.name ++ precompileEntries.map PrecompileEntry.name).Nodup := by
  refine List.nodup_append.mpr ⟨names_nodup, precompile_names_nodup, fun x hx y hy hxy => ?_⟩
  rw [entries, List.map_map] at hx
  obtain ⟨op, -, rfl⟩ := List.mem_map.mp hx
  subst hxy
  exact mnemonic_not_precompile_name op hy

/-! ## The calculator -/

/-- The names of the formulas of a list are a sublist of the names of its elements. -/
theorem filterMap_names_sublist {α : Type} (l : List α) (name : α → String)
    (addr : α → Nat → Bool) (cost : α → Option Expr) :
    ((l.filterMap fun x => (cost x).map (name x, addr x, ·)).map (·.1)).Sublist (l.map name) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : cost a <;> simp [h, ih, List.Sublist.cons]

/-- The calculator's module exports one function per formula, under its opcode's mnemonic or its
precompile's name. -/
theorem gasFormulas_names_nodup : (gasFormulas.map (·.1)).Nodup := by
  have names := all_names_nodup
  rw [entries, precompileEntries, List.map_map, List.map_map] at names
  rw [gasFormulas, List.map_append]
  exact names.sublist ((filterMap_names_sublist _ _ _ _).append
    (filterMap_names_sublist _ _ _ _))

/-- An opcode's calculator function: the function that the module exports under the opcode's
mnemonic is the formula's compiled function, so by `Gas.gasModule_runs` and
`Gas.gasModule_returns_eval` it returns the formula's value, or traps when a value leaves
[0, 2⁶³). -/
theorem calculator_function {op : Op} {g : Expr} (h : gasCost op = some g) :
    ∃ k, gasFormulas[k]? = some (mnemonic op, Gas.addressOperand op, g) ∧
      (Gas.gasModule gasFormulas).findExport (mnemonic op) = some k := by
  have mem : (mnemonic op, Gas.addressOperand op, g) ∈ gasFormulas :=
    List.mem_append_left _ (List.mem_filterMap.mpr ⟨op, mem_all op, by simp [h]⟩)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨k, hk, Gas.gasModule_findExport gasFormulas_names_nodup hk⟩

/-- A precompile's calculator function: the function that the module exports under the
precompile's name is the formula's compiled function, with no input an address. -/
theorem precompile_calculator_function {a : Nat} {g : Expr} (ha : a ∈ ADDRESSES)
    (h : Precompiles.gasCost a = some g) :
    ∃ k, gasFormulas[k]? = some (Precompiles.name a, fun _ => false, g) ∧
      (Gas.gasModule gasFormulas).findExport (Precompiles.name a) = some k := by
  have mem : (Precompiles.name a, (fun _ => false : Nat → Bool), g) ∈ gasFormulas :=
    List.mem_append_right _ (List.mem_filterMap.mpr ⟨a, ha, by simp [h]⟩)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨k, hk, Gas.gasModule_findExport gasFormulas_names_nodup hk⟩

end EvmComputer
