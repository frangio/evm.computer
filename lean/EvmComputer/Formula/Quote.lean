import EvmComputer.Formula.Parse
import EvmComputer.Formula.Print
import Lean.Elab.Tactic

/-! `formula% "text"` is the formula that the text parses to. The printer must give the same text back. -/

namespace EvmComputer.Formula.Quote

open Lean

deriving instance Repr for Read, Short, CostRef

def constant (repr : Std.Format) : Lean.Expr := .const repr.pretty.toName []

def ty : Ty → Lean.Expr
  | .num => mkConst ``Ty.num
  | .bool => mkConst ``Ty.bool
  | .unit => mkConst ``Ty.unit

variable (outer : Lean.Expr)

def scope (Γ : Scope) : Lean.Expr :=
  Γ.foldr (fun s Γ => mkApp3 (.const ``List.cons [0]) (mkConst ``Ty) (ty s) Γ) outer

def var : Var Γ t → Lean.Expr
  | .here (t := t) (Γ := Γ) => mkApp2 (mkConst ``Var.here) (ty t) (scope outer Γ)
  | .there (Γ := Γ) (t := t) (s := s) v => mkApp4 (mkConst ``Var.there) (scope outer Γ) (ty t) (ty s) (var v)

def name : Name n t → Lean.Expr
  | .read r => mkApp3 (mkConst ``Name.read) (mkRawNatLit n) (ty t) (constant (repr r))
  | .short s => mkApp2 (mkConst ``Name.short) (mkRawNatLit n) (constant (repr s))

def binary (op : Binary t) : Lean.Expr := mkConst <| match op with
  | .add => ``Binary.add | .sub => ``Binary.sub | .mul => ``Binary.mul | .div => ``Binary.div
  | .pow => ``Binary.pow | .bitAnd => ``Binary.bitAnd | .lt => ``Binary.lt | .gt => ``Binary.gt | .eq => ``Binary.eq

def vector (type : Lean.Expr) (args : List Lean.Expr) : Lean.Expr :=
  (args.foldr (fun a (n, v) =>
    (n + 1, mkApp4 (.const ``Matrix.vecCons [0]) type (mkNatLit n) a v))
    (0, .app (.const ``Matrix.vecEmpty [0]) type)).2

partial def expr (Ref : Lean.Expr) (ref : R → Lean.Expr) {Γ : Scope} {t : Ty} (e : Expr Name R Γ t) : Lean.Expr :=
    let h (c : Lean.Name) (Γ : Scope) := mkApp3 (mkConst c) (mkConst ``Name) Ref (scope outer Γ)
    match e with
    | .unit => h ``Expr.unit Γ
    | .num n => mkApp (h ``Expr.num Γ) (mkNatLit n)
    | .bool b => mkApp (h ``Expr.bool Γ) (toExpr b)
    | .var v => mkApp2 (h ``Expr.var Γ) (ty t) (var outer v)
    | .read (n := n) r args => mkApp4 (mkApp3 (mkConst ``Expr.read) (mkConst ``Name) Ref (mkRawNatLit n))
        (ty t) (scope outer Γ) (name r)
        (vector (mkApp4 (mkConst ``Expr) (mkConst ``Name) Ref (scope outer Γ) (ty .num))
          ((List.finRange n).map fun i => expr Ref ref (args i)))
    | .log2 a => mkApp (h ``Expr.log2 Γ) (expr Ref ref a)
    | .binary op a b => mkApp3 (mkApp4 (mkConst ``Expr.binary) (mkConst ``Name) Ref (ty t) (scope outer Γ)) (binary op) (expr Ref ref a) (expr Ref ref b)
    | .bind (s := s) a b => mkApp4 (h ``Expr.bind Γ) (ty s) (ty t) (expr Ref ref a) (expr Ref ref b)
    | .seq a b => mkApp3 (h ``Expr.seq Γ) (ty t) (expr Ref ref a) (expr Ref ref b)
    | .ite c a b => mkApp4 (h ``Expr.ite Γ) (ty t) (expr Ref ref c) (expr Ref ref a) (expr Ref ref b)
    | .addTo r a => mkApp2 (h ``Expr.addTo Γ) (ref r) (expr Ref ref a)

def costRef : CostRef → Lean.Expr := fun r => constant (repr r)


def output (arity : Lean.Expr) : Output n → Lean.Expr
  | .num e => mkApp2 (mkConst ``Output.num) arity (expr outer (mkConst ``Empty) nofun e)
  | .bool e => mkApp2 (mkConst ``Output.bool) arity (expr outer (mkConst ``Empty) nofun e)

open Lean Meta Elab

def listType (α : Lean.Name) (as : List Lean.Expr) : Lean.Expr :=
  as.foldr (mkApp3 (.const ``List.cons [0]) (mkConst α)) (.app (.const ``List.nil [0]) (mkConst α))

partial def literals (names : Lean.Expr) : MetaM (Option (List String)) := do
  match (← whnf names).getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, x, xs]) =>
    let .lit (.strVal x) ← whnf x | return none
    return (← literals xs).map (x :: ·)
  | _ => return none

def letNames : List Parse.Token → List String
  | .word "let" :: .word x :: ts => x :: letNames ts
  | _ :: ts => letNames ts
  | [] => []

def quoteNamed (names : List String) (text : String) (parsed : Option α)
    (print : Named α → String) (quote : α → Lean.Expr) (type : Lean.Expr) : MetaM Lean.Expr := do
  let some formula := parsed | throwError "the text does not parse:\n{text}"
  let named := ⟨letNames (Parse.tokens text.toList), formula⟩
  unless print named = text do
    throwError "the formula prints as another text:\n{print named}"
  return mkApp3 (mkConst ``Named.mk) type
    (listType ``String (named.lets.map mkStrLit)) (quote formula)

elab:max "formula%" text:str : term <= expected => do
  let expected ← Term.tryPostponeIfHasMVars expected "the kind of formula is not known"
  let (``Named, #[type]) := expected.getAppFnArgs
    | throwError "not a type of formulas: {expected}"
  let (kind, #[arity]) := type.getAppFnArgs | throwError "not a kind of formula: {type}"
  let names ← match arity.getAppFnArgs with
    | (``List.length, #[_, names]) => literals names
    | _ => pure none
  let outer := if names.isSome then .app (.const ``List.nil [0]) (mkConst ``Ty)
    else mkApp (mkConst ``Operands) arity
  let names := names.getD []
  let text := text.getString
  match kind with
  | ``Cost =>
    quoteNamed names text (Parse.cost names text.toList) (Print.cost names)
      (expr outer (mkConst ``CostRef) costRef) type
  | ``Halt =>
    quoteNamed names text (Parse.halt names text.toList) (Print.halt names)
      (expr outer (mkConst ``Empty) nofun) type
  | ``Output =>
    quoteNamed names text (Parse.output names text.toList) (Print.output names)
      (output outer (if names.isEmpty then arity else mkNatLit names.length)) type
  | _ => throwError "not a kind of formula: {type}"

end EvmComputer.Formula.Quote

namespace EvmComputer.Formula

open Lean Meta Elab

def evaluated (e : Lean.Expr) (evaluate : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let (``Option.some, #[type, value]) := (← whnf e).getAppFnArgs | throwError "none: {e}"
  let result := mkApp2 (.const ``Option.some [0]) type (← evaluate value)
  let name ← mkAuxLemma [] (mkApp3 (.const ``Eq [1]) (mkApp (.const ``Option [0]) type) e result)
    (mkApp2 (.const ``Eq.refl [1]) (mkApp (.const ``Option [0]) type) result)
  return mkConst name

def closed (e : Term) : TermElabM Lean.Expr := do
  let e ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- A proof that a closed option is `some` of its normal form. -/
elab "reduced%" e:term:max : term => do evaluated (← closed e) reduce

/-- A proof that a closed option of a formula is `some` of that formula, as the table has it. -/
elab "found%" e:term:max : term => do evaluated (← closed e) whnf

end EvmComputer.Formula
