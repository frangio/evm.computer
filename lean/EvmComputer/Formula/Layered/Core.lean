import Mathlib.Data.Fin.Tuple.Basic

namespace EvmComputer.Formula

inductive Ty where
  | num | bool | unit
  deriving DecidableEq

abbrev Ty.denote : Ty → Type
  | .num => Int
  | .bool => Bool
  | .unit => Unit

abbrev Context := List (String × Ty)

inductive Var : Context → Ty → Type where
  | here : Var ((x, t) :: Γ) t
  | there : Var Γ t → Var ((x, s) :: Γ) t

inductive Locals : Context → Type where
  | nil : Locals []
  | cons : t.denote → Locals Γ → Locals ((x, t) :: Γ)

def Var.eval : Var Γ t → Locals Γ → t.denote
  | .here, .cons a _ => a
  | .there v, .cons _ locals => v.eval locals

variable (Op : (args : List Ty) → (result : Ty) → Type) (Ref : Type)

inductive Expr : Context → Ty → Type where
  | unit : Expr Γ .unit
  | num : Nat → Expr Γ .num
  | bool : Bool → Expr Γ .bool
  | var : Var Γ t → Expr Γ t
  | op : Op ts t → ((i : Fin ts.length) → Expr Γ ts[i]) → Expr Γ t
  | bind (x : String) : Expr Γ s → Expr ((x, s) :: Γ) t → Expr Γ t
  | seq : Expr Γ .unit → Expr Γ t → Expr Γ t
  | ite : Expr Γ .bool → Expr Γ t → Expr Γ t → Expr Γ t
  | addTo : Ref → Expr Γ .num → Expr Γ .unit
  | subtractFrom : Ref → Expr Γ .num → Expr Γ .unit

abbrev Env := ∀ ⦃ts t⦄, Op ts t → ((i : Fin ts.length) → ts[i].denote) → t.denote

variable {Op Ref} [DecidableEq Ref] (env : Env Op)

def inOrder [Monad m] : ∀ {n} {α : Fin n → Type}, (∀ i, m (α i)) → m (∀ i, α i)
  | 0, _, _ => pure nofun
  | _ + 1, _, actions => do
    let first ← actions 0
    let rest ← inOrder fun i => actions i.succ
    pure (Fin.cons first rest)

namespace Expr

def eval : Expr Op Ref Γ t → Locals Γ → StateM (Ref → Int) t.denote
  | .unit, _ => pure ()
  | .num n, _ => pure (n : Int)
  | .bool b, _ => pure b
  | .var v, locals => pure (v.eval locals)
  | .op f args, locals => do
    let values ← inOrder fun i => (args i).eval locals
    pure (env f values)
  | .bind _ a b, locals => do
    let value ← a.eval locals
    b.eval (.cons value locals)
  | .seq a b, locals => do
    a.eval locals
    b.eval locals
  | .ite c a b, locals => do
    if ← c.eval locals then a.eval locals else b.eval locals
  | .addTo r a, locals => do
    let n ← a.eval locals
    modify fun totals => Function.update totals r (totals r + n)
  | .subtractFrom r a, locals => do
    let n ← a.eval locals
    modify fun totals => Function.update totals r (totals r - n)

def value (e : Expr Op Ref Γ t) (locals : Locals Γ) : t.denote :=
  ((e.eval env locals).run 0).run.1

def total (e : Expr Op Ref Γ t) (locals : Locals Γ) (ref : Ref) : Int :=
  ((e.eval env locals).run 0).run.2 ref

end Expr

end EvmComputer.Formula
