import EvmComputer.Formula.Syntax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Log

namespace EvmComputer.Formula

abbrev Ty.Value : Ty → Type
  | .num => Int
  | .bool => Bool
  | .unit => Unit

inductive Env : Scope → Type where
  | nil : Env []
  | cons : t.Value → Env Γ → Env (t :: Γ)

def Var.value : Var Γ t → Env Γ → t.Value
  | .here, .cons x _ => x
  | .there v, .cons _ env => v.value env

def Binary.apply : Binary t → Int → Int → t.Value
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => Int.fdiv a b
  | .pow, a, b => a ^ b.toNat
  | .bitAnd, a, b => Int.land a b
  | .lt, a, b => decide (a < b)
  | .gt, a, b => decide (a > b)
  | .eq, a, b => decide (a = b)

abbrev Reads (Read : (arity : Nat) → (result : Ty) → Type) :=
  ∀ ⦃n t⦄, Read n t → (Fin n → Int) → t.Value

namespace Expr

variable (reads : Reads Read)

def value : Expr Read Ref Γ t → Env Γ → t.Value
  | .unit, _ => ()
  | .num n, _ => (n : Int)
  | .bool b, _ => b
  | .var v, env => v.value env
  | .read r args, env => reads r fun i => (args i).value env
  | .log2 a, env => (Nat.log 2 (Int.toNat (a.value env)) : Int)
  | .binary op a b, env => op.apply (a.value env) (b.value env)
  | .bind a b, env => b.value (.cons (a.value env) env)
  | .seq _ b, env => b.value env
  | .ite c a b, env => if c.value env then a.value env else b.value env
  | .addTo _ _, _ => ()

def added [DecidableEq Ref] (ref : Ref) : Expr Read Ref Γ t → Env Γ → Int
  | .unit, _ => 0
  | .num _, _ => 0
  | .bool _, _ => 0
  | .var _, _ => 0
  | .read _ args, env => ∑ i, (args i).added ref env
  | .log2 a, env => a.added ref env
  | .binary _ a b, env => a.added ref env + b.added ref env
  | .bind a b, env => a.added ref env + b.added ref (.cons (a.value reads env) env)
  | .seq a b, env => a.added ref env + b.added ref env
  | .ite c a b, env =>
    c.added ref env + if c.value reads env then a.added ref env else b.added ref env
  | .addTo r a, env => a.added ref env + if r = ref then a.value reads env else 0

end Expr

end EvmComputer.Formula
