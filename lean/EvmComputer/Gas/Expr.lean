module

public import EvmComputer.Gas.Syntax
public import Mathlib.Data.Nat.Log

/-!
# Evaluation of the gas language

Integer evaluation of `Expr` in an environment `Env` of term values.
-/

@[expose] public section

namespace EvmComputer.Gas

/-- `C(a) = 3 × a + ⌊a × a / 512⌋`, the price of `a` words of memory, on integers. -/
def memPrice (a : Int) : Int := 3 * a + a * a / 512

/-- 1 when a condition holds, and 0 otherwise. -/
def ofBool (b : Bool) : Int := if b then 1 else 0

mutual

/-- The value of a cost when the terms have the values `env`. -/
def Expr.eval (env : Env) : Expr → Int
  | .num n => n
  | .term t => env t
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .divFloor a b => a.eval env / b.eval env
  | .divCeil a b => -(-a.eval env / b.eval env)
  | .log256 a => Nat.clog 256 (a.eval env).toNat
  | .log2 a => Nat.log 2 (a.eval env).toNat
  | .max a b => Max.max (a.eval env) (b.eval env)
  | .ite a c => if c.eval env ≠ 0 then a.eval env else 0
  | .eq a b => ofBool (a.eval env = b.eval env)
  | .ne a b => ofBool (a.eval env ≠ b.eval env)
  | .lt a b => ofBool (a.eval env < b.eval env)
  | .le a b => ofBool (a.eval env ≤ b.eval env)
  | .and a b => ofBool (a.eval env ≠ 0 ∧ b.eval env ≠ 0)
  | .or a b => ofBool (a.eval env ≠ 0 ∨ b.eval env ≠ 0)
  | .not a => ofBool (a.eval env = 0)
  | .mem ranges =>
    let before : Int := (env .msize : Int) / 32
    memPrice (Expr.memWords env before ranges) - memPrice before

/-- The words that memory grows to from `words` for the ranges: the furthest end of a range of
size not 0, rounded up to words. -/
def Expr.memWords (env : Env) (words : Int) : List (Expr × Expr) → Int
  | [] => words
  | (o, s) :: rest =>
    let size := s.eval env
    let end_ := if size ≠ 0 then -(-(o.eval env + size) / 32) else 0
    Expr.memWords env (Max.max words end_) rest

end

/-- The value of a refund, when the child of the step adds `child`. -/
def Refund.eval (env : Env) (child : Int) : Refund → Int
  | .own e => e.eval env
  | .child => child

/-- The value of a state gas, when the child of the step uses `child` and `succeeds` says whether there
is a child that succeeds. -/
def StateGas.eval (env : Env) (child : Int) (succeeds : Bool) : StateGas → Int
  | .own e => e.eval env
  | .child e => (if succeeds then e.eval env else 0) + child

end EvmComputer.Gas
