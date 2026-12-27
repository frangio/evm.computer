import EvmComputer.Formula.Layered.Surface
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Log

namespace EvmComputer.Formula

inductive Operator : List Ty → Ty → Type where
  | add : Operator [.num, .num] .num
  | sub : Operator [.num, .num] .num
  | mul : Operator [.num, .num] .num
  | div : Operator [.num, .num] .num
  | ceilDiv : Operator [.num, .num] .num
  | truncDiv : Operator [.num, .num] .num
  | rem : Operator [.num, .num] .num
  | pow : Operator [.num, .num] .num
  | max : Operator [.num, .num] .num
  | shl : Operator [.num, .num] .num
  | shr : Operator [.num, .num] .num
  | bitAnd : Operator [.num, .num] .num
  | bitOr : Operator [.num, .num] .num
  | bitXor : Operator [.num, .num] .num
  | bitNot : Operator [.num] .num
  | signed : Operator [.num] .num
  | log2 : Operator [.num] .num
  | ceilLog256 : Operator [.num] .num
  | eq : Operator [.num, .num] .bool
  | ne : Operator [.num, .num] .bool
  | lt : Operator [.num, .num] .bool
  | gt : Operator [.num, .num] .bool
  | le : Operator [.num, .num] .bool
  | and : Operator [.bool, .bool] .bool
  | or : Operator [.bool, .bool] .bool
  | not : Operator [.bool] .bool

abbrev Function : List Ty → Ty → Type
  | [], t => t.denote
  | s :: ts, t => s.denote → Function ts t

def Function.apply : ∀ {ts}, Function ts t → ((i : Fin ts.length) → ts[i].denote) → t.denote
  | [], f, _ => f
  | _ :: _, f, args => (f (args 0)).apply fun i => args i.succ

namespace Operator

def function : Operator ts t → Function ts t
  | .add => Int.add
  | .sub => Int.sub
  | .mul => Int.mul
  | .div => Int.fdiv
  | .ceilDiv => fun a b => -Int.fdiv (-a) b
  | .truncDiv => Int.tdiv
  | .rem => Int.tmod
  | .pow => fun a b => a ^ Int.toNat b
  | .max => fun a b => Max.max a b
  | .shl => fun a b => Int.mul a (2 ^ Int.toNat b)
  | .shr => fun a b => Int.fdiv a (2 ^ Int.toNat b)
  | .bitAnd => Int.land
  | .bitOr => Int.lor
  | .bitXor => Int.xor
  | .bitNot => fun a => -a - 1
  | .signed => fun a => Int.bmod a (2 ^ 256)
  | .log2 => fun a => Nat.log 2 (Int.toNat a)
  | .ceilLog256 => fun a => Nat.clog 256 (Int.toNat a)
  | .eq => fun a b => decide (a = b)
  | .ne => fun a b => decide (a ≠ b)
  | .lt => fun a b => decide (a < b)
  | .gt => fun a b => decide (a > b)
  | .le => fun a b => decide (a ≤ b)
  | .and => Bool.and
  | .or => Bool.or
  | .not => Bool.not

end Operator

namespace Form

def between (level left right : Level) (symbol : String) : Form 2 :=
  ⟨level, "", ![(left, s!" {symbol} "), (right, "")]⟩

def around (arg : Level) (before after : String) : Form 1 := ⟨.atom, before, ![(arg, after)]⟩

def fraction (before after : String) : Form 2 :=
  ⟨.atom, before, ![(.sum, " / "), (.sum, after)]⟩

def call (name : String) : Form arity :=
  ⟨.atom, if arity = 0 then name else s!"{name}(",
    fun i => (.inline, if i.val + 1 = arity then ")" else ", ")⟩

end Form

def Operator.form : Operator ts t → Form ts.length
  | .add => .between .sum .sum .product "+"
  | .sub => .between .sum .sum .product "−"
  | .mul => .between .product .product .atom "×"
  | .div => .fraction "⌊" "⌋"
  | .ceilDiv => .fraction "⌈" "⌉"
  | .truncDiv => .call "truncDiv"
  | .rem => .between .product .atom .atom "%"
  | .pow => .between .product .atom .atom "**"
  | .max => .call "max"
  | .shl => .between .product .atom .atom "<<"
  | .shr => .between .product .atom .atom ">>"
  | .bitAnd => .between .product .atom .atom "&"
  | .bitOr => .between .product .atom .atom "|"
  | .bitXor => .between .product .atom .atom "^"
  | .bitNot => .around .atom "~" ""
  | .signed => .call "signed"
  | .log2 => .around .inline "⌊log2(" ")⌋"
  | .ceilLog256 => .around .inline "⌈log256(" ")⌉"
  | .eq => .between .compare .sum .sum "="
  | .ne => .between .compare .sum .sum "≠"
  | .lt => .between .compare .sum .sum "<"
  | .gt => .between .compare .sum .sum ">"
  | .le => .between .compare .sum .sum "≤"
  | .and => .between .and .and .compare "and"
  | .or => .between .inline .inline .and "or"
  | .not => .around .atom "not " ""

end EvmComputer.Formula
