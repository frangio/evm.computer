import EvmComputer.Formula.Syntax

namespace EvmComputer.Formula.Expr

set_option hygiene false in local notation "Num" => Expr Read Ref Γ .num
set_option hygiene false in local notation "Cond" => Expr Read Ref Γ .bool
set_option hygiene false in local notation "Action" => Expr Read Ref Γ .unit

instance (n : Nat) : OfNat Num n := ⟨.num n⟩
instance : Add Num := ⟨.binary .add⟩
instance : Sub Num := ⟨.binary .sub⟩
instance : Mul Num := ⟨.binary .mul⟩
instance : Div Num := ⟨.binary .div⟩

abbrev pow (a b : Num) : Num := .binary .pow a b
abbrev bitAnd (a b : Num) : Num := .binary .bitAnd a b
abbrev lt (a b : Num) : Cond := .binary .lt a b
abbrev gt (a b : Num) : Cond := .binary .gt a b
abbrev eq (a b : Num) : Cond := .binary .eq a b

def not (a : Cond) : Cond := .ite a (.bool false) (.bool true)
def and (a b : Cond) : Cond := .ite a b (.bool false)
def or (a b : Cond) : Cond := .ite a (.bool true) b

def subtractFrom (ref : Ref) (a : Num) : Action := .addTo ref (0 - a)
def when (c : Cond) (a : Action) : Action := .ite c a .unit

def le (a b : Num) : Cond := not (lt b a)
def ne (a b : Num) : Cond := not (eq a b)

def ceilDiv (a b : Num) : Num := 0 - (0 - a) / b
def bitNot (a : Num) : Num := 0 - a - 1
def shl (a b : Num) : Num := a * pow 2 b
def shr (a b : Num) : Num := a / pow 2 b

def lift (f : ∀ {t}, Var Γ t → Var Δ t) : Var (s :: Γ) t → Var (s :: Δ) t
  | .here => .here
  | .there v => .there (f v)

def rename (f : ∀ {t}, Var Γ t → Var Δ t) : Expr Read Ref Γ t → Expr Read Ref Δ t
  | .unit => .unit
  | .num n => .num n
  | .bool b => .bool b
  | .var v => .var (f v)
  | .read r args => .read r fun i => (args i).rename f
  | .log2 a => .log2 (a.rename f)
  | .binary op a b => .binary op (a.rename f) (b.rename f)
  | .bind a b => .bind (a.rename f) (b.rename (lift f))
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .ite c a b => .ite (c.rename f) (a.rename f) (b.rename f)
  | .addTo r a => .addTo r (a.rename f)

def weaken (a : Expr Read Ref Γ t) : Expr Read Ref (s :: Γ) t := a.rename .there

def bind₁ (a : Num) (f : Expr Read Ref (.num :: Γ) .num → Expr Read Ref (.num :: Γ) .num) : Num :=
  .bind a (f (.var .here))

def bind₂ (a b : Num)
    (f : (a b : Expr Read Ref (.num :: .num :: Γ) .num) → Expr Read Ref (.num :: .num :: Γ) .num) :
    Num :=
  .bind a (.bind b.weaken (f (.var (.there .here)) (.var .here)))

def abs (a : Num) : Num := bind₁ a fun a => .ite (lt a 0) (0 - a) a
def max (a b : Num) : Num := bind₂ a b fun a b => .ite (lt a b) b a
def bitOr (a b : Num) : Num := bind₂ a b fun a b => a + b - bitAnd a b
def bitXor (a b : Num) : Num := bind₂ a b fun a b => a + b - 2 * bitAnd a b

def signed (a : Num) : Num :=
  bind₁ a fun a => a - pow 2 256 * ((a + pow 2 255) / pow 2 256)

def ceilLog256 (a : Num) : Num :=
  bind₁ a fun a => .ite (lt 1 a) (.log2 (a - 1) / 8 + 1) 0

def truncDiv (a b : Num) : Num :=
  bind₂ a b fun a b => bind₂ (abs a / abs b) (a * b) fun q ab => .ite (lt ab 0) (0 - q) q

def rem (a b : Num) : Num := bind₂ a b fun a b => a - b * truncDiv a b

def endWord (offset size : Num) : Num :=
  bind₂ offset size fun offset size => .ite (eq size 0) 0 (ceilDiv (offset + size) 32)

def maxEnd (words : Num) : List (Num × Num) → Num
  | [] => words
  | (offset, size) :: rest => maxEnd (max words (endWord offset size)) rest

def memoryCost (size : Num) (ranges : List (Num × Num)) : Num :=
  bind₁ (size / 32) fun old =>
    bind₁ (maxEnd old (ranges.map fun (offset, size) => (offset.weaken, size.weaken))) fun new =>
      3 * (new - old.weaken) + new * new / 512 - old.weaken * old.weaken / 512

end EvmComputer.Formula.Expr
