module

/-!
# The gas language syntax

Gas costs are expressions in a small arithmetic language:

```text
e ::= c | t | e + e | e − e | e × e | ⌊e / e⌋ | ⌈e / e⌉ | ⌈log256(e)⌉ | ⌊log2(e)⌋ | max(e, e)
    | (e if e) | e = e | e ≠ e | e < e | e ≤ e | e ∧ e | e ∨ e | ¬e | mem(e, e; …)
t ::= name | this | msize | childgas | static | gasleft | reservoir | depth | returndatasize
    | created | f(t) | cold(t, t)
```

A term `t` is what a cost reads from the frame before the step: an operand by its name, the
running contract, the memory size, the gas a child used (`childgas`), whether the frame is
static, the gas left, the state gas reservoir, the call depth, the size of the return data, the
address of the contract that a creation makes (`created`), or a function of terms such as
`cold(address)`. Conditions are expressions too: a comparison or a fact is 1 when it holds and 0
when it does not, and `(e if c)` is `e` when `c` is not 0, and 0 otherwise.

`mem(o, s; …)` is the price of growing memory over its ranges, the abbreviation

```text
C(a)           = 3 × a + ⌊a × a / 512⌋
mem(o, s; ...) = C(max(⌊msize / 32⌋, (⌈(o + s) / 32⌉ if s ≠ 0), ...)) − C(⌊msize / 32⌋)
```

which `Expr.memExpand` writes out in the other constructors.
-/

@[expose] public section

namespace EvmComputer.Gas

/-- A function that a cost reads from the state, of one term, or of two for `coldSlot`. -/
inductive Fn where
  /-- `balance(a)`: the balance of account `a`. -/
  | balance
  /-- `nonce(a)`: the nonce of account `a`. -/
  | nonce
  /-- `original(k)`: the value of slot `k` of the running contract when the transaction started. -/
  | original
  /-- `current(k)`: the value of slot `k` of the running contract now. -/
  | current
  /-- `delegate(a)`: the account that `a`'s EIP-7702 delegation names. -/
  | delegate
  /-- `cold(a)`: account `a` is not yet in the transaction's accessed set. A fact. -/
  | cold
  /-- `dead(a)`: account `a` is absent or empty. A fact. -/
  | dead
  /-- `exists(a)`: account `a` is in the state, even if it is empty. A fact, which prices a new
  account before Spurious Dragon. -/
  | present
  /-- `delegated(a)`: `a`'s code is an EIP-7702 delegation. A fact. -/
  | delegated
  /-- `cold(a, k)`: slot `k` of account `a` is not yet in the accessed set. A fact, of two terms,
  printed `cold` too: the number of arguments tells it from `cold`. -/
  | coldSlot
  /-- `deleted(a)`: the transaction already deletes account `a` when it ends. A fact. -/
  | deleted
  /-- `jumpdest(x)`: position `x` of the running code is a valid jump destination. A fact. -/
  | jumpdest
  deriving DecidableEq, Repr

/-- The name of a function in the text. -/
def Fn.name : Fn → String
  | .balance => "balance"
  | .nonce => "nonce"
  | .original => "original"
  | .current => "current"
  | .delegate => "delegate"
  | .cold | .coldSlot => "cold"
  | .dead => "dead"
  | .present => "exists"
  | .delegated => "delegated"
  | .deleted => "deleted"
  | .jumpdest => "jumpdest"

/-- Whether a function is a fact, which the calculator asks as a yes or no. -/
def Fn.isFact : Fn → Bool
  | .cold | .dead | .present | .delegated | .deleted | .coldSlot | .jumpdest => true
  | _ => false

/-- What a cost reads from the frame before the step. -/
inductive Term where
  /-- The `i`th operand, counted from the top of the stack. -/
  | operand (i : Nat)
  /-- The running contract. -/
  | this
  /-- The memory size in bytes. -/
  | msize
  /-- `childgas`: the gas that the child of a call or a creation used, what it was given minus
  what it gave back. -/
  | used
  /-- Whether the frame is static: it must not change the state. A fact. -/
  | static
  /-- The gas left before the step. -/
  | gasleft
  /-- The state gas reservoir before the step, from Glamsterdam (EIP-8037): state gas comes out of it
  first, and then out of the gas left. -/
  | reservoir
  /-- The number of calls and creations that the frame is inside of, 0 for that of a transaction. -/
  | depth
  /-- The size in bytes of the data that the frame's last call or creation returned. -/
  | returndatasize
  /-- The address that CREATE or CREATE2 gives to its contract. -/
  | created
  /-- A function of one term. -/
  | app (f : Fn) (a : Term)
  /-- A function of two terms. -/
  | app2 (f : Fn) (a b : Term)
  deriving DecidableEq, Repr

/-- Whether a term is a fact, which the calculator asks as a yes or no. -/
def Term.isFact : Term → Bool
  | .app f _ | .app2 f _ _ => f.isFact
  | .static => true
  | _ => false

/-- A gas cost. -/
inductive Expr where
  /-- A natural number. -/
  | num (n : Nat)
  /-- The value of a term: a number, or 1 or 0 for a fact. -/
  | term (t : Term)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  /-- `⌊a / b⌋`. -/
  | divFloor (a b : Expr)
  /-- `⌈a / b⌉`. -/
  | divCeil (a b : Expr)
  /-- `⌈log256(a)⌉`. -/
  | log256 (a : Expr)
  /-- `⌊log2(a)⌋`, the index of the highest set bit of `a`, and 0 when `a` is 0. -/
  | log2 (a : Expr)
  | max (a b : Expr)
  /-- `(a if c)`: `a` when `c` is not 0, and 0 otherwise. -/
  | ite (a c : Expr)
  /-- `a = b`: 1 or 0. -/
  | eq (a b : Expr)
  /-- `a ≠ b`: 1 or 0. -/
  | ne (a b : Expr)
  /-- `a < b`: 1 or 0. -/
  | lt (a b : Expr)
  /-- `a ≤ b`: 1 or 0. -/
  | le (a b : Expr)
  /-- `a ∧ b`: 1 when both are not 0, and 0 otherwise. -/
  | and (a b : Expr)
  /-- `a ∨ b`: 1 when either is not 0, and 0 otherwise. -/
  | or (a b : Expr)
  /-- `¬a`: 1 when `a` is 0, and 0 otherwise. -/
  | not (a : Expr)
  /-- `mem(o, s; …)`: the price of growing memory to cover each range `(o, s)`. -/
  | mem (ranges : List (Expr × Expr))
  deriving Repr

/-- What a step adds to the refund counter of the transaction. It can be negative. -/
inductive Refund where
  /-- The step adds the value of a formula. -/
  | own (e : Expr)
  /-- `childrefund`: the step adds only what the child of a call or a creation adds, which is 0 when
  the child fails. -/
  | child
  deriving Repr

/-- The formula of what the step adds itself, without its child. -/
def Refund.ownExpr : Refund → Expr
  | .own e => e
  | .child => .num 0

/-- The state gas that a step uses, from Glamsterdam (EIP-8037): what it pays for the state that it
adds, less what it gets back for state that it undoes. It can be negative. -/
inductive StateGas where
  /-- The step uses the value of a formula. -/
  | own (e : Expr)
  /-- The step uses what the child of a call or a creation uses, and the value of a formula when that
  child succeeds. The formula is the price of an account that only a child that succeeds adds. -/
  | child (e : Expr)
  deriving Repr

/-- The formula of the state gas that a step uses, without what its child uses. For a call or a creation
it holds when the child succeeds. -/
def StateGas.ownExpr : StateGas → Expr
  | .own e | .child e => e

/-- The gas of a step, as a vector: the execution gas that it takes, the refund that it adds, and from
Glamsterdam the state gas that it uses.

The components do not add up: the transaction pays back the refund when it ends, up to a part of the
gas that it used, and state gas comes out of a reservoir first. -/
structure Cost where
  execution : Expr
  refund : Refund
  /-- 0 before Glamsterdam, which has no state gas. -/
  state : StateGas := .own (.num 0)
  deriving Repr

/-- The values of the terms, with 1 for a fact that holds and 0 for one that does not. -/
abbrev Env := Term → Nat

/-- `mem(o, s; …)` written out in the other constructors: `C(new) − C(old)`. -/
def Expr.memExpand (ranges : List (Expr × Expr)) : Expr :=
  let before : Expr := .divFloor (.term .msize) (.num 32)
  let price (a : Expr) : Expr := .add (.mul (.num 3) a) (.divFloor (.mul a a) (.num 512))
  let grown := ranges.foldl
    (fun words (o, s) => .max words (.ite (.divCeil (.add o s) (.num 32)) (.ne s (.num 0)))) before
  .sub (price grown) (price before)

/-! ## Inputs -/

/-- Whether a term's value is an account address: an operand that the opcode reads as an address
(`addr i`), the running contract, a created one, or a delegate. -/
def Term.isAddress (addr : Nat → Bool) : Term → Bool
  | .operand i => addr i
  | .this | .created => true
  | .app .delegate _ => true
  | _ => false

/-- What the calculator asks for: the value of a term, or whether two address terms name the
same account. An address is never asked as a number; only comparisons of addresses are. -/
inductive Input where
  | term (t : Term)
  | same (a b : Term)
  deriving DecidableEq, Repr

/-- The value of an input: the term's value, or 1 when the two addresses are equal and 0
otherwise. -/
def Input.value (env : Env) : Input → Nat
  | .term t => env t
  | .same a b => if env a = env b then 1 else 0

/-- Whether an input is asked as a yes or no. -/
def Input.isFact : Input → Bool
  | .term t => t.isFact
  | .same _ _ => true

/-- The two address terms that `a = b` or `a ≠ b` compares, when both sides are address terms. -/
def Expr.addressPair (addr : Nat → Bool) : Expr → Expr → Option (Term × Term)
  | .term a, .term b => if a.isAddress addr && b.isAddress addr then some (a, b) else none
  | _, _ => none

mutual

/-- The inputs that a cost reads, with repeats, in the order they appear: a comparison of two
address terms is one input, and every other term is one. `mem` reads `msize`. -/
def Expr.atoms (addr : Nat → Bool) : Expr → List Input
  | .num _ => []
  | .term t => [.term t]
  | .eq a b | .ne a b =>
    match Expr.addressPair addr a b with
    | some (x, y) => [.same x y]
    | none => a.atoms addr ++ b.atoms addr
  | .add a b | .sub a b | .mul a b | .divFloor a b | .divCeil a b | .max a b | .ite a b
  | .lt a b | .le a b | .and a b | .or a b => a.atoms addr ++ b.atoms addr
  | .log256 a | .log2 a | .not a => a.atoms addr
  | .mem ranges => .term .msize :: Expr.rangeAtoms addr ranges

/-- The inputs that the ranges of a `mem` read. -/
def Expr.rangeAtoms (addr : Nat → Bool) : List (Expr × Expr) → List Input
  | [] => []
  | (o, s) :: rest => o.atoms addr ++ s.atoms addr ++ Expr.rangeAtoms addr rest

end

/-- The inputs of the components of a cost, each once, in the order they first appear, when
`addr` says which operands are addresses. The calculator asks for each, and the compiled function
takes them in this order. -/
def Cost.inputs (addr : Nat → Bool) (c : Cost) : List Input :=
  (c.execution.atoms addr ++ c.refund.ownExpr.atoms addr ++ c.state.ownExpr.atoms addr).eraseDups

/-! ## Text -/

/-- An operand name: an ASCII letter, then ASCII letters and digits. -/
def IsName (s : String) : Prop :=
  ∃ c cs, s.toList = c :: cs ∧ c.isAlpha ∧ ∀ d ∈ cs, d.isAlphanum

/-- Words of the language, which no operand may be named. -/
def reserved : List String :=
  ["this", "msize", "childgas", "max", "mem", "if", "log256", "log2", "balance", "original", "current",
    "delegate", "cold", "dead", "exists", "delegated", "deleted", "jumpdest", "static", "gasleft",
    "returndatasize", "created", "childrefund", "nonce", "reservoir", "depth", "childstate",
    "childsucceeds"]

/-- Operand names that the printer can use: distinct names that are not words of the language. -/
def NamesOk (names : List String) : Prop :=
  names.Nodup ∧ ∀ n ∈ names, IsName n ∧ n ∉ reserved

/-- The text of a term, with the names of the opcode's operands. -/
def Term.text (names : List String) : Term → String
  | .operand i => names.getD i "?"
  | .this => "this"
  | .msize => "msize"
  | .used => "childgas"
  | .static => "static"
  | .gasleft => "gasleft"
  | .reservoir => "reservoir"
  | .depth => "depth"
  | .returndatasize => "returndatasize"
  | .created => "created"
  | .app f a => f.name ++ "(" ++ a.text names ++ ")"
  | .app2 f a b => f.name ++ "(" ++ a.text names ++ ", " ++ b.text names ++ ")"

/-- The text of an input, such as `size`, `cold(address)` or `delegate(address) = address`. -/
def Input.text (names : List String) : Input → String
  | .term t => t.text names
  | .same a b => a.text names ++ " = " ++ b.text names

/-- Binding strength of an expression's outermost operator: `∨` binds weakest, then `∧`, then
comparisons, then `+` and `−`, then `×`; everything else, `¬e` among them, delimits itself. -/
def Expr.prec : Expr → Nat
  | .or .. => 0
  | .and .. => 1
  | .eq .. | .ne .. | .lt .. | .le .. => 2
  | .add .. | .sub .. => 3
  | .mul .. => 4
  | _ => 5

/-- Parentheses around `s` when an operand slot needs at least `need` and `e` binds weaker. -/
def paren (need : Nat) (e : Expr) (s : String) : String :=
  if e.prec < need then "(" ++ s ++ ")" else s

mutual

/-- The text of a cost, such as `10 + 50 × ⌈log256(exponent + 1)⌉`, with the names of the
opcode's operands. Binary operators associate to the left; comparisons do not chain. -/
def Expr.text (names : List String) : Expr → String
  | .num n => toString n
  | .term t => t.text names
  | .add a b => paren 3 a (a.text names) ++ " + " ++ paren 4 b (b.text names)
  | .sub a b => paren 3 a (a.text names) ++ " − " ++ paren 4 b (b.text names)
  | .mul a b => paren 4 a (a.text names) ++ " × " ++ paren 5 b (b.text names)
  | .divFloor a b => "⌊" ++ a.text names ++ " / " ++ b.text names ++ "⌋"
  | .divCeil a b => "⌈" ++ a.text names ++ " / " ++ b.text names ++ "⌉"
  | .log256 a => "⌈log256(" ++ a.text names ++ ")⌉"
  | .log2 a => "⌊log2(" ++ a.text names ++ ")⌋"
  | .max a b => "max(" ++ a.text names ++ ", " ++ b.text names ++ ")"
  | .ite a c => "(" ++ a.text names ++ " if " ++ c.text names ++ ")"
  | .eq a b => paren 3 a (a.text names) ++ " = " ++ paren 3 b (b.text names)
  | .ne a b => paren 3 a (a.text names) ++ " ≠ " ++ paren 3 b (b.text names)
  | .lt a b => paren 3 a (a.text names) ++ " < " ++ paren 3 b (b.text names)
  | .le a b => paren 3 a (a.text names) ++ " ≤ " ++ paren 3 b (b.text names)
  | .and a b => paren 1 a (a.text names) ++ " ∧ " ++ paren 2 b (b.text names)
  | .or a b => paren 0 a (a.text names) ++ " ∨ " ++ paren 1 b (b.text names)
  | .not a => "¬" ++ paren 5 a (a.text names)
  | .mem ranges => "mem(" ++ Expr.rangesText names ranges ++ ")"

/-- The ranges of a `mem`, `o, s; o, s`. -/
def Expr.rangesText (names : List String) : List (Expr × Expr) → String
  | [] => ""
  | [(o, s)] => o.text names ++ ", " ++ s.text names
  | (o, s) :: rest => o.text names ++ ", " ++ s.text names ++ "; " ++ Expr.rangesText names rest

end

/-- The text of a refund. -/
def Refund.text (names : List String) : Refund → String
  | .own e => e.text names
  | .child => "childrefund"

/-- The text of a state gas. -/
def StateGas.text (names : List String) : StateGas → String
  | .own e => e.text names
  | .child (.num 0) => "childstate"
  | .child e => "childstate + (" ++ e.text names ++ " if childsucceeds)"

/-- Each operand that a term names is one of the opcode's operands. -/
def Term.WellFormed (arity : Nat) : Term → Prop
  | .operand i => i < arity
  | .this | .msize | .used | .static | .gasleft | .reservoir | .depth | .returndatasize
  | .created => True
  | .app f a => f ≠ .coldSlot ∧ a.WellFormed arity
  | .app2 f a b => f = .coldSlot ∧ a.WellFormed arity ∧ b.WellFormed arity

mutual

/-- Each operand that a cost names is one of the opcode's operands, each function has its number
of arguments, and every `mem` has a range. -/
def Expr.WellFormed (arity : Nat) : Expr → Prop
  | .num _ => True
  | .term t => t.WellFormed arity
  | .add a b | .sub a b | .mul a b | .divFloor a b | .divCeil a b | .max a b | .ite a b
  | .eq a b | .ne a b | .lt a b | .le a b | .and a b | .or a b =>
    a.WellFormed arity ∧ b.WellFormed arity
  | .log256 a | .log2 a | .not a => a.WellFormed arity
  | .mem ranges => ranges ≠ [] ∧ Expr.RangesWellFormed arity ranges

/-- Each range of a `mem` is well formed. -/
def Expr.RangesWellFormed (arity : Nat) : List (Expr × Expr) → Prop
  | [] => True
  | (o, s) :: rest => o.WellFormed arity ∧ s.WellFormed arity ∧ Expr.RangesWellFormed arity rest

end

/-- The components of a cost are well formed. -/
def Cost.WellFormed (arity : Nat) (c : Cost) : Prop :=
  c.execution.WellFormed arity ∧ c.refund.ownExpr.WellFormed arity ∧ c.state.ownExpr.WellFormed arity

end EvmComputer.Gas
