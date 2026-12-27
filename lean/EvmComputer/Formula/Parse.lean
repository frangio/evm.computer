import EvmComputer.Formula.Evm

namespace EvmComputer.Formula.Parse

inductive Token where
  | word (w : String) | num (n : Nat) | sym (c : Char)
  | line | indent | dedent
  deriving DecidableEq

def lines : List Char → List (List Char)
  | [] => [[]]
  | '\n' :: cs => [] :: lines cs
  | c :: cs => match lines cs with
    | [] => [[c]]
    | l :: ls => (c :: l) :: ls

def digits (w : List Char) : Nat := w.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

def wordToken : List Char → List Token
  | [] => []
  | w => [if w.all Char.isDigit then .num (digits w) else .word (String.ofList w)]

def lineTokens (w : List Char) : List Char → List Token
  | [] => wordToken w
  | c :: cs =>
    if c.isAlphanum then lineTokens (w ++ [c]) cs
    else wordToken w ++ (if c = ' ' then [] else [.sym c]) ++ lineTokens [] cs

def layout (depth : Nat) : List (List Char) → List Token
  | [] => List.replicate depth .dedent
  | l :: ls =>
    let here := (l.takeWhile (· = ' ')).length / 2
    (if here = depth + 1 then [.indent] else List.replicate (depth - here) .dedent ++ [.line]) ++
      lineTokens [] l ++ layout here ls

def tokens (text : List Char) : List Token := layout 0 (lines text)

def readNamed : String → Option ((n : Nat) × (t : Ty) × Read n t)
  | "this" => some ⟨_, _, .this⟩
  | "msize" => some ⟨_, _, .msize⟩
  | "gasleft" => some ⟨_, _, .gasLeft⟩
  | "reservoir" => some ⟨_, _, .reservoir⟩
  | "depth" => some ⟨_, _, .depth⟩
  | "returndatasize" => some ⟨_, _, .returnDataSize⟩
  | "created" => some ⟨_, _, .created⟩
  | "childgas" => some ⟨_, _, .childGas⟩
  | "childrefund" => some ⟨_, _, .childRefund⟩
  | "childstate" => some ⟨_, _, .childState⟩
  | "childsucceeds" => some ⟨_, _, .childSucceeds⟩
  | "static" => some ⟨_, _, .static⟩
  | "balance" => some ⟨_, _, .balance⟩
  | "nonce" => some ⟨_, _, .nonce⟩
  | "original" => some ⟨_, _, .original⟩
  | "current" => some ⟨_, _, .current⟩
  | "delegate" => some ⟨_, _, .delegate⟩
  | "cold" => some ⟨_, _, .cold⟩
  | "coldSlot" => some ⟨_, _, .coldSlot⟩
  | "dead" => some ⟨_, _, .dead⟩
  | "exists" => some ⟨_, _, .present⟩
  | "delegated" => some ⟨_, _, .delegated⟩
  | "deleted" => some ⟨_, _, .deleted⟩
  | "jumpdest" => some ⟨_, _, .jumpdest⟩
  | _ => none

def shortNamed : String → Nat → Option ((n : Nat) × Short n)
  | "max", _ => some ⟨_, .max⟩
  | "truncDiv", _ => some ⟨_, .truncDiv⟩
  | "signed", _ => some ⟨_, .signed⟩
  | "mem", 2 => some ⟨_, .mem⟩
  | "mem", _ => some ⟨_, .mem₂⟩
  | _, _ => none

def nameOf (w : String) (args : Nat) : Option ((n : Nat) × (t : Ty) × Name n t) :=
  match shortNamed w args with
  | some ⟨_, s⟩ => some ⟨_, _, .short s⟩
  | none => (readNamed w).map fun ⟨_, _, r⟩ => ⟨_, _, .read r⟩

def keywords : List String := ["let", "if", "then", "else", "and", "or", "not", "true", "false"]

section

variable {Ref : Type} (refs : String → Option Ref)

abbrev Typed (Ref : Type) (n : Nat) := (t : Ty) × Expr Name Ref (Operands n) t

def nums {n : Nat} (f : Expr Name Ref (Operands n) .num → Expr Name Ref (Operands n) .num → Expr Name Ref (Operands n) t) :
    Typed Ref n → Typed Ref n → Option (Typed Ref n)
  | ⟨.num, a⟩, ⟨.num, b⟩ => some ⟨t, f a b⟩
  | _, _ => none

def bools (f : Expr Name Ref (Operands n) .bool → Expr Name Ref (Operands n) .bool → Expr Name Ref (Operands n) .bool) :
    Typed Ref n → Typed Ref n → Option (Typed Ref n)
  | ⟨.bool, a⟩, ⟨.bool, b⟩ => some ⟨.bool, f a b⟩
  | _, _ => none

def short (s : Short 2) (a b : Expr Name Ref Γ .num) : Expr Name Ref Γ .num := .read (.short s) ![a, b]

inductive Next where
  | repeats | stops

def operator : (level : Nat) → List Token →
    Option ((Typed Ref n → Typed Ref n → Option (Typed Ref n)) × Next × List Token)
  | 0, .word "or" :: ts => some (bools .or, .repeats, ts)
  | 1, .word "and" :: ts => some (bools .and, .repeats, ts)
  | 2, .sym '=' :: ts => some (nums .eq, .stops, ts)
  | 2, .sym '≠' :: ts => some (nums .ne, .stops, ts)
  | 2, .sym '<' :: ts => some (nums .lt, .stops, ts)
  | 2, .sym '>' :: ts => some (nums .gt, .stops, ts)
  | 2, .sym '≤' :: ts => some (nums .le, .stops, ts)
  | 3, .sym '+' :: ts => some (nums (· + ·), .repeats, ts)
  | 3, .sym '−' :: ts => some (nums (· - ·), .repeats, ts)
  | 4, .sym '×' :: ts => some (nums (· * ·), .repeats, ts)
  | 5, .sym '*' :: .sym '*' :: ts => some (nums .pow, .stops, ts)
  | 5, .sym '<' :: .sym '<' :: ts => some (nums .shl, .stops, ts)
  | 5, .sym '>' :: .sym '>' :: ts => some (nums .shr, .stops, ts)
  | 5, .sym '%' :: ts => some (nums (short .rem), .stops, ts)
  | 5, .sym '&' :: ts => some (nums .bitAnd, .stops, ts)
  | 5, .sym '|' :: ts => some (nums (short .bitOr), .stops, ts)
  | 5, .sym '^' :: ts => some (nums (short .bitXor), .stops, ts)
  | _, _ => none

def find : (names : List String) → String → Option (Var (Operands names.length) .num)
  | [], _ => none
  | x :: names, w => if w = x then some .here else (find names w).map .there

def vector (n : Nat) (as : List (Typed Ref m)) : Option (Fin n → Expr Name Ref (Operands m) .num) :=
  match n, as with
  | 0, [] => some ![]
  | n + 1, ⟨.num, a⟩ :: as => (vector n as).map (Matrix.vecCons a ·)
  | _, _ => none

def expect (t : Token) : List Token → Option (List Token)
  | [] => none
  | t' :: ts => if t = t' then some ts else none

def apply (names : List String) (w : String) (args : List (Typed Ref names.length)) :
    Option (Typed Ref names.length) :=
  match args, find names w with
  | [], some v => some ⟨_, .var v⟩
  | args, _ => do
    let ⟨n, t, name⟩ ← nameOf w args.length
    let args ← vector n args
    some ⟨t, .read name args⟩

abbrev Parser (α : Type) := List Token → Option (α × List Token)

mutual

def expr (names : List String) : (fuel level : Nat) → Parser (Typed Ref names.length)
  | 0, _, _ => none
  | fuel + 1, 6, ts => atom names fuel ts
  | fuel + 1, level, ts => do
    let (a, ts) ← expr names fuel (level + 1) ts
    more names fuel level a ts

def more (names : List String) : (fuel level : Nat) → Typed Ref names.length → Parser (Typed Ref names.length)
  | 0, _, _, _ => none
  | fuel + 1, level, a, ts =>
    match operator level ts with
    | none => some (a, ts)
    | some (op, next, ts) => do
      let (b, ts) ← expr names fuel (level + 1) ts
      let c ← op a b
      match next with
      | .repeats => more names fuel level c ts
      | .stops => some (c, ts)

def atom (names : List String) : (fuel : Nat) → Parser (Typed Ref names.length)
  | 0, _ => none
  | _ + 1, .num n :: ts => some (⟨_, .num n⟩, ts)
  | _ + 1, .word "true" :: ts => some (⟨_, .bool true⟩, ts)
  | _ + 1, .word "false" :: ts => some (⟨_, .bool false⟩, ts)
  | fuel + 1, .word "not" :: ts => do
    let (⟨.bool, a⟩, ts) ← atom names fuel ts | none
    some (⟨_, .not a⟩, ts)
  | fuel + 1, .sym '~' :: ts => do
    let (⟨.num, a⟩, ts) ← atom names fuel ts | none
    some (⟨_, .bitNot a⟩, ts)
  | fuel + 1, .sym '(' :: ts => do
    let (a, ts) ← expr names fuel 0 ts
    some (a, ← expect (.sym ')') ts)
  | fuel + 1, .sym '⌊' :: .word "log2" :: ts => do
    let (⟨.num, a⟩, ts) ← atom names fuel ts | none
    some (⟨_, .log2 a⟩, ← expect (.sym '⌋') ts)
  | fuel + 1, .sym '⌈' :: .word "log256" :: ts => do
    let (⟨.num, a⟩, ts) ← atom names fuel ts | none
    some (⟨_, .read (.short .ceilLog256) ![a]⟩, ← expect (.sym '⌉') ts)
  | fuel + 1, .sym '⌊' :: ts => do
    let (a, ts) ← expr names fuel 3 ts
    let (b, ts) ← expr names fuel 3 (← expect (.sym '/') ts)
    some (← nums (· / ·) a b, ← expect (.sym '⌋') ts)
  | fuel + 1, .sym '⌈' :: ts => do
    let (a, ts) ← expr names fuel 3 ts
    let (b, ts) ← expr names fuel 3 (← expect (.sym '/') ts)
    some (← nums (short .ceilDiv) a b, ← expect (.sym '⌉') ts)
  | fuel + 1, .word w :: .sym '(' :: ts => do
    let (args, ts) ← arguments names fuel ts
    some (← apply names w args, ts)
  | _ + 1, .word w :: ts => do some (← apply names w [], ts)
  | _, _ => none

def arguments (names : List String) : (fuel : Nat) → Parser (List (Typed Ref names.length))
  | 0, _ => none
  | fuel + 1, ts => do
    let (a, ts) ← expr names fuel 0 ts
    match ts with
    | .sym ',' :: ts =>
      let (as, ts) ← arguments names fuel ts
      some (a :: as, ts)
    | .sym ')' :: ts => some ([a], ts)
    | _ => none

end

mutual

def block (names : List String) : (fuel : Nat) → Parser (Typed Ref names.length)
  | 0, _ => none
  | fuel + 1, .word "let" :: .word x :: .sym '=' :: ts => do
    if x ∈ names ∨ x ∈ keywords then none
    let (⟨.num, a⟩, ts) ← value names fuel ts | none
    let (⟨t, b⟩, ts) ← block (x :: names) fuel (← expect .line ts)
    some (⟨t, .bind a b⟩, ts)
  | fuel + 1, ts => do
    let (a, ts) ← item names fuel ts
    match a, ts with
    | a, .line :: .word "else" :: ts => some (a, .line :: .word "else" :: ts)
    | ⟨.unit, a⟩, .line :: ts =>
      let (⟨t, b⟩, ts) ← block names fuel ts
      some (⟨t, .seq a b⟩, ts)
    | _, .line :: _ => none
    | a, ts => some (a, ts)

def value (names : List String) : (fuel : Nat) → Parser (Typed Ref names.length)
  | 0, _ => none
  | fuel + 1, .indent :: ts => do
    let (a, ts) ← block names fuel ts
    some (a, ← expect .dedent ts)
  | fuel + 1, ts => expr names fuel 0 ts

def item (names : List String) : (fuel : Nat) → Parser (Typed Ref names.length)
  | 0, _ => none
  | fuel + 1, .word "if" :: ts => do
    let (⟨.bool, c⟩, ts) ← expr names fuel 0 ts | none
    let (a, ts) ← value names fuel (← expect (.word "then") ts)
    match a, ts with
    | ⟨t, a⟩, .line :: .word "else" :: ts =>
      let (⟨u, b⟩, ts) ← match ts with
        | .word "if" :: _ => item names fuel ts
        | _ => value names fuel ts
      if h : u = t then some (⟨t, .ite c a (h ▸ b)⟩, ts) else none
    | ⟨.unit, a⟩, ts => some (⟨_, .when c a⟩, ts)
    | _, _ => none
  | fuel + 1, .word w :: .sym '+' :: .sym '=' :: ts => do
    let (⟨.num, a⟩, ts) ← expr names fuel 0 ts | none
    some (⟨_, .addTo (← refs w) a⟩, ts)
  | fuel + 1, .word w :: .sym '−' :: .sym '=' :: ts => do
    let (⟨.num, a⟩, ts) ← expr names fuel 0 ts | none
    some (⟨_, .subtractFrom (← refs w) a⟩, ts)
  | fuel + 1, ts => expr names fuel 0 ts

end

def formula (names : List String) (text : List Char) : Option (Typed Ref names.length) :=
  match tokens text with
  | .line :: ts => match block refs names (10 * ts.length) ts with
    | some (e, []) => some e
    | _ => none
  | _ => none

end

def costRef : String → Option CostRef
  | "gas" => some .gas
  | "gasAfter" => some .gasAfter
  | "refund" => some .refund
  | "state" => some .state
  | "stateAfter" => some .stateAfter
  | _ => none

def cost (names : List String) (text : List Char) : Option (Cost names.length) :=
  match formula costRef names text with
  | some ⟨.unit, e⟩ => some e
  | _ => none

def halt (names : List String) (text : List Char) : Option (Halt names.length) :=
  match formula (fun _ => none) names text with
  | some ⟨.bool, e⟩ => some e
  | _ => none

def output (names : List String) (text : List Char) : Option (Output names.length) :=
  match formula (fun _ => none) names text with
  | some ⟨.num, e⟩ => some (.num e)
  | some ⟨.bool, e⟩ => some (.bool e)
  | _ => none

end EvmComputer.Formula.Parse
