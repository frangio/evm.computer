import EvmComputer.Formula.Evm

namespace EvmComputer.Formula

structure Named (α : Type) where
  lets : List String
  formula : α

namespace Print

def read : Read n t → String
  | .this => "this"
  | .msize => "msize"
  | .gasLeft => "gasleft"
  | .reservoir => "reservoir"
  | .depth => "depth"
  | .returnDataSize => "returndatasize"
  | .created => "created"
  | .childGas => "childgas"
  | .childRefund => "childrefund"
  | .childState => "childstate"
  | .childSucceeds => "childsucceeds"
  | .static => "static"
  | .balance => "balance"
  | .nonce => "nonce"
  | .original => "original"
  | .current => "current"
  | .delegate => "delegate"
  | .cold => "cold"
  | .coldSlot => "coldSlot"
  | .dead => "dead"
  | .present => "exists"
  | .delegated => "delegated"
  | .deleted => "deleted"
  | .jumpdest => "jumpdest"

def costRef : CostRef → String
  | .gas => "gas"
  | .gasAfter => "gasAfter"
  | .refund => "refund"
  | .state => "state"
  | .stateAfter => "stateAfter"

inductive Level where
  | block | action | branch | or | and | compare | sum | product | operator | atom

structure Text where
  level : Level
  text : String

def Text.at (a : Text) (level : Level) : String :=
  if a.level.ctorIdx < level.ctorIdx then "(" ++ a.text ++ ")" else a.text

def Text.indented (a : Text) : String :=
  String.ofList (("\n" ++ a.text).toList.flatMap fun c => if c = '\n' then ['\n', ' ', ' '] else [c])

def Text.bound (a : Text) : String :=
  if a.level.ctorIdx < Level.or.ctorIdx then a.indented else " " ++ a.text

def Text.otherwise (a : Text) : String :=
  if a.level.ctorIdx = Level.branch.ctorIdx then " " ++ a.text else a.indented

def between (level left right : Level) (symbol : String) (a b : Text) : Text :=
  ⟨level, a.at left ++ " " ++ symbol ++ " " ++ b.at right⟩

def call (name : String) (args : List Text) : Text :=
  ⟨.atom, if args.isEmpty then name else name ++ "(" ++ ", ".intercalate (args.map (·.at .or)) ++ ")"⟩

def quotient (left right : String) (a b : Text) : Text :=
  ⟨.atom, left ++ a.at .sum ++ " / " ++ b.at .sum ++ right⟩

def name : {n : Nat} → {t : Ty} → Name n t → (Fin n → Text) → Text
  | _, _, .short .max, args => call "max" (List.ofFn args)
  | _, _, .short .truncDiv, args => call "truncDiv" (List.ofFn args)
  | _, _, .short .signed, args => call "signed" (List.ofFn args)
  | _, _, .short .mem, args => call "mem" (List.ofFn args)
  | _, _, .short .mem₂, args => call "mem" (List.ofFn args)
  | _, _, .short .ceilDiv, args => quotient "⌈" "⌉" (args 0) (args 1)
  | _, _, .short .rem, args => between .operator .atom .atom "%" (args 0) (args 1)
  | _, _, .short .bitOr, args => between .operator .atom .atom "|" (args 0) (args 1)
  | _, _, .short .bitXor, args => between .operator .atom .atom "^" (args 0) (args 1)
  | _, _, .short .ceilLog256, args => ⟨.atom, "⌈log256(" ++ (args 0).at .or ++ ")⌉"⟩
  | _, _, .read r, args => call (read r) (List.ofFn args)

def binary : Binary t → Text → Text → Text
  | .add => between .sum .sum .product "+"
  | .sub => between .sum .sum .product "−"
  | .mul => between .product .product .operator "×"
  | .div => quotient "⌊" "⌋"
  | .pow => between .operator .atom .atom "**"
  | .bitAnd => between .operator .atom .atom "&"
  | .lt => between .compare .sum .sum "<"
  | .gt => between .compare .sum .sum ">"
  | .eq => between .compare .sum .sum "="

def var : List String → Var Γ t → String
  | x :: _, .here => x
  | _ :: names, .there v => var names v
  | [], _ => ""

variable (ref : Ref → String)

def expr (names lets : List String) : Expr Name Ref Γ t → Text
  | .unit => ⟨.atom, "()"⟩
  | .num n => ⟨.atom, toString n⟩
  | .bool b => ⟨.atom, toString b⟩
  | .var v => ⟨.atom, var names v⟩
  | .read r args => name r fun i => expr names lets (args i)
  | .log2 a => ⟨.atom, "⌊log2(" ++ (expr names lets a).at .or ++ ")⌋"⟩
  | .binary .sub (.binary .sub (.num 0) a) (.num 1) => ⟨.atom, "~" ++ (expr names lets a).at .atom⟩
  | .binary .mul a (.binary .pow (.num 2) b) =>
    between .operator .atom .atom "<<" (expr names lets a) (expr names lets b)
  | .binary .div a (.binary .pow (.num 2) b) =>
    between .operator .atom .atom ">>" (expr names lets a) (expr names lets b)
  | .binary op a b => binary op (expr names lets a) (expr names lets b)
  | .bind a b =>
    let x := lets.headD ""
    ⟨.block, "let " ++ x ++ " =" ++ (expr names lets a).bound ++ "\n" ++
      (expr (x :: names) lets.tail b).text⟩
  | .seq a b => ⟨.block, (expr names lets a).at .action ++ "\n" ++ (expr names lets b).text⟩
  | .ite (.binary .eq a b) (.bool false) (.bool true) =>
    between .compare .sum .sum "≠" (expr names lets a) (expr names lets b)
  | .ite (.binary .lt b a) (.bool false) (.bool true) =>
    between .compare .sum .sum "≤" (expr names lets a) (expr names lets b)
  | .ite a (.bool false) (.bool true) => ⟨.atom, "not " ++ (expr names lets a).at .atom⟩
  | .ite a b (.bool false) => between .and .and .compare "and" (expr names lets a) (expr names lets b)
  | .ite a (.bool true) b => between .or .or .and "or" (expr names lets a) (expr names lets b)
  | .ite c a .unit =>
    ⟨.branch, "if " ++ (expr names lets c).at .or ++ " then" ++ (expr names lets a).indented⟩
  | .ite c a b =>
    ⟨.branch, "if " ++ (expr names lets c).at .or ++ " then" ++ (expr names lets a).indented ++
      "\nelse" ++ (expr names lets b).otherwise⟩
  | .addTo r (.binary .sub (.num 0) a) => ⟨.action, ref r ++ " −= " ++ (expr names lets a).at .or⟩
  | .addTo r a => ⟨.action, ref r ++ " += " ++ (expr names lets a).at .or⟩

def cost (names : List String) (cost : Named (Cost n)) : String :=
  (expr costRef names cost.lets cost.formula).text

def halt (names : List String) (halt : Named (Halt n)) : String :=
  (expr nofun names halt.lets halt.formula).text

def output (names : List String) (output : Named (Output n)) : String :=
  match output.formula with
  | .num e | .bool e => (expr nofun names output.lets e).text

end Print

end EvmComputer.Formula
