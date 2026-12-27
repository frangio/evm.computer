namespace EvmComputer.Formula

inductive Ty where
  | num | bool | unit
  deriving DecidableEq

inductive Binary : Ty → Type where
  | add : Binary .num
  | sub : Binary .num
  | mul : Binary .num
  | div : Binary .num
  | pow : Binary .num
  | bitAnd : Binary .num
  | lt : Binary .bool
  | gt : Binary .bool
  | eq : Binary .bool

abbrev Scope := List Ty

inductive Var : Scope → Ty → Type where
  | here : Var (t :: Γ) t
  | there : Var Γ t → Var (s :: Γ) t

variable (Read : (arity : Nat) → (result : Ty) → Type) (Ref : Type)

inductive Expr : Scope → Ty → Type where
  | unit : Expr Γ .unit
  | num : Nat → Expr Γ .num
  | bool : Bool → Expr Γ .bool
  | var : Var Γ t → Expr Γ t
  | read : Read n t → (Fin n → Expr Γ .num) → Expr Γ t
  | log2 : Expr Γ .num → Expr Γ .num
  | binary : Binary t → Expr Γ .num → Expr Γ .num → Expr Γ t
  | bind : Expr Γ s → Expr (s :: Γ) t → Expr Γ t
  | seq : Expr Γ .unit → Expr Γ t → Expr Γ t
  | ite : Expr Γ .bool → Expr Γ t → Expr Γ t → Expr Γ t
  | addTo : Ref → Expr Γ .num → Expr Γ .unit

end EvmComputer.Formula
