import EvmComputer.Formula.Layered.Core

namespace EvmComputer.Formula

inductive Level where
  | atom | product | sum | compare | and | inline | statement | block

structure Form (arity : Nat) where
  level : Level
  start : String
  args : Fin arity → Level × String

def Form.text (form : Form arity) (args : Fin arity → String) : String :=
  form.start ++ String.join (List.ofFn fun i => args i ++ (form.args i).2)

structure Style (Op : List Ty → Ty → Type) (Ref : Type) where
  op : Op ts t → Form ts.length
  ref : Ref → String
  isName : String → Prop

inductive Var.Surface : Var Γ t → String → Prop
  | here : Var.Surface (.here (x := x)) x
  | there : x ≠ y → Var.Surface v x → Var.Surface (.there (x := y) v) x

def indented (s : String) : String := s!"\n{s}".replace '\n' "\n  "

variable (style : Style Op Ref)

inductive Expr.Surface : Level → Expr Op Ref Γ t → String → Prop
  | looser : Surface tight a s → tight.ctorIdx < loose.ctorIdx → Surface loose a s
  | parens : Surface .block a s → Surface .atom a s!"({s})"
  | unit : Surface .atom .unit "()"
  | num : Surface .atom (.num n) (toString n)
  | bool : Surface .atom (.bool b) (toString b)
  | var : style.isName x → Var.Surface v x → Surface .atom (.var v) x
  | op : (∀ i, Surface ((style.op f).args i).1 (args i) (s i)) →
      Surface (style.op f).level (.op f args) ((style.op f).text s)
  | addTo : Surface .inline a s → Surface .statement (.addTo r a) s!"{style.ref r} += {s}"
  | subtractFrom : Surface .inline a s →
      Surface .statement (.subtractFrom r a) s!"{style.ref r} −= {s}"
  | when : Surface .inline c s → Surface .block a t →
      Surface .statement (.ite c a .unit) s!"if {s} then{indented t}"
  | ite : Surface .inline c s → Surface .block a t → Surface .block b u →
      Surface .statement (.ite c a b) s!"if {s} then{indented t}\nelse{indented u}"
  | iteInline : Surface .inline c s → Surface .block a t → Surface .statement b u →
      Surface .statement (.ite c a b) s!"if {s} then{indented t}\nelse {u}"
  | seq : Surface .statement a s → Surface .block b t → Surface .block (.seq a b) s!"{s}\n{t}"
  | bind : style.isName x → Surface .inline a s → Surface .block b t →
      Surface .block (.bind x a b) s!"let {x} = {s}\n{t}"
  | bindBlock : style.isName x → Surface .block a s → Surface .block b t →
      Surface .block (.bind x a b) s!"let {x} ={indented s}\n{t}"

end EvmComputer.Formula
