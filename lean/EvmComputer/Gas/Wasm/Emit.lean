import EvmComputer.Gas.Syntax
import Interpreter.Wasm.Syntax
import Interpreter.Wasm.Decoder.Wat
import Interpreter.Wasm.Validate

/-!
# Compiling gas formulas to WebAssembly

The gas calculator runs each cost as a WebAssembly function that returns its execution gas, its refund
and its state gas. This file defines folds over gas formulas (`Alg`, `Expr.fold`), compiles a cost to a Talos
`Wasm.Function` (`compile`), puts the costs of a page in one module (`gasModule`), prints that module as WAT text (`gasWat`), and
checks that Talos's decoder reads the text back to a matching, valid module (`watMatches`).

Values are natural numbers below `2^63` in `i64`s, but a refund or a state gas can be negative: when its formula is a
difference, the two sides are such numbers, and the result is a signed `i64`. A comparison `a = b` or `a ≠ b` of two address
terms (`Expr.addressPair`) is an input of its own, the bit `.same a b`. The generated code is
straight line: a check that fails traps by dividing by zero (`i32.const 1; ok; i32.div_u; drop`).
-/

namespace EvmComputer.Gas

/-! ## Folds over formulas -/

/-- The operations of the gas language other than `mem`, on values of type `β`. `eq` and `ne` also
see the formulas they compare, since a comparison of two addresses is an input of its own. -/
structure Alg (β : Type) where
  num : Nat → β
  term : Term → β
  add : β → β → β
  sub : β → β → β
  mul : β → β → β
  divFloor : β → β → β
  divCeil : β → β → β
  log256 : β → β
  log2 : β → β
  max : β → β → β
  ite : β → β → β
  eq : Expr → Expr → β → β → β
  ne : Expr → Expr → β → β → β
  lt : β → β → β
  le : β → β → β
  and : β → β → β
  or : β → β → β
  not : β → β

/-- `mem` over the ranges `ranges` (the offset's value, and the size and its value), written with
the other operations exactly as `Expr.memExpand` writes it. -/
def Alg.mem {β : Type} (A : Alg β) (ranges : List (β × Expr × β)) : β :=
  let before : β := A.divFloor (A.term .msize) (A.num 32)
  let price (a : β) : β := A.add (A.mul (A.num 3) a) (A.divFloor (A.mul a a) (A.num 512))
  let grown := ranges.foldl
    (fun words (o, se, s) => A.max words
      (A.ite (A.divCeil (A.add o s) (A.num 32)) (A.ne se (.num 0) s (A.num 0))))
    before
  A.sub (price grown) (price before)

mutual

/-- The fold of a formula, with `mem` folded as its expansion. -/
def Expr.fold {β : Type} (A : Alg β) : Expr → β
  | .num n => A.num n
  | .term t => A.term t
  | .add a b => A.add (a.fold A) (b.fold A)
  | .sub a b => A.sub (a.fold A) (b.fold A)
  | .mul a b => A.mul (a.fold A) (b.fold A)
  | .divFloor a b => A.divFloor (a.fold A) (b.fold A)
  | .divCeil a b => A.divCeil (a.fold A) (b.fold A)
  | .log256 a => A.log256 (a.fold A)
  | .log2 a => A.log2 (a.fold A)
  | .max a b => A.max (a.fold A) (b.fold A)
  | .ite a c => A.ite (a.fold A) (c.fold A)
  | .eq a b => A.eq a b (a.fold A) (b.fold A)
  | .ne a b => A.ne a b (a.fold A) (b.fold A)
  | .lt a b => A.lt (a.fold A) (b.fold A)
  | .le a b => A.le (a.fold A) (b.fold A)
  | .or a b => A.or (a.fold A) (b.fold A)
  | .not a => A.not (a.fold A)
  | .and a b => A.and (a.fold A) (b.fold A)
  | .mem ranges => A.mem (Expr.foldRanges A ranges)

/-- The folds of the ranges of a `mem`. -/
def Expr.foldRanges {β : Type} (A : Alg β) : List (Expr × Expr) → List (β × Expr × β)
  | [] => []
  | (o, s) :: rest => (o.fold A, s, s.fold A) :: Expr.foldRanges A rest

end

/-! ## The compiler -/

open Wasm

/-- `2^63 − 1`, the largest value. -/
def maxValue : UInt64 := 0x7FFFFFFFFFFFFFFF

section Code

variable (n : Nat)

/-! The scratch locals `x` (index `n`) and `y` (index `n + 1`) follow the `n` parameters. -/

/-- Pop the operands into the scratch locals: `x` the lower, `y` the top. -/
def saveXY : Program := [.localSet (n + 1), .localSet n]

/-- Trap, by dividing 1 by 0, unless the i32 that `ok` pushes is not 0. -/
def assert (ok : Program) : Program := ([.const 1] : Program) ++ ok ++ ([.divU, .drop] : Program)

/-- `x + y < 2^63`: the sum's top bit is 0. -/
def addOk : Program :=
  [.localGet n, .localGet (n + 1), .addI64, .constI64 63, .shrUI64, .eqzI64]
/-- `y ≤ x`. -/
def subOk : Program := [.localGet (n + 1), .localGet n, .leUI64]
/-- `x ≤ (2^63 − 1) / max(y, 1)`, that is `x × y < 2^63`. -/
def mulOk : Program :=
  [.localGet n, .constI64 maxValue, .localGet (n + 1), .localGet (n + 1), .eqzI64, .extendUI32,
    .orI64, .divUI64, .leUI64]

def addTail : Program :=
  saveXY n ++ assert (addOk n) ++ ([.localGet n, .localGet (n + 1), .addI64] : Program)
def subTail : Program :=
  saveXY n ++ assert (subOk n) ++ ([.localGet n, .localGet (n + 1), .subI64] : Program)
def mulTail : Program :=
  saveXY n ++ assert (mulOk n) ++ ([.localGet n, .localGet (n + 1), .mulI64] : Program)
def divFloorTail : Program := [.divUI64]
/-- `x / y + (x % y ≠ 0)`. -/
def divCeilTail : Program :=
  saveXY n ++ ([.localGet n, .localGet (n + 1), .divUI64, .localGet n, .localGet (n + 1), .remUI64,
    .constI64 0, .neI64, .extendUI32, .addI64] : Program)
/-- `(71 − clz(x − 1)) / 8` when `x ≠ 0`, and 0 when `x = 0`. -/
def log256Tail : Program :=
  [.localSet n, .constI64 71, .localGet n, .constI64 1, .subI64, .clzI64, .subI64, .constI64 8,
    .divUI64, .constI64 0, .localGet n, .constI64 0, .neI64, .select]
/-- `63 − clz(x)` when `x ≠ 0`, and 0 when `x = 0`. -/
def log2Tail : Program :=
  [.localSet n, .constI64 63, .localGet n, .clzI64, .subI64, .constI64 0, .localGet n,
    .constI64 0, .neI64, .select]
def maxTail : Program :=
  saveXY n ++ ([.localGet n, .localGet (n + 1), .localGet n, .localGet (n + 1), .gtUI64, .select] : Program)
def iteTail : Program :=
  saveXY n ++ ([.localGet n, .constI64 0, .localGet (n + 1), .constI64 0, .neI64, .select] : Program)
def eqTail : Program := [.eqI64, .extendUI32]
def neTail : Program := [.neI64, .extendUI32]
def ltTail : Program := [.ltUI64, .extendUI32]
def leTail : Program := [.leUI64, .extendUI32]
/-- `(x | y) ≠ 0`. -/
def orTail : Program := [.orI64, .constI64 0, .neI64, .extendUI32]
/-- `x = 0`. -/
def notTail : Program := [.eqzI64, .extendUI32]
def andTail : Program :=
  saveXY n ++ ([.localGet n, .constI64 0, .neI64, .localGet (n + 1), .constI64 0, .neI64, .and,
    .extendUI32] : Program)

/-- The code of a constant: it, or a trap when it is `2^63` or more (the trap is extended to
an i64 so that the code type-checks). -/
def numCode (v : Nat) : Program :=
  if v < 2 ^ 63 then [.constI64 (UInt64.ofNat v)] else [.const 1, .const 0, .divU, .extendUI32]

/-- The code of `a = b` (`ne := false`) or `a ≠ b` (`ne := true`): the input `.same x y` when `a`
and `b` are the address terms `x` and `y`, so that no code reads an address, and otherwise the
code of the operands `ca` and `cb` and a comparison. -/
def cmpCode (addr : Nat → Bool) (ix : Input → Nat) (ne : Bool) (a b : Expr) (ca cb : Program) :
    Program :=
  match Expr.addressPair addr a b with
  | some (x, y) => ([.localGet (ix (.same x y))] : Program) ++ (if ne then ([.eqzI64, .extendUI32] : Program) else [])
  | none => ca ++ cb ++ (if ne then neTail else eqTail)

/-- The code of the operations, with the input `i` in local `ix i` and the scratch locals at
`n` and `n + 1`. Each pushes one i64. -/
def compileAlg (addr : Nat → Bool) (ix : Input → Nat) : Alg Program where
  num v := numCode v
  term t := [.localGet (ix (.term t))]
  add a b := a ++ b ++ addTail n
  sub a b := a ++ b ++ subTail n
  mul a b := a ++ b ++ mulTail n
  divFloor a b := a ++ b ++ divFloorTail
  divCeil a b := a ++ b ++ divCeilTail n
  log256 a := a ++ log256Tail n
  log2 a := a ++ log2Tail n
  max a b := a ++ b ++ maxTail n
  ite a c := a ++ c ++ iteTail n
  eq ea eb a b := cmpCode addr ix false ea eb a b
  ne ea eb a b := cmpCode addr ix true ea eb a b
  lt a b := a ++ b ++ ltTail
  le a b := a ++ b ++ leTail
  or a b := a ++ b ++ orTail
  not a := a ++ notTail
  and a b := a ++ b ++ andTail n

end Code

/-- The code of a cost, when `addr` says which operands are addresses, with the input `i` in local
`ix i` and the scratch locals at `n` and `n + 1`: it pushes the cost's value as an i64, or
traps. -/
def compileCode (addr : Nat → Bool) (ix : Input → Nat) (n : Nat) (e : Expr) : Program :=
  e.fold (compileAlg n addr ix)

/-- The code of a formula whose value can be negative, as `compileCode`: it pushes the value as a
signed i64. Only a difference at the top of the formula can go below zero. -/
def signedCode (addr : Nat → Bool) (ix : Input → Nat) (n : Nat) : Expr → Program
  | .sub a b => compileCode addr ix n a ++ (compileCode addr ix n b ++ ([.subI64] : Program))
  | e => compileCode addr ix n e

/-- The local that holds an input: its position in the inputs. -/
def Cost.inputIndex (addr : Nat → Bool) (c : Cost) (i : Input) : Nat := (c.inputs addr).idxOf i

/-- The function of a cost, when `addr` says which operands are addresses: one i64 parameter per
input, in the order of `Cost.inputs addr`, two i64 scratch locals, and three i64 results: the
execution gas, and the refund and the state gas of the step itself, which are signed. The state gas is
0 for a cost that has none. -/
def compile (addr : Nat → Bool) (c : Cost) : Function where
  params := (c.inputs addr).map fun _ => .i64
  locals := [.i64, .i64]
  body := compileCode addr (c.inputIndex addr) (c.inputs addr).length c.execution ++
    (signedCode addr (c.inputIndex addr) (c.inputs addr).length c.refund.ownExpr ++
      signedCode addr (c.inputIndex addr) (c.inputs addr).length c.state.ownExpr)
  results := [.i64, .i64, .i64]

/-- The module of the costs of a page, each a name, the operands that are addresses, and a
formula: function `k` is the `k`th cost, exported under its name. -/
def gasModule (costs : List (String × (Nat → Bool) × Cost)) : Module where
  funcs := costs.map fun c => compile c.2.1 c.2.2
  exports := costs.mapIdx fun i c => { name := c.1, funcIdx := i }

/-! ## WebAssembly text -/

/-- The instructions that the compiler emits. -/
inductive Op where
  | localGet (i : Nat)
  | localSet (i : Nat)
  | i32Const (v : UInt32)
  | i64Const (v : UInt64)
  | i32DivU
  | i32And
  | drop
  | select
  | i64Add
  | i64Sub
  | i64Mul
  | i64DivU
  | i64RemU
  | i64ShrU
  | i64Or
  | i64Clz
  | i64Eqz
  | i64Eq
  | i64Ne
  | i64LtU
  | i64GtU
  | i64LeU
  | i64ExtendI32U
  deriving DecidableEq, Repr

/-- The Talos instruction. -/
def Op.instr : Op → Instruction
  | .localGet i => .localGet i
  | .localSet i => .localSet i
  | .i32Const v => .const v
  | .i64Const v => .constI64 v
  | .i32DivU => .divU
  | .i32And => .and
  | .drop => .drop
  | .select => .select none
  | .i64Add => .addI64
  | .i64Sub => .subI64
  | .i64Mul => .mulI64
  | .i64DivU => .divUI64
  | .i64RemU => .remUI64
  | .i64ShrU => .shrUI64
  | .i64Or => .orI64
  | .i64Clz => .clzI64
  | .i64Eqz => .eqzI64
  | .i64Eq => .eqI64
  | .i64Ne => .neI64
  | .i64LtU => .ltUI64
  | .i64GtU => .gtUI64
  | .i64LeU => .leUI64
  | .i64ExtendI32U => .extendUI32

/-- The text of the instruction. -/
def Op.wat : Op → String
  | .localGet i => s!"local.get {i}"
  | .localSet i => s!"local.set {i}"
  | .i32Const v => s!"i32.const {v.toNat}"
  | .i64Const v => s!"i64.const {v.toNat}"
  | .i32DivU => "i32.div_u"
  | .i32And => "i32.and"
  | .drop => "drop"
  | .select => "select"
  | .i64Add => "i64.add"
  | .i64Sub => "i64.sub"
  | .i64Mul => "i64.mul"
  | .i64DivU => "i64.div_u"
  | .i64RemU => "i64.rem_u"
  | .i64ShrU => "i64.shr_u"
  | .i64Or => "i64.or"
  | .i64Clz => "i64.clz"
  | .i64Eqz => "i64.eqz"
  | .i64Eq => "i64.eq"
  | .i64Ne => "i64.ne"
  | .i64LtU => "i64.lt_u"
  | .i64GtU => "i64.gt_u"
  | .i64LeU => "i64.le_u"
  | .i64ExtendI32U => "i64.extend_i32_u"

/-- The instruction as one the compiler emits, if it is one. -/
def opOf? : Instruction → Option Op
  | .localGet i => some (.localGet i)
  | .localSet i => some (.localSet i)
  | .const v => some (.i32Const v)
  | .constI64 v => some (.i64Const v)
  | .divU => some .i32DivU
  | .and => some .i32And
  | .drop => some .drop
  | .select none => some .select
  | .addI64 => some .i64Add
  | .subI64 => some .i64Sub
  | .mulI64 => some .i64Mul
  | .divUI64 => some .i64DivU
  | .remUI64 => some .i64RemU
  | .shrUI64 => some .i64ShrU
  | .orI64 => some .i64Or
  | .clzI64 => some .i64Clz
  | .eqzI64 => some .i64Eqz
  | .eqI64 => some .i64Eq
  | .neI64 => some .i64Ne
  | .ltUI64 => some .i64LtU
  | .gtUI64 => some .i64GtU
  | .leUI64 => some .i64LeU
  | .extendUI32 => some .i64ExtendI32U
  | _ => none

/-- A string in WAT text, with `"`, `\` and control characters escaped. -/
def watString (s : String) : String :=
  let hex (n : Nat) : String := String.singleton (Nat.digitChar n)
  let esc (c : Char) : String :=
    if c = '"' then "\\\"" else if c = '\\' then "\\\\"
    else if c.toNat < 0x20 ∨ c.toNat = 0x7f then "\\" ++ hex (c.toNat / 16) ++ hex (c.toNat % 16)
    else String.singleton c
  "\"" ++ String.join (s.toList.map esc) ++ "\""

/-- The text of an instruction; `unreachable` for one the compiler does not emit, which
`watMatches` then rejects. -/
def instrWat (i : Instruction) : String :=
  match opOf? i with
  | some o => o.wat
  | none => "unreachable"

def valueTypeWat : ValueType → String
  | .i32 => "i32"
  | .i64 => "i64"
  | .f32 => "f32"
  | .f64 => "f64"
  | _ => "unsupported"

def typesWat (keyword : String) (ts : List ValueType) : String :=
  if ts.isEmpty then "" else " (" ++ keyword ++ String.join (ts.map (" " ++ valueTypeWat ·)) ++ ")"

def funcWat (f : Function) : String :=
  "  (func" ++ typesWat "param" f.params ++ typesWat "result" f.results ++
    typesWat "local" f.locals ++ "\n" ++
    String.join (f.body.map fun i => "    " ++ instrWat i ++ "\n") ++ "  )\n"

/-- The WAT text of a module of functions and exports, as `wat2wasm` reads it. -/
def moduleWat (m : Module) : String :=
  "(module\n" ++ String.join (m.funcs.map funcWat) ++
    String.join (m.exports.map fun x =>
      "  (export " ++ watString x.name ++ " (func " ++ toString x.funcIdx ++ "))\n") ++ ")\n"

/-- The WAT text of the module of the costs of a page. -/
def gasWat (costs : List (String × (Nat → Bool) × Cost)) : String := moduleWat (gasModule costs)

/-! ### Reading the text back -/

def instrMatches (a b : Instruction) : Bool :=
  match opOf? a, opOf? b with
  | some x, some y => x == y
  | _, _ => false

def funcMatches (f g : Function) : Bool :=
  decide (f.params = g.params) && decide (f.locals = g.locals) &&
    decide (f.results = g.results) &&
    f.body.length == g.body.length && (f.body.zip g.body).all fun p => instrMatches p.1 p.2

/-- `m` has no imports, the exports of `m'`, and functions with the code of those of `m'`. -/
def moduleMatches (m m' : Module) : Bool :=
  m.imports.isEmpty && decide (m.exports = m'.exports) && m.funcs.length == m'.funcs.length &&
    (m.funcs.zip m'.funcs).all fun p => funcMatches p.1 p.2

/-- Talos's WAT decoder reads `gasWat costs` back to a module with the code of
`gasModule costs`, which Talos's validator (with its operand-stack type check) accepts. The
export program fails unless this holds. -/
def watMatches (costs : List (String × (Nat → Bool) × Cost)) : Bool :=
  match Wasm.Decoder.Wat.decodeForVerification (gasWat costs) with
  | .ok m => moduleMatches m (gasModule costs) && m.validate.toBool
  | .error _ => false

end EvmComputer.Gas
