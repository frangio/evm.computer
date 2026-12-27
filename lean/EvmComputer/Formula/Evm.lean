import EvmComputer.Formula.Semantics
import EvmComputer.Formula.Short
import EvmComputer.Gas.Measure
import Mathlib.Data.Fin.VecNotation

namespace EvmComputer.Formula

open EthLib.Base
open EthLib.Execution.Evm

inductive Read : (arity : Nat) → (result : Ty) → Type where
  | this : Read 0 .num
  | msize : Read 0 .num
  | gasLeft : Read 0 .num
  | reservoir : Read 0 .num
  | depth : Read 0 .num
  | returnDataSize : Read 0 .num
  | created : Read 0 .num
  | childGas : Read 0 .num
  | childRefund : Read 0 .num
  | childState : Read 0 .num
  | childSucceeds : Read 0 .bool
  | static : Read 0 .bool
  | balance : Read 1 .num
  | nonce : Read 1 .num
  | original : Read 1 .num
  | current : Read 1 .num
  | delegate : Read 1 .num
  | cold : Read 1 .bool
  | coldSlot : Read 1 .bool
  | dead : Read 1 .bool
  | present : Read 1 .bool
  | delegated : Read 1 .bool
  | deleted : Read 1 .bool
  | jumpdest : Read 1 .bool

inductive Short : (arity : Nat) → Type where
  | max : Short 2
  | ceilDiv : Short 2
  | truncDiv : Short 2
  | rem : Short 2
  | bitOr : Short 2
  | bitXor : Short 2
  | ceilLog256 : Short 1
  | signed : Short 1
  | mem : Short 2
  | mem₂ : Short 4

inductive Name : (arity : Nat) → (result : Ty) → Type where
  | read : Read n t → Name n t
  | short : Short n → Name n .num

abbrev Operands (n : Nat) : Scope := List.replicate n .num

def Env.ofOperands : ∀ {n}, (Fin n → Int) → Env (Operands n)
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (ofOperands fun i => f i.succ)

namespace Short

abbrev a : Expr Read Empty (.num :: Γ) .num := .var .here
abbrev b : Expr Read Empty (s :: .num :: Γ) .num := .var (.there .here)
abbrev c : Expr Read Empty (s :: t :: .num :: Γ) .num := .var (.there (.there .here))
abbrev d : Expr Read Empty (s :: t :: u :: .num :: Γ) .num := .var (.there (.there (.there .here)))
abbrev msize : Expr Read Empty Γ .num := .read .msize ![]

def body : Short n → Expr Read Empty (Operands n) .num
  | .max => .max a b
  | .ceilDiv => .ceilDiv a b
  | .truncDiv => .truncDiv a b
  | .rem => .rem a b
  | .bitOr => .bitOr a b
  | .bitXor => .bitXor a b
  | .ceilLog256 => .ceilLog256 a
  | .signed => .signed a
  | .mem => .memoryCost msize [(a, b)]
  | .mem₂ => .memoryCost msize [(a, b), (c, d)]

end Short

def Name.value (reads : Reads Read) : Name n t → (Fin n → Int) → t.Value
  | .read r, args => reads r args
  | .short s, args => s.body.value reads (.ofOperands args)

structure Child where
  gas : Int := 0
  refund : Int := 0
  state : Int := 0
  succeeds : Bool := false

def word (a : Int) : U256 := BitVec.ofInt 256 a
def address (a : Int) : Address := toAddressMasked (word a)
def slot (a : Int) : Bytes32 := (word a).toBeBytes

section

variable [GasMeter Meter] (evm : Evm fork Meter)

def codeAt (a : Address) : ByteArray := (evm.state.getAccountCode a).toOption.getD .empty

def createdAddress : Address :=
  let operand (i : Nat) : U256 := evm.stack.val.getD i 0
  let memory := memoryExtend evm.memory
    (extendMemory evm.memory.size [(operand 1, operand 2)]).expandBy
  let scheme : CreateScheme := if Gas.nextOp evm = some .create2 then .create2 (operand 3) else .create
  let creator := evm.message.currentTarget
  (scheme.address creator (evm.state.getAccount creator).nonce.toNat
    (memoryReadBytes memory (operand 1).toNat (operand 2).toNat)).toOption.getD (Address.ofNat 0)

def Read.value (child : Child) : Read n t → (Fin n → Int) → t.Value
  | .this, _ => (evm.message.currentTarget.toNat : Int)
  | .msize, _ => (evm.memory.size : Int)
  | .gasLeft, _ => (GasMeter.gasLeft evm.gas : Int)
  | .reservoir, _ => (GasMeter.reservoir evm.gas : Int)
  | .depth, _ => (evm.message.depth : Int)
  | .returnDataSize, _ => (evm.returnData.size : Int)
  | .created, _ => ((createdAddress evm).toNat : Int)
  | .childGas, _ => child.gas
  | .childRefund, _ => child.refund
  | .childState, _ => child.state
  | .childSucceeds, _ => child.succeeds
  | .static, _ => evm.message.isStatic
  | .balance, a => ((evm.state.getAccount (address (a 0))).balance.toNat : Int)
  | .nonce, a => ((evm.state.getAccount (address (a 0))).nonce.toNat : Int)
  | .original, a =>
    ((evm.state.getStorageOriginal evm.message.currentTarget (slot (a 0))).toNat : Int)
  | .current, a =>
    ((evm.state.getStorage evm.message.currentTarget (slot (a 0))).toNat : Int)
  | .delegate, a =>
    (((delegatedAddress (codeAt evm (address (a 0)))).map (·.toNat)).getD 0 : Nat)
  | .cold, a => decide (address (a 0) ∉ evm.substate.accessedAddresses)
  | .coldSlot, a =>
    decide (slot (a 0) ∉ evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)
  | .dead, a => !evm.state.isAccountAlive (address (a 0))
  | .present, a => evm.state.accountExists (address (a 0))
  | .delegated, a => isValidDelegation (codeAt evm (address (a 0)))
  | .deleted, a => decide (address (a 0) ∈ evm.substate.accountsToDelete)
  | .jumpdest, a =>
    decide (0 ≤ a 0) && isValidJumpDest evm.validJumpDestinations (a 0).toNat

def namesOf (child : Child) : Reads Name := fun _ _ => Name.value fun _ _ => Read.value evm child

end

inductive CostRef where
  | gas | gasAfter | refund | state | stateAfter
  deriving DecidableEq

abbrev Cost (n : Nat) := Expr Name CostRef (Operands n) .unit
abbrev Halt (n : Nat) := Expr Name Empty (Operands n) .bool

inductive Output (n : Nat) where
  | num : Expr Name Empty (Operands n) .num → Output n
  | bool : Expr Name Empty (Operands n) .bool → Output n

variable (reads : Reads Name) (env : Env (Operands n))

namespace Cost

variable (cost : Cost n)

def gasPaid : Int := cost.added reads .gas env + cost.added reads .gasAfter env
def refund : Int := cost.added reads .refund env
def statePaid : Int := cost.added reads .state env + cost.added reads .stateAfter env

def gasNeeded (reservoir : Int) : Int :=
  cost.added reads .gas env + Max.max 0 (cost.added reads .state env - reservoir)

end Cost

def Output.word : Output n → U256
  | .num e => Formula.word (e.value reads env)
  | .bool e => if e.value reads env then 1 else 0

end EvmComputer.Formula
