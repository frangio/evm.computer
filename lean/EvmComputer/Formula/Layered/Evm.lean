import EvmComputer.Formula.Layered.Operators
import EvmComputer.Gas.Measure

namespace EvmComputer.Formula

open EthLib.Base
open EthLib.Execution.Evm

inductive Read : List Ty → Ty → Type where
  | this : Read [] .num
  | msize : Read [] .num
  | gasLeft : Read [] .num
  | reservoir : Read [] .num
  | depth : Read [] .num
  | returnDataSize : Read [] .num
  | created : Read [] .num
  | childGas : Read [] .num
  | childRefund : Read [] .num
  | childState : Read [] .num
  | childSucceeds : Read [] .bool
  | static : Read [] .bool
  | balance : Read [.num] .num
  | nonce : Read [.num] .num
  | original : Read [.num] .num
  | current : Read [.num] .num
  | delegate : Read [.num] .num
  | cold : Read [.num] .bool
  | coldSlot : Read [.num] .bool
  | dead : Read [.num] .bool
  | present : Read [.num] .bool
  | delegated : Read [.num] .bool
  | deleted : Read [.num] .bool
  | jumpdest : Read [.num] .bool
  | mem : Read [.num, .num] .num
  | mem₂ : Read [.num, .num, .num, .num] .num

abbrev Operands (names : List String) : Context := names.map (·, .num)

def Locals.ofOperands : ∀ {names}, (Fin names.length → Int) → Locals (Operands names)
  | [], _ => .nil
  | _ :: _, f => .cons (f 0) (ofOperands fun i => f i.succ)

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

def memoryPrice (words : Int) : Int := 3 * words + words * words / 512

def endWord (offset size : Int) : Int := if size = 0 then 0 else (offset + size + 31) / 32

def memoryCost (ends : List Int) : Int :=
  let old := (evm.memory.size : Int) / 32
  memoryPrice (ends.foldl Max.max old) - memoryPrice old

def codeAt (a : Address) : ByteArray := (evm.state.getAccountCode a).toOption.getD .empty

def createdAddress : Address :=
  let operand (i : Nat) : U256 := evm.stack.val.getD i 0
  let memory := memoryExtend evm.memory
    (extendMemory evm.memory.size [(operand 1, operand 2)]).expandBy
  let scheme : CreateScheme := if Gas.nextOp evm = some .create2 then .create2 (operand 3) else .create
  let creator := evm.message.currentTarget
  (scheme.address creator (evm.state.getAccount creator).nonce.toNat
    (memoryReadBytes memory (operand 1).toNat (operand 2).toNat)).toOption.getD (Address.ofNat 0)

def Read.function (child : Child) : Read ts t → Function ts t
  | .this => (evm.message.currentTarget.toNat : Int)
  | .msize => (evm.memory.size : Int)
  | .gasLeft => (GasMeter.gasLeft evm.gas : Int)
  | .reservoir => (GasMeter.reservoir evm.gas : Int)
  | .depth => (evm.message.depth : Int)
  | .returnDataSize => (evm.returnData.size : Int)
  | .created => ((createdAddress evm).toNat : Int)
  | .childGas => child.gas
  | .childRefund => child.refund
  | .childState => child.state
  | .childSucceeds => child.succeeds
  | .static => evm.message.isStatic
  | .balance => fun a => ((evm.state.getAccount (address a)).balance.toNat : Int)
  | .nonce => fun a => ((evm.state.getAccount (address a)).nonce.toNat : Int)
  | .original => fun a =>
    ((evm.state.getStorageOriginal evm.message.currentTarget (slot a)).toNat : Int)
  | .current => fun a =>
    ((evm.state.getStorage evm.message.currentTarget (slot a)).toNat : Int)
  | .delegate => fun a =>
    (((delegatedAddress (codeAt evm (address a))).map (·.toNat)).getD 0 : Nat)
  | .cold => fun a => decide (address a ∉ evm.substate.accessedAddresses)
  | .coldSlot => fun a =>
    decide (slot a ∉ evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)
  | .dead => fun a => !evm.state.isAccountAlive (address a)
  | .present => fun a => evm.state.accountExists (address a)
  | .delegated => fun a => isValidDelegation (codeAt evm (address a))
  | .deleted => fun a => decide (address a ∈ evm.substate.accountsToDelete)
  | .jumpdest => fun a =>
    decide (0 ≤ a) && isValidJumpDest evm.validJumpDestinations a.toNat
  | .mem => fun a b => memoryCost evm [endWord a b]
  | .mem₂ => fun a b c d => memoryCost evm [endWord a b, endWord c d]

inductive Op : List Ty → Ty → Type where
  | operator : Operator ts t → Op ts t
  | read : Read ts t → Op ts t

def envOf (child : Child) : Env Op := fun _ _ => fun
  | .operator o => o.function.apply
  | .read r => (r.function evm child).apply

end

inductive CostRef where
  | gas | gasAfter | refund | state | stateAfter
  deriving DecidableEq

abbrev Cost (names : List String) := Expr Op CostRef (Operands names) .unit
abbrev Halt (names : List String) := Expr Op Empty (Operands names) .bool

inductive Output (names : List String) where
  | num : Expr Op Empty (Operands names) .num → Output names
  | bool : Expr Op Empty (Operands names) .bool → Output names

variable (env : Env Op) (locals : Locals (Operands names))

namespace Cost

variable (cost : Cost names)

def gasPaid : Int := cost.total env locals .gas + cost.total env locals .gasAfter
def refund : Int := cost.total env locals .refund
def statePaid : Int := cost.total env locals .state + cost.total env locals .stateAfter

def gasNeeded (reservoir : Int) : Int :=
  cost.total env locals .gas + Max.max 0 (cost.total env locals .state - reservoir)

end Cost

def Output.word : Output names → U256
  | .num e => Formula.word (e.value env locals)
  | .bool e => if e.value env locals then 1 else 0

def Read.word : Read ts t → String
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
  | .mem => "mem"
  | .mem₂ => "mem"

def CostRef.word : CostRef → String
  | .gas => "gas"
  | .gasAfter => "gasAfter"
  | .refund => "refund"
  | .state => "state"
  | .stateAfter => "stateAfter"

def IsName (x : String) : Prop :=
  x.all Char.isAlphanum ∧ x.any Char.isAlpha ∧
  x ∉ ["let", "if", "then", "else", "and", "or", "not", "true", "false"] ∧
  ∀ {ts t} (r : Read ts t), x ≠ r.word

def style (ref : Ref → String) : Style Op Ref where
  op
    | .operator o => o.form
    | .read r => .call r.word
  ref := ref
  isName := IsName

def Cost.Surface (cost : Cost names) (text : String) : Prop :=
  Expr.Surface (style CostRef.word) .block cost text

def Halt.Surface (halt : Halt names) (text : String) : Prop :=
  Expr.Surface (style nofun) .block halt text

def Output.Surface : Output names → String → Prop
  | .num e, text | .bool e, text => Expr.Surface (style nofun) .block e text

end EvmComputer.Formula
