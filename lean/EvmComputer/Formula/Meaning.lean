import EvmComputer.Formula.Table
import EvmComputer.Gas.Measure

namespace EvmComputer.Formula

open EthLib.Base (Fork)
open EthLib.Execution.Evm

def costAt (fork : Fork) (op : Op) : Option (Cost (names op).length) :=
  ((costs op).latest fork).map (·.formula)

def haltAt (fork : Fork) (op : Op) : Option (Halt (names op).length) :=
  ((halts op).latest fork).map (·.formula)

def outputOf (op : Op) : Option (Output (names op).length) :=
  (outputFormulas op).map (·.formula)

def isAddress : Op → Nat → Bool
  | .balance | .extcodesize | .extcodehash | .extcodecopy | .selfdestruct => (· = 0)
  | .call | .callcode | .delegatecall | .staticcall => (· = 1)
  | _ => fun _ => false

section

variable [GasMeter Meter] (op : Op) (evm : Evm fork Meter)

def operand (i : Nat) : Nat :=
  let word := (evm.stack.val.getD i 0).toNat
  if isAddress op i then word % 2 ^ 160 else word

def operands : Env (Operands n) := .ofOperands fun i => operand op evm i

end

section

variable (Meter : Type) [GasMeter Meter] (fork : Fork) (op : Op) (cost : Cost n) (halt : Halt n)

structure Runs : Prop where
  gas (child : Child) : Gas.CostsExactly (Meter := Meter) fork op fun evm used =>
    cost.gasPaid (namesOf evm { child with gas := used }) (operands op evm)
  refund (child : Child) : Gas.RefundsBy (Meter := Meter) fork op fun evm added =>
    cost.refund (namesOf evm { child with refund := added }) (operands op evm)
  halts (child : Child) : Gas.HaltsBy (Meter := Meter) fork op
    (fun evm => cost.gasNeeded (namesOf evm child) (operands op evm) (GasMeter.reservoir evm.gas))
    (fun evm => halt.value (namesOf evm child) (operands op evm) = true)

def NoState : Prop := ∀ (evm : Evm fork Nat) (child : Child),
  cost.statePaid (namesOf evm child) (operands op evm) = 0

def PaysState : Prop := ∀ child : Child, Gas.StateBy fork op fun evm used succeeds =>
  cost.statePaid (namesOf evm { child with state := used, succeeds }) (operands op evm)

def Describes : Prop :=
  if fork < .glamsterdam then Runs Nat fork op cost halt ∧ NoState fork op cost
  else Runs StateGasMeter fork op cost halt ∧ PaysState fork op cost

end

def Pushes (fork : Fork) (op : Op) (output : Output n) : Prop :=
  op.since ≤ fork ∧
  ∀ (Meter : Type) [GasMeter Meter] (evm : Evm fork Meter) (child : Child)
    (hpc : evm.pc < evm.code.size), Op.ofByte fork evm.code[evm.pc] = some op →
      ∀ result, step fork evm = .ok result → ∃ after, result = .next after ∧
        n ≤ evm.stack.val.length ∧
        after.stack.val =
          output.word (namesOf evm child) (operands op evm) :: evm.stack.val.drop n ∧
        after = { evm with stack := after.stack, gas := after.gas, pc := evm.pc + 1 }

end EvmComputer.Formula
