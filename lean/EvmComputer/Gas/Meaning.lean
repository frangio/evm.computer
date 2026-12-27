module

public import EvmComputer.Gas.Measure
public import EthLib.Base.Except
public import EthLib.Execution.Proofs.Evm.Machine.Stack
public import EvmComputer.Gas.Expr
public import EvmComputer.Gas.Table

/-!
# What a gas cost means

`Means fork op e` says that EthLib's interpreter makes `op` pay exactly `e` at `fork`: every step
that runs `op` and goes on takes the value of `e` from the gas left, with each term read from the
frame before the step.

A call or a creation runs a child first. Its step goes on from the frame that ends the child, and
`childgas` is then the gas that the child was given minus the gas it gave back. Any other step uses no
child, so `childgas` is 0 there.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The address that a term's value names: its low 160 bits, as BALANCE reads an address. -/
def addressOf (n : Nat) : Address := toAddressMasked (BitVec.ofNat 256 n)

/-- The storage key that a term's value names. -/
def keyOf (n : Nat) : EthLib.Base.Bytes32 := U256.toBeBytes (BitVec.ofNat 256 n)

/-- 1 when a fact holds, and 0 otherwise. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- The code of an account, or empty when the state cannot give it. -/
def codeAt (evm : Evm fork Meter) (a : Address) : ByteArray :=
  match evm.state.getAccountCode a with
  | .ok code => code
  | .error _ => .empty

/-- The value of a function of terms in a frame. -/
def Fn.value (evm : Evm fork Meter) : Fn → Nat → Nat → Nat
  | .balance, a, _ => (evm.state.getAccount (addressOf a)).balance.toNat
  | .nonce, a, _ => (evm.state.getAccount (addressOf a)).nonce.toNat
  | .original, k, _ => (evm.state.getStorageOriginal evm.message.currentTarget (keyOf k)).toNat
  | .current, k, _ => (evm.state.getStorage evm.message.currentTarget (keyOf k)).toNat
  | .delegate, a, _ =>
    ((delegatedAddress (codeAt evm (addressOf a))).map (·.toNat)).getD 0
  | .cold, a, _ => bit (addressOf a ∉ evm.substate.accessedAddresses)
  | .dead, a, _ => bit (!evm.state.isAccountAlive (addressOf a))
  | .present, a, _ => bit (evm.state.accountExists (addressOf a))
  | .delegated, a, _ => bit (isValidDelegation (codeAt evm (addressOf a)))
  | .deleted, a, _ => bit (addressOf a ∈ evm.substate.accountsToDelete)
  | .jumpdest, x, _ => bit (isValidJumpDest evm.validJumpDestinations x)
  | .coldSlot, a, k =>
    bit (keyOf k ∉ evm.substate.accessedStorageKeys.getD (addressOf a) ∅)

/-- The address that a creation gives to its contract, from its operands and memory: CREATE hashes the
running contract and its nonce, and CREATE2 the running contract, the salt and the init code. It is 0
when EthLib gives no address, for a nonce that has no RLP. -/
def createdAddress (evm : Evm fork Meter) : Address :=
  let word (i : Nat) : U256 := evm.stack.val.getD i 0
  let memory := memoryExtend evm.memory
    (extendMemory evm.memory.size [(word 1, word 2)]).expandBy
  let scheme : CreateScheme := if nextOp evm = some .create2 then .create2 (word 3) else .create
  match scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes memory (word 1).toNat (word 2).toNat) with
  | .ok address => address
  | .error _ => Address.ofNat 0

/-- The value of a term in the frame before a step, where the step's child used `used` gas and
`addr` says which operands are addresses. An address operand is the account it names: the low 160
bits of its word, as EthLib reads it. -/
def Term.value (addr : Nat → Bool) (evm : Evm fork Meter) (used : Nat) : Term → Nat
  | .operand i =>
    let w := (evm.stack.val.getD i 0).toNat
    if addr i then w % 2 ^ 160 else w
  | .this => evm.message.currentTarget.toNat
  | .msize => evm.memory.size
  | .used => used
  | .static => bit evm.message.isStatic
  | .gasleft => GasMeter.gasLeft evm.gas
  | .reservoir => GasMeter.reservoir evm.gas
  | .depth => evm.message.depth
  | .returndatasize => evm.returnData.size
  | .created => (createdAddress evm).toNat
  | .app f a => f.value evm (a.value addr evm used) 0
  | .app2 f a b => f.value evm (a.value addr evm used) (b.value addr evm used)

/-- The values of the terms in the frame before a step. -/
def envOf (addr : Nat → Bool) (evm : Evm fork Meter) (used : Nat) : Env := Term.value addr evm used

/-- What a formula of execution gas says about `op` at `fork`: the opcode exists at the fork, so the
claim is not vacuous, and it pays the value of the formula. The meter is that of the fork: `Nat`
before Glamsterdam, and `StateGasMeter` from it. -/
def Means (fork : Fork) (op : Op) (e : Expr) (Meter : Type := Nat) [GasMeter Meter] : Prop :=
  op.since ≤ fork ∧ CostsExactly (Meter := Meter) fork op fun evm used =>
    e.eval (envOf (addressOperand op) evm used)

/-- `op` adds the value of the refund `r`. -/
abbrev RefundsExactly (fork : Fork) (op : Op) (r : Refund) (Meter : Type := Nat)
    [GasMeter Meter] : Prop :=
  RefundsBy (Meter := Meter) fork op fun evm child =>
    r.eval (envOf (addressOperand op) evm 0) child

/-- `op` uses the value of the state gas `s`. -/
abbrev StateExactly (fork : Fork) (op : Op) (s : StateGas) : Prop :=
  StateBy fork op fun evm child succeeds =>
    s.eval (envOf (addressOperand op) evm 0) child succeeds

/-- At `fork`, `op` pays the gas `c`: the execution gas, the refund, and the state gas, which is 0 before
Glamsterdam. The meter is that of the fork. -/
def Pays (fork : Fork) (op : Op) (c : Cost) : Prop :=
  if fork < .glamsterdam then
    Means fork op c.execution ∧ RefundsExactly fork op c.refund ∧ c.state = .own (.num 0)
  else Means fork op c.execution StateGasMeter ∧ RefundsExactly fork op c.refund StateGasMeter ∧
    StateExactly fork op c.state

/-! ## Error conditions -/

/-- `op` halts with an error exactly when its gas left is below the value of `need` or that of `cond`
is not 0. -/
abbrev HaltsIff (fork : Fork) (op : Op) (need cond : Expr) (Meter : Type := Nat)
    [GasMeter Meter] : Prop :=
  HaltsBy (Meter := Meter) fork op (fun evm => need.eval (envOf (addressOperand op) evm 0))
    fun evm => cond.eval (envOf (addressOperand op) evm 0) ≠ 0

/-- `HaltsIff` with the meter of the fork. -/
def HaltsAt (fork : Fork) (op : Op) (need cond : Expr) : Prop :=
  if fork < .glamsterdam then HaltsIff fork op need cond
  else HaltsIff fork op need cond StateGasMeter

end EvmComputer.Gas
