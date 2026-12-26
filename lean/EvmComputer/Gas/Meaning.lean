module

public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Evm.OpTables
public import EthLib.Base.Except
public import EthLib.Execution.Proofs.Evm.Machine.Stack
public import EvmComputer.Gas.Expr
public import EvmComputer.Gas.Table

/-!
# What a gas cost means

`Means fork op e` says that EthLib's interpreter makes `op` pay exactly `e` at `fork`: every step
that runs `op` and goes on takes the value of `e` from the gas left, with each term read from the
frame before the step.

The meter is `Nat`, EthLib's meter of every fork up to BPO5, so the gas left is a number.

A call or a creation runs a child first. Its step goes on from the frame that ends the child, and
`childgas` is then the gas that the child was given minus the gas it gave back. Any other step uses no
child, so `childgas` is 0 there.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm

variable {fork : Fork}

/-- The address that a term's value names: its low 160 bits, as BALANCE reads an address. -/
def addressOf (n : Nat) : Address := toAddressMasked (BitVec.ofNat 256 n)

/-- The storage key that a term's value names. -/
def keyOf (n : Nat) : EthLib.Base.Bytes32 := U256.toBeBytes (BitVec.ofNat 256 n)

/-- 1 when a fact holds, and 0 otherwise. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- The code of an account, or empty when the state cannot give it. -/
def codeAt (evm : Evm fork Nat) (a : Address) : ByteArray :=
  match evm.state.getAccountCode a with
  | .ok code => code
  | .error _ => .empty

/-- The value of a function of terms in a frame. -/
def Fn.value (evm : Evm fork Nat) : Fn → Nat → Nat → Nat
  | .balance, a, _ => (evm.state.getAccount (addressOf a)).balance.toNat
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

/-- The value of a term in the frame before a step, where the step's child used `used` gas and
`addr` says which operands are addresses. An address operand is the account it names: the low 160
bits of its word, as EthLib reads it. -/
def Term.value (addr : Nat → Bool) (evm : Evm fork Nat) (used : Nat) : Term → Nat
  | .operand i =>
    let w := (evm.stack.val.getD i 0).toNat
    if addr i then w % 2 ^ 160 else w
  | .this => evm.message.currentTarget.toNat
  | .msize => evm.memory.size
  | .used => used
  | .static => bit evm.message.isStatic
  | .gasleft => evm.gas
  | .returndatasize => evm.returnData.size
  | .app f a => f.value evm (a.value addr evm used) 0
  | .app2 f a b => f.value evm (a.value addr evm used) (b.value addr evm used)

/-- The values of the terms in the frame before a step. -/
def envOf (addr : Nat → Bool) (evm : Evm fork Nat) (used : Nat) : Env := Term.value addr evm used

/-- The gas that the message of a step burned without running it: the gas of a creation whose
address collides, as EthLib's `stepWithCharges` reports it, and 0 for every other step. -/
def burned : Option StepCharge → Nat
  | some (.collision _ gas) => gas
  | _ => 0

/-- At `fork`, `op` pays exactly `cost` of the frame before the step and the gas its child used,
in every frame whose memory is whole words, as in every frame EthLib runs:

* a step that runs `op` and gives the next frame, without halting on an error other than
  REVERT, takes `cost evm used` from the gas left, where `used` is the gas a colliding creation
  burned, and 0 for every other step;
* a step that runs `op` and starts a child goes on from the frame that ends the child with
  `cost evm used` less gas than `evm` had, where `used` is the gas the child was given minus the
  gas it has left.

A step that halts on an error takes all the gas, whatever the cost, so the claim leaves it out. -/
def CostsExactly (fork : Fork) (op : Op) (cost : Evm fork Nat → Nat → Int) : Prop :=
  (∀ (evm after : Evm fork Nat) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → evm.memory.size % 32 = 0 →
      step fork evm = .ok (.next after) → (after.error = none ∨ after.error = some .revert) →
      (after.gas : Int) = evm.gas - cost evm (burned (stepWithCharges fork evm).2)) ∧
  (∀ (evm caller : Evm fork Nat) (message : Message fork) resume (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → evm.memory.size % 32 = 0 →
      step fork evm = .ok (.child caller message resume) →
      ∀ child after, child.gas ≤ message.gas → resume child = .ok after →
        (after.gas : Int) = evm.gas - cost evm (message.gas - child.gas))

/-- What a formula of execution gas says about `op` at `fork`: the opcode exists at the fork, so the
claim is not vacuous, and it pays the value of the formula. -/
def Means (fork : Fork) (op : Op) (e : Expr) : Prop :=
  op.since ≤ fork ∧ CostsExactly fork op fun evm used => e.eval (envOf (addressOperand op) evm used)

/-- The refund counter of a frame, which can be negative. -/
abbrev refundOf (evm : Evm fork Nat) : Int := evm.substate.refundCounter

/-- At `fork`, `op` adds exactly the refund `r` to the counter of the frame:

* a step that runs `op` and gives the next frame, without halting on an error other than REVERT,
  adds the value of `r` in the frame before the step, with 0 for a child;
* a step that runs `op` and starts a child goes on from the frame that ends the child with that
  value added, where the child adds its own counter, which starts at 0, or 0 when it fails.

A step that halts on an error loses the counter of its frame, so the claim leaves it out. -/
def RefundsExactly (fork : Fork) (op : Op) (r : Refund) : Prop :=
  (∀ (evm after : Evm fork Nat) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → step fork evm = .ok (.next after) →
      (after.error = none ∨ after.error = some .revert) →
      refundOf after = refundOf evm + r.eval (envOf (addressOperand op) evm 0) 0) ∧
  (∀ (evm caller : Evm fork Nat) (message : Message fork) resume (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → step fork evm = .ok (.child caller message resume) →
      ∀ child after, resume child = .ok after →
        refundOf after = refundOf evm + r.eval (envOf (addressOperand op) evm 0)
          (if child.error.isNone then refundOf child else 0))

/-! ## Error conditions -/

/-- A step halts with an error: it fails with an error that halts the frame, not one that aborts
the whole run, or it gives a frame that halted with an error other than REVERT. -/
def Halts (result : Except EvmError (StepResult fork Nat)) : Prop :=
  (∃ e, result = .error e ∧ e.aborts = false) ∨
    ∃ after e, result = .ok (.next after) ∧ after.error = some e ∧ e ≠ .revert

/-- The stack has the words that `op` takes, and room for the words it leaves. -/
def StackFits (op : Op) (evm : Evm fork Nat) : Prop :=
  ∃ takes leaves, op.stackWords (immediateByte evm.code evm.pc) = some (takes, leaves) ∧
    takes ≤ evm.stack.val.length ∧ evm.stack.val.length - takes + leaves ≤ 1024

/-- At `fork`, `op` halts with an error exactly when its gas left is below `need` or `cond`
holds, in every frame that holds no error yet, whose memory is whole words, whose stack fits
`op`, and whose step does not abort the whole run. `need` is the gas that the step charges before it can go on, and `cond`
is the opcode's own error condition, 0 for an opcode that has none. -/
def HaltsIff (fork : Fork) (op : Op) (need cond : Expr) : Prop :=
  op.since ≤ fork ∧
  ∀ (evm : Evm fork Nat) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → evm.memory.size % 32 = 0 →
      evm.error = none → StackFits op evm →
      (∀ e, step fork evm = .error e → e.aborts = false) →
      (Halts (step fork evm) ↔
        ((evm.gas : Int) < need.eval (envOf (addressOperand op) evm 0) ∨
          cond.eval (envOf (addressOperand op) evm 0) ≠ 0))

/-! ## Least and greatest gas -/

/-- A step of `op` from `evm` goes on and takes `c` gas, not counting what its child used: the
frame holds no error and has whole-word memory, and either the step gives the next frame without
halting on an error, with `c` its gas less what a colliding creation burned, or it starts a child
and goes on from the frame that ends it with `c` less gas, not counting the child's. -/
def Charges (fork : Fork) (op : Op) (evm : Evm fork Nat) (c : Int) : Prop :=
  ∃ hpc : evm.pc < evm.code.size, Op.ofByte fork evm.code[evm.pc] = some op ∧
    evm.memory.size % 32 = 0 ∧ evm.error = none ∧
    ((∃ after, step fork evm = .ok (.next after) ∧
        (after.error = none ∨ after.error = some .revert) ∧
        c = (evm.gas : Int) - after.gas - burned (stepWithCharges fork evm).2) ∨
      ∃ caller message resume child after,
        step fork evm = .ok (.child caller message resume) ∧ child.gas ≤ message.gas ∧
          resume child = .ok after ∧
          c = (evm.gas : Int) - after.gas - (message.gas - child.gas))

/-- At `fork`, every step of `op` that goes on takes at least `lo` gas, not counting its child's,
and some step takes exactly `lo`. With `some hi`, every step takes at most `hi` and some step takes
exactly `hi`. With `none`, some step takes at least 2^64 gas, more than any transaction carries:
a word bounds every operand, so the greatest charge is finite, but it is of no use to show. -/
def GasRange (fork : Fork) (op : Op) (lo : Nat) (hi : Option Nat) : Prop :=
  (∀ evm c, Charges fork op evm c → lo ≤ c) ∧ (∃ evm, Charges fork op evm lo) ∧
    match hi with
    | some hi => (∀ evm c, Charges fork op evm c → c ≤ hi) ∧ ∃ evm, Charges fork op evm hi
    | none => ∃ evm c, Charges fork op evm c ∧ 2 ^ 64 ≤ c

end EvmComputer.Gas
