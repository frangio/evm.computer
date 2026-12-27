module

public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Evm.OpTables

/-!
# What a step takes

What EthLib's interpreter takes from a frame in one step of an opcode, and when the step halts, as
statements about functions of the frame. They name no formula language.

The meter is `Nat` up to BPO5, so the gas left is a number. From Glamsterdam it is `StateGasMeter`,
which also pays state gas, from a reservoir and then from the gas left. The execution gas of a step
is then the drop in the gas that the frame holds (`heldOf`): the gas left, and the state gas that
came out of it. So execution gas does not count state gas, and `StateBy` says what that is.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork)
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The opcode that a frame runs next. -/
def nextOp (evm : Evm fork Meter) : Option Op :=
  if h : evm.pc < evm.code.size then Op.ofByte fork evm.code[evm.pc] else none

/-- The gas that the message of a step burned without running it: the gas of a creation whose
address collides, as EthLib's `stepWithCharges` reports it, and 0 for every other step. -/
def burned : Option StepCharge → Nat
  | some (.collision _ gas) => gas
  | _ => 0

/-- The execution gas that a frame holds: its gas left, and from Glamsterdam also the state gas that
it paid out of its gas left. -/
abbrev heldOf (evm : Evm fork Meter) : Nat := GasMeter.gasHeld evm.gas

/-- At `fork`, `op` pays exactly `cost` of the frame before the step and the gas its child used,
in every frame whose memory is whole words, as in every frame EthLib runs:

* a step that runs `op` and gives the next frame, without halting on an error other than
  REVERT, takes `cost evm used` from the gas left, where `used` is the gas a colliding creation
  burned, and 0 for every other step;
* a step that runs `op` and starts a child goes on from the frame that ends the child with
  `cost evm used` less gas than `evm` had, where `used` is the gas the child was given minus the
  gas it has left.

A step that halts on an error takes all the gas, whatever the cost, so the claim leaves it out. -/
def CostsExactly (fork : Fork) (op : Op) (cost : Evm fork Meter → Nat → Int) : Prop :=
  (∀ (evm after : Evm fork Meter) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → evm.memory.size % 32 = 0 →
      step fork evm = .ok (.next after) → (after.error = none ∨ after.error = some .revert) →
      (heldOf after : Int) = heldOf evm - cost evm (burned (stepWithCharges fork evm).2)) ∧
  (∀ (evm caller : Evm fork Meter) (message : Message fork) resume (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → evm.memory.size % 32 = 0 →
      step fork evm = .ok (.child caller message resume) →
      ∀ child after, heldOf child ≤ message.gas → resume child = .ok after →
        (heldOf after : Int) = heldOf evm - cost evm (message.gas - heldOf child))

/-- The refund counter of a frame, which can be negative. -/
abbrev refundOf (evm : Evm fork Meter) : Int := evm.substate.refundCounter

/-- At `fork`, `op` adds exactly the refund `refund` to the counter of the frame:

* a step that runs `op` and gives the next frame, without halting on an error other than REVERT,
  adds `refund` of the frame before the step, and 0 for a child;
* a step that runs `op` and starts a child goes on from the frame that ends the child with that
  value added, where the child adds its own counter, which starts at 0, or 0 when it fails.

A step that halts on an error loses the counter of its frame, so the claim leaves it out. -/
def RefundsBy (fork : Fork) (op : Op) (refund : Evm fork Meter → Int → Int) : Prop :=
  (∀ (evm after : Evm fork Meter) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → step fork evm = .ok (.next after) →
      (after.error = none ∨ after.error = some .revert) →
      refundOf after = refundOf evm + refund evm 0) ∧
  (∀ (evm caller : Evm fork Meter) (message : Message fork) resume (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → step fork evm = .ok (.child caller message resume) →
      ∀ child after, resume child = .ok after →
        refundOf after = refundOf evm + refund evm
          (if child.error.isNone then refundOf child else 0))

/-- The state gas that a frame has used, with that of its children. It can be negative. -/
abbrev stateGasOf (evm : Evm fork StateGasMeter) : Int := evm.gas.stateGasUsed

/-- At `fork`, `op` uses exactly the state gas `state`:

* a step that runs `op` and gives the next frame, without halting on an error other than REVERT,
  uses `state` of the frame before the step, with no child;
* a step that runs `op` and starts a child goes on from the frame that ends the child with that
  value used. The child started with the reservoir of its message, and has committed no state gas, as
  only the frame of a transaction does.

It does not matter whether the reservoir or the gas left pays: both count as state gas. -/
def StateBy (fork : Fork) (op : Op) (state : Evm fork StateGasMeter → Int → Bool → Int) : Prop :=
  (∀ (evm after : Evm fork StateGasMeter) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → step fork evm = .ok (.next after) →
      (after.error = none ∨ after.error = some .revert) →
      stateGasOf after = stateGasOf evm + state evm 0 false) ∧
  (∀ (evm caller : Evm fork StateGasMeter) (message : Message fork) resume
    (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → step fork evm = .ok (.child caller message resume) →
      ∀ child after, child.gas.grant = message.reservoir → child.gas.committed = 0 →
        resume child = .ok after →
        stateGasOf after = stateGasOf evm +
          state evm (stateGasOf child) child.error.isNone)

/-! ## Error conditions -/

/-- A step halts with an error: it fails with an error that halts the frame, not one that aborts
the whole run, or it gives a frame that halted with an error other than REVERT. -/
def Halts (result : Except EvmError (StepResult fork Meter)) : Prop :=
  (∃ e, result = .error e ∧ e.aborts = false) ∨
    ∃ after e, result = .ok (.next after) ∧ after.error = some e ∧ e ≠ .revert

/-- The stack has the words that `op` takes, and room for the words it leaves. -/
def StackFits (op : Op) (evm : Evm fork Meter) : Prop :=
  ∃ takes leaves, op.stackWords (immediateByte evm.code evm.pc) = some (takes, leaves) ∧
    takes ≤ evm.stack.val.length ∧ evm.stack.val.length - takes + leaves ≤ 1024

/-- At `fork`, `op` halts with an error exactly when its gas left is below `need` or `cond`
holds, in every frame that holds no error yet, whose memory is whole words, whose stack fits
`op`, and whose step does not abort the whole run. `need` is the gas that the step charges before it
can go on, and `cond` is the opcode's own error condition, false for an opcode that has none. From
Glamsterdam `need` also counts the state gas that the reservoir does not cover, which comes out of the
gas left. -/
def HaltsBy (fork : Fork) (op : Op) (need : Evm fork Meter → Int) (cond : Evm fork Meter → Prop) : Prop :=
  op.since ≤ fork ∧
  ∀ (evm : Evm fork Meter) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → evm.memory.size % 32 = 0 →
      evm.error = none → StackFits op evm →
      (∀ e, step fork evm = .error e → e.aborts = false) →
      (Halts (step fork evm) ↔
        ((GasMeter.gasLeft evm.gas : Int) < need evm ∨
          cond evm))

/-! ## Least and greatest gas -/

/-- A step of `op` from `evm` goes on and takes `c` execution gas, not counting what its child used: the
frame holds no error and has whole-word memory, and either the step gives the next frame without
halting on an error, with `c` its gas less what a colliding creation burned, or it starts a child
and goes on from the frame that ends it with `c` less gas, not counting the child's. -/
def Charges (fork : Fork) (op : Op) (evm : Evm fork Meter) (c : Int) : Prop :=
  ∃ hpc : evm.pc < evm.code.size, Op.ofByte fork evm.code[evm.pc] = some op ∧
    evm.memory.size % 32 = 0 ∧ evm.error = none ∧
    ((∃ after, step fork evm = .ok (.next after) ∧
        (after.error = none ∨ after.error = some .revert) ∧
        c = (heldOf evm : Int) - heldOf after - burned (stepWithCharges fork evm).2) ∨
      ∃ caller message resume child after,
        step fork evm = .ok (.child caller message resume) ∧ heldOf child ≤ message.gas ∧
          resume child = .ok after ∧
          c = (heldOf evm : Int) - heldOf after - (message.gas - heldOf child))

/-- At `fork`, every step of `op` that goes on takes at least `lo` gas, not counting its child's,
and some step takes exactly `lo`. With `some hi`, every step takes at most `hi` and some step takes
exactly `hi`. With `none`, some step takes at least 2^64 gas, more than any transaction carries:
a word bounds every operand, so the greatest charge is finite, but it is of no use to show. -/
def GasRange (fork : Fork) (op : Op) (lo : Nat) (hi : Option Nat) (Meter : Type := Nat)
    [GasMeter Meter] : Prop :=
  (∀ (evm : Evm fork Meter) c, Charges fork op evm c → lo ≤ c) ∧
    (∃ evm : Evm fork Meter, Charges fork op evm lo) ∧
    match hi with
    | some hi => (∀ (evm : Evm fork Meter) c, Charges fork op evm c → c ≤ hi) ∧
        ∃ evm : Evm fork Meter, Charges fork op evm hi
    | none => ∃ (evm : Evm fork Meter) (c : Int), Charges fork op evm c ∧ 2 ^ 64 ≤ c

/-- `GasRange` with the meter of the fork. -/
def RangeAt (fork : Fork) (op : Op) (lo : Nat) (hi : Option Nat) : Prop :=
  if fork < .glamsterdam then GasRange fork op lo hi else GasRange fork op lo hi StateGasMeter

end EvmComputer.Gas
