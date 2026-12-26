module

public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Evm.Call.MessageCall
public import EvmComputer.Gas.Meaning

/-!
# What an unchanged behavior means

An opcode behaves the same at forks `f` and `g`, with `f` before `g`, when its steps from frames that
agree give results that agree, whatever the gas (`SameBehavior`).

Two frames at different forks agree when each field but the gas is equal (`FrameAgree`). No field
of a gas meter is compared, so the definition also relates frames with different meters. The gas
that a call or a creation passes on is gas too, and is not compared.

A step that runs out of gas is related to every step: the gas formula and the error condition say
when that happens. GAS pushes the gas left, so steps are compared when they leave the same gas. Two
steps that both halt with an error agree, whatever the errors: either takes all the gas of the frame and
undoes its changes, and no opcode reads which error it was. From Glamsterdam some opcodes check for a
static frame before they pop the stack, which changes only that.

The refund that a step adds is gas too: `Gas.RefundsExactly` gives it at each fork.

Some data has a meaning only at some forks, and is compared where both forks use it:

* the fields of a block that a fork adds;
* the accessed addresses and slots, which price an access from Berlin;
* the touched accounts, whose empty ones the end of a transaction deletes from Spurious Dragon until
  Paris.

From Paris, a change that leaves an account empty deletes it at once, where the end of the
transaction did before. So across that fork, two states agree when they give the same accounts, code
and storage, with an absent account read as the empty one (`SameReads`).

Three things are not compared:

* What EthLib does to run the message of a call: before Paris, it gives an absent target an empty
  account, and it moves the ether. The precompiles that a fork adds have their own histories. The log of
  the move is compared (`SameTransferLog`): EIP-7708 adds it at Glamsterdam.
* The output of a creation that halts with an error. It is empty from Byzantium, the fork that adds
  the opcodes that could read it.
* The blob schedule of a block, which sets what BLOBBASEFEE gives. It is configuration of the chain,
  so frames that agree have the same.
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState EMPTY_ACCOUNT)

variable {f g : Fork} {M N : Type}

/-! ## Agreement -/

/-- Two messages at forks `f` and `g` agree on every field but the gas and the reservoir, and on
each field that only some forks have when both have it. -/
structure MsgAgree (a : Message f) (b : Message g) : Prop where
  chainId : a.blockEnv.chainId = b.blockEnv.chainId
  coinbase : a.blockEnv.coinbase = b.blockEnv.coinbase
  number : a.blockEnv.number = b.blockEnv.number
  gasLimit : a.blockEnv.gasLimit = b.blockEnv.gasLimit
  timestamp : a.blockEnv.timestamp = b.blockEnv.timestamp
  difficulty : a.blockEnv.difficulty = b.blockEnv.difficulty
  blockHashes : a.blockEnv.blockHashes = b.blockEnv.blockHashes
  blobGasPrice : a.blockEnv.blobGasPrice = b.blockEnv.blobGasPrice
  baseFeePerGas : ∀ h₁ h₂, a.blockEnv.baseFeePerGas h₁ = b.blockEnv.baseFeePerGas h₂
  prevRandao : ∀ h₁ h₂, a.blockEnv.prevRandao h₁ = b.blockEnv.prevRandao h₂
  excessBlobGas : ∀ h₁ h₂, a.blockEnv.excessBlobGas h₁ = b.blockEnv.excessBlobGas h₂
  parentBeaconBlockRoot : ∀ h₁ h₂,
    a.blockEnv.parentBeaconBlockRoot h₁ = b.blockEnv.parentBeaconBlockRoot h₂
  slotNumber : ∀ h₁ h₂, a.blockEnv.slotNumber h₁ = b.blockEnv.slotNumber h₂
  blobSchedule : ∀ h₁ h₂, a.blockEnv.blobSchedule h₁ = b.blockEnv.blobSchedule h₂
  origin : a.txEnv.origin = b.txEnv.origin
  gasPrice : a.txEnv.gasPrice = b.txEnv.gasPrice
  blobVersionedHashes : ∀ h₁ h₂, a.txEnv.blobVersionedHashes h₁ = b.txEnv.blobVersionedHashes h₂
  precompiles : a.txEnv.precompiles = b.txEnv.precompiles
  caller : a.caller = b.caller
  target : a.target = b.target
  currentTarget : a.currentTarget = b.currentTarget
  value : a.value = b.value
  calldata : a.calldata = b.calldata
  codeAddress : a.codeAddress = b.codeAddress
  code : a.code = b.code
  depth : a.depth = b.depth
  shouldTransferValue : a.shouldTransferValue = b.shouldTransferValue
  isStatic : a.isStatic = b.isStatic
  disablePrecompiles : a.disablePrecompiles = b.disablePrecompiles
  isCallCode : a.isCallCode = b.isCallCode

/-- Whether a fork records the accounts that a transaction touches, to delete the empty ones. -/
def TracksTouched (fork : Fork) : Prop := .spuriousDragon ≤ fork ∧ fork < .paris

/-- Two substates agree: on the accounts to delete and the logs, on the sets that both forks use,
and on the refund counter when `refund` holds. -/
structure SubstateAgree (f g : Fork) (refund : Prop) (a b : Substate) : Prop where
  accountsToDelete : a.accountsToDelete = b.accountsToDelete
  logs : a.logs = b.logs
  simulatedLogs : a.simulatedLogs = b.simulatedLogs
  touchedAccounts : TracksTouched f → TracksTouched g → a.touchedAccounts = b.touchedAccounts
  refundCounter : refund → a.refundCounter = b.refundCounter
  accessedAddresses : .berlin ≤ f → .berlin ≤ g → a.accessedAddresses = b.accessedAddresses
  accessedStorageKeys : .berlin ≤ f → .berlin ≤ g → a.accessedStorageKeys = b.accessedStorageKeys

/-- Two states give the same accounts, with an absent account read as the empty one, the same
code, and the same storage of each account that is not empty. -/
structure SameReads (s t : TransactionState) : Prop where
  account : ∀ a, s.getAccount a = t.getAccount a
  code : ∀ h, s.getCode h = t.getCode h
  storage : ∀ a k, s.getAccount a ≠ EMPTY_ACCOUNT → s.getStorage a k = t.getStorage a k
  original : ∀ a k, s.getStorageOriginal a k = t.getStorageOriginal a k
  transient : ∀ a k, s.getTransientStorage a k = t.getTransientStorage a k
  created : s.createdAccounts = t.createdAccounts

/-- Two states after a step at `f` and at `g` agree: they are equal, or, when `g` is the first of the
two that deletes an empty account at once, they give the same reads. -/
def StateAgree (f g : Fork) (s t : TransactionState) : Prop :=
  s = t ∨ (f < .paris ∧ .paris ≤ g ∧ SameReads s t)

/-- Two frames at forks `f` and `g` agree on every field but the gas: their states by `state`, and
their refund counters when `refund` holds. -/
structure FrameAgree (state : TransactionState → TransactionState → Prop) (refund : Prop)
    (a : Evm f M) (b : Evm g N) : Prop where
  pc : a.pc = b.pc
  stack : a.stack = b.stack
  memory : a.memory = b.memory
  code : a.code = b.code
  validJumpDestinations : a.validJumpDestinations = b.validJumpDestinations
  running : a.running = b.running
  message : MsgAgree a.message b.message
  output : a.output = b.output
  returnData : a.returnData = b.returnData
  state : state a.state b.state
  substate : SubstateAgree f g refund a.substate b.substate
  error : a.error = b.error

/-! ## Steps -/

/-- Two results agree: either runs out of gas, both fail with the same error, or both succeed
with values that `R` relates. -/
def ResultAgree {α β : Type} (R : α → β → Prop) (x : Except EvmError α) (y : Except EvmError β) :
    Prop :=
  x = .error .outOfGas ∨ y = .error .outOfGas ∨ (∃ e, x = .error e ∧ y = .error e) ∨
    ∃ a b, x = .ok a ∧ y = .ok b ∧ R a b

/-- A step runs out of gas: it fails so, or it gives a frame that halted so. -/
def OutOfGas : Except EvmError (StepResult f M) → Prop
  | .error e => e = .outOfGas
  | .ok (.next after) => after.error = some .outOfGas
  | .ok (.child ..) => False

/-- Two next frames agree: they have the same refund when `refund` holds, and they agree when they
have the same gas left. -/
def NextAgree [GasMeter M] [GasMeter N] (refund : Prop) (a : Evm f M) (b : Evm g N) : Prop :=
  (refund → a.substate.refundCounter = b.substate.refundCounter) ∧
    (GasMeter.gasLeft a.gas = GasMeter.gasLeft b.gas → FrameAgree (StateAgree f g) refund a b)

/-- Two steps that do not run out of gas agree.

* Two next frames agree by `NextAgree`.
* Two messages to run agree, as do the frames that wait for them. From frames that agree as the
  ends of the two messages, the caller goes on to frames that agree. -/
def StepAgree [GasMeter M] [GasMeter N] (refund : Prop) :
    StepResult f M → StepResult g N → Prop
  | .next a, .next b => NextAgree refund a b
  | .child a m resume, .child b n resume' =>
    FrameAgree (StateAgree f g) refund a b ∧ MsgAgree m n ∧
      ∀ c d, FrameAgree Eq refund c d →
        ResultAgree (FrameAgree Eq refund) (resume c) (resume' d)
  | _, _ => False

/-- The steps of an opcode from agreeing frames agree at `f` and `g`, with the meters `M` and `N`,
unless one of them runs out of gas, or both halt with an error. -/
def SameStep (refund : Prop) (f g : Fork) (op : Op) (M N : Type := Nat) [GasMeter M] [GasMeter N] :
    Prop :=
  ∀ (a : Evm f M) (b : Evm g N) (hpc : a.pc < a.code.size),
    Op.ofByte f a.code[a.pc] = some op → FrameAgree Eq refund a b →
      OutOfGas (step f a) ∨ OutOfGas (step g b) ∨ (Gas.Halts (step f a) ∧ Gas.Halts (step g b)) ∨
        ResultAgree (StepAgree refund) (step f a) (step g b)

/-! ## Creations

The message of a creation runs the init code between two steps of EthLib that depend on the fork:
`prepareCreation` makes the account, and `depositCode` stores the code that the init code returns. -/

/-- The frame without the output of an exceptional halt, which is empty from Byzantium, and which no
opcode reads before. -/
def dropFailedOutput (evm : Evm f M) : Evm f M :=
  if evm.error.isSome ∧ evm.error ≠ some .revert then { evm with output := .empty } else evm

/-- A creation starts and ends the same at `f` and `g`: from the same state, the new account is
made the same, and from agreeing frames with the same gas, the code is stored the same and for
the same gas. Every fork before Glamsterdam has the same price for the code. -/
def SameCreation (f g : Fork) : Prop :=
  (∀ state address, ((prepareCreation f state address).toOption.isSome =
      (prepareCreation g state address).toOption.isSome) ∧
    ∀ s t, prepareCreation f state address = .ok s → prepareCreation g state address = .ok t →
      StateAgree f g s t) ∧
  ∀ snapshot (a : Evm f Nat) (b : Evm g Nat), FrameAgree Eq True a b → a.gas = b.gas →
    (∃ e, depositCode f snapshot a = .error e ∧ depositCode g snapshot b = .error e) ∨
      ∃ a' b', depositCode f snapshot a = .ok a' ∧ depositCode g snapshot b = .ok b' ∧
        a'.gas = b'.gas ∧
          FrameAgree (StateAgree f g) True (dropFailedOutput a') (dropFailedOutput b')

/-! ## Moves of ether -/

/-- The opcodes that can move ether to another account. CALLCODE sends it to the same account. -/
def MovesEther (op : Op) : Prop := op = .call ∨ op = .create ∨ op = .create2 ∨ op = .selfdestruct

/-- A move of ether adds the same log at `f` and `g`, or none at both. -/
def SameTransferLog (f g : Fork) : Prop :=
  ∀ logs sender recipient amount,
    pushTransferLog f logs sender recipient amount = pushTransferLog g logs sender recipient amount

/-- An opcode behaves the same at `f` and at a later fork `g`, apart from gas: its steps do, and for an
opcode that moves ether, the log of the move. For a creation, so does what runs before and after the
init code, when both forks are before Glamsterdam.

From Glamsterdam the steps have its meter. There every creation differs by the log of its move, so
`SameCreation`, which compares the gas of the code too, has nothing to add. -/
def SameBehavior (f g : Fork) (op : Op) : Prop :=
  (MovesEther op → SameTransferLog f g) ∧
    if g < .glamsterdam then
      SameStep False f g op ∧ (op = .create ∨ op = .create2 → SameCreation f g)
    else SameStep False f g op Nat StateGasMeter

/-! ## Precompiles -/

/-- A precompile behaves the same at `f` and `g`, apart from gas: on every call data, with enough
gas, both give the same output or both fail. -/
def SamePrecompile (f g : Fork) (address : Nat) : Prop :=
  ∀ data, ∃ enough, ∀ gas ≥ enough,
    Precompiles.run f address data gas = Precompiles.run g address data gas

end EvmComputer.Behavior
