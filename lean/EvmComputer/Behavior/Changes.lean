module

public import EvmComputer.Behavior.Calls
public import EvmComputer.Gas.Range

/-!
# The changes are real

For each fork that `behaviorForks` or `refundForks` lists, a frame on which the step at the fork and
the step at the fork before it differ. The kernel runs both steps.
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork Address U256 Bytes32 Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.State
open Gas (frame baseMessage baseState baseSubstate)

variable {f g : Fork} {ρ : Prop}

/-! ## Frames -/

/-- A state where the contract at the address 0 delegates to the address 1, which has no code, and
its slot 0 held `original` before the transaction and holds `current` now. -/
def changeState (original current : U256) : TransactionState :=
  let slot (value : U256) : StorageMap :=
    (∅ : StorageMap).insert default
      ((∅ : Std.ExtTreeMap Bytes32 U256).insert (U256.toBeBytes 0) value)
  { baseState with
    blockState := { baseState.blockState with storageWrites := slot original }
    accountWrites := (∅ : Std.ExtTreeMap Address (Option Account)).insert default
      (some { nonce := 1, balance := 1, codeHash := default })
    storageWrites := slot current
    codeWrites := (∅ : Std.ExtTreeMap Hash32 ByteArray).insert default
      (delegationIndicator (EthLib.Base.toAddressMasked 1)) }

/-- `baseMessage` in a block with difficulty 1 and randomness 0, and the blob schedule of Dencun at
every fork, which is configuration of the chain. -/
def changeMessage (fork : Fork) : Message fork :=
  { baseMessage fork with
    blockEnv := { (baseMessage fork).blockEnv with
      difficulty := 1
      blobSchedule := fun _ => EthLib.Execution.Fees.BlobBaseFee.blobSchedule .dencun (by decide) } }

/-- A frame that runs one opcode on `changeState`. -/
def changeFrame (fork : Fork) (op : Op) (stack : List U256) (original current : U256 := 0) :
    Evm fork Nat :=
  { frame (fork := fork) op.toByte stack 100000 with
    state := changeState original current
    message := changeMessage fork }

/-- The frames of two forks agree. -/
theorem changeFrame_agree (op : Op) (stack : List U256) (original current : U256) :
    FrameAgree Eq ρ (changeFrame f op stack original current)
      (changeFrame g op stack original current) where
  pc := rfl
  stack := rfl
  memory := rfl
  code := rfl
  validJumpDestinations := rfl
  running := rfl
  message := by constructor <;> first | rfl | (intros; rfl)
  output := rfl
  returnData := rfl
  state := rfl
  substate := by constructor <;> first | rfl | (intros; rfl)
  error := rfl

/-! ## Steps -/

/-- Whether two steps show a change: they go on with the same gas and another stack or other
accounts to delete, or they run other code. -/
def stepsDiffer : Except EvmError (StepResult f Nat) → Except EvmError (StepResult g Nat) → Bool
  | .ok (.next a), .ok (.next b) =>
    a.error.isNone && b.error.isNone && a.gas == b.gas &&
      (a.stack.val != b.stack.val ||
        a.substate.accountsToDelete.toList != b.substate.accountsToDelete.toList)
  | .ok (.child _ m _), .ok (.child _ n _) => m.code.data != n.code.data
  | _, _ => false

theorem not_sameStep {op : Op} (stack : List U256)
    (hop : Op.ofByte f op.toByte = some op)
    (differ : stepsDiffer (step f (changeFrame f op stack)) (step g (changeFrame g op stack)) =
      true) : ¬SameStep ρ f g op := by
  intro h
  have h := h (changeFrame f op stack) (changeFrame g op stack) Nat.zero_lt_one hop
    (changeFrame_agree op stack 0 0)
  generalize step f (changeFrame f op stack) = x at h differ
  generalize step g (changeFrame g op stack) = y at h differ
  rcases x with e | (a | ⟨a, m, r⟩) <;> rcases y with e' | (b | ⟨b, n, r'⟩) <;>
    simp only [stepsDiffer, Bool.false_eq_true] at differ
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, Bool.or_eq_true,
      bne_iff_ne] at differ
    obtain ⟨⟨⟨ha, hb⟩, gas⟩, differ⟩ := differ
    rcases h with h | h | h | h | ⟨e, h, -⟩ | ⟨x, y, h, h', hxy⟩
    · rw [OutOfGas, ha] at h; cases h
    · rw [OutOfGas, hb] at h; cases h
    · cases h
    · cases h
    · cases h
    · cases h; cases h'
      have agree := hxy.2 gas
      rcases differ with d | d
      · exact d (by rw [agree.stack])
      · exact d (by rw [agree.substate.accountsToDelete])
  · simp only [bne_iff_ne] at differ
    rcases h with h | h | h | h | ⟨e, h, -⟩ | ⟨x, y, h, h', hxy⟩
    · exact h
    · exact h
    · cases h
    · cases h
    · cases h
    · cases h; cases h'
      exact differ (by rw [hxy.2.1.code])

theorem prevrandao_paris : ¬SameStep False .bellatrix .paris .prevrandao :=
  not_sameStep [] (by decide) (by decide +kernel)

theorem selfdestruct_dencun : ¬SameStep False .shapella .dencun .selfdestruct :=
  not_sameStep [1] (by decide) (by decide +kernel)

theorem call_pectra {op : Op} (h : op = .call ∨ op = .callcode ∨ op = .delegatecall ∨
    op = .staticcall) : ¬SameStep False .dencun .pectra op := by
  rcases h with rfl | rfl | rfl | rfl <;>
    exact not_sameStep [0, 0, 0, 0, 0, 0, 0] (by decide) (by decide +kernel)

/-! ## Creations -/

theorem error_dropFailedOutput (evm : Evm f Nat) :
    (dropFailedOutput evm).error = evm.error := by
  unfold dropFailedOutput
  split <;> rfl

/-- The frame that ends an init code, with its output and the gas left. -/
def endFrame (fork : Fork) (output : ByteArray) (gas : Nat) : Evm fork Nat :=
  { frame (fork := fork) 0 [] gas with output, message := changeMessage fork }

/-- Creations differ at two forks where one keeps a code that the other rejects. -/
theorem not_sameCreation (output : ByteArray) (gas : Nat)
    (differ : ((depositCode f baseState (endFrame f output gas)).toOption.map
        (·.error.isSome)) ≠
      ((depositCode g baseState (endFrame g output gas)).toOption.map (·.error.isSome))) :
    ¬SameCreation f g := by
  intro h
  have agree : FrameAgree Eq True (endFrame f output gas)
      (endFrame g output gas) := by
    constructor <;> first
      | rfl
      | (constructor <;> first | rfl | (intros; rfl))
  rcases h.2 baseState _ _ agree rfl with ⟨e, h1, h2⟩ | ⟨a, b, h1, h2, -, h⟩
  · exact differ (by rw [h1, h2]; rfl)
  · have e := h.error
    rw [error_dropFailedOutput, error_dropFailedOutput] at e
    exact differ (by rw [h1, h2]; simp [Except.toOption, e])

/-- From Homestead, a creation that cannot pay for its code fails. -/
theorem creation_homestead : ¬SameCreation .frontier .homestead :=
  not_sameCreation ⟨#[0]⟩ 0 (by decide +kernel)

/-- From London, a creation whose code starts with `0xef` fails. -/
theorem creation_london : ¬SameCreation .berlin .london :=
  not_sameCreation ⟨#[0xef]⟩ 100000 (by decide +kernel)

/-- From Spurious Dragon, a contract starts with nonce 1. -/
theorem creation_spuriousDragon : ¬SameCreation .tangerineWhistle .spuriousDragon := by
  intro h
  have nonces : ((prepareCreation .tangerineWhistle baseState default).toOption.map
      fun s => (s.getAccount default).nonce) = some 0 ∧
    ((prepareCreation .spuriousDragon baseState default).toOption.map
      fun s => (s.getAccount default).nonce) = some 1 := by decide +kernel
  have h := (h.1 baseState default).2
  cases h1 : prepareCreation .tangerineWhistle baseState default with
  | error e => rw [h1] at nonces; cases nonces.1
  | ok s =>
    cases h2 : prepareCreation .spuriousDragon baseState default with
    | error e => rw [h2] at nonces; cases nonces.2
    | ok t =>
      rcases h s t h1 h2 with rfl | ⟨-, h, -⟩
      · rw [h1, h2] at nonces
        exact absurd (nonces.1.symm.trans nonces.2) (by decide)
      · exact absurd h (by decide)

/-! ## Refunds -/

/-- Whether two steps go on with different refunds. -/
def refundsDiffer : Except EvmError (StepResult f Nat) → Except EvmError (StepResult g Nat) → Bool
  | .ok (.next a), .ok (.next b) =>
    a.error.isNone && b.error.isNone && a.substate.refundCounter != b.substate.refundCounter
  | _, _ => false

theorem not_sameRefund {op : Op} (stack : List U256) (original current : U256)
    (hop : Op.ofByte f op.toByte = some op)
    (differ : refundsDiffer (step f (changeFrame f op stack original current))
      (step g (changeFrame g op stack original current)) = true) : ¬SameRefund f g op := by
  intro h
  have h := h (changeFrame f op stack original current) (changeFrame g op stack original current)
    Nat.zero_lt_one hop (changeFrame_agree op stack original current)
  generalize step f (changeFrame f op stack original current) = x at h differ
  generalize step g (changeFrame g op stack original current) = y at h differ
  rcases x with e | (a | ⟨a, m, r⟩) <;> rcases y with e' | (b | ⟨b, n, r'⟩) <;>
    simp only [refundsDiffer, Bool.false_eq_true] at differ
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at differ
  obtain ⟨⟨ha, hb⟩, differ⟩ := differ
  exact differ (h (by rw [OutOfGas, ha]; simp) (by rw [OutOfGas, hb]; simp) _ _ rfl rfl)

/-- From Istanbul, a write that puts back the value 0 refunds the price of the first write, not that of
a clear slot. -/
theorem sstore_istanbul : ¬SameRefund .petersburg .istanbul .sstore :=
  not_sameRefund [0, 0] 0 1 (by decide) (by decide +kernel)

/-- From Berlin, that refund counts the lower price of a warm read. -/
theorem sstore_berlin : ¬SameRefund .phase0 .berlin .sstore :=
  not_sameRefund [0, 0] 0 1 (by decide) (by decide +kernel)

/-- From London, a clear slot gives back 4800 and not 15000. -/
theorem sstore_london : ¬SameRefund .berlin .london .sstore :=
  not_sameRefund [0, 0] 1 1 (by decide) (by decide +kernel)

/-- From London, SELFDESTRUCT gives back nothing. -/
theorem selfdestruct_london : ¬SameRefund .berlin .london .selfdestruct :=
  not_sameRefund [1] 0 0 (by decide) (by decide +kernel)

end EvmComputer.Behavior
