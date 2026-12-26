module

public import EvmComputer.Behavior.Steps

/-!
# Instructions that behave the same at every fork

Each instruction but PREVRANDAO, SSTORE, SELFDESTRUCT, the calls and the creations does the same at
each fork that has it, apart from its price (`sameStep_plain`).
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork Address U256 Bytes32 Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open Gas (Early not_glamsterdam)

variable {f g : Fork} {ρ : Prop} {σ : TransactionState → TransactionState → Prop}
variable {M N : Type} [GasMeter M] [GasMeter N] [LawfulGasMeter M] [LawfulGasMeter N]
variable {a : Evm f M} {b : Evm g N}

/-! ## Shapes that instructions share -/

/-- Push a word, then go to the next opcode: how most instructions end. -/
theorem push_agree (h : FrameAgree σ ρ a b) {x y : U256} (e : x = y) (n : Nat := 1) :
    ResultAgree (FrameAgree σ ρ) (pushWord a x >>= fun e => pure (advance e n))
      (pushWord b y >>= fun e => pure (advance e n)) := by
  subst e
  exact (pushWord_agree h x).bind fun _ _ h => .ok (advance_agree h n)

theorem readFrame_agree (h : FrameAgree σ ρ a b) (m n : Nat) {va : Evm f M → U256}
    {vb : Evm g N → U256} (hv : ∀ a b, FrameAgree σ ρ a b → va a = vb b) :
    ResultAgree (FrameAgree σ ρ) (readFrame m va a) (readFrame n vb b) :=
  (chargeGas_agree h m n).bind fun a' b' h' => push_agree h' (hv a' b' h')

theorem readNumber_agree (h : FrameAgree σ ρ a b) (m n : Nat) {va : Evm f M → Nat}
    {vb : Evm g N → Nat} (hv : va a = vb b) :
    ResultAgree (FrameAgree σ ρ) (readNumber m va a) (readNumber n vb b) := by
  unfold readNumber
  rw [hv]
  split
  · exact readFrame_agree h m n fun _ _ _ => rfl
  · exact (chargeGas_agree h m n).bind fun _ _ _ => .error _

theorem unaryOp_agree (h : FrameAgree σ ρ a b) (m n : Nat) (k : U256 → U256) :
    ResultAgree (FrameAgree σ ρ) (unaryOp m k a) (unaryOp n k b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  exact (chargeGas_agree h1 m n).bind fun _ _ h2 => push_agree h2 rfl

theorem binaryOp_agree (h : FrameAgree σ ρ a b) (m n : Nat) (k : U256 → U256 → U256) :
    ResultAgree (FrameAgree σ ρ) (binaryOp m k a) (binaryOp n k b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  exact (chargeGas_agree h2 m n).bind fun _ _ h3 => push_agree h3 rfl

theorem ternaryOp_agree (h : FrameAgree σ ρ a b) (m n : Nat) (k : U256 → U256 → U256 → U256) :
    ResultAgree (FrameAgree σ ρ) (ternaryOp m k a) (ternaryOp n k b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine (popWord_agree h2).bind ?_
  rintro ⟨z, a3⟩ ⟨_, b3⟩ ⟨rfl, h3⟩
  exact (chargeGas_agree h3 m n).bind fun _ _ h4 => push_agree h4 rfl

/-! ## The stack -/

theorem popStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (popStep a) (popStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  exact (chargeGas_agree h1 _ _).bind fun _ _ h2 => .ok (advance_agree h2)

theorem pushN_agree (n : Fin 33) (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (pushN n a) (pushN n b) :=
  (chargeGas_agree h _ _).bind fun a' b' h' => push_agree h' (by rw [h'.code, h'.pc]) _

theorem dupN_agree (n : Fin 16) (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (dupN n a) (dupN n b) := by
  refine (chargeGas_agree h _ _).bind fun a' b' h' => ?_
  rw [h'.stack]
  split
  · exact .error _
  · exact push_agree h' rfl

theorem swapN_agree (n : Fin 16) (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (swapN n a) (swapN n b) := by
  refine (chargeGas_agree h _ _).bind fun a' b' h' => ?_
  rw [h'.stack]
  split
  · split
    · exact .error _
    · exact .ok (advance_agree (by exact { h' with stack := rfl }))
  · exact .error _

theorem expStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (expStep f a) (expStep g b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  exact (chargeGas_agree h2 _ _).bind fun _ _ h3 => push_agree h3 rfl

theorem keccak256Step_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (keccak256Step a) (keccak256Step b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  exact (chargeGasAndMemory_agree h2 _ _ _).bind fun _ _ h3 => push_agree h3 (by rw [h3.memory])

/-! ## Control flow -/

theorem stopStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (stopStep a) (stopStep b) :=
  .ok (advance_agree (by exact { h with running := rfl }))

theorem jumpStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (jumpStep a) (jumpStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (chargeGas_agree h1 _ _).bind fun a2 b2 h2 => ?_
  dsimp only
  rw [h2.validJumpDestinations]
  split
  · exact .ok { h2 with pc := rfl, validJumpDestinations := rfl }
  · exact .error _

theorem jumpiStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (jumpiStep a) (jumpiStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine (chargeGas_agree h2 _ _).bind fun a3 b3 h3 => ?_
  dsimp only
  rw [h3.validJumpDestinations]
  split
  · exact .ok (advance_agree h3)
  split
  · exact .ok { h3 with pc := rfl, validJumpDestinations := rfl }
  · exact .error _

theorem jumpdestStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (jumpdestStep a) (jumpdestStep b) :=
  (chargeGas_agree h _ _).bind fun _ _ h => .ok (advance_agree h)

theorem haltWithOutput_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (haltWithOutput a) (haltWithOutput b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  exact (chargeGasAndMemory_agree h2 _ _ _).bind fun _ _ h3 =>
    .ok { h3 with output := by simp only [h3.memory], running := rfl }

theorem revertStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (revertStep a) (revertStep b) :=
  (haltWithOutput_agree h).bind fun _ _ h => .ok { h with error := rfl }

/-- GAS pushes the gas left, so it agrees on frames that it leaves with the same gas. -/
theorem gas_agree (m n : Nat) :
    InstructionAgree ρ (readFrame (fork := f) (Meter := M) m fun evm => BitVec.ofNat 256 (GasMeter.gasLeft evm.gas))
      (readFrame (fork := g) (Meter := N) n fun evm => BitVec.ofNat 256 (GasMeter.gasLeft evm.gas)) := by
  intro a b h
  refine .of_result ((chargeGas_agree h m n).bind fun a' b' h' => ?_)
  by_cases e : GasMeter.gasLeft a'.gas = GasMeter.gasLeft b'.gas
  · exact (push_agree h' (by simp only [e])).mono fun _ _ h => h.weaken.next
  · -- The frames do not leave the same gas, and only their stacks matter to the push.
    simp only [pushWord, h'.stack, Stack.push]
    split
    · exact .error _
    · exact .ok ⟨h'.substate.refundCounter, fun e' => absurd e' e⟩

/-! ## Memory -/

theorem mloadStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (mloadStep a) (mloadStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  exact (chargeGasAndMemory_agree h1 _ _ _).bind fun _ _ h2 => push_agree h2 (by rw [h2.memory])

private theorem withMemory_agree (h : FrameAgree σ ρ a b) {ma mb : ByteArray} (hm : ma = mb) :
    FrameAgree σ ρ { a with memory := ma } { b with memory := mb } :=
  { h with memory := hm }

theorem mstoreStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (mstoreStep a) (mstoreStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  exact (chargeGasAndMemory_agree h2 _ _ _).bind fun _ _ h3 =>
    .ok (advance_agree (withMemory_agree h3 (by rw [h3.memory])))

theorem mstore8Step_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (mstore8Step a) (mstore8Step b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  exact (chargeGasAndMemory_agree h2 _ _ _).bind fun _ _ h3 =>
    .ok (advance_agree (withMemory_agree h3 (by rw [h3.memory])))

theorem mcopyStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (mcopyStep a) (mcopyStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine (popWord_agree h2).bind ?_
  rintro ⟨z, a3⟩ ⟨_, b3⟩ ⟨rfl, h3⟩
  exact (chargeGasAndMemory_agree h3 _ _ _).bind fun _ _ h4 =>
    .ok (advance_agree (withMemory_agree h4 (by rw [h4.memory])))

theorem calldataloadStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (calldataloadStep a) (calldataloadStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  exact (chargeGas_agree h1 _ _).bind fun _ _ h2 => push_agree h2 (by rw [h2.message.calldata])

theorem copyToMemory_agree (h : FrameAgree σ ρ a b) (m n : Nat) {s t : ByteArray} (e : s = t) :
    ResultAgree (FrameAgree σ ρ) (copyToMemory m s a) (copyToMemory n t b) := by
  subst e
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine (popWord_agree h2).bind ?_
  rintro ⟨z, a3⟩ ⟨_, b3⟩ ⟨rfl, h3⟩
  exact (chargeGasAndMemory_agree h3 _ _ _).bind fun _ _ h4 =>
    .ok (advance_agree (withMemory_agree h4 (by rw [h4.memory])))

theorem returndatacopyStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (returndatacopyStep a) (returndatacopyStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine (popWord_agree h2).bind ?_
  rintro ⟨z, a3⟩ ⟨_, b3⟩ ⟨rfl, h3⟩
  refine (chargeGas_agree h3 _ _).bind fun a4 b4 h4 => ?_
  dsimp only
  rw [h4.returnData, h3.memory]
  split
  · exact .error _
  · exact .ok (advance_agree (by exact { h4 with
      memory := by simp only [h4.memory], returnData := rfl }))

/-! ## The environment -/

theorem blockhashStep_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (blockhashStep a) (blockhashStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  exact (chargeGas_agree h1 _ _).bind fun _ _ h2 =>
    push_agree h2 (by rw [h2.message.blockHashes, h2.message.number])

theorem blobhashStep_agree (hf : .dencun ≤ f) (hg : .dencun ≤ g) (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (blobhashStep hf a) (blobhashStep hg b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  exact (chargeGas_agree h1 _ _).bind fun _ _ h2 =>
    push_agree h2 (by rw [h2.message.blobVersionedHashes hf hg])

/-! ## Accounts -/

theorem balanceStep_agree (h : FrameAgree Eq ρ a b) :
    ResultAgree (FrameAgree Eq ρ) (balanceStep a) (balanceStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (chargeGas_agree (accessAddress_agree h1 _) _ _).bind fun a2 b2 h2 => ?_
  have h3 := recordAccountRead_agree h2 (EthLib.Base.toAddressMasked x)
  exact push_agree h3 (by rw [h3.state])

theorem extcodesizeStep_agree (h : FrameAgree Eq ρ a b) :
    ResultAgree (FrameAgree Eq ρ) (extcodesizeStep a) (extcodesizeStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (chargeGas_agree (accessAddress_agree h1 _) _ _).bind fun a2 b2 h2 => ?_
  have h3 := recordAccountRead_agree h2 (EthLib.Base.toAddressMasked x)
  refine (ResultAgree.of_eq (by rw [h3.state])).bind ?_
  rintro code _ rfl
  exact push_agree h3 rfl

theorem extcodecopyStep_agree (h : FrameAgree Eq ρ a b) :
    ResultAgree (FrameAgree Eq ρ) (extcodecopyStep a) (extcodecopyStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine (popWord_agree h2).bind ?_
  rintro ⟨z, a3⟩ ⟨_, b3⟩ ⟨rfl, h3⟩
  refine (popWord_agree h3).bind ?_
  rintro ⟨w, a4⟩ ⟨_, b4⟩ ⟨rfl, h4⟩
  refine (chargeGasAndMemory_agree (accessAddress_agree h4 _) _ _ _).bind fun a5 b5 h5 => ?_
  have h6 := recordAccountRead_agree h5 (EthLib.Base.toAddressMasked x)
  refine (ResultAgree.of_eq (by rw [h6.state])).bind ?_
  rintro code _ rfl
  exact .ok (advance_agree (withMemory_agree h6 (by rw [h6.memory])))

theorem extcodehashStep_agree (h : FrameAgree Eq ρ a b) :
    ResultAgree (FrameAgree Eq ρ) (extcodehashStep a) (extcodehashStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (chargeGas_agree (accessAddress_agree h1 _) _ _).bind fun a2 b2 h2 => ?_
  have h3 := recordAccountRead_agree h2 (EthLib.Base.toAddressMasked x)
  exact push_agree h3 (by rw [h3.state])

/-! ## Storage and logs -/

theorem sloadStep_agree (h : FrameAgree Eq ρ a b) :
    ResultAgree (FrameAgree Eq ρ) (sloadStep a) (sloadStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  dsimp only
  rw [h1.message.currentTarget]
  refine (chargeGas_agree (accessStorageKey_agree h1 _ _) _ _).bind fun a2 b2 h2 => ?_
  have h3 := recordStorageRead_agree h2 b1.message.currentTarget x.toBeBytes
  exact push_agree h3 (by rw [h3.state])

theorem tloadStep_agree (h : FrameAgree Eq ρ a b) :
    ResultAgree (FrameAgree Eq ρ) (tloadStep a) (tloadStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  exact (chargeGas_agree h1 _ _).bind fun _ _ h2 =>
    push_agree h2 (by rw [h2.state, h2.message.currentTarget])

theorem tstoreStep_agree (h : FrameAgree Eq ρ a b) :
    ResultAgree (FrameAgree Eq ρ) (tstoreStep a) (tstoreStep b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine (chargeGas_agree h2 _ _).bind fun a3 b3 h3 => ?_
  dsimp only
  rw [h3.message.isStatic]
  split
  · exact .error _
  · exact .ok (advance_agree (by exact { h3 with state := by simp only [h3.state, h3.message.currentTarget] }))

theorem popTopics_agree (n : Nat) : ∀ {a : Evm f M} {b : Evm g N}, FrameAgree σ ρ a b →
    ResultAgree (WithFrame σ ρ) (popTopics a n) (popTopics b n) := by
  induction n with
  | zero => exact fun h => .ok ⟨rfl, h⟩
  | succ n ih =>
    intro a b h
    refine (popWord_agree h).bind ?_
    rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
    refine (ih h1).bind ?_
    rintro ⟨t, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
    exact .ok ⟨rfl, h2⟩

theorem logStep_agree (n : Nat) (h : FrameAgree σ ρ a b) :
    ResultAgree (FrameAgree σ ρ) (logStep n a) (logStep n b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine (popTopics_agree n h2).bind ?_
  rintro ⟨t, a3⟩ ⟨_, b3⟩ ⟨rfl, h3⟩
  refine (chargeGasAndMemory_agree h3 _ _ _).bind fun a4 b4 h4 => ?_
  dsimp only
  rw [h4.message.isStatic]
  split
  · exact .error _
  · exact .ok (advance_agree (by exact { h4 with
      substate := { h4.substate with
        logs := by simp only [h4.substate.logs, h4.message.currentTarget, h4.memory]
        simulatedLogs := by
          simp only [h4.substate.simulatedLogs, h4.message.currentTarget, h4.memory] } }))

/-! ## The opcodes -/

/-- The opcodes whose instruction has a fork rule other than its price, or that send a message. -/
def IsSpecial : Op → Bool
  | .prevrandao | .sstore | .selfdestruct | .call | .callcode | .delegatecall | .staticcall
  | .create | .create2 => true
  | _ => false

/-- The steps of an opcode with no fork rule but its price agree at two forks, the first before
Glamsterdam. -/
theorem sameStep_plain [Early f] {op : Op} (hop : IsSpecial op = false)
    (since : op.since ≤ f) (hfg : f ≤ g) : SameStep ρ f g op M N := by
  have since' : op.since ≤ g := Nat.le_trans since hfg
  have lt : ¬op.since = .glamsterdam := fun h => not_glamsterdam (fork := f) (h ▸ since)
  cases op <;> first
    | exact absurd rfl lt
    | (cases hop; done)
    | (apply sameStep_of_instruction hfg
       case hf => instruction_from since
       case hg => instruction_from since'
       case h =>
         first
         | with_reducible exact gas_agree _ _
         | (refine .of_frames fun a b h => ?_
            first
            | (with_reducible first
               | exact binaryOp_agree h _ _ _ | exact unaryOp_agree h _ _ _
               | exact ternaryOp_agree h _ _ _ | exact pushN_agree _ h
               | exact dupN_agree _ h | exact swapN_agree _ h | exact logStep_agree _ h
               | exact popStep_agree h | exact expStep_agree h | exact keccak256Step_agree h
               | exact stopStep_agree h | exact jumpStep_agree h | exact jumpiStep_agree h
               | exact jumpdestStep_agree h | exact revertStep_agree h | exact mloadStep_agree h
               | exact mstoreStep_agree h | exact mstore8Step_agree h | exact mcopyStep_agree h
               | exact calldataloadStep_agree h | exact returndatacopyStep_agree h
               | exact copyToMemory_agree h _ _ h.message.calldata
               | exact copyToMemory_agree h _ _ h.code | exact blockhashStep_agree h
               | exact balanceStep_agree h
               | exact extcodesizeStep_agree h | exact extcodecopyStep_agree h
               | exact extcodehashStep_agree h | exact sloadStep_agree h
               | exact tloadStep_agree h | exact tstoreStep_agree h)
            | exact blobhashStep_agree since since' h
            | (with_reducible refine readNumber_agree h _ _ ?_
               have m := h.message
               first
               | exact m.gasPrice | exact m.number | exact m.gasLimit | exact m.baseFeePerGas _ _
               | (simp only [BlockEnvironment.blobBaseFee, m.blobGasPrice]
                  rw [m.blobSchedule since since', m.excessBlobGas since since']))
            | (with_reducible refine readFrame_agree h _ _ fun a b h => ?_
               have m := h.message
               first
               | rw [h.pc] | rw [h.memory] | rw [h.code] | rw [h.returnData]
               | rw [m.currentTarget] | rw [m.origin] | rw [m.caller] | rw [m.value]
               | rw [m.coinbase] | rw [m.timestamp] | rw [m.chainId] | rw [m.calldata])
            | (rw [h.message.currentTarget]
               refine readFrame_agree (recordAccountRead_agree h _) _ _ fun a b h => ?_
               rw [h.state, h.message.currentTarget])
            | exact haltWithOutput_agree h))

end EvmComputer.Behavior
