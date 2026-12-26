module

public import EvmComputer.Behavior.State

/-!
# Calls and creations

The steps of a call behave the same at two forks on the same side of Pectra, which makes a call
follow a delegation. The steps of a creation behave the same at every fork before Glamsterdam: what
the forks change runs before and after its init code, and `sameCreation` compares that.
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork Address U256 Bytes32)
open EthLib.Execution.Evm
open EthLib.Execution.State
open Gas (Early not_glamsterdam)

variable {f g : Fork} {ρ : Prop} {σ : TransactionState → TransactionState → Prop}
variable {M N : Type} [GasMeter M] [GasMeter N] [LawfulGasMeter M] [LawfulGasMeter N]
variable {a : Evm f M} {b : Evm g N}

/-- `EndsAgree.bind` for the steps of calls and creations. -/
theorem EndsAgree.thenStep {γ δ : Type} {S : γ → δ → Prop}
    {R : StepResult f M → StepResult g N → Prop}
    {x : Except EvmError γ} {y : Except EvmError δ} {k : γ → Except EvmError (StepResult f M)}
    {l : δ → Except EvmError (StepResult g N)} (h : ResultAgree S x y)
    (next : ∀ a b, S a b → EndsAgree OutOfGas OutOfGas R (k a) (l b)) :
    EndsAgree OutOfGas OutOfGas R (x >>= k) (y >>= l) :=
  .bind (p := OutOfGas) (q := OutOfGas) rfl rfl h next

/-- `EndsAgree.keepReads` for the steps of calls and creations. -/
theorem EndsAgree.keepStep (h : FrameAgree Eq ρ a b) {x : Except EvmError (StepResult f M)}
    {y : Except EvmError (StepResult g N)}
    (k : EndsAgree OutOfGas OutOfGas (StepAgree ρ) x y) :
    EndsAgree OutOfGas OutOfGas (StepAgree ρ) (EthLib.Execution.Evm.keepReads a .next x)
      (EthLib.Execution.Evm.keepReads b .next y) :=
  .keepReads (OutOfGas.keepReads _) (OutOfGas.keepReads _) rfl rfl
    (fun e => (exceptionalHalt_agree h e).weaken.next) k

/-- A next frame that agrees is a step that agrees. -/
theorem next_agree {x : Except EvmError (Evm f M)} {y : Except EvmError (Evm g N)}
    (h : ResultAgree (FrameAgree (StateAgree f g) ρ) x y) :
    ResultAgree (StepAgree ρ) (StepResult.next <$> x) (StepResult.next <$> y) := by
  rcases h with rfl | rfl | ⟨e, rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .error e
  · exact .ok h.next

/-! ## The end of a child -/

theorem touchedOnSuccess_agree (h : FrameAgree σ ρ a b) {c : Evm f M} {d : Evm g N}
    (hc : FrameAgree Eq ρ c d) (hf : TracksTouched f) (hg : TracksTouched g) :
    touchedOnSuccess f a c = touchedOnSuccess g b d := by
  simp only [touchedOnSuccess, ge_iff_le, hf.1, hf.2, hg.1, hg.2, and_self, ↓reduceIte,
    h.substate.touchedAccounts hf hg, hc.substate.touchedAccounts hf hg, hc.state,
    hc.message.currentTarget]

theorem touchedOnError_agree (h : FrameAgree σ ρ a b) {c : Evm f M} {d : Evm g N}
    (hc : FrameAgree Eq ρ c d) (hf : TracksTouched f) (hg : TracksTouched g) :
    touchedOnError f a c = touchedOnError g b d := by
  simp only [touchedOnError, ge_iff_le, hf.1, hf.2, hg.1, hg.2, true_and,
    h.substate.touchedAccounts hf hg, hc.substate.touchedAccounts hf hg, hc.state,
    hc.message.currentTarget]

theorem incorporateChild_agree (h : FrameAgree σ ρ a b) {c : Evm f M} {d : Evm g N}
    (hc : FrameAgree Eq ρ c d) :
    FrameAgree Eq ρ (incorporateChild f a c) (incorporateChild g b d) := by
  have s := h.substate
  have t := hc.substate
  unfold incorporateChild
  rw [hc.error]
  split
  · exact { h with
      state := hc.state
      substate :=
        { accountsToDelete := by simp only [s.accountsToDelete, t.accountsToDelete]
          logs := by simp only [s.logs, t.logs]
          simulatedLogs := by simp only [s.simulatedLogs, t.simulatedLogs]
          touchedAccounts := touchedOnSuccess_agree h hc
          refundCounter := fun r => by simp only [s.refundCounter r, t.refundCounter r]
          accessedAddresses := t.accessedAddresses
          accessedStorageKeys := t.accessedStorageKeys } }
  · exact { h with
      state := hc.state
      substate := { s with touchedAccounts := touchedOnError_agree h hc } }

theorem resumeCall_agree (h : FrameAgree σ ρ a b) (m n : Nat) (start size : U256)
    {c : Evm f M} {d : Evm g N} (hc : FrameAgree Eq ρ c d) :
    ResultAgree (FrameAgree Eq ρ) (resumeCall f a m start size c)
      (resumeCall g b n start size d) := by
  unfold resumeCall
  rw [hc.error, hc.output]
  have h1 := incorporateChild_agree h hc
  have h2 : FrameAgree Eq ρ
      (if d.error.isNone then incorporateChild f a c else refillStateGas (incorporateChild f a c) m)
      (if d.error.isNone then incorporateChild g b d
        else refillStateGas (incorporateChild g b d) n) := by
    split
    · exact h1
    · exact refill_agree h1 m n
  refine ResultAgree.bind (pushWord_agree (by exact { h2 with returnData := rfl }) _)
    fun _ _ h3 => .ok (advance_agree (by exact { h3 with memory := by simp only [h3.memory] }))

theorem resumeCreate_agree (h : FrameAgree σ ρ a b) (m n : Nat) (x : Address)
    {c : Evm f M} {d : Evm g N} (hc : FrameAgree Eq ρ c d) :
    ResultAgree (FrameAgree Eq ρ) (resumeCreate f a m x c) (resumeCreate g b n x d) := by
  unfold resumeCreate
  rw [hc.error, hc.output]
  have h1 := incorporateChild_agree h hc
  have h2 : FrameAgree Eq ρ
      (if d.error.isNone then incorporateChild f a c else refillStateGas (incorporateChild f a c) m)
      (if d.error.isNone then incorporateChild g b d
        else refillStateGas (incorporateChild g b d) n) := by
    split
    · exact h1
    · exact refill_agree h1 m n
  exact ResultAgree.bind (pushWord_agree (by exact { h2 with returnData := rfl }) _)
    fun _ _ h3 => .ok (advance_agree h3)

/-! ## Calls -/

theorem skipCall_agree (h : FrameAgree σ ρ a b) (m n r s : Nat) :
    ResultAgree (FrameAgree σ ρ) (skipCall a m r) (skipCall b n s) :=
  ResultAgree.bind (pushWord_agree (by exact { h with returnData := rfl }) _)
    fun _ _ h => .ok (advance_agree h)

theorem popCallOperands_agree (kind : CallKind) (h : FrameAgree σ ρ a b) :
    ResultAgree (WithFrame σ ρ) (popCallOperands kind a) (popCallOperands kind b) := by
  refine (popWord_agree h).bind ?_
  rintro ⟨x1, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine (popWord_agree h1).bind ?_
  rintro ⟨x2, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  have value : ResultAgree (WithFrame σ ρ) (popCallValue kind a2) (popCallValue kind b2) := by
    unfold popCallValue
    split
    · exact popWord_agree h2
    · exact .ok ⟨rfl, h2⟩
  refine value.bind ?_
  rintro ⟨x3, a3⟩ ⟨_, b3⟩ ⟨rfl, h3⟩
  refine (popWord_agree h3).bind ?_
  rintro ⟨x4, a4⟩ ⟨_, b4⟩ ⟨rfl, h4⟩
  refine (popWord_agree h4).bind ?_
  rintro ⟨x5, a5⟩ ⟨_, b5⟩ ⟨rfl, h5⟩
  refine (popWord_agree h5).bind ?_
  rintro ⟨x6, a6⟩ ⟨_, b6⟩ ⟨rfl, h6⟩
  refine (popWord_agree h6).bind ?_
  rintro ⟨x7, a7⟩ ⟨_, b7⟩ ⟨rfl, h7⟩
  exact .ok ⟨rfl, h7⟩

/-- Two callees are the same code, whatever the price of the access to a delegate. -/
def CalleeAgree (c d : Callee) : Prop :=
  c.codeAddress = d.codeAddress ∧ c.code = d.code ∧ c.delegated = d.delegated

theorem accessDelegation_agree (pectra : .pectra ≤ f ↔ .pectra ≤ g)
    (h : FrameAgree Eq ρ a b) (x : Address) (m n : Nat) :
    ResultAgree (fun p q => CalleeAgree p.1 q.1 ∧ FrameAgree Eq ρ p.2 q.2)
      (accessDelegation a x m) (accessDelegation b x n) := by
  unfold accessDelegation bindDelegation
  refine ResultAgree.bind (S := _) (R := Eq) (.of_eq (by rw [h.state])) ?_
  rintro code _ rfl
  simp only [ge_iff_le, pectra]
  split
  · rename_i delegate _
    have h1 := recordAccountRead_agree (accessAddress_agree h delegate) delegate
    refine ResultAgree.bind (checkGas_agree _ _ _ _) fun _ _ _ => ?_
    refine ResultAgree.bind (R := Eq) (.of_eq (by rw [h1.state])) ?_
    rintro code _ rfl
    exact .ok ⟨⟨rfl, rfl, rfl⟩, h1⟩
  · exact .ok ⟨⟨rfl, rfl, rfl⟩, h⟩

/-- At a fork before Glamsterdam, and for every call but CALL, a call has the same rules. -/
abbrev OldCall (fork : Fork) (kind : CallKind) : Prop := ¬(fork ≥ .glamsterdam ∧ kind = .call)

theorem payCall_agree {kind : CallKind} (hf : OldCall f kind) (hg : OldCall g kind)
    (h : FrameAgree Eq ρ a b)
    (call : CallOperands) (m m' x x' n n' : Nat) :
    ResultAgree (fun p q => FrameAgree Eq ρ p.2 q.2) (payCall kind call m x n a)
      (payCall kind call m' x' n' b) := by
  simp only [payCall_eq, hf, hg, ↓reduceIte]
  exact (chargeGas_agree h _ _).bind fun _ _ h => .ok h

theorem callMessage_agree (h : FrameAgree Eq ρ a b) (kind : CallKind) (call : CallOperands)
    {c d : Callee} (hc : CalleeAgree c d) (m n r s : Nat) :
    MsgAgree (callMessage kind call c m r a) (callMessage kind call d n s b) := by
  have k := h.message
  obtain ⟨hc1, hc2, hc3⟩ := hc
  exact { k with
    caller := by simp only [callMessage, k.caller, k.currentTarget]
    target := by simp only [callMessage, k.currentTarget]
    currentTarget := by simp only [callMessage, k.currentTarget]
    value := by simp only [callMessage, k.value]
    calldata := by simp only [callMessage, h.memory]
    codeAddress := by simp only [callMessage, hc1]
    code := by simp only [callMessage, hc2]
    depth := by simp only [callMessage, k.depth]
    shouldTransferValue := rfl
    isStatic := by simp only [callMessage, k.isStatic]
    disablePrecompiles := by simp only [callMessage, hc3]
    isCallCode := rfl }

theorem finishCall_agree (h : FrameAgree Eq ρ a b) (kind : CallKind) (call : CallOperands)
    {c d : Callee} (hc : CalleeAgree c d) (m n r s e : Nat) :
    ResultAgree (StepAgree ρ) (finishCall kind call c m r e a) (finishCall kind call d n s e b) := by
  have h1 : FrameAgree Eq ρ (callerFrame a e) (callerFrame b e) := by
    unfold callerFrame
    rw [h.message.currentTarget]
    exact recordAccountRead_agree (by exact { h with
      memory := by simp only [h.memory], returnData := rfl }) _
  unfold finishCall finishCallUsing
  rw [h.message.isStatic]
  split
  · exact .error _
  dsimp only
  rw [h1.state, h1.message.currentTarget]
  split
  · exact next_agree ((skipCall_agree (refill_agree h1 _ _) _ _ _ _).mono fun _ _ h => h.weaken)
  unfold genericCall
  rw [h1.message.depth]
  split
  · exact next_agree ((skipCall_agree (refill_agree h1 _ _) _ _ _ _).mono fun _ _ h => h.weaken)
  · exact .ok ⟨h1.weaken, callMessage_agree h1 kind call hc _ _ _ _,
      fun _ _ hc => resumeCall_agree h1 _ _ _ _ hc⟩

theorem callStep_agree (pectra : .pectra ≤ f ↔ .pectra ≤ g) {kind : CallKind} (hf : OldCall f kind)
    (hg : OldCall g kind)
    (h : FrameAgree Eq ρ a b) :
    EndsAgree OutOfGas OutOfGas (StepAgree ρ) (callStep kind a) (callStep kind b) := by
  simp only [callStep_eq, ← and_assoc, hf, hg, false_and, ↓reduceIte, pure_bind]
  refine .thenStep (popCallOperands_agree kind h) ?_
  rintro ⟨call, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  dsimp only
  refine .thenStep (checkGas_agree _ _ _ _) fun _ _ _ => ?_
  have h2 := recordAccountRead_agree (accessAddress_agree h1 call.address) call.address
  refine .keepStep h2 (.thenStep (accessDelegation_agree pectra h2 _ _ _) ?_)
  rintro ⟨c, a3⟩ ⟨d, b3⟩ ⟨hc, h3⟩
  refine .keepStep h3 (.thenStep (payCall_agree hf hg h3 _ _ _ _ _ _ _) ?_)
  rintro ⟨m, a4⟩ ⟨n, b4⟩ h4
  rw [h1.memory]
  exact .of_result (finishCall_agree h4 kind call hc _ _ _ _ _)

/-! ## Creations -/

theorem popScheme_agree (kind : CreateKind) (h : FrameAgree σ ρ a b) :
    ResultAgree (WithFrame σ ρ) (kind.popScheme a) (kind.popScheme b) := by
  cases kind with
  | create => exact .ok ⟨rfl, h⟩
  | create2 =>
    refine (popWord_agree h).bind ?_
    rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
    exact .ok ⟨rfl, h1⟩

theorem launchCreate_agree (hfg : f ≤ g) (h : FrameAgree Eq ρ a b) (value : U256)
    (code : ByteArray) (scheme : CreateScheme) :
    EndsAgree OutOfGas OutOfGas (StepAgree ρ) (launchCreate a value code scheme)
      (launchCreate b value code scheme) := by
  have h1 : FrameAgree Eq ρ
      (recordAccountRead { a with returnData := .empty } a.message.currentTarget)
      (recordAccountRead { b with returnData := .empty } b.message.currentTarget) := by
    rw [h.message.currentTarget]
    exact recordAccountRead_agree (by exact { h with returnData := rfl }) _
  unfold launchCreate launchCreateUsing
  dsimp only
  rw [h1.state, h1.message.depth, h.message.currentTarget] at *
  split
  · exact .of_result (next_agree ((skipCall_agree h1 _ _ _ _).mono fun _ _ h => h.weaken))
  refine .thenStep (S := Eq) (.of_eq rfl) ?_
  rintro x _ rfl
  have h2 := recordAccountRead_agree (accessAddress_agree h1 x) x
  refine .keepStep h2 ?_
  refine .thenStep (chargeStateGas_agree h2 _ _) fun a3 b3 h3 => ?_
  refine .thenStep (chargeGas_agree h3 _ _) fun a4 b4 h4 => ?_
  rw [h4.state]
  refine .thenStep (modifyState_agree hfg (.refl _) _ (.inl rfl)).result fun s t hst => ?_
  have h5 : FrameAgree (StateAgree f g) ρ { a4 with state := s } { b4 with state := t } :=
    { h4 with state := hst }
  split
  · have m := h4.message
    refine .of_result (.ok ⟨{ h5 with }, { m with
      caller := rfl, target := rfl, currentTarget := rfl, value := rfl, calldata := rfl,
      codeAddress := rfl, code := rfl, depth := by simp only [m.depth], shouldTransferValue := rfl,
      isStatic := rfl, disablePrecompiles := rfl, isCallCode := rfl },
      fun c d hc => resumeCreate_agree (σ := StateAgree f g) (by exact { h5 with }) _ _ _ hc⟩)
  · exact .of_result ((pushWord_agree (refill_agree h5 _ _) _).bind fun _ _ h =>
      .ok (FrameAgree.next (advance_agree h)))

theorem createStep_agree [Early f] [Early g] (hfg : f ≤ g) (kind : CreateKind)
    (h : FrameAgree Eq ρ a b) :
    EndsAgree OutOfGas OutOfGas (StepAgree ρ) (createStep kind a) (createStep kind b) := by
  unfold createStep createStepUsing
  simp only [not_glamsterdam, false_and, ↓reduceIte, pure_bind]
  refine .thenStep (popWord_agree h) ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine .thenStep (popWord_agree h1) ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  refine .thenStep (popWord_agree h2) ?_
  rintro ⟨z, a3⟩ ⟨_, b3⟩ ⟨rfl, h3⟩
  refine .thenStep (popScheme_agree kind h3) ?_
  rintro ⟨scheme, a4⟩ ⟨_, b4⟩ ⟨rfl, h4⟩
  refine .thenStep (chargeGasAndMemory_agree h4 _ _ _) fun a5 b5 h5 => ?_
  dsimp only
  rw [h5.memory]
  unfold genericCreateUsing
  split
  · exact .inl rfl
  by_cases big : (maxInitCodeSize g).any
      (· < (memoryReadBytes b5.memory y.toNat z.toNat).size) = true
  · exact .inr (.inl (by simp only [big, ↓reduceIte]; rfl))
  simp only [big, ↓reduceIte, h5.message.isStatic]
  split
  · exact .of_result (.error _)
  · exact launchCreate_agree hfg h5 _ _ _

/-! ## The opcodes -/

/-- An opcode that sends a message has steps that agree when its message instructions do. -/
theorem sameStep_of_message {op : Op} (hfg : f ≤ g)
    (hf : instruction (Meter := M) f op = none) (hg : instruction (Meter := N) g op = none)
    {r : Evm f M → Except EvmError (StepResult f M)}
    {r' : Evm g N → Except EvmError (StepResult g N)}
    (hr : messageInstruction f op = some r) (hr' : messageInstruction g op = some r')
    (h : ∀ a b, FrameAgree Eq ρ a b → EndsAgree OutOfGas OutOfGas (StepAgree ρ) (r a) (r' b)) :
    SameStep ρ f g op M N := by
  intro a b hpc hop agree
  obtain ⟨hpc', hop'⟩ := ofByte_agree hfg agree hpc hop
  simp only [step, stepWith, hpc, hpc', dite_true, hop, hop', hf, hg, hr, hr']
  exact (h a b agree).imp_right (·.imp_right .inr)

/-- The kind of a call opcode. -/
def callKind : Op → Option CallKind
  | .call => some .call
  | .callcode => some .callcode
  | .delegatecall => some .delegatecall
  | .staticcall => some .staticcall
  | _ => none

theorem callInstruction_of_kind {fork : Fork} {op : Op} {kind : CallKind}
    (hk : callKind op = some kind) (since : op.since ≤ fork) :
    instruction (Meter := M) fork op = none ∧
      messageInstruction (Meter := M) fork op = some (callStep kind) := by
  cases op <;> simp only [callKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
    refine ⟨rfl, ?_⟩ <;> first
    | rfl
    | (simp only [Op.since] at since
       simp only [messageInstruction, callInstruction, callInstructionFor, since, ↓reduceIte]
       rfl)

theorem sameStep_call {op : Op} {kind : CallKind}
    (hk : callKind op = some kind) (hf : OldCall f kind) (hg : OldCall g kind)
    (since : op.since ≤ f) (hfg : f ≤ g)
    (pectra : .pectra ≤ f ↔ .pectra ≤ g) : SameStep ρ f g op M N :=
  have hf' := callInstruction_of_kind hk since
  have hg' := callInstruction_of_kind hk (Nat.le_trans since hfg)
  sameStep_of_message hfg hf'.1 hg'.1 hf'.2 hg'.2 fun _ _ h => callStep_agree pectra hf hg h

theorem sameStep_create [Early f] [Early g] (hfg : f ≤ g) : SameStep ρ f g .create M N :=
  sameStep_of_message hfg rfl rfl rfl rfl fun _ _ h => createStep_agree hfg .create h

theorem sameStep_create2 [Early f] [Early g] (since : Op.create2.since ≤ f) (hfg : f ≤ g) :
    SameStep ρ f g .create2 M N := by
  have since' : Op.create2.since ≤ g := Nat.le_trans since hfg
  simp only [Op.since] at since since'
  refine sameStep_of_message hfg rfl rfl (r := createStep .create2)
    (r' := createStep .create2) ?_ ?_ fun _ _ h => createStep_agree hfg .create2 h
  · simp only [messageInstruction, createInstruction, since, ↓reduceIte]; rfl
  · simp only [messageInstruction, createInstruction, since', ↓reduceIte]; rfl

/-! ## Before and after the init code -/

/-- Creations start and end the same at two forks that no change of theirs separates: Homestead,
Spurious Dragon and London. -/
theorem sameCreation [Early f] [Early g] (hfg : f ≤ g) (homestead : .homestead ≤ f ↔ .homestead ≤ g)
    (dragon : .spuriousDragon ≤ f ↔ .spuriousDragon ≤ g) (london : .london ≤ f ↔ .london ≤ g) :
    SameCreation f g := by
  constructor
  · intro s x
    unfold prepareCreation
    simp only [ge_iff_le, dragon]
    split
    · rcases modifyState_agree hfg (.refl ((s.destroyStorage x).markAccountCreated x)) x
        (k := fun account => .ok { account with nonce := account.nonce + 1 }) (.inl rfl) with
        ⟨e, h1, h2⟩ | ⟨s, t, h1, h2, h⟩
      · simp only [TransactionState.incrementNonce, h1, h2]
        exact ⟨by first | trivial | rfl, fun _ _ h => by cases h⟩
      · simp only [TransactionState.incrementNonce, h1, h2]
        exact ⟨by first | trivial | rfl, fun _ _ h1 h2 => by cases h1; cases h2; exact h⟩
    · exact ⟨by simp, fun _ _ h1 h2 => by cases h1; cases h2; exact .refl _⟩
  · intro snapshot a b h gas
    have size : maxCodeSize f = maxCodeSize g := by
      simp only [maxCodeSize, not_glamsterdam, ↓reduceIte, ge_iff_le, dragon]
    have fail : ∀ e : EvmError, e ≠ .revert →
        FrameAgree (StateAgree f g) True
          (dropFailedOutput { a with
            state := a.state.restoreTxState snapshot
            gas := GasMeter.exhaust a.gas
            output := if f ≥ .byzantium then .empty else a.output
            error := some e })
          (dropFailedOutput { b with
            state := b.state.restoreTxState snapshot
            gas := GasMeter.exhaust b.gas
            output := if g ≥ .byzantium then .empty else b.output
            error := some e }) := fun e he => by
      simp only [dropFailedOutput, Option.isSome_some, ne_eq, Option.some.injEq, he,
        not_false_eq_true, and_self, ↓reduceIte]
      exact { h with output := rfl, error := rfl, state := .inl (by rw [h.state]) }
    have keep : ∀ {a' : Evm f Nat} {b' : Evm g Nat}, FrameAgree (StateAgree f g) True a' b' →
        FrameAgree (StateAgree f g) True (dropFailedOutput a') (dropFailedOutput b') := fun h => by
      unfold dropFailedOutput
      rw [h.error]
      split
      · exact { h with output := rfl, error := rfl }
      · exact h
    unfold depositCode
    rw [h.error]
    split
    · exact .inr ⟨_, _, rfl, rfl, gas, keep { h with state := .inl (by rw [h.state]), error := rfl }⟩
    simp only [ge_iff_le, london, homestead, size, not_glamsterdam, false_and, ↓reduceIte,
      chargeCodeDeposit, h.output, gas]
    simp only [h.output, gas, ge_iff_le] at fail
    by_cases ef : .london ≤ g ∧ b.output[0]? = some 0xef
    · simp only [ef, and_self, ↓reduceIte]
      exact .inr ⟨_, _, rfl, rfl, rfl, fail _ (by decide)⟩
    simp only [ef, ↓reduceIte]
    cases hc : GasMeter.charge b.gas (b.output.size * GasCosts.CODE_DEPOSIT_PER_BYTE) with
    | error e =>
      cases LawfulGasMeter.charge_error hc
      by_cases hh : .homestead ≤ g
      · simp only [hh, ↓reduceIte]
        exact .inr ⟨_, _, rfl, rfl, rfl, fail _ (by decide)⟩
      · simp only [hh, ↓reduceIte]
        exact .inr ⟨_, _, rfl, rfl, rfl,
          keep { h with output := rfl, error := rfl, state := .inl h.state }⟩
    | ok left =>
      dsimp only
      by_cases big : (maxCodeSize g).any (· < b.output.size) = true
      · simp only [big, ↓reduceIte]
        exact .inr ⟨_, _, rfl, rfl, rfl, fail _ (by decide)⟩
      simp only [big, Bool.false_eq_true, ↓reduceIte, h.state, h.message.currentTarget,
        TransactionState.setCode]
      rcases modifyState_agree hfg (.refl _) b.message.currentTarget (.inl rfl) with
        ⟨e, h1, h2⟩ | ⟨s, t, h1, h2, hst⟩
      · rw [h1, h2]
        exact .inl ⟨_, rfl, rfl⟩
      · rw [h1, h2]
        exact .inr ⟨_, _, rfl, rfl, rfl,
          keep { h with output := rfl, error := rfl, state := hst }⟩

end EvmComputer.Behavior
