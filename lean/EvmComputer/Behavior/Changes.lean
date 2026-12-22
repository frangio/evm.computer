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

private def emptyFrame (fork : Fork) (op : Op) (stack : List U256) : Evm fork Nat :=
  { frame (fork := fork) op.toByte stack 100000 with message := changeMessage fork }

private theorem emptyFrame_agree (op : Op) (stack : List U256) :
    FrameAgree Eq ρ (emptyFrame f op stack) (emptyFrame g op stack) where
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

private theorem modifyState_ok (fork : Fork) (tx : TransactionState) (addr : Address)
    {fn : Account → Except StateError Account} {gn : Account → Account}
    (hf : ∀ a, fn a = .ok (gn a)) :
    ∃ tx', tx.modifyState fork addr fn = .ok tx' ∧
      tx'.createdAccounts = tx.createdAccounts := by
  unfold TransactionState.modifyState
  simp only [hf, Bind.bind, Except.bind, Pure.pure, Except.pure]
  split <;> exact ⟨_, rfl, rfl⟩

private theorem credit_zero (addr : Address) (a : Account) :
    Account.credit addr 0 a = .ok { a with balance := a.balance + 0 } := by
  unfold Account.credit
  have h : a.balance.toNat + (0 : U256).toNat < 2 ^ 256 := by simpa using a.balance.isLt
  simp only [h, ↓reduceIte]

private theorem debit_zero (addr : Address) (a : Account) :
    Account.debit addr 0 a = .ok { a with balance := a.balance - 0 } := by
  unfold Account.debit
  have h : ¬a.balance < (0 : U256) := by
    change ¬a.balance.toNat < 0
    exact Nat.not_lt_zero _
  simp only [h, ↓reduceIte]

private theorem selfdestructTransfer_ok_zero (fork : Fork) (tx : TransactionState) (addr : Address)
    (hbal : (tx.getAccount addr).balance = 0) :
    ∃ tx', selfdestructTransfer fork tx addr addr = .ok tx' ∧
      tx'.createdAccounts = tx.createdAccounts := by
  unfold selfdestructTransfer
  rw [hbal]
  split
  · unfold TransactionState.moveEther
    have ⟨t1, ht1, hc1⟩ := modifyState_ok fork tx addr (debit_zero addr)
    have ⟨t2, ht2, hc2⟩ := modifyState_ok fork t1 addr (credit_zero addr)
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, ht1, ht2]
    split
    · have ⟨t3, ht3, hc3⟩ :=
        modifyState_ok fork t2 addr (gn := fun a => { a with balance := 0 }) (fun _ => rfl)
      exact ⟨t3, ht3, hc3.trans (hc2.trans hc1)⟩
    · exact ⟨t2, rfl, hc2.trans hc1⟩
  · unfold TransactionState.createEther TransactionState.setAccountBalance
    have ⟨t1, ht1, hc1⟩ := modifyState_ok fork tx addr (credit_zero addr)
    have ⟨t2, ht2, hc2⟩ :=
      modifyState_ok fork t1 addr (gn := fun a => { a with balance := 0 }) (fun _ => rfl)
    simp only [Bind.bind, Except.bind, ht1, ht2]
    exact ⟨t2, rfl, hc2.trans hc1⟩

private theorem toAddressMasked_zero : EthLib.Base.toAddressMasked 0 = default := by decide +kernel

private theorem step_selfdestruct_empty (fork : Fork) (hgl : fork < .glamsterdam)
    (hbe : .berlin ≤ fork) (hop : Op.ofByte fork Op.selfdestruct.toByte = some .selfdestruct) :
    ∃ e : Evm fork Nat, step fork (emptyFrame fork .selfdestruct [0]) = .ok (.next e) ∧
      e.error = none ∧ e.gas = 92400 ∧
      e.substate.accountsToDelete =
        if fork < .dencun then (∅ : Std.ExtTreeSet Address compare).insert default else ∅ := by
  have hpc : (emptyFrame fork .selfdestruct [0]).pc < (emptyFrame fork .selfdestruct [0]).code.size :=
    Nat.zero_lt_one
  have hinst : instruction (Meter := Nat) fork .selfdestruct = some (selfdestructStep fork) := rfl
  have hstep : step fork (emptyFrame fork .selfdestruct [0]) =
      StepResult.next <$> selfdestructStep fork (emptyFrame fork .selfdestruct [0]) := by
    simp only [step, stepWith, hpc, dite_true, id]
    have hop' : Op.ofByte fork (emptyFrame fork .selfdestruct [0]).code[(emptyFrame fork .selfdestruct [0]).pc] =
        some .selfdestruct := hop
    simp only [hop', hinst]
  rw [hstep]
  have hngl : ¬(fork ≥ .glamsterdam) := Nat.not_le.mpr hgl
  have htw : fork ≥ .tangerineWhistle := Nat.le_trans (by decide) hbe
  have hsd : fork ≥ .spuriousDragon := Nat.le_trans (by decide) hbe
  have hbal : ((baseState.recordAccountRead default).getAccount default).balance = 0 := rfl
  obtain ⟨t, ht, hcr⟩ :=
    selfdestructTransfer_ok_zero fork (baseState.recordAccountRead default) default hbal
  have hcr' : default ∉ t.createdAccounts := by rw [hcr]; exact Std.ExtTreeSet.not_mem_empty
  have hnotmem : ¬(default ∈ (∅ : Std.ExtTreeSet Address compare)) := Std.ExtTreeSet.not_mem_empty
  have hct : (changeMessage fork).currentTarget = default := rfl
  have hst : (changeMessage fork).isStatic = false := rfl
  unfold selfdestructStep
  simp only [hngl, false_and, ↓reduceIte, popWord, Stack.pop, emptyFrame, frame,
    toAddressMasked_zero, accessAddress, hbe, checkGas, GasMeter.gasLeft, selfdestructCost,
    selfdestructBaseCost, htw, accountAccessCost, recordAccountRead, keepReads,
    selfdestructCreatesAccount, hsd, hct, hst, hbal, chargeGas, GasMeter.charge, chargeStateGas,
    GasMeter.chargeState, selfdestructStateGas, finishSelfdestruct, baseSubstate,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map,
    Except.mapError, STACK_LIMIT, List.take, hnotmem, decide_true, ht, hcr', or_false,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Bool.false_eq_true, bne_self_eq_false,
    Bool.and_false, not_false_eq_true]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem selfdestruct_dencun : ¬SameStep False .shapella .dencun .selfdestruct := by
  intro h
  have h := h (emptyFrame .shapella .selfdestruct [0]) (emptyFrame .dencun .selfdestruct [0])
    Nat.zero_lt_one (by decide) (emptyFrame_agree .selfdestruct [0])
  obtain ⟨a, ha, hae, hag, had⟩ := step_selfdestruct_empty .shapella (by decide) (by decide) (by decide)
  obtain ⟨b, hb, hbe, hbg, hbd⟩ := step_selfdestruct_empty .dencun (by decide) (by decide) (by decide)
  rw [ha, hb] at h
  rcases h with h | h | h | h | ⟨e, h, -⟩ | ⟨x, y, hx, hy, hxy⟩
  · rw [OutOfGas, hae] at h; cases h
  · rw [OutOfGas, hbe] at h; cases h
  · cases h
  · cases h
  · cases h
  · cases hx; cases hy
    have hdel := (hxy.2 (hag.trans hbg.symm)).substate.accountsToDelete
    rw [had, hbd] at hdel
    simp only [show Fork.shapella < Fork.dencun by decide,
      show ¬(Fork.dencun < Fork.dencun) by decide, ↓reduceIte] at hdel
    have hmem : default ∈ (∅ : Std.ExtTreeSet Address compare).insert default :=
      Std.ExtTreeSet.mem_insert_self
    rw [hdel] at hmem
    exact Std.ExtTreeSet.not_mem_empty hmem

private theorem exists_ne_emptyCodeHash : ∃ h : Hash32, h ≠ EMPTY_CODE_HASH := by
  let h1 : Hash32 := Vector.replicate 32 1
  by_cases h : (default : Hash32) = EMPTY_CODE_HASH
  · exact ⟨h1, fun e => absurd (h.trans e.symm) (by decide +kernel)⟩
  · exact ⟨default, h⟩

private def addr1 : Address := Vector.replicate 20 1

private theorem addr1_cmp_default : compare addr1 (default : Address) ≠ .eq := by decide +kernel

private theorem delegated_addr1 : delegatedAddress (delegationIndicator addr1) = some addr1 := by
  decide +kernel

private def callState (h : Hash32) : TransactionState :=
  { baseState with
    accountWrites :=
      ((∅ : Std.ExtTreeMap Address (Option Account)).insert default
        (some { nonce := 1, balance := 1, codeHash := h })).insert addr1
        (some { nonce := 1, balance := 0, codeHash := EMPTY_CODE_HASH })
    codeWrites := (∅ : Std.ExtTreeMap Hash32 ByteArray).insert h (delegationIndicator addr1) }

private def callFrame (fork : Fork) (op : Op) (h : Hash32) : Evm fork Nat :=
  { frame (fork := fork) op.toByte [0, 0, 0, 0, 0, 0, 0] 100000 with
    state := callState h
    message := changeMessage fork }

private theorem callFrame_agree (op : Op) (h : Hash32) :
    FrameAgree Eq ρ (callFrame f op h) (callFrame g op h) where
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

private theorem getAccountCode_callState_zero {h : Hash32} (hh : h ≠ EMPTY_CODE_HASH)
    (ar : Std.ExtTreeSet Address compare) :
    ({ callState h with accountReads := ar }).getAccountCode default =
      .ok (delegationIndicator addr1) := by
  unfold TransactionState.getAccountCode TransactionState.getAccount
    TransactionState.getAccountOptional TransactionState.getCode callState
  simp only [Std.ExtTreeMap.getElem?_insert, addr1_cmp_default, ↓reduceIte,
    Std.ReflCmp.compare_self, Option.getD_some, hh]

private theorem getAccountCode_callState_one (h : Hash32)
    (ar : Std.ExtTreeSet Address compare) :
    ({ callState h with accountReads := ar }).getAccountCode addr1 = .ok ByteArray.empty := by
  unfold TransactionState.getAccountCode TransactionState.getAccount
    TransactionState.getAccountOptional TransactionState.getCode callState
  simp only [Std.ExtTreeMap.getElem?_insert_self, Option.getD_some, ↓reduceIte]

private theorem getAccount_callState_zero (h : Hash32)
    (ar : Std.ExtTreeSet Address compare) :
    ({ callState h with accountReads := ar }).getAccount default =
      { nonce := 1, balance := 1, codeHash := h } := by
  unfold TransactionState.getAccount TransactionState.getAccountOptional callState
  simp only [Std.ExtTreeMap.getElem?_insert, addr1_cmp_default, ↓reduceIte,
    Std.ReflCmp.compare_self, Option.getD_some]

private theorem popCallOperands_zeros {fork : Fork} (kind : CallKind) (evm : Evm fork Nat)
    (hs : evm.stack.val = [0, 0, 0, 0, 0, 0, 0]) (hv : evm.message.value = 0) :
    ∃ s, popCallOperands kind evm = .ok (⟨0, default, 0, 0, 0, 0, 0⟩, { evm with stack := s }) := by
  rcases evm with ⟨pc, ⟨st, hst⟩, mem, code, vjd, gas, run, msg, out, rd, state, sub, err⟩
  dsimp only at hs hv
  subst hs
  cases kind <;> exact ⟨_, by
    simp only [popCallOperands, popCallValue, CallKind.sendsValue, ↓reduceIte, popWord, Stack.pop,
      Bind.bind, Except.bind, Pure.pure, Except.pure, toAddressMasked_zero]
    rfl⟩

private theorem callMessage_code {fork : Fork} (kind : CallKind) (call : CallOperands)
    (callee : Callee) (subCall reservoir : Nat) (evm : Evm fork Nat) :
    (callMessage kind call callee subCall reservoir evm).code = callee.code := by
  cases kind <;> rfl

private theorem callNewAccount_zero {fork : Fork} (kind : CallKind) (s : TransactionState)
    (hsp : .spuriousDragon ≤ fork) :
    callNewAccountExecutionGas fork kind s ⟨0, default, 0, 0, 0, 0, 0⟩ = 0 ∧
    callNewAccountStateGas fork kind s ⟨0, default, 0, 0, 0, 0, 0⟩ = 0 := by
  cases kind <;>
    simp only [callNewAccountExecutionGas, callNewAccountStateGas, callNewAccountCost,
      hsp, true_or, ne_self_iff_false, false_and, and_false, ↓reduceIte, ite_self, and_self]

private theorem extendMemory_zeros :
    extendMemory ByteArray.empty.size [(0, 0), (0, 0)] = { expandBy := 0, cost := 0 } := by
  decide +kernel

private theorem step_call_dencun_pectra (h : Hash32) (hh : h ≠ EMPTY_CODE_HASH)
    (op : Op) (kind : CallKind) (fork : Fork) (hde : .dencun ≤ fork) (hgl : fork < .glamsterdam)
    (hop : Op.ofByte fork op.toByte = some op)
    (hi1 : instruction (Meter := Nat) fork op = none)
    (hi2 : messageInstruction (Meter := Nat) fork op = some (callStep kind)) :
    ∃ a m r, step fork (callFrame fork op h) = .ok (.child a m r) ∧
      m.code = if fork ≥ .pectra then ByteArray.empty else delegationIndicator addr1 := by
  have hpc : (callFrame fork op h).pc < (callFrame fork op h).code.size := Nat.zero_lt_one
  have hstep : step fork (callFrame fork op h) = callStep kind (callFrame fork op h) := by
    simp only [step, stepWith, hpc, dite_true, id]
    have hop' : Op.ofByte fork (callFrame fork op h).code[(callFrame fork op h).pc] = some op := hop
    simp only [hop', hi1, hi2]
  rw [hstep]
  obtain ⟨s, hpop⟩ := popCallOperands_zeros (fork := fork) kind (callFrame fork op h) rfl rfl
  have hngl : ¬(fork ≥ .glamsterdam) := Nat.not_le.mpr hgl
  have hbe : fork ≥ .berlin := Nat.le_trans (by decide) hde
  have hsp : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hde
  have htw : fork ≥ .tangerineWhistle := Nat.le_trans (by decide) hde
  have hget0 := getAccountCode_callState_zero hh
  have hget1 := getAccountCode_callState_one h
  have hacc0 := getAccount_callState_zero h
  have hlt0 : ¬((1 : U256) < 0) := by decide
  have hna := fun st => callNewAccount_zero (fork := fork) kind st hsp
  have hnotmem : ¬(default ∈ (∅ : Std.ExtTreeSet Address compare)) := Std.ExtTreeSet.not_mem_empty
  have hnotmem1 : ¬(addr1 ∈ (∅ : Std.ExtTreeSet Address compare).insert default) := by decide +kernel
  have hct : (changeMessage fork).currentTarget = default := rfl
  have hst : (changeMessage fork).isStatic = false := rfl
  have hdp : (changeMessage fork).depth = 0 := rfl
  have h0n : (0 : U256).toNat = 0 := rfl
  unfold callStep callStepUsing
  rw [hpop]
  by_cases hpe : fork ≥ .pectra
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hngl, hpe, false_and, ↓reduceIte,
      callFrame, frame, hct, hst, hdp, baseSubstate, extendMemory_zeros,
      accessAddress, hbe, hnotmem, callBaseCost, accountAccessCost, callValueCost,
      checkGas, GasMeter.gasLeft, recordAccountRead, keepReads, bindDelegation,
      TransactionState.recordAccountRead, hget0, hget1, Except.mapError, delegated_addr1,
      hnotmem1, decide_true, hna, callExtraGas, payCallUsing, messageCallGasUsing,
      h0n, Nat.zero_min, ite_self, finishCallUsing, genericCall, callerFrame,
      chargeGas, GasMeter.charge, GasMeter.reservoir,
      hacc0, hlt0, htw, Bool.false_eq_true, and_false, not_false_eq_true,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.add_zero]
    exact ⟨_, _, _, rfl, callMessage_code _ _ _ _ _ _⟩
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hngl, hpe, false_and, ↓reduceIte,
      callFrame, frame, hct, hst, hdp, baseSubstate, extendMemory_zeros,
      accessAddress, hbe, hnotmem, callBaseCost, accountAccessCost, callValueCost,
      checkGas, GasMeter.gasLeft, recordAccountRead, keepReads, bindDelegation,
      TransactionState.recordAccountRead, hget0, Except.mapError, decide_true,
      hna, callExtraGas, payCallUsing, messageCallGasUsing,
      h0n, Nat.zero_min, ite_self, finishCallUsing, genericCall, callerFrame,
      chargeGas, GasMeter.charge, GasMeter.reservoir,
      hacc0, hlt0, htw, Bool.false_eq_true, and_false, not_false_eq_true,
      Nat.reduceLT, Nat.reduceSub, Nat.add_zero]
    exact ⟨_, _, _, rfl, callMessage_code _ _ _ _ _ _⟩

private theorem not_sameStep_call (op : Op) (kind : CallKind)
    (hopD : Op.ofByte .dencun op.toByte = some op)
    (hopP : Op.ofByte .pectra op.toByte = some op)
    (hi1D : instruction (Meter := Nat) .dencun op = none)
    (hi2D : messageInstruction (Meter := Nat) .dencun op = some (callStep kind))
    (hi1P : instruction (Meter := Nat) .pectra op = none)
    (hi2P : messageInstruction (Meter := Nat) .pectra op = some (callStep kind)) :
    ¬SameStep False .dencun .pectra op := by
  intro h
  obtain ⟨ch, hch⟩ := exists_ne_emptyCodeHash
  have h := h (callFrame .dencun op ch) (callFrame .pectra op ch)
    Nat.zero_lt_one hopD (callFrame_agree op ch)
  obtain ⟨a, m, r, hm, hmc⟩ :=
    step_call_dencun_pectra ch hch op kind .dencun (by decide) (by decide) hopD hi1D hi2D
  obtain ⟨b, n, r', hn, hnc⟩ :=
    step_call_dencun_pectra ch hch op kind .pectra (by decide) (by decide) hopP hi1P hi2P
  rw [hm, hn] at h
  rcases h with h | h | h | h | ⟨e, h, -⟩ | ⟨x, y, hx, hy, hxy⟩
  · exact h
  · exact h
  · cases h
  · cases h
  · cases h
  · cases hx; cases hy
    have hcode := hxy.2.1.code
    rw [hmc, hnc] at hcode
    simp only [show ¬(Fork.dencun ≥ Fork.pectra) by decide,
      show Fork.pectra ≥ Fork.pectra by decide, ↓reduceIte] at hcode
    exact absurd (congrArg ByteArray.size hcode) (by decide +kernel)

theorem call_pectra {op : Op} (h : op = .call ∨ op = .callcode ∨ op = .delegatecall ∨
    op = .staticcall) : ¬SameStep False .dencun .pectra op := by
  rcases h with rfl | rfl | rfl | rfl
  · exact not_sameStep_call .call .call (by decide) (by decide) rfl rfl rfl rfl
  · exact not_sameStep_call .callcode .callcode (by decide) (by decide) rfl rfl rfl rfl
  · exact not_sameStep_call .delegatecall .delegatecall (by decide) (by decide) rfl rfl rfl rfl
  · exact not_sameStep_call .staticcall .staticcall (by decide) (by decide) rfl rfl rfl rfl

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

private def sstoreState (original current : U256) : TransactionState :=
  let key := U256.toBeBytes 0
  let slot (value : U256) : StorageMap :=
    (∅ : StorageMap).insert default ((∅ : Std.ExtTreeMap Bytes32 U256).insert key value)
  { baseState with
    blockState := { baseState.blockState with storageWrites := slot original }
    accountWrites := (∅ : Std.ExtTreeMap Address (Option Account)).insert default
      (some { nonce := 1, balance := 1, codeHash := default })
    storageWrites := slot current }

private def sstoreFrame (fork : Fork) (original current : U256) : Evm fork Nat :=
  { frame (fork := fork) Op.sstore.toByte [0, 0] 100000 with
    state := sstoreState original current
    message := changeMessage fork }

private theorem sstoreFrame_agree (original current : U256) :
    FrameAgree Eq ρ (sstoreFrame f original current) (sstoreFrame g original current) where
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

private theorem step_sstore_refund (fork : Fork) (original current : U256)
    (hgl : fork < .glamsterdam)
    (hop : Op.ofByte fork Op.sstore.toByte = some .sstore)
    (hcost : ∀ cold : Bool, sstoreCost fork original current 0 cold ≤ 100000)
    (hstgas : sstoreStateGas fork original current 0 = 0) :
    ∃ e : Evm fork Nat, step fork (sstoreFrame fork original current) = .ok (.next e) ∧
      e.error = none ∧ e.substate.refundCounter = sstoreRefund fork original current 0 := by
  have hpc : (sstoreFrame fork original current).pc < (sstoreFrame fork original current).code.size :=
    Nat.zero_lt_one
  have hinst : instruction (Meter := Nat) fork .sstore = some sstoreStep := rfl
  have hstep : step fork (sstoreFrame fork original current) =
      StepResult.next <$> sstoreStep (sstoreFrame fork original current) := by
    simp only [step, stepWith, hpc, dite_true, id]
    have hop' : Op.ofByte fork (sstoreFrame fork original current).code[(sstoreFrame fork original current).pc] =
        some .sstore := hop
    simp only [hop', hinst]
  rw [hstep]
  have hngl : ¬(fork ≥ .glamsterdam) := Nat.not_le.mpr hgl
  have hct : (changeMessage fork).currentTarget = default := rfl
  have hst : (changeMessage fork).isStatic = false := rfl
  have hstip : ¬(100000 ≤ GasCosts.CALL_STIPEND) := by decide
  have horig : (sstoreState original current).getStorageOriginal default (U256.toBeBytes 0) = original := by
    unfold TransactionState.getStorageOriginal StorageMap.slot sstoreState
    simp only [baseState, TransactionState.ofBlock, Std.ExtTreeSet.not_mem_empty, ↓reduceIte,
      Std.ExtTreeMap.getElem?_insert_self, Option.bind_some]
  have hcurr : (sstoreState original current).getStorage default (U256.toBeBytes 0) = current := by
    unfold TransactionState.getStorage StorageMap.slot sstoreState
    simp only [Std.ExtTreeMap.getElem?_insert_self, Option.bind_some]
  have hacc : ∀ sr, ({ sstoreState original current with storageReads := sr }).getAccountOptional default =
      some { nonce := 1, balance := 1, codeHash := default } := by
    intro sr
    unfold TransactionState.getAccountOptional sstoreState
    simp only [Std.ExtTreeMap.getElem?_insert_self]
  have hlt : ∀ cold : Bool, ¬(100000 < sstoreCost fork original current 0 cold) :=
    fun cold => Nat.not_lt.mpr (hcost cold)
  unfold sstoreStep
  by_cases hbe : fork ≥ .berlin <;> (
    simp only [hngl, hbe, ↓reduceIte, popWord, Stack.pop, sstoreFrame, frame,
      STACK_LIMIT, List.take, GasMeter.gasLeft, hstip, and_false, hct, hst,
      horig, hcurr, accessStorageKey, recordStorageRead, keepReads,
      refillStateGas, GasMeter.refill, chargeGas, GasMeter.charge,
      chargeStateGas, GasMeter.chargeState, hstgas, hlt, TransactionState.setStorage,
      TransactionState.recordStorageRead, hacc, Option.isNone_some,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map,
      Except.mapError, baseSubstate, advance, Bool.false_eq_true, Nat.not_lt_zero,
      Int.zero_add]
    exact ⟨_, rfl, rfl, rfl⟩)

private theorem not_sameRefund_sstore (f g : Fork) (original current : U256)
    (hf : f < .glamsterdam) (hg : g < .glamsterdam)
    (hopf : Op.ofByte f Op.sstore.toByte = some .sstore)
    (hopg : Op.ofByte g Op.sstore.toByte = some .sstore)
    (hcf : ∀ cold, sstoreCost f original current 0 cold ≤ 100000)
    (hcg : ∀ cold, sstoreCost g original current 0 cold ≤ 100000)
    (hsf : sstoreStateGas f original current 0 = 0)
    (hsg : sstoreStateGas g original current 0 = 0)
    (hne : sstoreRefund f original current 0 ≠ sstoreRefund g original current 0) :
    ¬SameRefund f g .sstore := by
  intro h
  have h := h (sstoreFrame f original current) (sstoreFrame g original current)
    Nat.zero_lt_one hopf (sstoreFrame_agree original current)
  obtain ⟨a, ha, hae, har⟩ := step_sstore_refund f original current hf hopf hcf hsf
  obtain ⟨b, hb, hbe, hbr⟩ := step_sstore_refund g original current hg hopg hcg hsg
  have heq := h (by rw [ha, OutOfGas, hae]; simp) (by rw [hb, OutOfGas, hbe]; simp) _ _ ha hb
  change a.substate.refundCounter = b.substate.refundCounter at heq
  rw [har, hbr] at heq
  exact hne heq

/-- From Istanbul, a write that puts back the value 0 refunds the price of the first write, not that of
a clear slot. -/
theorem sstore_istanbul : ¬SameRefund .petersburg .istanbul .sstore :=
  not_sameRefund_sstore .petersburg .istanbul 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- From Berlin, that refund counts the lower price of a warm read. -/
theorem sstore_berlin : ¬SameRefund .phase0 .berlin .sstore :=
  not_sameRefund_sstore .phase0 .berlin 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- From London, a clear slot gives back 4800 and not 15000. -/
theorem sstore_london : ¬SameRefund .berlin .london .sstore :=
  not_sameRefund_sstore .berlin .london 1 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- From London, SELFDESTRUCT gives back nothing. -/
theorem selfdestruct_london : ¬SameRefund .berlin .london .selfdestruct := by
  intro h
  have h := h (emptyFrame .berlin .selfdestruct [0]) (emptyFrame .london .selfdestruct [0])
    Nat.zero_lt_one (by decide) (emptyFrame_agree .selfdestruct [0])
  have differ : refundsDiffer (step .berlin (emptyFrame .berlin .selfdestruct [0]))
      (step .london (emptyFrame .london .selfdestruct [0])) = true := by decide +kernel
  generalize step .berlin (emptyFrame .berlin .selfdestruct [0]) = x at h differ
  generalize step .london (emptyFrame .london .selfdestruct [0]) = y at h differ
  rcases x with e | (a | ⟨a, m, r⟩) <;> rcases y with e' | (b | ⟨b, n, r'⟩) <;>
    simp only [refundsDiffer, Bool.false_eq_true] at differ
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at differ
  obtain ⟨⟨ha, hb⟩, differ⟩ := differ
  exact differ (h (by rw [OutOfGas, ha]; simp) (by rw [OutOfGas, hb]; simp) _ _ rfl rfl)

end EvmComputer.Behavior
