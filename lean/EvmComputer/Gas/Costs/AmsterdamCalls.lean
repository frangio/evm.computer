module

public import EvmComputer.Gas.Costs.Amsterdam
import EthLib.Base.Proofs.Address

/-!
# Gas of the calls at Glamsterdam

Proofs that EthLib's interpreter takes the execution gas, refund and state gas at Glamsterdam of the
four calls (`call_means`).

CALL pays the state gas of an account that it creates before its callee runs, and gets it back when
no callee runs or the callee fails. So the step uses it only when the callee succeeds.
-/

@[expose] public section

namespace EvmComputer.Gas.Amsterdam

open EthLib.Base (Fork U256 Address toAddressMasked bind_ok_iff)
open EthLib.Execution.Evm
open Calls (opd addressT callAddr callRanges callKind stipendOf delegateCost popCallOperands_frame
  accessDelegation_ok map_ok_iff step_call)

/-! ## The steps -/

/-- What the step of a call takes from the frame `evm`: `F` of execution gas and what the message
used, and the state gas that the message used, with `S` when it succeeds. -/
def CallTakes (evm : Frame) (F S : Int) : StepResult .glamsterdam StateGasMeter → Prop
  | .next after => (after.error = none ∨ after.error = some .revert) →
      (heldOf after : Int) = heldOf evm - F ∧ stateGasOf after = stateGasOf evm
  | .child _ message resume => ∀ child after, resume child = .ok after →
      (heldOf child ≤ message.gas →
        (heldOf after : Int) = heldOf evm - (F + (message.gas - heldOf child : Nat))) ∧
      (child.gas.grant = message.reservoir → child.gas.committed = 0 →
        stateGasOf after = stateGasOf evm +
          ((if child.error.isNone then S else 0) + stateGasOf child))

theorem absorb_used (caller child : StateGasMeter) (ok : Bool) (hc : child.committed = 0) :
    (caller.drain.absorb child ok).stateGasUsed =
      caller.stateGasUsed + child.stateGasUsed + caller.reservoir - child.grant := by
  cases ok <;>
    simp only [StateGasMeter.absorb, StateGasMeter.repay, StateGasMeter.drain,
      StateGasMeter.stateGasUsed, hc, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem absorb_held (caller child : StateGasMeter) (ok : Bool) :
    (caller.drain.absorb child ok).gasHeld = caller.gasHeld + child.gasHeld :=
  LawfulGasMeter.gasHeld_absorb (Meter := StateGasMeter) caller.drain child ok

theorem drain_used (m : StateGasMeter) : m.drain.stateGasUsed = m.stateGasUsed + m.reservoir := by
  simp only [StateGasMeter.drain, StateGasMeter.stateGasUsed]; omega

theorem drain_held (m : StateGasMeter) : m.drain.gasHeld = m.gasHeld := rfl

theorem cancel_held (m : StateGasMeter) (gas reservoir : Nat) :
    (m.cancel (StateGasMeter.start gas reservoir)).gasHeld = m.gasHeld + gas := by
  simp only [StateGasMeter.cancel, StateGasMeter.start, StateGasMeter.gasHeld]; omega

theorem cancel_used (m : StateGasMeter) (gas reservoir : Nat) :
    (m.cancel (StateGasMeter.start gas reservoir)).stateGasUsed = m.stateGasUsed - reservoir := by
  simp only [StateGasMeter.cancel, StateGasMeter.start, StateGasMeter.stateGasUsed]; omega

/-- A call that runs no message gets back the gas and the reservoir of the message. -/
theorem skipCall_takes {evm after : Frame} {gas reservoir : Nat}
    (h : skipCall evm gas reservoir = .ok after) :
    heldOf after = heldOf evm + gas ∧ stateGasOf after = stateGasOf evm - reservoir := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  exact ⟨cancel_held _ _ _, cancel_used _ _ _⟩

theorem pushWord_ne {evm : Frame} {x : U256} : pushWord evm x ≠ .error .revert := by
  intro h
  unfold pushWord at h
  rcases StateCosts.bind_error h with h | ⟨_, -, h⟩
  · unfold Stack.push at h
    split at h <;> simp_all
  · cases h

theorem skipCall_ne {evm : Frame} {gas reservoir : Nat} :
    skipCall evm gas reservoir ≠ .error .revert := by
  intro h
  unfold skipCall at h
  rcases StateCosts.bind_error h with h | ⟨_, -, h⟩
  · exact pushWord_ne h
  · cases h

/-- What a call that has paid, `newAccount` of state gas included, does with the gas. -/
def Finishes (paid : Frame) (subCall newAccount : Nat) : StepResult .glamsterdam StateGasMeter → Prop
  | .next after => heldOf after = heldOf paid + subCall ∧
      stateGasOf after = stateGasOf paid - newAccount
  | .child _ message resume => message.gas = subCall ∧ message.reservoir = paid.gas.reservoir ∧
      ∀ child after, resume child = .ok after → heldOf after = heldOf paid + heldOf child ∧
        (child.gas.committed = 0 → stateGasOf after = stateGasOf paid + stateGasOf child +
          paid.gas.reservoir - child.gas.grant - if child.error.isNone then 0 else newAccount)

theorem resumeCall_takes {paid child after : Frame} {newAccount expandBy : Nat} {start size : U256}
    (h : resumeCall .glamsterdam (callerFrame paid expandBy) newAccount start size child =
      .ok after) :
    heldOf after = heldOf paid + heldOf child ∧
      (child.gas.committed = 0 → stateGasOf after = stateGasOf paid + stateGasOf child +
        paid.gas.reservoir - child.gas.grant - if child.error.isNone then 0 else newAccount) := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  have held := absorb_held paid.gas child.gas child.error.isNone
  have used := absorb_used paid.gas child.gas child.error.isNone
  cases hc : child.error.isNone
  · rw [hc] at held used
    refine ⟨?_, fun h0 => ?_⟩
    · simp only [advance, hc, incorporateChild_eq, refillStateGas, callerFrame, recordAccountRead,
        Bool.false_eq_true, ↓reduceIte]
      exact (refill_held _ _).trans held
    · simp only [advance, hc, incorporateChild_eq, refillStateGas, callerFrame, recordAccountRead,
        Bool.false_eq_true, ↓reduceIte]
      exact (refill_used _ _).trans (congrArg (· - (newAccount : Int)) (used h0))
  · rw [hc] at held used
    refine ⟨?_, fun h0 => ?_⟩
    · simp only [advance, hc, incorporateChild_eq, callerFrame, recordAccountRead, ↓reduceIte]
      exact held
    · simp only [advance, hc, incorporateChild_eq, callerFrame, recordAccountRead, ↓reduceIte]
      exact (used h0).trans (Int.sub_zero _).symm

theorem skipped_takes {paid after : Frame} {subCall newAccount expandBy : Nat}
    (h : skipCall (refillStateGas (callerFrame paid expandBy) newAccount) subCall
      paid.gas.reservoir = .ok after) :
    heldOf after = heldOf paid + subCall ∧ stateGasOf after = stateGasOf paid - newAccount := by
  obtain ⟨held, used⟩ := skipCall_takes h
  refine ⟨held.trans ?_, used.trans ?_⟩
  · show (StateGasMeter.refill paid.gas.drain newAccount).gasHeld + _ = _
    rw [refill_held, drain_held]; rfl
  · show (StateGasMeter.refill paid.gas.drain newAccount).stateGasUsed - _ = _
    rw [refill_used, drain_used]
    simp only [stateGasOf]; omega

theorem finishCall_takes {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall newAccount expandBy : Nat} {paid : Frame} {r : StepResult .glamsterdam StateGasMeter}
    (h : finishCall kind call callee subCall newAccount expandBy paid = .ok r) :
    Finishes paid subCall newAccount r := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, h1, rfl⟩ := map_ok_iff.mp h
    exact skipped_takes h1
  · unfold genericCall at h
    split at h
    · obtain ⟨after, h1, rfl⟩ := map_ok_iff.mp h
      exact skipped_takes h1
    · cases h
      exact ⟨rfl, rfl, fun child after h => resumeCall_takes h⟩

theorem map_ne {α β : Type} {f : α → β} {x : Except EvmError α} (h : x ≠ .error .revert) :
    f <$> x ≠ .error .revert := by
  cases x with
  | error e => intro h'; cases h'; exact h rfl
  | ok a => intro h'; cases h'

theorem finishCall_ne {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall newAccount expandBy : Nat} {paid : Frame} :
    finishCall kind call callee subCall newAccount expandBy paid ≠ .error .revert := by
  unfold finishCall finishCallUsing
  split
  · nofun
  dsimp only
  split
  · exact map_ne skipCall_ne
  · unfold genericCall
    split
    · exact map_ne skipCall_ne
    · nofun

/-- A call pays its extra price, the growth of memory, the state gas and a grant, and its callee gets
the grant and the stipend. Only CALL pays state gas. -/
theorem payCall_takes {kind : CallKind} {call : CallOperands} {mem extra newAccount subCall : Nat}
    {evm after : Frame} (hn : kind ≠ .call → newAccount = 0)
    (h : payCall kind call mem extra newAccount evm = .ok (subCall, after)) :
    ∃ grant, subCall = grant + stipendOf call.value ∧
      (heldOf after : Int) = heldOf evm - (grant + extra + mem) ∧
      stateGasOf after = stateGasOf evm + newAccount := by
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨hk, h1, rfl⟩
  · obtain ⟨g1, rfl, held1, used1⟩ := chargeGas_ok h1
    obtain ⟨g2, rfl, held2, used2⟩ := chargeStateGas_ok h2
    obtain ⟨g3, rfl, held3, used3⟩ := chargeGas_ok h3
    dsimp only at held2 used2 held3 used3
    refine ⟨_, subCall_eq_cost_add_stipend, ?_, ?_⟩
    · show (g3.gasHeld : Int) = evm.gas.gasHeld - _
      rw [held3, held2, held1]; push_cast; omega
    · show g3.stateGasUsed = evm.gas.stateGasUsed + _
      rw [used3, used2, used1]
  · obtain ⟨g1, rfl, held1, used1⟩ := chargeGas_ok h1
    have hc : kind ≠ .call := fun h => hk ⟨Nat.le_refl _, h⟩
    refine ⟨(messageCallGas .glamsterdam call.value call.gas.toNat (GasMeter.gasLeft evm.gas) mem
      extra).cost - extra, ?_, ?_, ?_⟩
    · simp only [messageCallGas, messageCallGasUsing, stipendOf]
      omega
    · show (g1.gasHeld : Int) = evm.gas.gasHeld - _
      rw [held1]
      simp only [messageCallGas, messageCallGasUsing]
      omega
    · show g1.stateGasUsed = evm.gas.stateGasUsed + _
      rw [used1, hn hc]; simp

theorem payCall_ne {kind : CallKind} {call : CallOperands} {mem extra newAccount : Nat}
    {evm : Frame} : payCall kind call mem extra newAccount evm ≠ .error .revert := by
  intro h
  rw [payCall_eq] at h
  split at h
  · rcases StateCosts.bind_error h with h | ⟨_, -, h⟩
    · cases chargeGas_error h
    rcases StateCosts.bind_error h with h | ⟨_, -, h⟩
    · cases chargeStateGas_error h
    rcases StateCosts.bind_error h with h | ⟨_, -, h⟩
    · cases chargeGas_error h
    · cases h
  · rcases StateCosts.bind_error h with h | ⟨_, -, h⟩
    · cases chargeGas_error h
    · cases h

theorem accessDelegation_ne {evm : Frame} {a : Address} {known : Nat} :
    accessDelegation evm a known ≠ .error .revert := by
  intro h
  unfold accessDelegation bindDelegation at h
  rcases StateCosts.bind_error h with h | ⟨code, -, h⟩
  · exact StateCosts.mapError_state h rfl
  dsimp only at h
  split at h
  · rcases StateCosts.bind_error h with h | ⟨_, -, h⟩
    · unfold checkGas at h
      split at h <;> cases h
    rcases StateCosts.bind_error h with h | ⟨_, -, h⟩
    · exact StateCosts.mapError_state h rfl
    · cases h
  · cases h

theorem callStep_takes {kind : CallKind} {evm : Frame} {r : StepResult .glamsterdam StateGasMeter}
    (h : callStep kind evm = .ok r) :
    (∃ after, r = .next after ∧ ¬(after.error = none ∨ after.error = some .revert)) ∨
    ∃ call popped callee accessed, popCallOperands kind evm = .ok (call, popped) ∧
      let growth := extendMemory popped.memory.size
        [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
      let target := accessAddress popped call.address
      accessDelegation (recordAccountRead target.2 call.address) call.address
          (callBaseCost .glamsterdam target.1 + callValueCost .glamsterdam call.value + growth.cost) =
        .ok (callee, accessed) ∧
      CallTakes evm (callExtraGas .glamsterdam kind accessed.state call target.1 callee +
          growth.cost - stipendOf call.value)
        (callNewAccountStateGas .glamsterdam kind accessed.state call) r := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨s, w, rfl, -, -, -⟩ := popCallOperands_frame h1
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  have hg2 : (accessAddress { evm with stack := s } call.address).2.gas = evm.gas :=
    Calls.accessAddress_gas _ _
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, hab, rfl⟩
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := bind_ok_iff.mp h
    refine .inr ⟨call, _, callee, e3, h1, h3, ?_⟩
    obtain ⟨hg3, -, -⟩ := accessDelegation_ok h3
    have hg : e3.gas = evm.gas := hg3.trans hg2
    rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := bind_ok_iff.mp h
      have hn : kind ≠ .call → callNewAccountStateGas .glamsterdam kind e3.state call = 0 :=
        fun hk => ite_eq_right fun h => hk h.2.1
      obtain ⟨grant, rfl, held4, used4⟩ := payCall_takes hn h4
      have hf := finishCall_takes h
      simp only [heldOf, stateGasOf, hg] at held4 used4
      cases r with
      | next after =>
        intro _
        obtain ⟨held, used⟩ := hf
        refine ⟨?_, ?_⟩
        · rw [held]; push_cast; simp only [heldOf]; omega
        · rw [used]; simp only [stateGasOf]; omega
      | child caller message resume =>
        intro child after hres
        obtain ⟨hm, hr, hres'⟩ := hf
        obtain ⟨held, used⟩ := hres' child after hres
        refine ⟨fun hle => ?_, fun hgr h0 => ?_⟩
        · rw [hm] at hle ⊢
          rw [held]; push_cast [hle]; simp only [heldOf] at hle ⊢; omega
        · rw [used h0, hgr, hr]
          simp only [stateGasOf]
          split <;> omega
    · intro hne
      exfalso
      simp only [exceptionalHalt] at hne
      have : e = .revert := by
        rcases hne with hne | hne
        · cases hne
        · exact Option.some.inj hne
      subst this
      rcases StateCosts.bind_error he with he | ⟨_, -, he⟩
      · exact payCall_ne he
      · exact finishCall_ne he
  · -- The access to a delegate ran out of gas, so the frame halts.
    refine .inl ⟨_, rfl, fun hne => ?_⟩
    simp only [exceptionalHalt] at hne
    have : e = .revert := by
      rcases hne with hne | hne
      · cases hne
      · exact Option.some.inj hne
    subst this
    rcases StateCosts.bind_error he with he | ⟨_, -, he⟩
    · exact accessDelegation_ne he
    · unfold keepReads at he
      split at he
      · split at he
        · cases he; simp_all
        · cases he
      · cases he

/-! ## The formulas are what the steps take -/

private theorem ofBool_ne (p : Prop) [Decidable p] : (ofBool (decide p) = 0) = ¬p := by
  by_cases h : p <;> simp [h, ofBool]

private theorem bit_eq (b : Bool) : (((bit b : Nat) : Int) = 0) = (b = false) := by
  cases b <;> simp [bit]

section
variable {kind : CallKind} {evm : Frame} {call : CallOperands} {s : Stack} {w : U256} {used : Nat}

/-- The terms of the formulas, in a frame whose stack holds the operands of the call. -/
structure Reads (kind : CallKind) (evm : Frame) (used : Nat) (call : CallOperands) (env : Env) :
    Prop where
  address : env addressT = call.address.toNat
  value : kind.sendsValue = true → env (.operand 2) = call.value.toNat
  cold : env (.app .cold addressT) =
    bit (decide (call.address ∉ evm.substate.accessedAddresses))
  dead : env (.app .dead addressT) = bit (!evm.state.isAccountAlive call.address)
  delegated : env (.app .delegated addressT) = bit (isValidDelegation (codeAt evm call.address))
  delegate : env (.app .delegate addressT) =
    ((delegatedAddress (codeAt evm call.address)).map (·.toNat)).getD 0
  coldDelegate : env (.app .cold (.app .delegate addressT)) =
    bit (decide (addressOf (env (.app .delegate addressT)) ∉ evm.substate.accessedAddresses))
  used : env .used = used

theorem reads
    (hstack : evm.stack.val = call.gas :: w :: ((if kind.sendsValue then [call.value] else []) ++
        call.inputStart :: call.inputSize :: call.outputStart :: call.outputSize :: s.val))
    (haddr : call.address = toAddressMasked w) :
    Reads kind evm used call (envOf callAddr evm used) := by
  have ha : envOf callAddr evm used addressT = call.address.toNat := by
    simp only [envOf, Term.value, callAddr, beq_self_eq_true, ↓reduceIte, hstack,
      List.getD_cons_succ, List.getD_cons_zero, haddr, Calls.toNat_toAddressMasked]
  have ha' : Term.value callAddr evm used addressT = call.address.toNat := ha
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro hk
    simp [envOf, Term.value, callAddr, hstack, hk]
  all_goals
    simp only [envOf, Term.value.eq_def _ _ _ (.app _ _), Fn.value, ha', StateCosts.addressOf_this]

theorem callExecution_eval {env : Env} (r : Reads kind evm used call env) {growth : Int}
    (hval : kind.sendsValue = false → call.value = 0)
    (hmem : (Expr.mem (callRanges kind)).eval env = growth) {callee : Callee} {code : ByteArray}
    (hcodeAt : codeAt evm call.address = code)
    (hcallee : callee.accessCost =
      delegateCost { evm with substate := accessedAccount evm call.address } code)
    (st : EthLib.Execution.State.TransactionState) :
    (callExecution kind).eval env =
      (callExtraGas .glamsterdam kind st call
        (decide (call.address ∉ evm.substate.accessedAddresses)) callee + growth -
        stipendOf call.value : Int) + used := by
  have hb : Fork.berlin ≤ .glamsterdam := by decide
  have hp : Fork.pectra ≤ .glamsterdam := by decide
  have delegate : (Expr.ite (.num 100) (.term (.app .delegated addressT))).eval env +
      (Expr.ite (.num 2900) (.and (.and (.term (.app .delegated addressT))
        (.term (.app .cold (.app .delegate addressT))))
        (.ne (.term (.app .delegate addressT)) (.term addressT)))).eval env = callee.accessCost := by
    simp only [Expr.eval, r.delegated, r.coldDelegate, r.delegate, r.address, hcodeAt, hcallee,
      delegateCost, hp, ↓reduceIte, ne_eq, ofBool_ne, bit_eq]
    cases hd : delegatedAddress code with
    | none =>
      have : isValidDelegation code = false := by
        unfold delegatedAddress at hd; split at hd <;> simp_all
      simp [this]
    | some d =>
      have : isValidDelegation code = true := by
        unfold delegatedAddress at hd; split at hd <;> simp_all
      have hins : d ∈ evm.substate.accessedAddresses.insert call.address ↔
          (call.address = d ∨ d ∈ evm.substate.accessedAddresses) := by
        rw [Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
      have price : ∀ c, accountAccessCost .glamsterdam c = if c then 3000 else 100 := by decide
      simp only [this, Option.map_some, Option.getD_some, StateCosts.addressOf_this, price,
        accessedAccount, coldAccount, hb, true_and, ↓reduceIte, hins, Int.natCast_inj,
        EthLib.Base.Address.toNat_inj]
      by_cases h1 : d ∈ evm.substate.accessedAddresses <;> by_cases h2 : d = call.address
      · subst h2; simp [h1]
      · simp [h1]
      · subst h2; simp [h1]
      · simp [h1, Ne.symm h2, h2]
  have access : (Expr.add (.num 100) (.ite (.num 2900) (.term (.app .cold addressT)))).eval env =
      callBaseCost .glamsterdam (decide (call.address ∉ evm.substate.accessedAddresses)) := by
    simp only [Expr.eval, r.cold]
    cases decide (call.address ∉ evm.substate.accessedAddresses) <;> decide
  have nonzero : kind.sendsValue = true → ∀ n : Nat,
      (Expr.ite (.num n) (.ne (opd 2) (.num 0))).eval env = if call.value = 0 then 0 else (n : Int) := by
    intro hk n
    have h0 : ((call.value.toNat : Int) = ((0 : Nat) : Int)) = (call.value = 0) :=
      propext (Int.natCast_eq_zero.trans (StateCosts.toNat_eq_zero_iff _))
    simp only [Expr.eval, r.value hk, ne_eq, ofBool_ne, h0, not_not]
    by_cases h : call.value = 0 <;> simp [h]
  have new : callNewAccountExecutionGas .glamsterdam kind st call = 0 := by
    unfold callNewAccountExecutionGas callNewAccountCost
    split <;> rfl
  have value : callValueCost .glamsterdam call.value = if call.value = 0 then 0 else 11300 := rfl
  have hused : (Expr.term .used).eval env = used := congrArg Nat.cast r.used
  have sum : ∀ a b : Expr, (Expr.add a b).eval env = a.eval env + b.eval env := fun _ _ => rfl
  have dif : ∀ a b : Expr, (Expr.sub a b).eval env = a.eval env - b.eval env := fun _ _ => rfl
  rw [sum] at access
  unfold callExecution callPrice callExtraGas
  cases hk : kind.sendsValue
  · have cost : callValueCost .glamsterdam call.value = 0 := by rw [hval hk]; rfl
    have stipend : stipendOf call.value = 0 := by rw [hval hk]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, sum, hmem, hused, new, cost, stipend]
    push_cast
    omega
  · have price := nonzero hk 11300
    have back := nonzero hk 2300
    have stipend : stipendOf call.value = if call.value = 0 then 0 else 2300 := rfl
    simp only [↓reduceIte, sum, dif, hmem, hused, new]
    by_cases hz : call.value = 0
    · rw [ite_eq_left hz] at price back value stipend
      rw [price, back, value, stipend]; omega
    · rw [ite_eq_right hz] at price back value stipend
      rw [price, back, value, stipend]; omega

theorem callState_eval {env : Env} (r : Reads kind evm used call env)
    {st : EthLib.Execution.State.TransactionState}
    (halive : st.isAccountAlive = evm.state.isAccountAlive) (child : Int) (ok : Bool) :
    (callState kind).eval env child ok =
      (if ok then (callNewAccountStateGas .glamsterdam kind st call : Int) else 0) + child := by
  have hg : Fork.glamsterdam ≥ .glamsterdam := Nat.le_refl _
  unfold callState callAccount StateGas.eval callNewAccountStateGas
  by_cases hk : kind = .call
  · subst hk
    have h0 : ((call.value.toNat : Int) = ((0 : Nat) : Int)) = (call.value = 0) :=
      propext (Int.natCast_eq_zero.trans (StateCosts.toNat_eq_zero_iff _))
    have price : GasCosts.NEW_ACCOUNT_STATE_GAS = 183600 := rfl
    have facts : ((Expr.and (.ne (opd 2) (.num 0)) (.term (.app .dead addressT))).eval env = 0) =
        ¬(call.value ≠ 0 ∧ ¬st.isAccountAlive call.address) := by
      simp only [Expr.eval, r.value rfl, r.dead, halive, ne_eq, ofBool_ne, bit_eq, h0]
      cases evm.state.isAccountAlive call.address <;> simp
    simp only [↓reduceIte, hg, true_and, price]
    congr 1
    cases ok
    · rfl
    · simp only [↓reduceIte, Expr.eval.eq_def env (.ite _ _)]
      by_cases h : call.value ≠ 0 ∧ ¬st.isAccountAlive call.address
      · rw [ite_eq_left h, ite_eq_left (by rw [ne_eq, facts, not_not]; exact h)]; rfl
      · rw [ite_eq_right h, ite_eq_right (by rw [ne_eq, facts, not_not]; exact h)]; rfl
  · have none : ¬(Fork.glamsterdam ≥ .glamsterdam ∧ kind = .call ∧ call.value ≠ 0 ∧
        ¬st.isAccountAlive call.address) := fun h => hk h.2.1
    rw [ite_eq_right hk, ite_eq_right none]
    cases ok <;> rfl

end

/-- The step of a call takes the values of its formulas. -/
theorem callStep_formula {kind : CallKind} {evm : Frame} {r : StepResult .glamsterdam StateGasMeter}
    (h : callStep kind evm = .ok r) :
    (∃ after, r = .next after ∧ ¬(after.error = none ∨ after.error = some .revert)) ∨
    ∃ F S : Int, CallTakes evm F S r ∧
      (evm.memory.size % 32 = 0 →
        ∀ used, (callExecution kind).eval (envOf callAddr evm used) = F + used) ∧
      ∀ child ok, (callState kind).eval (envOf callAddr evm 0) child ok =
        (if ok then S else 0) + child := by
  rcases callStep_takes h with h | ⟨call, popped, callee, accessed, hpop, hacc, htakes⟩
  · exact .inl h
  refine .inr ⟨_, _, htakes, fun aligned used => ?_, fun child ok => ?_⟩
  all_goals
    obtain ⟨s, w, rfl, haddr, hval, hstack⟩ := popCallOperands_frame hpop
    obtain ⟨-, halive, code, hcode, hcallee⟩ := accessDelegation_ok hacc
    simp only [accessAddress_eq] at hcode hcallee halive ⊢
  · have hF : List.Forall₂ (fun r r' => r.1.eval (envOf callAddr evm used) = r'.1.toNat ∧
        r.2.eval (envOf callAddr evm used) = r'.2.toNat) (callRanges kind)
        [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)] := by
      cases kind <;>
        simp [callRanges, CallKind.sendsValue, Expr.eval, envOf, Term.value, callAddr, hstack]
    have hmem := mem_eval (envOf callAddr evm used) hF aligned
    have cold : coldAccount evm call.address =
        decide (call.address ∉ evm.substate.accessedAddresses) := by
      have hb : Fork.berlin ≤ .glamsterdam := by decide
      simp [coldAccount, hb]
    have hcode' : evm.state.getAccountCode call.address = .ok code := hcode
    rw [callExecution_eval (reads hstack haddr) hval hmem (by simp [codeAt, hcode']) hcallee
      accessed.state]
    show _ = (callExtraGas .glamsterdam kind accessed.state call (coldAccount evm call.address)
      callee + _ - _ : Int) + _
    rw [cold]
    rfl
  · exact callState_eval (reads hstack haddr) halive.1 child ok

/-- EthLib's interpreter takes the three gases of each call at Glamsterdam. -/
theorem call_means {op : Op} {kind : CallKind} (hk : callKind op = some kind) :
    Means .glamsterdam op (callExecution kind) StateGasMeter ∧
      RefundsExactly .glamsterdam op .child StateGasMeter ∧
      StateExactly .glamsterdam op (callState kind) := by
  have since := since_le op
  have run : ∀ (evm : Frame) (hpc : evm.pc < evm.code.size),
      Op.ofByte .glamsterdam evm.code[evm.pc] = some op →
      step .glamsterdam evm = callStep kind evm ∧
        burned (stepWithCharges .glamsterdam evm).2 = 0 :=
    fun evm hpc hop => step_call since hpc hop hk
  unfold Means StateExactly
  rw [Calls.addressOperand_call hk]
  refine ⟨⟨since, ?_, ?_⟩, Refunds.refunds_child fun evm hpc hop => ?_, ?_, ?_⟩
  · intro evm after hpc hop aligned hstep hne
    rw [(run evm hpc hop).1] at hstep
    rcases callStep_formula hstep with ⟨_, h, hn⟩ | ⟨F, S, ht, hF, -⟩
    · cases h; exact absurd hne hn
    · dsimp only
      rw [(run evm hpc hop).2, hF aligned 0, (ht hne).1]; simp
  · intro evm caller message resume hpc hop aligned hstep child after hle hres
    rw [(run evm hpc hop).1] at hstep
    rcases callStep_formula hstep with ⟨_, h, hn⟩ | ⟨F, S, ht, hF, -⟩
    · cases h
    · dsimp only
      rw [hF aligned]
      exact (ht child after hres).1 hle
  · rw [(run evm hpc hop).1]
    exact Refunds.callStep_refund kind rfl
  · intro evm after hpc hop hstep hne
    rw [(run evm hpc hop).1] at hstep
    rcases callStep_formula hstep with ⟨_, h, hn⟩ | ⟨F, S, ht, -, hS⟩
    · cases h; exact absurd hne hn
    · dsimp only; rw [hS, (ht hne).2]; simp
  · intro evm caller message resume hpc hop hstep child after hgr h0 hres
    rw [(run evm hpc hop).1] at hstep
    rcases callStep_formula hstep with ⟨_, h, hn⟩ | ⟨F, S, ht, -, hS⟩
    · cases h
    · dsimp only; rw [hS]
      exact (ht child after hres).2 hgr h0

end EvmComputer.Gas.Amsterdam
