import EvmComputer.Gas.Steps
import EvmComputer.Operands
import EthLib.Base.Proofs.Address
import Mathlib.Tactic.NormNum
import EvmComputer.Gas.Costs.Memory

/-!
# Costs of the calls and the creations

CALL, CALLCODE, DELEGATECALL, STATICCALL, CREATE and CREATE2 at Fusaka. `used` is the gas that the
message used, what it was given minus what it gave back, so a cost covers the whole call.

A call whose charge fails halts inside `keepReads` and gives `.next` with no gas left, which
`Means` leaves out; a creation whose address collides burns the gas of its message, which `Means`
reads as `used` from `stepWithCharges`. The growth of memory is `mem_eval` of `Memory.lean`.

A call reads `cold(delegate(address))` before the step, but EthLib reads whether the delegate is
cold after the address joined the accessed set: an account that delegates to itself pays a warm
access for its delegate. So the price of a cold delegate asks that the delegate is not the address
that the `address` operand names.
-/

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address toAddressMasked bind_ok_iff)
open EthLib.Execution.Evm

namespace Calls

open GasCosts

variable {fork : Fork} {Meter : Type}

theorem popWord_frame {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) :
    ∃ s, after = { evm with stack := s } ∧ evm.stack.val = x :: s.val := by
  obtain ⟨⟨_, s⟩, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨s, rfl, Stack.pop_eq_ok_iff.mp h1⟩

/-- The pops of a call change only the stack, which held the operands on top. -/
theorem popCallOperands_frame {kind : CallKind} {evm after : Evm fork Meter} {call : CallOperands}
    (h : popCallOperands kind evm = .ok (call, after)) :
    ∃ s w, after = { evm with stack := s } ∧ call.address = toAddressMasked w ∧
      (kind.sendsValue = false → call.value = 0) ∧
      evm.stack.val = call.gas :: w :: ((if kind.sendsValue then [call.value] else []) ++
        call.inputStart :: call.inputSize :: call.outputStart :: call.outputSize :: s.val) := by
  obtain ⟨⟨g, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨a, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨v, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨i, e4⟩, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨is, e5⟩, h5, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨o, e6⟩, h6, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨os, e7⟩, h7, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨s1, rfl, hs1⟩ := popWord_frame h1
  obtain ⟨s2, rfl, hs2⟩ := popWord_frame h2
  obtain ⟨s4, rfl, hs4⟩ := popWord_frame h4
  obtain ⟨s5, rfl, hs5⟩ := popWord_frame h5
  obtain ⟨s6, rfl, hs6⟩ := popWord_frame h6
  obtain ⟨s7, rfl, hs7⟩ := popWord_frame h7
  unfold popCallValue at h3
  cases hk : kind.sendsValue
  · simp only [hk, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    refine ⟨s7, a, rfl, rfl, fun _ => rfl, ?_⟩
    simp only [List.nil_append, ite_false, Bool.false_eq_true]
    simp_all
  · simp only [hk, ite_true] at h3
    obtain ⟨s3, rfl, hs3⟩ := popWord_frame h3
    refine ⟨s7, a, rfl, rfl, ?_, ?_⟩
    · intro h; cases h
    · simp_all

/-! ## The parts of a call at Fusaka -/

theorem map_ok_iff {ε α β : Type} {f : α → β} {x : Except ε α} {y : β} :
    f <$> x = .ok y ↔ ∃ a, x = .ok a ∧ f a = y := by
  cases x <;> simp [Functor.map, Except.map]

theorem not_glamsterdam : ¬ (Fork.fusaka ≥ .glamsterdam) := by decide

theorem pectra_le : Fork.fusaka ≥ .pectra := by decide

theorem checkGas_fusaka (evm : Evm .fusaka Nat) (n : Nat) : checkGas evm n = .ok () := by
  simp [checkGas, not_glamsterdam]; rfl

/-- An access to a delegate keeps the gas and the state's accounts, fails only with an error that
aborts, and costs the access to the delegate that the code of the address names, after the
address joined the accessed set. -/
theorem accessDelegation_fusaka {evm after : Evm .fusaka Nat} {a : Address} {known : Nat}
    {callee : Callee} (h : accessDelegation evm a known = .ok (callee, after)) :
    after.gas = evm.gas ∧ after.state.isAccountAlive = evm.state.isAccountAlive ∧
      ∃ code, evm.state.getAccountCode a = .ok code ∧
        callee.accessCost = match delegatedAddress code with
          | some d => accountAccessCost .fusaka (decide (d ∉ evm.substate.accessedAddresses))
          | none => 0 := by
  unfold accessDelegation bindDelegation at h
  obtain ⟨code, hcode, h⟩ := bind_ok_iff.mp h
  have hcode' : evm.state.getAccountCode a = .ok code := by
    cases hc : evm.state.getAccountCode a with
    | error e => simp [hc, Except.mapError] at hcode
    | ok c => simp [hc, Except.mapError] at hcode; rw [hcode]
  simp only [pectra_le, ite_true] at h
  cases hd : delegatedAddress code with
  | none =>
    simp only [hd] at h
    cases h
    exact ⟨rfl, rfl, code, hcode', by simp [hd]⟩
  | some d =>
    simp only [hd] at h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    refine ⟨rfl, rfl, code, hcode', ?_⟩
    simp only [hd, accessAddress]
    simp [show Fork.fusaka ≥ .berlin by decide]

/-- An access to a delegate at Fusaka fails only with an error that aborts. -/
theorem accessDelegation_error {evm : Evm .fusaka Nat} {a : Address} {known : Nat} {e : EvmError}
    (h : accessDelegation evm a known = .error e) : e.aborts = true := by
  unfold accessDelegation bindDelegation at h
  cases hc : evm.state.getAccountCode a with
  | error e' =>
    simp [hc, Except.mapError, bind, Except.bind] at h
    subst h; rfl
  | ok code =>
    simp only [hc, Except.mapError, bind, Except.bind, pectra_le, ite_true] at h
    cases hd : delegatedAddress code with
    | none => simp [hd, pure, Except.pure] at h
    | some d =>
      simp only [hd, checkGas_fusaka] at h
      cases hc2 : (recordAccountRead (accessAddress evm d).2 d).state.getAccountCode d with
      | error e' => simp [hc2] at h; subst h; rfl
      | ok c => simp [hc2, pure, Except.pure] at h

/-- The stipend of a call with value. -/
abbrev stipendOf (value : U256) : Nat := if value = 0 then 0 else GasCosts.CALL_STIPEND

/-- A call at Fusaka pays its extra price, the growth of memory and a grant in one charge, and its
callee gets the grant and the stipend. -/
theorem payCall_fusaka {kind : CallKind} {call : CallOperands} {mem extra subCall : Nat}
    {evm after : Evm .fusaka Nat} (h : payCall kind call mem extra 0 evm = .ok (subCall, after)) :
    ∃ grant, subCall = grant + stipendOf call.value ∧
      (after.gas : Int) = evm.gas - (grant + extra + mem) ∧
      after = { evm with gas := after.gas } := by
  rw [payCall_eq] at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  cases h
  refine ⟨(messageCallGas .fusaka call.value call.gas.toNat (GasMeter.gasLeft evm.gas) mem
    extra).cost - extra, ?_, ?_, ?_⟩
  · simp only [messageCallGas, messageCallGasUsing, stipendOf]
    omega
  · rw [chargeGas_nat h1]
    simp only [messageCallGas, messageCallGasUsing]
    omega
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h1
    cases h; rfl

theorem bind_error {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε}
    (h : x >>= f = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => left; simpa [bind, Except.bind] using h
  | ok a => right; exact ⟨a, rfl, h⟩

theorem chargeGas_error {evm : Evm fork Nat} {n : Nat} {e : EvmError}
    (h : chargeGas evm n = .error e) : e = .outOfGas := by
  unfold chargeGas at h
  rcases bind_error h with h | ⟨_, -, h⟩
  · simp only [GasMeter.charge] at h
    split at h <;> simp_all
  · cases h

theorem payCall_error {kind : CallKind} {call : CallOperands} {mem extra : Nat}
    {evm : Evm .fusaka Nat} {e : EvmError} (h : payCall kind call mem extra 0 evm = .error e) :
    e = .outOfGas := by
  rw [payCall_eq] at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  rcases bind_error h with h | ⟨_, -, h⟩
  · exact chargeGas_error h
  · cases h

theorem pushWord_error {evm : Evm fork Nat} {x : U256} {e : EvmError}
    (h : pushWord evm x = .error e) : e = .stackOverflow := by
  unfold pushWord at h
  rcases bind_error h with h | ⟨_, -, h⟩
  · unfold Stack.push at h
    split at h <;> simp_all
  · cases h

theorem skipCall_gas {evm after : Evm fork Nat} {gas reservoir : Nat}
    (h : skipCall evm gas reservoir = .ok after) : after.gas = evm.gas + gas := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  rfl

theorem skipCall_error {evm : Evm fork Nat} {gas reservoir : Nat} {e : EvmError}
    (h : skipCall evm gas reservoir = .error e) : e = .stackOverflow := by
  unfold skipCall at h
  rcases bind_error h with h | ⟨_, -, h⟩
  · exact pushWord_error h
  · cases h

theorem resumeCall_gas {caller child after : Evm fork Nat} {newAccount : Nat}
    {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    after.gas = caller.gas + child.gas := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  by_cases hc : child.error.isNone <;>
    simp [hc, advance, incorporateChild_eq, refillStateGas, GasMeter.refill, GasMeter.absorb]

/-- What a call that has paid at Fusaka does with the gas: a call that runs no message gets back
what it would have given, and a call that runs one gets back what its callee holds at the end. -/
def FinishGas (paid : Evm .fusaka Nat) (subCall : Nat) : StepResult .fusaka Nat → Prop
  | .next after => after.gas = paid.gas + subCall
  | .child _ message resume => message.gas = subCall ∧
      ∀ child after, resume child = .ok after → after.gas = paid.gas + child.gas

theorem finishCall_fusaka {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall expandBy : Nat} {paid : Evm .fusaka Nat} {r : StepResult .fusaka Nat}
    (h : finishCall kind call callee subCall 0 expandBy paid = .ok r) : FinishGas paid subCall r := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, h1, rfl⟩ := map_ok_iff.mp h
    have := skipCall_gas h1
    exact this
  · unfold genericCall at h
    split at h
    · obtain ⟨after, h1, rfl⟩ := map_ok_iff.mp h
      have := skipCall_gas h1
      exact this
    · cases h
      exact ⟨rfl, fun child after h => (resumeCall_gas h).trans rfl⟩

theorem finishCall_error {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall expandBy : Nat} {paid : Evm .fusaka Nat} {e : EvmError}
    (h : finishCall kind call callee subCall 0 expandBy paid = .error e) : e ≠ .revert := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h; nofun
  dsimp only at h
  split at h
  · cases h1 : skipCall (refillStateGas (callerFrame paid expandBy) 0) subCall
        (GasMeter.reservoir paid.gas) with
    | error e' => rw [h1] at h; cases h; rw [skipCall_error h1]; nofun
    | ok _ => simp [h1, Functor.map, Except.map] at h
  · unfold genericCall at h
    split at h
    · cases h1 : skipCall (refillStateGas (callerFrame paid expandBy) 0)
          (callMessage kind call callee subCall (GasMeter.reservoir paid.gas)
            (callerFrame paid expandBy)).gas
          (callMessage kind call callee subCall (GasMeter.reservoir paid.gas)
            (callerFrame paid expandBy)).reservoir with
      | error e' => rw [h1] at h; cases h; rw [skipCall_error h1]; nofun
      | ok _ => simp [h1, Functor.map, Except.map] at h
    · cases h

/-- What the step of a call takes from the frame `evm`, for a price `F` in EthLib's terms: a step
that goes on with no message, and does not halt, takes `F`, and one that runs a message takes `F`
and what the message used. -/
def CallTakes (evm : Evm .fusaka Nat) (F : Int) : StepResult .fusaka Nat → Prop
  | .next after => (after.error = none ∨ after.error = some .revert) →
      (after.gas : Int) = evm.gas - F
  | .child _ message resume => ∀ child after, child.gas ≤ message.gas → resume child = .ok after →
      (after.gas : Int) = evm.gas - (F + (message.gas - child.gas : Nat))

theorem callStep_takes {kind : CallKind} {evm : Evm .fusaka Nat} {r : StepResult .fusaka Nat}
    (h : callStep kind evm = .ok r) :
    ∃ call popped callee accessed, popCallOperands kind evm = .ok (call, popped) ∧
      let growth := extendMemory popped.memory.size
        [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
      let target := accessAddress popped call.address
      accessDelegation (recordAccountRead target.2 call.address) call.address
          (callBaseCost .fusaka target.1 + callValueCost .fusaka call.value + growth.cost) =
        .ok (callee, accessed) ∧
      CallTakes evm (callExtraGas .fusaka kind accessed.state call target.1 callee + growth.cost -
        stipendOf call.value) r := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨s, w, rfl, -, -, -⟩ := popCallOperands_frame h1
  rcases hacc : accessAddress { evm with stack := s } call.address with ⟨cold, e2⟩
  rw [hacc] at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  have hg2 : e2.gas = evm.gas := by
    have := congrArg (fun p => p.2.gas) hacc
    simp only [accessAddress] at this
    split at this <;> exact this.symm
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, hab, rfl⟩
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := bind_ok_iff.mp h
    refine ⟨call, _, callee, e3, h1, ?_⟩
    simp only [hacc]
    refine ⟨h3, ?_⟩
    obtain ⟨hg3, -, -⟩ := accessDelegation_fusaka h3
    rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := bind_ok_iff.mp h
      have h4' := h4
      simp only [show callNewAccountStateGas .fusaka kind e3.state call = 0 by
        simp [callNewAccountStateGas, not_glamsterdam]] at h4' h
      obtain ⟨grant, rfl, hg4, -⟩ := payCall_fusaka h4'
      have hf := finishCall_fusaka h
      rw [hg3] at hg4
      change e2.gas = evm.gas at hg2
      cases r with
      | next after =>
        intro _
        simp only [FinishGas] at hf
        rw [hf]; push_cast; rw [hg4, show (recordAccountRead e2 call.address).gas = e2.gas from rfl,
          hg2]; omega
      | child caller message resume =>
        intro child after hle hres
        obtain ⟨hm, hres'⟩ := hf
        rw [hres' child after hres]
        push_cast; rw [hg4, show (recordAccountRead e2 call.address).gas = e2.gas from rfl, hg2]
        rw [hm] at hle ⊢
        push_cast [hle]; omega
    · intro hne
      exfalso
      simp only [exceptionalHalt] at hne
      have : e = .revert := by rcases hne with hne | hne <;> simp_all
      subst this
      rcases bind_error he with he | ⟨_, -, he⟩
      · cases payCall_error he
      · exact finishCall_error he rfl
  · exfalso
    rcases bind_error he with he | ⟨_, -, he⟩
    · rw [accessDelegation_error he] at hab; cases hab
    · unfold keepReads at he
      split at he
      · split at he
        · cases he; simp_all
        · cases he
      · cases he

/-! ## The prices at Fusaka -/

theorem accountAccessCost_fusaka (c : Bool) :
    accountAccessCost .fusaka c = if c then 2600 else 100 := by
  cases c <;> rfl

theorem callBaseCost_fusaka (c : Bool) : callBaseCost .fusaka c = if c then 2600 else 100 := by
  cases c <;> rfl

theorem callValueCost_fusaka (v : U256) : callValueCost .fusaka v = if v = 0 then 0 else 9000 := by
  simp [callValueCost, not_glamsterdam, GasCosts.CALL_VALUE]

theorem callNewAccountCost_fusaka (st : EthLib.Execution.State.TransactionState) (a : Address)
    (v : U256) : callNewAccountCost .fusaka st a v =
      if v ≠ 0 ∧ st.isAccountAlive a = false then 25000 else 0 := by
  simp only [callNewAccountCost, not_glamsterdam, ite_false,
    show Fork.fusaka ≥ .spuriousDragon by decide, ite_true, GasCosts.NEW_ACCOUNT]
  by_cases hv : v = 0 <;> cases st.isAccountAlive a <;> simp [hv]

/-! ## Terms -/

theorem addressOf_toNat (w : U256) : addressOf w.toNat = toAddressMasked w := by
  simp [addressOf]

theorem addressOf_this (a : Address) : addressOf a.toNat = a := by
  have := EthLib.Base.toAddressMasked_toU256 a
  simpa [addressOf, Address.toU256] using this

theorem toNat_toAddressMasked (w : U256) : (toAddressMasked w).toNat = w.toNat % 2 ^ 160 := by
  rw [← EthLib.Base.Address.toNat_toU256, EthLib.Base.toNat_toU256_toAddressMasked]

/-! ## The formulas -/

/-- The `i`th operand. -/
abbrev opd (i : Nat) : Expr := .term (.operand i)

/-- The `address` operand of a call. -/
abbrev addressT : Term := .operand 1

/-- Which operands of a call are addresses: `address`, the second. -/
def callAddr : Nat → Bool := (· == 1)

/-- No operand of a creation is an address. -/
def noAddr : Nat → Bool := fun _ => false

theorem value_app {addr : Nat → Bool} {evm : Evm .fusaka Nat} {used : Nat} {f : Fn} {a : Term} :
    Term.value addr evm used (.app f a) = f.value evm (Term.value addr evm used a) 0 := rfl

theorem value_used {addr : Nat → Bool} {evm : Evm .fusaka Nat} {used : Nat} :
    Term.value addr evm used .used = used := rfl

theorem value_callAddr_ne {evm : Evm .fusaka Nat} {used i : Nat} (h : i ≠ 1) :
    Term.value callAddr evm used (.operand i) = (evm.stack.val.getD i 0).toNat := by
  simp [Term.value, callAddr, h]

/-- The ranges of memory of a call: the input, then the output. -/
def callRanges (kind : CallKind) : List (Expr × Expr) :=
  let i := if kind.sendsValue then 3 else 2
  [(opd i, opd (i + 1)), (opd (i + 2), opd (i + 3))]

/-- The cost of a call of kind `kind` at Fusaka. -/
def callExpr (kind : CallKind) : Expr :=
  let nz : Expr := .ne (opd 2) (.num 0)
  let base : Expr := .add (.num 100) (.ite (.num 2500) (.term (.app .cold addressT)))
  let base : Expr := if kind.sendsValue then .add base (.ite (.num 9000) nz) else base
  let base : Expr := if kind = .call then
    .add base (.ite (.num 25000) (.and nz (.term (.app .dead addressT)))) else base
  let delegated : Expr := .term (.app .delegated addressT)
  let base : Expr := .add (.add base (.ite (.num 100) delegated))
    (.ite (.num 2500) (.and (.and delegated (.term (.app .cold (.app .delegate addressT))))
      (.ne (.term (.app .delegate addressT)) (.term addressT))))
  let total : Expr := .add (.add base (.mem (callRanges kind))) (.term .used)
  if kind.sendsValue then .sub total (.ite (.num 2300) nz) else total

theorem eval_add {env : Env} {a b : Expr} : (Expr.add a b).eval env = a.eval env + b.eval env := by
  simp [Expr.eval]

theorem eval_sub {env : Env} {a b : Expr} : (Expr.sub a b).eval env = a.eval env - b.eval env := by
  simp [Expr.eval]

theorem eval_num {env : Env} {n : Nat} : (Expr.num n).eval env = n := by
  simp [Expr.eval]

theorem eval_used {env : Env} : (Expr.term .used).eval env = env .used := by
  simp [Expr.eval]

theorem callExpr_eval {kind : CallKind} {evm : Evm .fusaka Nat} {call : CallOperands} {s : Stack}
    {w : U256} {used : Nat} {growth : Int}
    (hstack : evm.stack.val = call.gas :: w :: ((if kind.sendsValue then [call.value] else []) ++
        call.inputStart :: call.inputSize :: call.outputStart :: call.outputSize :: s.val))
    (haddr : call.address = toAddressMasked w) (hval : kind.sendsValue = false → call.value = 0)
    (hmem : (Expr.mem (callRanges kind)).eval (envOf callAddr evm used) = growth)
    {callee : Callee} {code : ByteArray}
    (hcode : evm.state.getAccountCode call.address = .ok code)
    (hcallee : callee.accessCost = match delegatedAddress code with
      | some d => accountAccessCost .fusaka
          (decide (d ∉ evm.substate.accessedAddresses.insert call.address))
      | none => 0)
    {st : EthLib.Execution.State.TransactionState}
    (halive : st.isAccountAlive = evm.state.isAccountAlive) :
    (callExpr kind).eval (envOf callAddr evm used) =
      (callExtraGas .fusaka kind st call (decide (call.address ∉ evm.substate.accessedAddresses))
        callee + growth - stipendOf call.value : Int) + used := by
  have hcodeAt : codeAt evm call.address = code := by simp [codeAt, hcode]
  have hw : (evm.stack.val.getD 1 0) = w := by rw [hstack]; rfl
  have hv1 : Term.value callAddr evm used addressT = call.address.toNat := by
    simp only [Term.value, callAddr, hw, haddr, toNat_toAddressMasked]; simp
  have hv2' := value_callAddr_ne (evm := evm) (used := used) (i := 2) (by decide)
  -- the delegation part
  have hdel : (Expr.add (Expr.ite (.num 100) (.term (.app .delegated addressT)))
      (.ite (.num 2500) (.and (.and (.term (.app .delegated addressT))
        (.term (.app .cold (.app .delegate addressT))))
        (.ne (.term (.app .delegate addressT)) (.term addressT))))).eval (envOf callAddr evm used) =
      callee.accessCost := by
    simp only [Expr.eval, envOf, value_app, hv1, Fn.value, addressOf_this, hcodeAt, hcallee]
    cases hd : delegatedAddress code with
    | none =>
      have : isValidDelegation code = false := by
        unfold delegatedAddress at hd; split at hd <;> simp_all
      simp [this, bit, ofBool]
    | some d =>
      have : isValidDelegation code = true := by
        unfold delegatedAddress at hd; split at hd <;> simp_all
      simp only [this, bit, ite_true, Option.map_some, Option.getD_some, addressOf_this,
        accountAccessCost_fusaka]
      have hne : ((d.toNat : Int) ≠ (call.address.toNat : Int)) ↔ d ≠ call.address := by
        rw [Ne, Ne, Int.natCast_inj, EthLib.Base.Address.toNat_inj]
      have hins : d ∈ evm.substate.accessedAddresses.insert call.address ↔
          (call.address = d ∨ d ∈ evm.substate.accessedAddresses) := by
        rw [Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases h1 : d ∈ evm.substate.accessedAddresses <;> by_cases h2 : d = call.address
      · simp only [hins, h1, h2, or_true, not_true_eq_false, decide_false, ofBool]
        norm_num
      · simp only [hins, h1, or_true, not_true_eq_false, decide_false, ofBool]
        norm_num
      · subst h2; simp only [hins, h1, true_or, not_true_eq_false, decide_false, ofBool]
        norm_num
      · have h2' : ¬ call.address = d := fun h => h2 h.symm
        have h3 : (d.toNat : Int) ≠ (call.address.toNat : Int) := hne.mpr h2
        simp only [hins, h1, h2', false_or, not_false_eq_true, decide_true, ofBool, h3]
        norm_num [h2]
  have hcold : (Expr.ite (.num 2500) (.term (.app .cold addressT))).eval (envOf callAddr evm used) + 100 =
      callBaseCost .fusaka (decide (call.address ∉ evm.substate.accessedAddresses)) := by
    simp only [Expr.eval, envOf, value_app, hv1, Fn.value, addressOf_this,
      callBaseCost_fusaka, bit]
    by_cases h : call.address ∈ evm.substate.accessedAddresses <;> simp [h]
  have hv2 : kind.sendsValue = true → (evm.stack.val.getD 2 0) = call.value := by
    intro hk; rw [hstack, hk]; rfl
  have hval' : (Expr.ite (.num 9000) (.ne (opd 2) (.num 0))).eval (envOf callAddr evm used) =
      if kind.sendsValue then (callValueCost .fusaka call.value : Int) else 9000 *
        (if (evm.stack.val.getD 2 0).toNat ≠ 0 then 1 else 0) := by
    cases hk : kind.sendsValue
    · simp [Expr.eval, envOf, hv2', ofBool]
    · simp only [Expr.eval, envOf, hv2', hv2 hk, callValueCost_fusaka, ofBool]
      by_cases h : call.value = 0
      · simp [h]
      · have : call.value.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
        have h0 : call.value ≠ 0#256 := h
        simp [h0, this]
  have hstip : kind.sendsValue = true →
      (Expr.ite (.num 2300) (.ne (opd 2) (.num 0))).eval (envOf callAddr evm used) =
        (stipendOf call.value : Int) := by
    intro hk
    simp only [Expr.eval, envOf, hv2', hv2 hk, stipendOf, ofBool]
    by_cases h : call.value = 0
    · simp [h]
    · have : call.value.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
      have h0 : call.value ≠ 0#256 := h
      simp [h0, this, GasCosts.CALL_STIPEND]
  have hnew : kind = .call →
      (Expr.ite (.num 25000) (.and (.ne (opd 2) (.num 0)) (.term (.app .dead addressT)))).eval
        (envOf callAddr evm used) = (callNewAccountCost .fusaka st call.address call.value : Int) := by
    intro hk
    subst hk
    simp only [Expr.eval, envOf, value_app, hv1, hv2', Fn.value, hv2 rfl, addressOf_this,
      callNewAccountCost_fusaka, halive, ofBool, bit]
    by_cases h : call.value = 0
    · simp [h]
    · have : call.value.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
      have h0 : call.value ≠ 0#256 := h
      cases evm.state.isAccountAlive call.address <;> simp [h0, this]
  cases kind
  · simp only [callExpr, CallKind.sendsValue, ite_true, eval_add, eval_sub, eval_used, hmem]
    simp only [CallKind.sendsValue, ite_true] at hval'
    rw [hstip rfl, hval', hnew rfl]
    rw [eval_add] at hdel
    simp only [callExtraGas, callNewAccountExecutionGas, ite_true, envOf, value_used,
      eval_num] at hdel hcold ⊢
    push_cast
    omega
  · simp only [callExpr, CallKind.sendsValue, ite_true, eval_add, eval_sub, eval_used, hmem,
      reduceCtorEq, ite_false]
    simp only [CallKind.sendsValue, ite_true] at hval'
    rw [hstip rfl, hval']
    rw [eval_add] at hdel
    simp only [callExtraGas, callNewAccountExecutionGas, reduceCtorEq, ite_false, envOf,
      value_used, eval_num] at hdel hcold ⊢
    push_cast
    omega
  all_goals
    simp only [callExpr, CallKind.sendsValue, Bool.false_eq_true, ite_false, eval_add, eval_used,
      hmem, reduceCtorEq]
    have hv0 := hval rfl
    rw [eval_add] at hdel
    simp only [callExtraGas, callNewAccountExecutionGas, reduceCtorEq, ite_false, envOf,
      value_used, eval_num, hv0, callValueCost_fusaka, stipendOf, ite_true] at hdel hcold ⊢
    push_cast
    omega

/-! ## Steps of the calls and the creations -/

theorem none_orElse {α : Type} {b : Option α} : (none <|> b) = b := rfl

theorem some_orElse {α : Type} {a : α} {b : Option α} : (some a <|> b) = some a := rfl

/-- The kind of call of an opcode. -/
def callKind : Op → Option CallKind
  | .call => some .call
  | .callcode => some .callcode
  | .delegatecall => some .delegatecall
  | .staticcall => some .staticcall
  | _ => none

theorem step_call {evm : Evm .fusaka Nat} {op : Op} {kind : CallKind}
    (hpc : evm.pc < evm.code.size) (hop : Op.ofByte .fusaka evm.code[evm.pc] = some op)
    (hk : callKind op = some kind) :
    step .fusaka evm = callStep kind evm ∧ burned (stepWithCharges .fusaka evm).2 = 0 := by
  cases op <;> simp only [callKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
  refine ⟨?_, ?_⟩ <;>
  simp only [step, stepWith, stepWithCharges, hpc, dite_true, hop]
  all_goals first
    | rfl
    | (simp only [show instruction (Meter := Nat) Fork.fusaka Op.call = none from rfl,
        show instruction (Meter := Nat) Fork.fusaka Op.callcode = none from rfl,
        show instruction (Meter := Nat) Fork.fusaka Op.delegatecall = none from rfl,
        show instruction (Meter := Nat) Fork.fusaka Op.staticcall = none from rfl,
        stepWithCharges.message, callInstructionWithCharges, callInstructionFor,
        show (Fork.homestead ≤ .fusaka) by decide, show (Fork.byzantium ≤ .fusaka) by decide,
        ite_true, Option.map_some, some_orElse]
       split
       · rename_i c _; cases c <;> rfl
       · rfl)

theorem accessAddress_fusaka {Meter : Type} (evm : Evm .fusaka Meter) (a : Address) :
    accessAddress evm a = (decide (a ∉ evm.substate.accessedAddresses),
      { evm with substate := { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert a } }) := by
  simp [accessAddress, show Fork.fusaka ≥ .berlin by decide]

/-- The step of a call at Fusaka takes the value of its formula, less what its message used. -/
theorem callStep_formula {kind : CallKind} {evm : Evm .fusaka Nat} {r : StepResult .fusaka Nat}
    (h : callStep kind evm = .ok r) (aligned : evm.memory.size % 32 = 0) :
    ∃ F : Int, CallTakes evm F r ∧ ∀ used, (callExpr kind).eval (envOf callAddr evm used) = F + used := by
  obtain ⟨call, popped, callee, accessed, hpop, hacc, htakes⟩ := callStep_takes h
  refine ⟨_, htakes, fun used => ?_⟩
  obtain ⟨s, w, rfl, haddr, hval, hstack⟩ := popCallOperands_frame hpop
  obtain ⟨-, halive, code, hcode, hcallee⟩ := accessDelegation_fusaka hacc
  simp only [accessAddress_fusaka] at hcode hcallee halive ⊢
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf callAddr evm used) = r'.1.toNat ∧
      r.2.eval (envOf callAddr evm used) = r'.2.toNat) (callRanges kind)
      [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)] := by
    cases kind <;>
      simp [callRanges, CallKind.sendsValue, Expr.eval, envOf, Term.value, callAddr, hstack]
  have hmem := mem_eval (envOf callAddr evm used) hF aligned
  rw [callExpr_eval hstack haddr hval hmem hcode hcallee halive]
  rfl

/-! ## Creations -/

-- A copy of the private lemmas of EthLib's `Proofs/Evm/Call/Charges.lean`, which this checkout
-- does not build: the creation step is its step with charges, less the charges.

theorem map_keepReads {α β : Type} (f : α → β) (evm : Evm fork Nat)
    (halted : Evm fork Nat → α) (rest : Except EvmError α) :
    f <$> keepReads evm halted rest = keepReads evm (f ∘ halted) (f <$> rest) := by
  cases rest with
  | ok result => rfl
  | error e =>
    cases h : e.aborts <;> simp [keepReads, h, Functor.map, Except.map]

theorem map_launchCreateUsing {α β : Type} (f : α → β)
    (finish : StepResult fork Nat → Option (Address × Nat) → α) (evm : Evm fork Nat)
    (value : U256) (initCode : ByteArray) (salt : Option U256) :
    f <$> launchCreateUsing finish evm value initCode salt =
      launchCreateUsing (fun result collided => f (finish result collided))
        evm value initCode salt := by
  unfold launchCreateUsing
  dsimp only
  split
  · simp only [← comp_map, Function.comp_def]
  · rw [map_bind]
    apply bind_congr
    intro address
    rw [map_keepReads]
    congr 1
    simp only [map_bind, apply_ite]
    rfl

theorem map_createStepUsing {α β : Type} (f : α → β)
    (finish : StepResult fork Nat → Option (Address × Nat) → α) (create2 : Bool)
    (evm : Evm fork Nat) :
    f <$> createStepUsing finish create2 evm =
      createStepUsing (fun result collided => f (finish result collided)) create2 evm := by
  unfold createStepUsing
  dsimp only
  split
  · rfl
  rw [map_bind]; apply bind_congr; rintro ⟨value, evm⟩
  rw [map_bind]; apply bind_congr; rintro ⟨start, evm⟩
  rw [map_bind]; apply bind_congr; rintro ⟨size, evm⟩
  rw [map_bind]; apply bind_congr; rintro ⟨salt, evm⟩
  rw [map_bind]; apply bind_congr; intro evm
  unfold genericCreateUsing
  split
  · rfl
  · split
    · rfl
    · exact map_launchCreateUsing f finish evm value _ salt

theorem createStep_eq_fst (create2 : Bool) (evm : Evm fork Nat) :
    createStep create2 evm = Prod.fst <$> createStepWithCharges create2 evm := by
  unfold createStepWithCharges createStep
  rw [map_createStepUsing]

theorem accessAddress_gas {Meter : Type} (evm : Evm fork Meter) (a : Address) :
    (accessAddress evm a).2.gas = evm.gas := by
  unfold accessAddress; split <;> rfl

theorem recordAccountRead_gas {Meter : Type} (evm : Evm fork Meter) (a : Address) :
    (recordAccountRead evm a).gas = evm.gas := rfl

theorem createNewAccountStateGas_fusaka (st : EthLib.Execution.State.TransactionState)
    (a : Address) : createNewAccountStateGas .fusaka st a = 0 := by
  simp [createNewAccountStateGas, not_glamsterdam]

theorem mapError_state_ne {α : Type} {x : Except EthLib.Execution.State.StateError α} :
    x.mapError EvmError.state ≠ .error .revert := by
  cases x <;> simp [Except.mapError]

/-- The gas that a creation burned in a collision, or 0. -/
def collided : Option (Address × Nat) → Nat
  | some (_, gas) => gas
  | none => 0

/-- What the step of a creation takes from the frame `evm`, for a price `F`: a step that goes on
with no message, and does not halt, takes `F` and the gas that a collision burned, and one that
runs a message takes `F` and what the message used. -/
def CreateTakes (evm : Evm .fusaka Nat) (F : Int) :
    StepResult .fusaka Nat × Option (Address × Nat) → Prop
  | (.next after, c) => (after.error = none ∨ after.error = some .revert) →
      (after.gas : Int) = evm.gas - (F + collided c)
  | (.child _ message resume, _) => ∀ child after, child.gas ≤ message.gas →
      resume child = .ok after → (after.gas : Int) = evm.gas - (F + (message.gas - child.gas : Nat))

theorem resumeCreate_gas {caller child after : Evm fork Nat} {newAccount : Nat} {address : Address}
    (h : resumeCreate fork caller newAccount address child = .ok after) :
    after.gas = caller.gas + child.gas := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  by_cases hc : child.error.isNone <;>
    simp [hc, advance, incorporateChild_eq, refillStateGas, GasMeter.refill, GasMeter.absorb]

theorem chargeGasAndMemory_gas {evm after : Evm fork Nat} {cost : Nat} {ranges}
    (h : chargeGasAndMemory evm cost ranges = .ok after) :
    (after.gas : Int) = evm.gas - (cost + (extendMemory evm.memory.size ranges).cost : Nat) := by
  obtain ⟨e, h1, h⟩ := bind_ok_iff.mp h
  have := chargeGas_nat h1
  cases h
  exact this

theorem chargeStateGas_nat {evm after : Evm fork Nat} {n : Nat}
    (h : chargeStateGas evm n = .ok after) : (after.gas : Int) = evm.gas - n := by
  obtain ⟨g, h1, h⟩ := bind_ok_iff.mp h
  cases h
  simp only [GasMeter.chargeState] at h1
  split at h1
  · cases h1
  · cases h1; simp only; omega

theorem chargeStateGas_error {evm : Evm fork Nat} {n : Nat} {e : EvmError}
    (h : chargeStateGas evm n = .error e) : e = .outOfGas := by
  unfold chargeStateGas at h
  rcases bind_error h with h | ⟨_, -, h⟩
  · simp only [GasMeter.chargeState] at h
    split at h <;> simp_all
  · cases h

/-- The step of a creation at Fusaka takes its price, which reads the size of the init code and
the growth of memory, and the gas of its message. -/
theorem createStep_takes {create2 : Bool} {evm : Evm .fusaka Nat}
    {x : StepResult .fusaka Nat × Option (Address × Nat)}
    (h : createStepWithCharges create2 evm = .ok x) :
    ∃ (value start size : U256) (s : List U256), evm.stack.val = value :: start :: size :: s ∧
      CreateTakes evm (createBaseCost .fusaka +
        (if create2 then OPCODE_KECCAK256_PER_WORD * wordCount size.toNat else 0) +
        initCodeCost size.toNat + (extendMemory evm.memory.size [(start, size)]).cost : Nat) x := by
  unfold createStepWithCharges createStepUsing at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨⟨value, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨start, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨salt, e4⟩, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  obtain ⟨s1, rfl, hs1⟩ := popWord_frame h1
  obtain ⟨s2, rfl, hs2⟩ := popWord_frame h2
  obtain ⟨s3, rfl, hs3⟩ := popWord_frame h3
  have he4 : e4.gas = evm.gas ∧ e4.memory = evm.memory := by
    unfold popSalt at h4
    split at h4
    · obtain ⟨⟨_, e⟩, h4, h⟩ := bind_ok_iff.mp h4
      cases h
      obtain ⟨_, rfl, -⟩ := popWord_frame h4
      exact ⟨rfl, rfl⟩
    · cases h4; exact ⟨rfl, rfl⟩
  refine ⟨value, start, size, s3.val, by rw [hs1, hs2, hs3], ?_⟩
  have hg5 := chargeGasAndMemory_gas h5
  rw [he4.1, he4.2] at hg5
  simp only [show Fork.fusaka ≥ .shapella by decide, ite_true] at hg5
  unfold genericCreateUsing at h
  split at h
  · cases h
  split at h
  · cases h
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, h6, rfl⟩ := map_ok_iff.mp h
    intro _
    rw [skipCall_gas h6]
    simp only [collided]
    have : (recordAccountRead { e5 with returnData := .empty } e5.message.currentTarget).gas =
      e5.gas := rfl
    rw [this]
    push_cast at hg5 ⊢
    omega
  obtain ⟨address, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
  · obtain ⟨e6, h6, h⟩ := bind_ok_iff.mp h
    obtain ⟨e7, h7, h⟩ := bind_ok_iff.mp h
    obtain ⟨st, -, h⟩ := bind_ok_iff.mp h
    have hg6 := chargeStateGas_nat h6
    have hg7 := chargeGas_nat h7
    split at h
    · cases h
      intro child after hle hres
      rw [resumeCreate_gas hres]
      simp only [GasMeter.drain, GasMeter.gasLeft] at hle ⊢
      push_cast [hle]
      simp only [recordAccountRead_gas, accessAddress_gas, createNewAccountStateGas_fusaka,
        GasMeter.gasLeft] at hg6 hg7 hle ⊢
      push_cast [hle] at hg5 hg6 hg7 ⊢
      omega
    · obtain ⟨e8, h8, h⟩ := bind_ok_iff.mp h
      cases h
      intro _
      have hg8 := pushWord_gas h8
      simp only [recordAccountRead_gas, accessAddress_gas, createNewAccountStateGas_fusaka,
        GasMeter.gasLeft, collided] at hg6 hg7 hg8 ⊢
      rw [show (advance e8).gas = e8.gas from rfl, hg8]
      simp only [refillStateGas, GasMeter.refill]
      push_cast at hg5 hg6 hg7 ⊢
      omega
  · intro hne
    exfalso
    simp only [exceptionalHalt] at hne
    have : e = .revert := by
      rcases hne with hne | hne
      · cases hne
      · exact Option.some.inj hne
    subst this
    rcases bind_error he with he | ⟨_, -, he⟩
    · cases chargeStateGas_error he
    rcases bind_error he with he | ⟨_, -, he⟩
    · cases chargeGas_error he
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact mapError_state_ne he
    split at he
    · cases he
    rcases bind_error he with he | ⟨_, -, he⟩
    · cases pushWord_error he
    · cases he

/-- The cost of CREATE, or of CREATE2 when `create2` holds, at Fusaka. -/
def createExpr (create2 : Bool) : Expr :=
  let words : Expr := .divCeil (opd 2) (.num 32)
  let base : Expr := .add (.num 32000) (.mul (.num 2) words)
  let base : Expr := if create2 then .add base (.mul (.num 6) words) else base
  .add (.add base (.mem [(opd 1, opd 2)])) (.term .used)

theorem wordCount_eq (x : Nat) : wordCount x = (x + 31) / 32 := by
  unfold wordCount WORD_BYTES; rw [ceil32_eq]; omega

theorem createExpr_eval {create2 : Bool} {evm : Evm .fusaka Nat} {value start size : U256}
    {s : List U256} (hstack : evm.stack.val = value :: start :: size :: s)
    (aligned : evm.memory.size % 32 = 0) (used : Nat) :
    (createExpr create2).eval (envOf noAddr evm used) =
      ((createBaseCost .fusaka +
        (if create2 then OPCODE_KECCAK256_PER_WORD * wordCount size.toNat else 0) +
        initCodeCost size.toNat + (extendMemory evm.memory.size [(start, size)]).cost : Nat) : Int)
        + used := by
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf noAddr evm used) = r'.1.toNat ∧
      r.2.eval (envOf noAddr evm used) = r'.2.toNat) [(opd 1, opd 2)] [(start, size)] := by
    simp [Expr.eval, envOf, Term.value, noAddr, hstack]
  have hmem : (Expr.mem [(opd 1, opd 2)]).eval (envOf noAddr evm used) =
      (extendMemory evm.memory.size [(start, size)]).cost := mem_eval (envOf noAddr evm used) hF aligned
  have hwords : (Expr.divCeil (opd 2) (.num 32)).eval (envOf noAddr evm used) =
      (((size.toNat + 31) / 32 : Nat) : Int) := by
    simp only [Expr.eval, envOf, Term.value, noAddr, Bool.false_eq_true, ite_false, hstack]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    omega
  have hmul {k : Nat} {e : Expr} : (Expr.mul (.num k) e).eval (envOf noAddr evm used) =
      k * e.eval (envOf noAddr evm used) := by simp [Expr.eval]
  have hb : createBaseCost .fusaka = 32000 := rfl
  cases create2 <;>
    simp only [createExpr, Bool.false_eq_true, ite_true, ite_false, eval_add, eval_used, eval_num,
      hmem, hmul, hwords, hb, initCodeCost, wordCount_eq, CODE_INIT_PER_WORD,
      OPCODE_KECCAK256_PER_WORD] <;>
    simp only [envOf, value_used] <;>
    push_cast <;> omega

/-- Whether an opcode is CREATE2, for the two creations. -/
def createKind : Op → Option Bool
  | .create => some false
  | .create2 => some true
  | _ => none

theorem step_create {evm : Evm .fusaka Nat} {op : Op} {create2 : Bool}
    (hpc : evm.pc < evm.code.size) (hop : Op.ofByte .fusaka evm.code[evm.pc] = some op)
    (hk : createKind op = some create2) :
    step .fusaka evm = createStep create2 evm ∧
      ∀ r c, createStepWithCharges create2 evm = .ok (r, c) →
        burned (stepWithCharges .fusaka evm).2 = collided c := by
  cases op <;> simp only [createKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
  refine ⟨?_, ?_⟩ <;>
  simp only [step, stepWith, stepWithCharges, hpc, dite_true, hop]
  all_goals first
    | rfl
    | (simp only [show instruction (Meter := Nat) Fork.fusaka Op.create = none from rfl,
        show instruction (Meter := Nat) Fork.fusaka Op.create2 = none from rfl,
        stepWithCharges.message, callInstructionWithCharges, callInstructionFor,
        createInstructionWithCharges, show (Fork.constantinople ≤ .fusaka) by decide,
        ite_true, Option.map_some, Option.map_none, none_orElse]
       intro r c hc
       simp only [hc]
       cases c <;> rfl)

theorem burned_collision (c : Option (Address × Nat)) :
    burned (c.map fun x => StepCharge.collision x.1 x.2) = collided c := by
  cases c <;> rfl

theorem addressOperand_call {op : Op} {kind : CallKind} (hk : callKind op = some kind) :
    addressOperand op = callAddr := by
  cases op <;> simp only [callKind, reduceCtorEq] at hk <;> rfl

theorem addressOperand_create {op : Op} {c : Bool} (hk : createKind op = some c) :
    addressOperand op = noAddr := by
  cases op <;> simp only [createKind, reduceCtorEq] at hk <;> rfl

theorem callExpr_means {op : Op} {kind : CallKind} (hk : callKind op = some kind) :
    Means .fusaka op (callExpr kind) := by
  unfold Means
  rw [addressOperand_call hk]
  refine ⟨?_, ?_, ?_⟩
  · cases op <;> simp only [callKind, reduceCtorEq] at hk <;> decide
  · intro evm after hpc hop aligned hstep hne
    beta_reduce
    obtain ⟨hs, hb⟩ := step_call hpc hop hk
    rw [hs] at hstep
    obtain ⟨F, ht, hF⟩ := callStep_formula hstep aligned
    rw [hb, hF 0]
    have := ht hne
    push_cast
    omega
  · intro evm caller message resume hpc hop aligned hstep child after hle hres
    beta_reduce
    obtain ⟨hs, -⟩ := step_call hpc hop hk
    rw [hs] at hstep
    obtain ⟨F, ht, hF⟩ := callStep_formula hstep aligned
    rw [hF]
    exact ht child after hle hres

theorem createExpr_means {op : Op} {create2 : Bool} (hk : createKind op = some create2) :
    Means .fusaka op (createExpr create2) := by
  unfold Means
  rw [addressOperand_create hk]
  refine ⟨?_, ?_, ?_⟩
  · cases op <;> simp only [createKind, reduceCtorEq] at hk <;> decide
  · intro evm after hpc hop aligned hstep hne
    beta_reduce
    obtain ⟨hs, hb⟩ := step_create hpc hop hk
    rw [hs, createStep_eq_fst] at hstep
    obtain ⟨⟨r, c⟩, hc, hr⟩ := map_ok_iff.mp hstep
    simp only at hr
    subst hr
    obtain ⟨value, start, size, s, hstack, ht⟩ := createStep_takes hc
    rw [hb _ _ hc, createExpr_eval hstack aligned]
    exact ht hne
  · intro evm caller message resume hpc hop aligned hstep child after hle hres
    beta_reduce
    obtain ⟨hs, -⟩ := step_create hpc hop hk
    rw [hs, createStep_eq_fst] at hstep
    obtain ⟨⟨r, c⟩, hc, hr⟩ := map_ok_iff.mp hstep
    simp only at hr
    subst hr
    obtain ⟨value, start, size, s, hstack, ht⟩ := createStep_takes hc
    rw [createExpr_eval hstack aligned]
    exact ht child after hle hres

end Calls

open Calls in
/-- The gas cost of a call or a creation at Fusaka, or none for another opcode. -/
def callCost : Op → Option Expr
  | .call => some (callExpr .call)
  | .callcode => some (callExpr .callcode)
  | .delegatecall => some (callExpr .delegatecall)
  | .staticcall => some (callExpr .staticcall)
  | .create => some (createExpr false)
  | .create2 => some (createExpr true)
  | _ => none

theorem callCost_means {op : Op} {e : Expr} (h : callCost op = some e) :
    Means gasFork op e := by
  cases op <;> simp only [callCost, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals first
    | exact Calls.callExpr_means rfl
    | exact Calls.createExpr_means rfl

theorem callCost_wellFormed {op : Op} {e : Expr} (h : callCost op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  cases op <;> simp only [callCost, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [Calls.callExpr, Calls.createExpr, Calls.callRanges, CallKind.sendsValue,
      Expr.WellFormed, Expr.RangesWellFormed, Term.WellFormed, inputs]

end EvmComputer.Gas
