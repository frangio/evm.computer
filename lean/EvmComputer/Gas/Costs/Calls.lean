module

public import EvmComputer.Gas.Steps
public import EvmComputer.Operands
import EthLib.Base.Proofs.Address
public import EvmComputer.Gas.Costs.Memory

/-!
# Costs of the calls and the creations

CALL, CALLCODE, DELEGATECALL, STATICCALL, CREATE and CREATE2 at each fork before Glamsterdam. `used`
is the gas that the message used, what it was given minus what it gave back, so a cost covers the
whole call.

A call whose charge fails halts inside `keepReads` and gives `.next` with no gas left, which
`Means` leaves out; a creation whose address collides burns the gas of its message, which `Means`
reads as `used` from `stepWithCharges`. The growth of memory is `mem_eval` of `Memory.lean`.

A call reads `cold(delegate(address))` before the step, but EthLib reads whether the delegate is
cold after the address joined the accessed set: an account that delegates to itself pays a warm
access for its delegate. So the price of a cold delegate asks that the delegate is not the address
that the `address` operand names.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address toAddressMasked bind_ok_iff)
open EthLib.Execution.Evm

variable {fork : Fork}

namespace Calls

open GasCosts

variable {Meter : Type}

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
    rw [hs1, hs2, hs4, hs5, hs6, hs7]
  · simp only [hk, ite_true] at h3
    obtain ⟨s3, rfl, hs3⟩ := popWord_frame h3
    refine ⟨s7, a, rfl, rfl, ?_, ?_⟩
    · intro h; cases h
    · simp only [ite_true, List.cons_append, List.nil_append]
      rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]

/-! ## The parts of a call -/

theorem map_ok_iff {ε α β : Type} {f : α → β} {x : Except ε α} {y : β} :
    f <$> x = .ok y ↔ ∃ a, x = .ok a ∧ f a = y := by
  cases x <;> simp [Functor.map, Except.map]

/-- What the access to the delegate that `code` names costs, from Pectra. -/
def delegateCost (evm : Evm fork Meter) (code : ByteArray) : Nat :=
  if .pectra ≤ fork then
    match delegatedAddress code with
    | some d => accountAccessCost fork (coldAccount evm d)
    | none => 0
  else 0

theorem checkGas_eq [Early fork] (evm : Evm fork Nat) (n : Nat) : checkGas evm n = .ok () := by
  simp [checkGas, not_glamsterdam]; rfl

/-- An access to a delegate keeps the gas and the state's accounts, fails only with an error that
aborts, and costs the access to the delegate that the code of the address names, after the
address joined the accessed set. -/
theorem accessDelegation_ok [GasMeter Meter] {evm after : Evm fork Meter} {a : Address} {known : Nat}
    {callee : Callee} (h : accessDelegation evm a known = .ok (callee, after)) :
    after.gas = evm.gas ∧ (after.state.isAccountAlive = evm.state.isAccountAlive ∧
        after.state.accountExists = evm.state.accountExists) ∧
      ∃ code, evm.state.getAccountCode a = .ok code ∧
        callee.accessCost = delegateCost evm code := by
  unfold accessDelegation bindDelegation at h
  obtain ⟨code, hcode, h⟩ := bind_ok_iff.mp h
  have hcode' : evm.state.getAccountCode a = .ok code := by
    cases hc : evm.state.getAccountCode a with
    | error e => simp [hc, Except.mapError] at hcode
    | ok c => simp [hc, Except.mapError] at hcode; rw [hcode]
  by_cases hp : .pectra ≤ fork
  case neg =>
    simp only [hp, ite_false] at h
    cases h
    exact ⟨rfl, ⟨rfl, rfl⟩, code, hcode', by simp [delegateCost, hp]⟩
  simp only [hp, ite_true] at h
  cases hd : delegatedAddress code with
  | none =>
    simp only [hd] at h
    cases h
    exact ⟨rfl, ⟨rfl, rfl⟩, code, hcode', by simp [delegateCost, hd]⟩
  | some d =>
    simp only [hd] at h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    rw [accessAddress_eq] at h
    cases h
    exact ⟨rfl, ⟨rfl, rfl⟩, code, hcode', by simp [delegateCost, hp, hd]⟩

/-- An access to a delegate fails only with an error that aborts. -/
theorem accessDelegation_error [Early fork] {evm : Evm fork Nat} {a : Address} {known : Nat} {e : EvmError}
    (h : accessDelegation evm a known = .error e) : e.aborts = true := by
  unfold accessDelegation bindDelegation at h
  cases hc : evm.state.getAccountCode a with
  | error e' =>
    simp [hc, Except.mapError, bind, Except.bind] at h
    subst h; rfl
  | ok code =>
    simp only [hc, Except.mapError, bind, Except.bind] at h
    by_cases hp : .pectra ≤ fork
    case neg => simp [hp, pure, Except.pure] at h
    simp only [hp, ite_true] at h
    cases hd : delegatedAddress code with
    | none => simp [hd, pure, Except.pure] at h
    | some d =>
      simp only [hd, checkGas_eq] at h
      cases hc2 : (recordAccountRead (accessAddress evm d).2 d).state.getAccountCode d with
      | error e' => simp [hc2] at h; subst h; rfl
      | ok c => simp [hc2, pure, Except.pure] at h

/-- The stipend of a call with value. -/
abbrev stipendOf (value : U256) : Nat := if value = 0 then 0 else GasCosts.CALL_STIPEND

/-- A call pays its extra price, the growth of memory and a grant in one charge, and its
callee gets the grant and the stipend. -/
theorem payCall_grants [Early fork] {kind : CallKind} {call : CallOperands} {mem extra subCall : Nat}
    {evm after : Evm fork Nat} (h : payCall kind call mem extra 0 evm = .ok (subCall, after)) :
    ∃ grant, subCall = grant + stipendOf call.value ∧
      (after.gas : Int) = evm.gas - (grant + extra + mem) ∧
      after = { evm with gas := after.gas } := by
  rw [payCall_eq] at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  cases h
  refine ⟨(messageCallGas fork call.value call.gas.toNat (GasMeter.gasLeft evm.gas) mem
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

theorem payCall_error [Early fork] {kind : CallKind} {call : CallOperands} {mem extra : Nat}
    {evm : Evm fork Nat} {e : EvmError} (h : payCall kind call mem extra 0 evm = .error e) :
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

/-- What a call that has paid does with the gas: a call that runs no message gets back
what it would have given, and a call that runs one gets back what its callee holds at the end. -/
def FinishGas (paid : Evm fork Nat) (subCall : Nat) : StepResult fork Nat → Prop
  | .next after => after.gas = paid.gas + subCall
  | .child _ message resume => message.gas = subCall ∧
      ∀ child after, resume child = .ok after → after.gas = paid.gas + child.gas

theorem finishCall_gas {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall expandBy : Nat} {paid : Evm fork Nat} {r : StepResult fork Nat}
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
    {subCall expandBy : Nat} {paid : Evm fork Nat} {e : EvmError}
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
def CallTakes (evm : Evm fork Nat) (F : Int) : StepResult fork Nat → Prop
  | .next after => (after.error = none ∨ after.error = some .revert) →
      (after.gas : Int) = evm.gas - F
  | .child _ message resume => ∀ child after, child.gas ≤ message.gas → resume child = .ok after →
      (after.gas : Int) = evm.gas - (F + (message.gas - child.gas : Nat))

theorem callNewAccountStateGas_eq [Early fork] (kind : CallKind)
    (st : EthLib.Execution.State.TransactionState) (call : CallOperands) :
    callNewAccountStateGas fork kind st call = 0 := by
  simp [callNewAccountStateGas, not_glamsterdam]

theorem callStep_takes [Early fork] {kind : CallKind} {evm : Evm fork Nat} {r : StepResult fork Nat}
    (h : callStep kind evm = .ok r) :
    ∃ call popped callee accessed, popCallOperands kind evm = .ok (call, popped) ∧
      let growth := extendMemory popped.memory.size
        [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
      let target := accessAddress popped call.address
      accessDelegation (recordAccountRead target.2 call.address) call.address
          (callBaseCost fork target.1 + callValueCost fork call.value + growth.cost) =
        .ok (callee, accessed) ∧
      CallTakes evm (callExtraGas fork kind accessed.state call target.1 callee + growth.cost -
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
    obtain ⟨hg3, -, -⟩ := accessDelegation_ok h3
    rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := bind_ok_iff.mp h
      have h4' := h4
      simp only [callNewAccountStateGas_eq] at h4' h
      obtain ⟨grant, rfl, hg4, -⟩ := payCall_grants h4'
      have hf := finishCall_gas h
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
      simp only [callNewAccountStateGas_eq] at he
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

/-! ## The prices -/

theorem accountAccessCost_eq [Early fork] (c : Bool) :
    accountAccessCost fork c = if c then 2600 else 100 := by
  cases c <;> simp [accountAccessCost, not_glamsterdam, GasCosts.WARM_ACCESS]

theorem callValueCost_eq [Early fork] (v : U256) : callValueCost fork v = if v = 0 then 0 else 9000 := by
  simp [callValueCost, not_glamsterdam, GasCosts.CALL_VALUE]

theorem callNewAccountCost_eq [Early fork] (st : EthLib.Execution.State.TransactionState)
    (a : Address) (v : U256) : callNewAccountCost fork st a v =
      if (if .spuriousDragon ≤ fork then v ≠ 0 ∧ st.isAccountAlive a = false
        else st.accountExists a = false) then 25000 else 0 := by
  simp only [callNewAccountCost, not_glamsterdam, ite_false, GasCosts.NEW_ACCOUNT, ge_iff_le]
  by_cases hs : .spuriousDragon ≤ fork
  · by_cases hv : v = 0 <;> cases st.isAccountAlive a <;> simp [hv, hs]
  · cases st.accountExists a <;> simp [hs]

/-! ## Terms -/

theorem addressOf_toNat (w : U256) : addressOf w.toNat = toAddressMasked w := by
  simp [addressOf]

theorem addressOf_this (a : Address) : addressOf a.toNat = a := by
  have := EthLib.Base.toAddressMasked_toU256 a
  simpa [addressOf, Address.toU256] using this

theorem toNat_toAddressMasked (w : U256) : (toAddressMasked w).toNat = w.toNat % 2 ^ 160 := by
  rw [← EthLib.Base.Address.toNat_toU256, EthLib.Base.toNat_toU256_toAddressMasked]

/-! ## The formulas -/

theorem value_app {addr : Nat → Bool} {evm : Evm fork Nat} {used : Nat} {f : Fn} {a : Term} :
    Term.value addr evm used (.app f a) = f.value evm (Term.value addr evm used a) 0 := rfl

theorem value_used {addr : Nat → Bool} {evm : Evm fork Nat} {used : Nat} :
    Term.value addr evm used .used = used := rfl

theorem value_callAddr_ne [GasMeter Meter] {evm : Evm fork Meter} {used i : Nat} (h : i ≠ 1) :
    Term.value callAddr evm used (.operand i) = (evm.stack.val.getD i 0).toNat := by
  simp [Term.value, callAddr, h]

theorem eval_add {env : Env} {a b : Expr} : (Expr.add a b).eval env = a.eval env + b.eval env := rfl

theorem eval_sub {env : Env} {a b : Expr} : (Expr.sub a b).eval env = a.eval env - b.eval env := rfl

theorem eval_num {env : Env} {n : Nat} : (Expr.num n).eval env = n := rfl

theorem eval_used {env : Env} : (Expr.term .used).eval env = env .used := rfl

private theorem eval_term {env : Env} {t : Term} : (Expr.term t).eval env = env t := rfl
private theorem eval_mul {env : Env} {a b : Expr} : (Expr.mul a b).eval env = a.eval env * b.eval env := rfl
private theorem eval_divCeil {env : Env} {a b : Expr} :
    (Expr.divCeil a b).eval env = -(-a.eval env / b.eval env) := rfl
private theorem eval_ite {env : Env} {a c : Expr} :
    (Expr.ite a c).eval env = if c.eval env ≠ 0 then a.eval env else 0 := rfl
private theorem eval_ne {env : Env} {a b : Expr} :
    (Expr.ne a b).eval env = ofBool (a.eval env ≠ b.eval env) := rfl
private theorem eval_lt {env : Env} {a b : Expr} :
    (Expr.lt a b).eval env = ofBool (a.eval env < b.eval env) := rfl
private theorem eval_and {env : Env} {a b : Expr} :
    (Expr.and a b).eval env = ofBool (a.eval env ≠ 0 ∧ b.eval env ≠ 0) := rfl
private theorem eval_or {env : Env} {a b : Expr} :
    (Expr.or a b).eval env = ofBool (a.eval env ≠ 0 ∨ b.eval env ≠ 0) := rfl
private theorem eval_not {env : Env} {a : Expr} :
    (Expr.not a).eval env = ofBool (a.eval env = 0) := rfl
private theorem val_operand {addr : Nat → Bool} {evm : Evm fork Nat} {u i : Nat} :
    Term.value addr evm u (.operand i) =
      if addr i then (evm.stack.val.getD i 0).toNat % 2 ^ 160 else (evm.stack.val.getD i 0).toNat := rfl
private theorem val_static [GasMeter Meter] {addr : Nat → Bool} {evm : Evm fork Meter} {u : Nat} :
    Term.value addr evm u .static = bit evm.message.isStatic := rfl

private theorem ofBool_ne_zero (p : Prop) [Decidable p] : (ofBool (decide p) ≠ 0) = p := by
  by_cases h : p <;> simp [h, ofBool]

private theorem bit_ne_zero (b : Bool) : ((bit b : Int) ≠ 0) = (b = true) := by
  cases b <;> decide

theorem callExpr_eval [Early fork] {kind : CallKind} {evm : Evm fork Nat} {call : CallOperands} {s : Stack}
    {w : U256} {used : Nat} {growth : Int}
    (hstack : evm.stack.val = call.gas :: w :: ((if kind.sendsValue then [call.value] else []) ++
        call.inputStart :: call.inputSize :: call.outputStart :: call.outputSize :: s.val))
    (haddr : call.address = toAddressMasked w) (hval : kind.sendsValue = false → call.value = 0)
    (hmem : (Expr.mem (callRanges kind)).eval (envOf callAddr evm used) = growth)
    {callee : Callee} {code : ByteArray}
    (hcode : evm.state.getAccountCode call.address = .ok code)
    (hcallee : callee.accessCost =
      delegateCost { evm with substate := accessedAccount evm call.address } code)
    {st : EthLib.Execution.State.TransactionState}
    (halive : st.isAccountAlive = evm.state.isAccountAlive ∧
      st.accountExists = evm.state.accountExists) :
    (callExpr fork kind).eval (envOf callAddr evm used) =
      (callExtraGas fork kind st call (coldAccount evm call.address)
        callee + growth - stipendOf call.value : Int) + used := by
  have hcodeAt : codeAt evm call.address = code := by simp [codeAt, hcode]
  have hw : (evm.stack.val.getD 1 0) = w := by rw [hstack]; rfl
  have hv1 : Term.value callAddr evm used addressT = call.address.toNat := by
    simp only [val_operand, callAddr, hw, haddr, toNat_toAddressMasked]; simp
  have hv2' := value_callAddr_ne (evm := evm) (used := used) (i := 2) (by decide)
  -- The access to a delegate, which only a fork from Pectra prices.
  have hdel : .pectra ≤ fork → (Expr.add (Expr.ite (.num 100) (.term (.app .delegated addressT)))
      (.ite (.num 2500) (.and (.and (.term (.app .delegated addressT))
        (.term (.app .cold (.app .delegate addressT))))
        (.ne (.term (.app .delegate addressT)) (.term addressT))))).eval (envOf callAddr evm used) =
      callee.accessCost := by
    intro hp
    have hb : .berlin ≤ fork := from_earlier hp
    simp only [eval_add, eval_ite, eval_num, eval_term, eval_and, eval_ne, ofBool_ne_zero, envOf,
      value_app, hv1, Fn.value, addressOf_this, hcodeAt, hcallee, delegateCost, hp, ite_true]
    cases hd : delegatedAddress code with
    | none =>
      have : isValidDelegation code = false := by
        unfold delegatedAddress at hd; split at hd <;> simp_all
      simp [this, bit]
    | some d =>
      have : isValidDelegation code = true := by
        unfold delegatedAddress at hd; split at hd <;> simp_all
      simp only [this, bit_ne_zero, ite_true, Option.map_some, Option.getD_some,
        addressOf_this, accountAccessCost_eq, accessedAccount, coldAccount, hb, true_and]
      have hne : ((d.toNat : Int) ≠ (call.address.toNat : Int)) ↔ d ≠ call.address := by
        rw [Ne, Ne, Int.natCast_inj, EthLib.Base.Address.toNat_inj]
      have hins : d ∈ evm.substate.accessedAddresses.insert call.address ↔
          (call.address = d ∨ d ∈ evm.substate.accessedAddresses) := by
        rw [Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases h1 : d ∈ evm.substate.accessedAddresses <;> by_cases h2 : d = call.address
      · subst h2; simp [hins, h1]
      · simp [hins, h1]
      · subst h2; simp [hins, h1]
      · have h2' : call.address ≠ d := Ne.symm h2
        simp [hins, h1, h2', hne.mpr h2]
  have hnodel : ¬.pectra ≤ fork → callee.accessCost = 0 := fun hp => by
    simp [hcallee, delegateCost, hp]
  have hbase : (if .berlin ≤ fork then
        Expr.add (.num 100) (.ite (.num 2500) (.term (.app .cold addressT)))
      else .num (callBaseCost fork false)).eval (envOf callAddr evm used) =
      callBaseCost fork (coldAccount evm call.address) := by
    by_cases hb : .berlin ≤ fork
    · simp only [hb, ite_true, eval_add, eval_num, eval_ite, eval_term, envOf, value_app, hv1,
        Fn.value, addressOf_this, callBaseCost, ge_iff_le, accountAccessCost_eq, bit_ne_zero,
        coldAccount, true_and]
      by_cases h : call.address ∈ evm.substate.accessedAddresses <;> simp [h]
    · simp only [hb, ite_false, eval_num, coldAccount, false_and, decide_false]
  have hv2 : kind.sendsValue = true → (evm.stack.val.getD 2 0) = call.value := by
    intro hk; rw [hstack, hk]; rfl
  have hval' : (Expr.ite (.num 9000) (.ne (opd 2) (.num 0))).eval (envOf callAddr evm used) =
      if kind.sendsValue then (callValueCost fork call.value : Int) else 9000 *
        (if (evm.stack.val.getD 2 0).toNat ≠ 0 then 1 else 0) := by
    cases hk : kind.sendsValue
    · simp only [eval_ite, eval_num, eval_ne, eval_term, ofBool_ne_zero, envOf, hv2',
        Int.ofNat_zero, Int.natCast_eq_zero, ne_eq, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [eval_ite, eval_num, eval_ne, eval_term, ofBool_ne_zero, envOf, hv2', hv2 hk,
        callValueCost_eq, Int.ofNat_zero, ↓reduceIte]
      by_cases h : call.value = 0
      · simp [h]
      · have : call.value.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
        have h0 : call.value ≠ 0#256 := h
        simp [h0]; omega
  have hstip : kind.sendsValue = true →
      (Expr.ite (.num 2300) (.ne (opd 2) (.num 0))).eval (envOf callAddr evm used) =
        (stipendOf call.value : Int) := by
    intro hk
    simp only [eval_ite, eval_num, eval_ne, eval_term, ofBool_ne_zero, envOf, hv2', hv2 hk,
      stipendOf, Int.ofNat_zero]
    by_cases h : call.value = 0
    · simp [h]
    · have : call.value.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
      have h0 : call.value ≠ 0#256 := h
      simp [h0, this, GasCosts.CALL_STIPEND]
  have hnew : kind = .call →
      (Expr.ite (.num 25000) (if .spuriousDragon ≤ fork then
        .and (.ne (opd 2) (.num 0)) (.term (.app .dead addressT))
        else .not (.term (.app .present addressT)))).eval
        (envOf callAddr evm used) = (callNewAccountCost fork st call.address call.value : Int) := by
    intro hk
    subst hk
    rw [callNewAccountCost_eq, halive.1, halive.2]
    by_cases hs : .spuriousDragon ≤ fork
    · simp only [hs, ite_true, eval_ite, eval_num, eval_and, eval_ne, eval_term, ofBool_ne_zero,
        envOf, value_app, hv1, hv2', Fn.value, hv2 rfl, addressOf_this, bit_ne_zero, Int.ofNat_zero]
      by_cases h : call.value = 0
      · simp [h]
      · have : call.value.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
        have h0 : call.value ≠ 0#256 := h
        cases evm.state.isAccountAlive call.address <;> simp [h0, this]
    · simp only [hs, ite_false, eval_ite, eval_num, eval_not, eval_term, ofBool_ne_zero, envOf,
        value_app, hv1, Fn.value, addressOf_this, bit]
      cases evm.state.accountExists call.address <;> simp
  -- Past the delegate, the price is the access, the value and the new account.
  have hsum : (callPrice fork kind).eval (envOf callAddr evm used) =
      (callExtraGas fork kind st call (coldAccount evm call.address) callee + growth : Int) := by
    have hd : ∀ b : Expr, (if .pectra ≤ fork then
        Expr.add (.add b (.ite (.num 100) (.term (.app .delegated addressT))))
          (.ite (.num 2500) (.and (.and (.term (.app .delegated addressT))
            (.term (.app .cold (.app .delegate addressT))))
            (.ne (.term (.app .delegate addressT)) (.term addressT)))) else b).eval
          (envOf callAddr evm used) = b.eval (envOf callAddr evm used) + callee.accessCost := by
      intro b
      by_cases hp : .pectra ≤ fork
      · have := hdel hp
        rw [eval_add] at this
        simp only [hp, ite_true, eval_add]; omega
      · simp only [hp, ite_false, hnodel hp]; omega
    simp only [callPrice]
    rw [eval_add, hd, hmem]
    cases kind
    · simp only [CallKind.sendsValue, ite_true] at hval' ⊢
      rw [eval_add, eval_add, hbase, hval', hnew rfl]
      simp only [callExtraGas, callNewAccountExecutionGas, ite_true]
      push_cast; omega
    · simp only [CallKind.sendsValue, ite_true, reduceCtorEq, ite_false] at hval' ⊢
      rw [eval_add, hbase, hval']
      simp only [callExtraGas, callNewAccountExecutionGas, reduceCtorEq, ite_false]
      push_cast; omega
    all_goals
      simp only [CallKind.sendsValue, Bool.false_eq_true, reduceCtorEq, ite_false]
      rw [hbase]
      simp only [callExtraGas, callNewAccountExecutionGas, reduceCtorEq, ite_false, hval rfl,
        callValueCost_eq, ite_true]
      push_cast; omega
  have hu : (envOf callAddr evm used) .used = used := rfl
  unfold callExpr
  cases hk : kind.sendsValue
  · simp only [Bool.false_eq_true, ite_false, eval_add, eval_used, hsum, hval hk, stipendOf,
      ite_true, hu]
    omega
  · simp only [ite_true, eval_sub, eval_add, eval_used, hsum, hstip hk, hu]
    omega

/-! ## Steps of the calls and the creations -/

theorem none_orElse {α : Type} {b : Option α} : (none <|> b) = b := rfl

theorem some_orElse {α : Type} {a : α} {b : Option α} : (some a <|> b) = some a := rfl

theorem instruction_call [GasMeter Meter] {op : Op} {kind : CallKind} (hk : callKind op = some kind) :
    instruction (Meter := Meter) fork op = none := by
  cases op <;> simp only [callKind, reduceCtorEq] at hk <;> rfl

theorem step_call [GasMeter Meter] {evm : Evm fork Meter} {op : Op} {kind : CallKind} (since : op.since ≤ fork)
    (hpc : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op)
    (hk : callKind op = some kind) :
    step fork evm = callStep kind evm ∧ burned (stepWithCharges fork evm).2 = 0 := by
  have hnone := instruction_call (Meter := Meter) (fork := fork) hk
  have hrun : ∀ {α : Type} (run : CallKind → α), callInstructionFor run fork op = some (run kind) := by
    intro α run
    cases op <;> simp only [callKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
      first | rfl | (simp only [Op.since] at since; simp only [callInstructionFor, since, ite_true])
  refine ⟨?_, ?_⟩
  · simp only [step, stepWith, hpc, dite_true, hop, hnone, messageInstruction, callInstruction, hrun,
      some_orElse]
  · simp only [stepWithCharges, stepWith, hpc, dite_true, hop, hnone, stepWithCharges.message,
      callInstructionWithCharges, hrun, Option.map_some, some_orElse]
    split
    · rename_i c _; cases c <;> rfl
    · rfl

/-- The step of a call takes the value of its formula, less what its message used. -/
theorem callStep_formula [Early fork] {kind : CallKind} {evm : Evm fork Nat} {r : StepResult fork Nat}
    (h : callStep kind evm = .ok r) (aligned : evm.memory.size % 32 = 0) :
    ∃ F : Int, CallTakes evm F r ∧ ∀ used, (callExpr fork kind).eval (envOf callAddr evm used) = F + used := by
  obtain ⟨call, popped, callee, accessed, hpop, hacc, htakes⟩ := callStep_takes h
  refine ⟨_, htakes, fun used => ?_⟩
  obtain ⟨s, w, rfl, haddr, hval, hstack⟩ := popCallOperands_frame hpop
  obtain ⟨-, halive, code, hcode, hcallee⟩ := accessDelegation_ok hacc
  simp only [accessAddress_eq] at hcode hcallee halive ⊢
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf callAddr evm used) = r'.1.toNat ∧
      r.2.eval (envOf callAddr evm used) = r'.2.toNat) (callRanges kind)
      [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)] := by
    cases kind <;>
      simp [callRanges, CallKind.sendsValue, eval_term, envOf, val_operand, callAddr, hstack]
  have hmem := mem_eval (envOf callAddr evm used) hF aligned
  rw [callExpr_eval hstack haddr hval hmem hcode hcallee halive]
  rfl

/-! ## Creations -/

-- A copy of the private lemmas of EthLib's `Proofs/Evm/Call/Charges.lean`, which this checkout
-- does not build: the creation step is its step with charges, less the charges.

theorem map_keepReads [GasMeter Meter] {α β : Type} (f : α → β) (evm : Evm fork Meter)
    (halted : Evm fork Meter → α) (rest : Except EvmError α) :
    f <$> keepReads evm halted rest = keepReads evm (f ∘ halted) (f <$> rest) := by
  cases rest with
  | ok result => rfl
  | error e =>
    cases h : e.aborts <;> simp [keepReads, h, Functor.map, Except.map]

theorem map_launchCreateUsing [GasMeter Meter] {α β : Type} (f : α → β)
    (finish : StepResult fork Meter → Option (Address × Nat) → α) (evm : Evm fork Meter)
    (value : U256) (initCode : ByteArray) (salt : CreateScheme) :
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

/-- The kind of a creation: CREATE2 when `create2` holds, and CREATE otherwise. -/
abbrev kindOf : (create2 : Bool) → CreateKind
  | true => .create2
  | false => .create

theorem hashCost_eq (create2 : Bool) (size : Nat) : (kindOf create2).hashCost size =
    if create2 then OPCODE_KECCAK256_PER_WORD * wordCount size else 0 := by
  cases create2 <;> rfl

theorem map_createStepUsing [GasMeter Meter] {α β : Type} (f : α → β)
    (finish : StepResult fork Meter → Option (Address × Nat) → α) (create2 : Bool)
    (evm : Evm fork Meter) :
    f <$> createStepUsing finish (kindOf create2) evm =
      createStepUsing (fun result collided => f (finish result collided)) (kindOf create2) evm := by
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

theorem createStep_eq_fst [GasMeter Meter] (create2 : Bool) (evm : Evm fork Meter) :
    createStep (kindOf create2) evm = Prod.fst <$> createStepWithCharges (kindOf create2) evm := by
  unfold createStepWithCharges createStep
  rw [map_createStepUsing]

theorem accessAddress_gas {Meter : Type} (evm : Evm fork Meter) (a : Address) :
    (accessAddress evm a).2.gas = evm.gas := by
  unfold accessAddress; split <;> rfl

theorem recordAccountRead_gas {Meter : Type} (evm : Evm fork Meter) (a : Address) :
    (recordAccountRead evm a).gas = evm.gas := rfl

theorem createNewAccountStateGas_eq [Early fork] (st : EthLib.Execution.State.TransactionState)
    (a : Address) : createNewAccountStateGas fork st a = 0 := by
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
def CreateTakes (evm : Evm fork Nat) (F : Int) :
    StepResult fork Nat × Option (Address × Nat) → Prop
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

/-- The step of a creation takes its price, which reads the size of the init code and
the growth of memory, and the gas of its message. -/
theorem createStep_takes [Early fork] {create2 : Bool} {evm : Evm fork Nat}
    {x : StepResult fork Nat × Option (Address × Nat)}
    (h : createStepWithCharges (kindOf create2) evm = .ok x) :
    ∃ (value start size : U256) (s : List U256), evm.stack.val = value :: start :: size :: s ∧
      CreateTakes evm (createBaseCost fork +
        (if create2 then OPCODE_KECCAK256_PER_WORD * wordCount size.toNat else 0) +
        (if .shapella ≤ fork then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost : Nat) x := by
  unfold createStepWithCharges createStepUsing at h
  simp only [not_glamsterdam, false_and, ite_false, hashCost_eq] at h
  obtain ⟨⟨value, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨start, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨salt, e4⟩, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  obtain ⟨s1, rfl, hs1⟩ := popWord_frame h1
  obtain ⟨s2, rfl, hs2⟩ := popWord_frame h2
  obtain ⟨s3, rfl, hs3⟩ := popWord_frame h3
  have he4 : e4.gas = evm.gas ∧ e4.memory = evm.memory := by
    cases create2
    · cases h4; exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, e⟩, h4, h⟩ := bind_ok_iff.mp h4
      cases h
      obtain ⟨_, rfl, -⟩ := popWord_frame h4
      exact ⟨rfl, rfl⟩
  refine ⟨value, start, size, s3.val, by rw [hs1, hs2, hs3], ?_⟩
  have hg5 := chargeGasAndMemory_gas h5
  rw [he4.1, he4.2] at hg5
  simp only [ge_iff_le] at hg5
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
      simp only [recordAccountRead_gas, accessAddress_gas, createNewAccountStateGas_eq,
        GasMeter.gasLeft] at hg6 hg7 hle ⊢
      push_cast [hle] at hg5 hg6 hg7 ⊢
      omega
    · obtain ⟨e8, h8, h⟩ := bind_ok_iff.mp h
      cases h
      intro _
      have hg8 := pushWord_gas h8
      simp only [recordAccountRead_gas, accessAddress_gas, createNewAccountStateGas_eq,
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

theorem wordCount_eq (x : Nat) : wordCount x = (x + 31) / 32 := by
  unfold wordCount Nat.ceilDiv WORD_BYTES; omega

theorem createExpr_eval [Early fork] {create2 : Bool} {evm : Evm fork Nat} {value start size : U256}
    {s : List U256} (hstack : evm.stack.val = value :: start :: size :: s)
    (aligned : evm.memory.size % 32 = 0) (used : Nat) :
    (createExpr fork create2).eval (envOf noAddr evm used) =
      ((createBaseCost fork +
        (if create2 then OPCODE_KECCAK256_PER_WORD * wordCount size.toNat else 0) +
        (if .shapella ≤ fork then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost : Nat) : Int)
        + used := by
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf noAddr evm used) = r'.1.toNat ∧
      r.2.eval (envOf noAddr evm used) = r'.2.toNat) [(opd 1, opd 2)] [(start, size)] := by
    simp [eval_term, envOf, val_operand, noAddr, hstack]
  have hmem : (Expr.mem [(opd 1, opd 2)]).eval (envOf noAddr evm used) =
      (extendMemory evm.memory.size [(start, size)]).cost := mem_eval (envOf noAddr evm used) hF aligned
  have hwords : (Expr.divCeil (opd 2) (.num 32)).eval (envOf noAddr evm used) =
      (((size.toNat + 31) / 32 : Nat) : Int) := by
    simp only [eval_divCeil, eval_term, eval_num, envOf, val_operand, noAddr, Bool.false_eq_true,
      ite_false, hstack, List.getD_cons_succ, List.getD_cons_zero]
    omega
  have hmul {k : Nat} {e : Expr} : (Expr.mul (.num k) e).eval (envOf noAddr evm used) =
      k * e.eval (envOf noAddr evm used) := rfl
  have hb : createBaseCost fork = 32000 := by
    simp [createBaseCost, not_glamsterdam, OPCODE_CREATE_BASE]
  by_cases hs : .shapella ≤ fork <;> cases create2 <;>
    simp only [createExpr, createNeed, hs, Bool.false_eq_true, ite_true, ite_false, eval_add, eval_used, eval_num,
      hmem, hmul, hwords, hb, initCodeCost, wordCount_eq, CODE_INIT_PER_WORD,
      OPCODE_KECCAK256_PER_WORD] <;>
    simp only [envOf, value_used] <;>
    omega

theorem instruction_create [GasMeter Meter] {op : Op} {create2 : Bool} (hk : createKind op = some create2) :
    instruction (Meter := Meter) fork op = none := by
  cases op <;> simp only [createKind, reduceCtorEq] at hk <;> rfl

theorem step_create [GasMeter Meter] {evm : Evm fork Meter} {op : Op} {create2 : Bool} (since : op.since ≤ fork)
    (hpc : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op)
    (hk : createKind op = some create2) :
    step fork evm = createStep (kindOf create2) evm ∧
      ∀ r c, createStepWithCharges (kindOf create2) evm = .ok (r, c) →
        burned (stepWithCharges fork evm).2 = collided c := by
  have hnone := instruction_create (Meter := Meter) (fork := fork) hk
  have hcall : ∀ {α : Type} (run : CallKind → α), callInstructionFor run fork op = none := by
    intro α run
    cases op <;> simp only [createKind, reduceCtorEq] at hk <;> rfl
  have hrun : createInstruction (Meter := Meter) fork op = some (createStep (kindOf create2)) ∧
      createInstructionWithCharges (Meter := Meter) fork op =
        some (createStepWithCharges (kindOf create2)) := by
    cases op <;> simp only [createKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
      first
      | exact ⟨rfl, rfl⟩
      | (simp only [Op.since] at since
         simp only [createInstruction, createInstructionWithCharges, since, ite_true, and_self])
  refine ⟨?_, ?_⟩
  · simp only [step, stepWith, hpc, dite_true, hop, hnone, messageInstruction, callInstruction, hcall,
      hrun.1, none_orElse]
  · intro r c hc
    simp only [stepWithCharges, stepWith, hpc, dite_true, hop, hnone, stepWithCharges.message,
      callInstructionWithCharges, hcall, hrun.2, Option.map_some, Option.map_none, none_orElse, hc]
    cases c <;> rfl

theorem burned_collision (c : Option (Address × Nat)) :
    burned (c.map fun x => StepCharge.collision x.1 x.2) = collided c := by
  cases c <;> rfl

theorem addressOperand_call {op : Op} {kind : CallKind} (hk : callKind op = some kind) :
    addressOperand op = callAddr := by
  cases op <;> simp only [callKind, reduceCtorEq] at hk <;> rfl

theorem addressOperand_create {op : Op} {c : Bool} (hk : createKind op = some c) :
    addressOperand op = noAddr := by
  cases op <;> simp only [createKind, reduceCtorEq] at hk <;> rfl

theorem callExpr_means [Early fork] {op : Op} {kind : CallKind} (since : op.since ≤ fork)
    (hk : callKind op = some kind) :
    Means fork op (callExpr fork kind) := by
  unfold Means
  rw [addressOperand_call hk]
  refine ⟨since, ?_, ?_⟩
  · intro evm after hpc hop aligned hstep hne
    dsimp only
    obtain ⟨hs, hb⟩ := step_call since hpc hop hk
    rw [hs] at hstep
    obtain ⟨F, ht, hF⟩ := callStep_formula hstep aligned
    rw [hb, hF 0]
    have := ht hne
    simp only [heldOf, GasMeter.gasHeld]
    omega
  · intro evm caller message resume hpc hop aligned hstep child after hle hres
    dsimp only
    obtain ⟨hs, -⟩ := step_call since hpc hop hk
    rw [hs] at hstep
    obtain ⟨F, ht, hF⟩ := callStep_formula hstep aligned
    rw [hF]
    exact ht child after hle hres

theorem createExpr_means [Early fork] {op : Op} {create2 : Bool} (since : op.since ≤ fork)
    (hk : createKind op = some create2) :
    Means fork op (createExpr fork create2) := by
  unfold Means
  rw [addressOperand_create hk]
  refine ⟨since, ?_, ?_⟩
  · intro evm after hpc hop aligned hstep hne
    dsimp only
    obtain ⟨hs, hb⟩ := step_create since hpc hop hk
    rw [hs, createStep_eq_fst] at hstep
    obtain ⟨⟨r, c⟩, hc, hr⟩ := map_ok_iff.mp hstep
    simp only at hr
    subst hr
    obtain ⟨value, start, size, s, hstack, ht⟩ := createStep_takes hc
    rw [hb _ _ hc, createExpr_eval hstack aligned]
    exact ht hne
  · intro evm caller message resume hpc hop aligned hstep child after hle hres
    dsimp only
    obtain ⟨hs, -⟩ := step_create since hpc hop hk
    rw [hs, createStep_eq_fst] at hstep
    obtain ⟨⟨r, c⟩, hc, hr⟩ := map_ok_iff.mp hstep
    simp only at hr
    subst hr
    obtain ⟨value, start, size, s, hstack, ht⟩ := createStep_takes hc
    rw [createExpr_eval hstack aligned]
    exact ht child after hle hres

/-! ## Error conditions -/

theorem exists_cons {α : Type} {l : List α} (h : 0 < l.length) : ∃ x r, l = x :: r := by
  cases l with
  | nil => simp at h
  | cons x r => exact ⟨x, r, rfl⟩

theorem popWord_ok {evm : Evm fork Meter} (h : 0 < evm.stack.val.length) :
    ∃ x after, popWord evm = .ok (x, after) := by
  obtain ⟨x, r, hxr⟩ := exists_cons h
  have hle : r.length ≤ STACK_LIMIT := by
    have := evm.stack.property; rw [hxr] at this; simp at this; omega
  have hp : evm.stack.pop = .ok (x, ⟨r, hle⟩) := Stack.pop_eq_ok_iff.mpr hxr
  exact ⟨x, _, by simp only [popWord, hp, bind, Except.bind, pure, Except.pure]; rfl⟩

theorem popWord_len {evm after : Evm fork Meter} {x : U256} (h : popWord evm = .ok (x, after)) :
    after.stack.val.length + 1 = evm.stack.val.length := by
  rw [popWord_stack h]; simp

theorem popCallOperands_ok {kind : CallKind} {evm : Evm fork Meter}
    (h : (if kind.sendsValue then 7 else 6) ≤ evm.stack.val.length) :
    ∃ call after, popCallOperands kind evm = .ok (call, after) := by
  obtain ⟨_, e1, h1⟩ := popWord_ok (evm := evm) (by split at h <;> omega)
  have l1 := popWord_len h1
  obtain ⟨_, e2, h2⟩ := popWord_ok (evm := e1) (by split at h <;> omega)
  have l2 := popWord_len h2
  cases hk : kind.sendsValue
  · simp only [hk, Bool.false_eq_true, ite_false] at h
    obtain ⟨_, e3, h3⟩ := popWord_ok (evm := e2) (by omega)
    have l3 := popWord_len h3
    obtain ⟨_, e4, h4⟩ := popWord_ok (evm := e3) (by omega)
    have l4 := popWord_len h4
    obtain ⟨_, e5, h5⟩ := popWord_ok (evm := e4) (by omega)
    have l5 := popWord_len h5
    obtain ⟨_, e6, h6⟩ := popWord_ok (evm := e5) (by omega)
    exact ⟨_, _, by simp only [popCallOperands, popCallValue, hk, h1, h2, h3, h4, h5, h6, bind,
      Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]; rfl⟩
  · simp only [hk, ite_true] at h
    obtain ⟨_, e3, h3⟩ := popWord_ok (evm := e2) (by omega)
    have l3 := popWord_len h3
    obtain ⟨_, e4, h4⟩ := popWord_ok (evm := e3) (by omega)
    have l4 := popWord_len h4
    obtain ⟨_, e5, h5⟩ := popWord_ok (evm := e4) (by omega)
    have l5 := popWord_len h5
    obtain ⟨_, e6, h6⟩ := popWord_ok (evm := e5) (by omega)
    have l6 := popWord_len h6
    obtain ⟨_, e7, h7⟩ := popWord_ok (evm := e6) (by omega)
    exact ⟨_, _, by simp only [popCallOperands, popCallValue, hk, h1, h2, h3, h4, h5, h6, h7,
      bind, Except.bind, pure, Except.pure, ite_true]; rfl⟩

theorem pushWord_ok {evm : Evm fork Meter} (x : U256) (room : evm.stack.val.length < 1024) :
    ∃ s, pushWord evm x = .ok { evm with stack := s } := by
  unfold pushWord Stack.push
  split
  · rename_i h; simp only [STACK_LIMIT] at h; omega
  · exact ⟨_, rfl⟩

theorem skipCall_ok [GasMeter Meter] {evm : Evm fork Meter} {g r : Nat} (room : evm.stack.val.length < 1024) :
    ∃ after, skipCall evm g r = .ok after ∧ after.error = evm.error := by
  obtain ⟨s, hs⟩ := pushWord_ok
    (evm := ({ evm with gas := GasMeter.credit evm.gas g r, returnData := ByteArray.empty } : Evm fork Meter)) 0 room
  unfold skipCall
  rw [hs]
  exact ⟨_, rfl, rfl⟩

theorem skipCall_ne_error [GasMeter Meter] {evm : Evm fork Meter} {g r : Nat} {e : EvmError}
    (room : evm.stack.val.length < 1024) : skipCall evm g r ≠ .error e := by
  obtain ⟨_, h, -⟩ := skipCall_ok (g := g) (r := r) room
  rw [h]; nofun

theorem skipCall_err [GasMeter Meter] {evm after : Evm fork Meter} {g r : Nat} (h : skipCall evm g r = .ok after) :
    after.error = evm.error := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  rfl

theorem map_error_iff {ε α β : Type} {f : α → β} {x : Except ε α} {e : ε} :
    f <$> x = .error e ↔ x = .error e := by
  cases x <;> simp [Functor.map, Except.map]

/-- A paid call fails only with the static check of CALL with value, when its stack has room. -/
theorem finishCall_static [GasMeter Meter] {kind : CallKind} {call : CallOperands} {callee : Callee}
    {sub new expandBy : Nat} {paid : Evm fork Meter} {e : EvmError}
    (room : paid.stack.val.length < 1024)
    (h : finishCall kind call callee sub new expandBy paid = .error e) :
    kind = .call ∧ paid.message.isStatic = true ∧ call.value ≠ 0 := by
  unfold finishCall finishCallUsing at h
  split at h
  · assumption
  dsimp only at h
  split at h
  · rw [map_error_iff] at h; exact absurd h (skipCall_ne_error room)
  · unfold genericCall at h
    split at h
    · rw [map_error_iff] at h; exact absurd h (skipCall_ne_error room)
    · cases h

/-- A paid call that goes on passed the static check, and keeps the error of its frame. -/
theorem finishCall_goes [GasMeter Meter] {kind : CallKind} {call : CallOperands} {callee : Callee}
    {sub new expandBy : Nat} {paid : Evm fork Meter} {r : StepResult fork Meter}
    (h : finishCall kind call callee sub new expandBy paid = .ok r) :
    ¬(kind = .call ∧ paid.message.isStatic = true ∧ call.value ≠ 0) ∧
      ∀ after, r = .next after → after.error = paid.error := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  rename_i hst
  refine ⟨hst, ?_⟩
  dsimp only at h
  split at h
  · obtain ⟨a, ha, rfl⟩ := map_ok_iff.mp h
    intro after hr; cases hr; have := skipCall_err ha; exact this
  · unfold genericCall at h
    split at h
    · obtain ⟨a, ha, rfl⟩ := map_ok_iff.mp h
      intro after hr; cases hr; have := skipCall_err ha; exact this
    · cases h; intro after hr; cases hr

theorem chargeGas_error_lt {evm : Evm fork Nat} {n : Nat} {e : EvmError}
    (h : chargeGas evm n = .error e) : evm.gas < n := by
  unfold chargeGas at h
  rcases bind_error h with h | ⟨_, -, h⟩
  · simp only [GasMeter.charge] at h
    split at h
    · assumption
    · cases h
  · cases h

/-- What a call must hold to pay, on top of its extra price and memory: before Tangerine Whistle,
all the gas it asks for, and nothing after, since EIP-150 caps the grant by the gas left. -/
abbrev askedGas (fork : Fork) (call : CallOperands) : Nat :=
  if .tangerineWhistle ≤ fork then 0 else call.gas.toNat

/-- A call fails to pay exactly when its gas is below its extra price, memory and `askedGas`. -/
theorem payCall_error_lt [Early fork] {kind : CallKind} {call : CallOperands} {mem extra : Nat}
    {evm : Evm fork Nat} {e : EvmError} (h : payCall kind call mem extra 0 evm = .error e) :
    evm.gas < extra + mem + askedGas fork call := by
  rw [payCall_eq] at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  rcases bind_error h with h | ⟨_, -, h⟩
  · have hl := chargeGas_error_lt h
    simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas, GasMeter.gasLeft,
      ge_iff_le] at hl
    by_cases ht : .tangerineWhistle ≤ fork <;> simp only [ht, true_and, false_and, ite_true,
      ite_false, askedGas] at hl ⊢
    · split at hl <;> omega
    · omega
  · cases h

theorem payCall_le [Early fork] {kind : CallKind} {call : CallOperands} {mem extra subCall : Nat}
    {evm after : Evm fork Nat} (h : payCall kind call mem extra 0 evm = .ok (subCall, after)) :
    extra + mem + askedGas fork call ≤ evm.gas := by
  rw [payCall_eq] at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨e1, h1, -⟩ := bind_ok_iff.mp h
  have := chargeGas_nat h1
  simp only [messageCallGas, messageCallGasUsing, GasMeter.gasLeft, ge_iff_le] at this
  by_cases ht : .tangerineWhistle ≤ fork <;> simp only [ht, false_and, ite_true, ite_false,
    askedGas] at this ⊢ <;> omega

theorem halts_halt {x : Evm fork Nat} {e : EvmError} (he : e ≠ .revert) :
    Halts (fork := fork) (.ok (.next (exceptionalHalt x e))) :=
  .inr ⟨_, e, rfl, rfl, he⟩

theorem not_halts_ok {r : StepResult fork Nat} (h : ∀ after, r = .next after → after.error = none) :
    ¬ Halts (fork := fork) (.ok r) := by
  rintro (⟨e, h1, -⟩ | ⟨after, e, h1, h2, -⟩)
  · cases h1
  · cases h1; rw [h after rfl] at h2; cases h2

theorem stip_eval [GasMeter Meter] {evm : Evm fork Meter} {v : U256} {used : Nat}
    (hv2 : evm.stack.val.getD 2 0 = v) :
    (Expr.ite (.num 2300) (.ne (opd 2) (.num 0))).eval (envOf callAddr evm used) =
      (stipendOf v : Int) := by
  have hv2' := value_callAddr_ne (evm := evm) (used := used) (i := 2) (by decide)
  simp only [eval_ite, eval_num, eval_ne, eval_term, ofBool_ne_zero, envOf, hv2', hv2, stipendOf,
    Int.ofNat_zero]
  by_cases h : v = 0
  · simp [h]
  · have : v.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    have h0 : v ≠ 0#256 := h
    simp [h0, this, GasCosts.CALL_STIPEND]

theorem callCond_eval [GasMeter Meter] {kind : CallKind} {evm : Evm fork Meter} {v : U256} {used : Nat}
    (hv2 : kind = .call → evm.stack.val.getD 2 0 = v) :
    (callCond kind).eval (envOf callAddr evm used) ≠ 0 ↔
      (kind = .call ∧ evm.message.isStatic = true ∧ v ≠ 0) := by
  have hv2' := value_callAddr_ne (evm := evm) (used := used) (i := 2) (by decide)
  unfold callCond
  by_cases hk : kind = .call
  · simp only [hk, ite_true, eval_and, eval_ne, eval_term, eval_num, ofBool_ne_zero, envOf,
      val_static, hv2', hv2 hk, bit_ne_zero, Int.ofNat_zero, true_and]
    by_cases h : v = 0
    · have h0 : v = 0#256 := h
      simp [h0]
    · have : v.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
      have h0 : v ≠ 0#256 := h
      cases evm.message.isStatic <;> simp [this, h0]
  · simp only [hk, ite_false, eval_num, Int.ofNat_zero, ne_eq, not_true_eq_false, false_and]

theorem callNeed_eval [Early fork] {kind : CallKind} {evm : Evm fork Nat} {call : CallOperands} {s : Stack}
    {w : U256} {growth : Int}
    (hstack : evm.stack.val = call.gas :: w :: ((if kind.sendsValue then [call.value] else []) ++
        call.inputStart :: call.inputSize :: call.outputStart :: call.outputSize :: s.val))
    (haddr : call.address = toAddressMasked w) (hval : kind.sendsValue = false → call.value = 0)
    (hmem : (Expr.mem (callRanges kind)).eval (envOf callAddr evm 0) = growth)
    {callee : Callee} {code : ByteArray}
    (hcode : evm.state.getAccountCode call.address = .ok code)
    (hcallee : callee.accessCost =
      delegateCost { evm with substate := accessedAccount evm call.address } code)
    {st : EthLib.Execution.State.TransactionState}
    (halive : st.isAccountAlive = evm.state.isAccountAlive ∧
      st.accountExists = evm.state.accountExists) :
    (callNeed fork kind).eval (envOf callAddr evm 0) =
      (callExtraGas fork kind st call (coldAccount evm call.address)
        callee + growth + askedGas fork call : Int) := by
  have hg : (Expr.term (.operand 0)).eval (envOf callAddr evm 0) = call.gas.toNat := by
    simp only [eval_term, envOf, val_operand, callAddr, hstack, List.getD_cons_zero]; rfl
  have hn : (callNeed fork kind).eval (envOf callAddr evm 0) =
      (callPrice fork kind).eval (envOf callAddr evm 0) + askedGas fork call := by
    by_cases ht : .tangerineWhistle ≤ fork <;> simp [callNeed, askedGas, ht, eval_add, hg]
  rw [hn]
  have h := callExpr_eval (used := 0) hstack haddr hval hmem hcode hcallee halive
  unfold callExpr at h
  have hu : (envOf callAddr evm 0) .used = 0 := rfl
  cases hk : kind.sendsValue
  · simp only [hk, Bool.false_eq_true, ite_false, eval_add, eval_used, hu] at h
    have : stipendOf call.value = 0 := by simp [stipendOf, hval hk]
    rw [this] at h; push_cast at h; omega
  · simp only [hk, ite_true, eval_sub, eval_add, eval_used] at h
    have hv2 : evm.stack.val.getD 2 0 = call.value := by rw [hstack, hk]; rfl
    rw [stip_eval hv2, hu] at h
    push_cast at h; omega

theorem callStep_halts [Early fork] {kind : CallKind} {evm : Evm fork Nat}
    (aligned : evm.memory.size % 32 = 0) (herr : evm.error = none)
    (hlen : (if kind.sendsValue then 7 else 6) ≤ evm.stack.val.length)
    (hroom : evm.stack.val.length - (if kind.sendsValue then 7 else 6) + 1 ≤ 1024)
    (hab : ∀ e, callStep kind evm = .error e → e.aborts = false) :
    Halts (callStep kind evm) ↔
      ((evm.gas : Int) < (callNeed fork kind).eval (envOf callAddr evm 0) ∨
        (callCond kind).eval (envOf callAddr evm 0) ≠ 0) := by
  obtain ⟨call, popped, hpop⟩ := popCallOperands_ok hlen
  rw [callStep_eq, hpop] at hab ⊢
  simp only [bind, Except.bind, not_glamsterdam, false_and, ite_false, checkGas_eq,
    callNewAccountStateGas_eq] at hab ⊢
  split
  · rename_i e hacc
    exfalso
    rw [hacc] at hab
    have hb := accessDelegation_error hacc
    have := hab e (by simp only [keepReads, hb, ite_true])
    rw [hb] at this; cases this
  rename_i p hacc
  obtain ⟨callee, e3⟩ := p
  obtain ⟨s, w, rfl, haddr, hval, hstack⟩ := popCallOperands_frame hpop
  have hslen : s.val.length < 1024 := by
    have := congrArg List.length hstack
    cases hk : kind.sendsValue <;> simp [hk] at this hroom <;> omega
  have hv2 : kind = .call → evm.stack.val.getD 2 0 = call.value := by
    intro hk; subst hk; rw [hstack]; rfl
  rw [callCond_eval hv2]
  have hg3 := (accessDelegation_ok hacc).1
  have he3 : e3.message = evm.message ∧ e3.stack = s ∧ e3.error = evm.error := by
    rcases accessDelegation_steps hacc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [accessAddress_eq, recordAccountRead]
  obtain ⟨-, halive, code, hcode, hcallee⟩ := accessDelegation_ok hacc
  simp only [accessAddress_eq] at hcode hcallee halive hg3 ⊢
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf callAddr evm 0) = r'.1.toNat ∧
      r.2.eval (envOf callAddr evm 0) = r'.2.toNat) (callRanges kind)
      [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)] := by
    cases kind <;>
      simp [callRanges, CallKind.sendsValue, eval_term, envOf, val_operand, callAddr, hstack]
  have hmem := mem_eval (envOf callAddr evm 0) hF aligned
  rw [callNeed_eval hstack haddr hval hmem hcode hcallee halive]
  simp only [recordAccountRead] at hg3
  split
  · rename_i e hpay
    have he := payCall_error hpay
    have hlt := payCall_error_lt hpay
    subst he
    simp only [keepReads, show EvmError.outOfGas.aborts = false from rfl, Bool.false_eq_true,
      ite_false]
    simp only [iff_true_intro (halts_halt (fork := fork) (x := e3) (e := .outOfGas) nofun),
      true_iff]
    left
    rw [hg3] at hlt
    exact_mod_cast hlt
  · rename_i q hpay
    obtain ⟨sub, e4⟩ := q
    have hle := payCall_le hpay
    obtain ⟨-, -, -, he4⟩ := payCall_grants hpay
    rw [hg3] at hle
    generalize hfin : finishCall kind call callee sub 0 _ e4 = R
    cases R with
    | error e =>
      have hst := finishCall_static (by rw [he4]; simp only [he3.2.1]; exact hslen) hfin
      rw [he4] at hst
      simp only [he3.1] at hst
      have hne : e ≠ .revert := by
        unfold finishCall finishCallUsing at hfin
        intro h; subst h
        exact finishCall_error hfin rfl
      rw [hacc] at hab; simp only [accessAddress_eq] at hab
      rw [hpay] at hab; simp only at hab; rw [hfin] at hab
      cases ha : e.aborts
      · simp only [keepReads, ha, Bool.false_eq_true, ite_false]
        simp only [iff_true_intro (halts_halt (fork := fork) (x := e3) hne), true_iff]
        exact .inr hst
      · exfalso
        have := hab e (by simp only [keepReads, ha, ite_true])
        rw [ha] at this; cases this
    | ok r =>
      obtain ⟨hst, hr⟩ := finishCall_goes hfin
      simp only [keepReads]
      rw [he4] at hst
      simp only [he3.1] at hst
      simp only [iff_false_intro (not_halts_ok (fork := fork) (r := r) (fun after h => by
        rw [hr after h, he4]; simp only [he3.2.2, herr])), false_iff, not_or]
      exact ⟨not_lt.mpr (by exact_mod_cast hle), hst⟩

theorem popScheme_ok {create2 : Bool} {evm : Evm fork Nat}
    (h : (if create2 then 1 else 0) ≤ evm.stack.val.length) :
    ∃ salt after, (kindOf create2).popScheme evm = .ok (salt, after) ∧ after.gas = evm.gas ∧
      after.memory = evm.memory ∧ after.message = evm.message ∧ after.error = evm.error ∧
      after.stack.val.length + (if create2 then 1 else 0) = evm.stack.val.length := by
  cases create2
  · exact ⟨.create, evm, rfl, rfl, rfl, rfl, rfl, by simp⟩
  · obtain ⟨x, e, hx⟩ := popWord_ok (evm := evm) (by simp at h; omega)
    have hl := popWord_len hx
    obtain ⟨s, he, -⟩ := popWord_frame hx
    refine ⟨.create2 x, e, ?_, by rw [he], by rw [he], by rw [he], by rw [he], by simpa using hl⟩
    simp only [CreateKind.popScheme, hx, bind, Except.bind, pure, Except.pure]

theorem size_memoryExtend' (m : ByteArray) (n : Nat) : (memoryExtend m n).size = m.size + n := by
  unfold memoryExtend
  split
  · subst_vars; simp
  · simp only [ByteArray.size_append]
    show m.size + (Array.replicate n (0 : UInt8)).size = _
    simp

theorem expand_ge {m : Nat} {start size : U256} (hm : m % 32 = 0) (hz : size ≠ 0) :
    start.toNat + size.toNat ≤ m + (extendMemory m [(start, size)]).expandBy := by
  simp only [extendMemory, hz, ite_false, ceil32_eq]
  split <;> simp <;> omega

theorem initCode_size {mem : ByteArray} {start size : U256} (hm : mem.size % 32 = 0) :
    (memoryReadBytes (memoryExtend mem (extendMemory mem.size [(start, size)]).expandBy)
      start.toNat size.toNat).size = size.toNat := by
  unfold memoryReadBytes
  split
  · simp_all
  · rename_i hz
    have hz' : size ≠ 0 := fun h => hz (by simp [h])
    have := expand_ge (start := start) hm hz'
    simp only [ByteArray.size_extract, size_memoryExtend']
    omega

theorem chargeGasAndMemory_frame {evm after : Evm fork Nat} {c : Nat} {ranges : List (U256 × U256)}
    (h : chargeGasAndMemory evm c ranges = .ok after) :
    after.memory = memoryExtend evm.memory (extendMemory evm.memory.size ranges).expandBy ∧
      after.stack = evm.stack ∧ after.message = evm.message ∧ after.error = evm.error := by
  obtain ⟨e, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem chargeGasAndMemory_error {evm : Evm fork Nat} {c : Nat} {ranges : List (U256 × U256)}
    {e : EvmError} (h : chargeGasAndMemory evm c ranges = .error e) :
    e = .outOfGas ∧ evm.gas < c + (extendMemory evm.memory.size ranges).cost := by
  unfold chargeGasAndMemory at h
  rcases bind_error h with h | ⟨_, -, h⟩
  · exact ⟨chargeGas_error h, chargeGas_error_lt h⟩
  · cases h

theorem chargeStateGas_zero (evm : Evm fork Nat) : chargeStateGas evm 0 = .ok evm := by
  simp [chargeStateGas, GasMeter.chargeState, bind, Except.bind, pure, Except.pure]

theorem chargeGas_frame {evm after : Evm fork Nat} {n : Nat} (h : chargeGas evm n = .ok after) :
    after = { evm with gas := after.gas } := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

/-- A creation that has paid halts never: it fails only with an error that aborts, and
the frame it goes on with keeps its error. -/
theorem launch_cases [Early fork] {e5 : Evm fork Nat} {value : U256} {code : ByteArray} {salt : CreateScheme}
    (room : e5.stack.val.length < 1024) :
    (∃ e, launchCreateUsing (fun r (_ : Option (Address × Nat)) => r) e5 value code salt = .error e ∧
      e.aborts = true) ∨
    ∃ r, launchCreateUsing (fun r (_ : Option (Address × Nat)) => r) e5 value code salt = .ok r ∧
      ∀ after, r = .next after → after.error = e5.error := by
  unfold launchCreateUsing
  dsimp only
  split
  · right
    obtain ⟨a, ha, he⟩ := skipCall_ok (g := 0) (r := 0)
      (evm := recordAccountRead { e5 with returnData := .empty } e5.message.currentTarget) room
    rw [ha]
    exact ⟨_, rfl, fun after h => by cases h; exact he⟩
  · simp only [bind, Except.bind]
    split
    · left
      rename_i e hadr
      refine ⟨e, rfl, ?_⟩
      cases salt with
      | create2 => cases hadr
      | create =>
        revert hadr
        simp only [CreateScheme.address]
        cases createAddress _ _ with
        | error _ => simp only [Except.mapError, Except.error.injEq]; intro h; subst h; rfl
        | ok _ => simp only [Except.mapError, reduceCtorEq]; intro h; cases h
    · rename_i address hadr
      simp only [createNewAccountStateGas_eq, chargeStateGas_zero]
      split
      · rename_i e hg
        exfalso
        have := chargeGas_error_lt hg
        simp only [createMessageGas, maxMessageCallGas, GasMeter.gasLeft] at this
        split at this <;> omega
      · rename_i v hg
        have hv := chargeGas_frame hg
        split
        · rename_i e hn
          left
          have hab : e.aborts = true := by
            revert hn
            cases EthLib.Execution.State.TransactionState.incrementNonce _ _ _ with
            | error _ => simp only [Except.mapError, Except.error.injEq]; intro h; subst h; rfl
            | ok _ => simp only [Except.mapError, reduceCtorEq]; intro h; cases h
          exact ⟨e, by simp only [keepReads, hab, ite_true], hab⟩
        · rename_i st hn
          right
          split
          · exact ⟨_, rfl, fun after h => by cases h⟩
          · obtain ⟨s', hs'⟩ := pushWord_ok
              (evm := refillStateGas { v with state := st } 0) 0
              (by rw [hv]; simpa [accessAddress_eq, recordAccountRead, refillStateGas] using room)
            rw [hs']
            refine ⟨_, rfl, fun after h => ?_⟩
            cases h
            rw [hv]
            simp [accessAddress_eq, recordAccountRead, refillStateGas, advance]

theorem createStep_halts [Early fork] {create2 : Bool} {evm : Evm fork Nat}
    (aligned : evm.memory.size % 32 = 0) (herr : evm.error = none)
    (hlen : (if create2 then 4 else 3) ≤ evm.stack.val.length)
    (hroom : evm.stack.val.length - (if create2 then 4 else 3) + 1 ≤ 1024)
    (hab : ∀ e, createStep (kindOf create2) evm = .error e → e.aborts = false) :
    Halts (createStep (kindOf create2) evm) ↔
      ((evm.gas : Int) < (createNeed fork create2).eval (envOf noAddr evm 0) ∨
        (createCond fork).eval (envOf noAddr evm 0) ≠ 0) := by
  obtain ⟨value, e1, h1⟩ := popWord_ok (evm := evm) (by split at hlen <;> omega)
  have l1 := popWord_len h1
  obtain ⟨start, e2, h2⟩ := popWord_ok (evm := e1) (by split at hlen <;> omega)
  have l2 := popWord_len h2
  obtain ⟨size, e3, h3⟩ := popWord_ok (evm := e2) (by split at hlen <;> omega)
  have l3 := popWord_len h3
  obtain ⟨salt, e4, h4, g4, m4, s4, r4, l4⟩ := popScheme_ok (create2 := create2) (evm := e3)
    (by cases create2 with
      | false => exact Nat.zero_le _
      | true => simp only [ite_true] at hlen ⊢; omega)
  have hstack : evm.stack.val = value :: start :: size :: e3.stack.val := by
    rw [popWord_stack h1, popWord_stack h2, popWord_stack h3]
  obtain ⟨_, rfl, -⟩ := popWord_frame h1
  obtain ⟨_, rfl, -⟩ := popWord_frame h2
  obtain ⟨_, rfl, -⟩ := popWord_frame h3
  simp only at g4 m4 s4 r4
  have hroom4 : e4.stack.val.length < 1024 := by
    simp only at l1 l2 l3
    cases create2 <;> simp at hlen hroom l4 <;> omega
  -- the formula's terms
  have hneed : (createNeed fork create2).eval (envOf noAddr evm 0) =
      ((createBaseCost fork +
        (if create2 then OPCODE_KECCAK256_PER_WORD * wordCount size.toNat else 0) +
        (if .shapella ≤ fork then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost : Nat) : Int) := by
    have := createExpr_eval (create2 := create2) hstack aligned 0
    have hu : (envOf noAddr evm 0) .used = 0 := rfl
    unfold createExpr at this
    rw [eval_add, eval_used, hu] at this
    simpa using this
  have hcond : (createCond fork).eval (envOf noAddr evm 0) ≠ 0 ↔
      ((.shapella ≤ fork ∧ 49152 < size.toNat) ∨ evm.message.isStatic = true) := by
    by_cases hf : .shapella ≤ fork
    case neg =>
      simp only [createCond, hf, ite_false, eval_term, envOf, val_static, bit_ne_zero, false_and,
        false_or]
    simp only [createCond, hf, ite_true, true_and, eval_or, eval_lt, eval_num, eval_term,
      ofBool_ne_zero, envOf, val_operand, val_static, noAddr, Bool.false_eq_true, ite_false,
      hstack, List.getD_cons_succ, List.getD_cons_zero, bit_ne_zero, Int.ofNat_lt]
  rw [hneed, hcond]
  unfold createStep createStepUsing at hab ⊢
  simp only [not_glamsterdam, false_and, ite_false, h1, h2, h3, h4, hashCost_eq, bind, Except.bind,
    ge_iff_le] at hab ⊢
  split
  · rename_i e hc
    obtain ⟨rfl, hlt⟩ := chargeGasAndMemory_error hc
    refine iff_of_true (Or.inl ⟨_, rfl, rfl⟩) ?_
    left
    rw [g4, m4] at hlt
    exact_mod_cast hlt
  · rename_i e5 hc
    obtain ⟨hm5, hs5, hmsg5, he5⟩ := chargeGasAndMemory_frame hc
    have hg5 := chargeGasAndMemory_gas hc
    rw [g4, m4] at hg5
    rw [m4] at hm5
    have hcode : (memoryReadBytes e5.memory start.toNat size.toNat).size = size.toNat := by
      rw [hm5]; exact initCode_size aligned
    have hmsg : e5.message = evm.message := by rw [hmsg5, s4]
    unfold genericCreateUsing at hab ⊢
    split
    · rename_i hsz
      refine iff_of_true (Or.inl ⟨_, rfl, rfl⟩) ?_
      right; left
      rw [hcode] at hsz
      by_cases hf : .shapella ≤ fork
      · exact ⟨hf, by simpa [maxInitCodeSize, hf, not_glamsterdam] using hsz⟩
      · simp [maxInitCodeSize, hf, not_glamsterdam] at hsz
    · rename_i hsz
      rw [hcode] at hsz
      split
      · rename_i hst
        refine iff_of_true (Or.inl ⟨_, rfl, rfl⟩) ?_
        right; right
        simpa [hmsg] using hst
      · rename_i hst
        rw [hc] at hab
        simp only [hcode, hst, hsz, Bool.false_eq_true, ite_false] at hab
        rcases launch_cases (e5 := e5) (value := value)
          (code := memoryReadBytes e5.memory start.toNat size.toNat) (salt := salt)
          (by rw [hs5]; exact hroom4) with ⟨e, he, ha⟩ | ⟨r, hr, hn⟩
        · exfalso
          have := hab e he
          rw [ha] at this; cases this
        · rw [hr]
          simp only [iff_false_intro (not_halts_ok (fork := fork) (r := r) (fun after h => by
            rw [hn after h, he5, r4]; exact herr)), false_iff, not_or]
          refine ⟨not_lt.mpr (by push_cast at hg5 ⊢; omega), fun h => hsz (by
            simpa [maxInitCodeSize, h.1, not_glamsterdam] using h.2), by simpa [hmsg] using hst⟩

theorem callExpr_halts [Early fork] {op : Op} {kind : CallKind} (since : op.since ≤ fork)
    (hk : callKind op = some kind) :
    HaltsIff fork op (callNeed fork kind) (callCond kind) := by
  unfold HaltsIff
  rw [addressOperand_call hk]
  refine ⟨since, ?_⟩
  intro evm hpc hop aligned herr hfits hab
  obtain ⟨hs, -⟩ := step_call since hpc hop hk
  rw [hs] at hab ⊢
  obtain ⟨takes, leaves, hsw, ht, hl⟩ := hfits
  have : takes = (if kind.sendsValue then 7 else 6) ∧ leaves = 1 := by
    cases op <;> simp only [callKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
      simp [Op.stackWords] at hsw <;> simp [CallKind.sendsValue, hsw]
  obtain ⟨rfl, rfl⟩ := this
  exact callStep_halts aligned herr ht hl hab

theorem createExpr_halts [Early fork] {op : Op} {create2 : Bool} (since : op.since ≤ fork)
    (hk : createKind op = some create2) :
    HaltsIff fork op (createNeed fork create2) (createCond fork) := by
  unfold HaltsIff
  rw [addressOperand_create hk]
  refine ⟨since, ?_⟩
  intro evm hpc hop aligned herr hfits hab
  obtain ⟨hs, -⟩ := step_create since hpc hop hk
  rw [hs] at hab ⊢
  obtain ⟨takes, leaves, hsw, ht, hl⟩ := hfits
  have : takes = (if create2 then 4 else 3) ∧ leaves = 1 := by
    cases op <;> simp only [createKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
      simp [Op.stackWords] at hsw <;> simp [hsw]
  obtain ⟨rfl, rfl⟩ := this
  exact createStep_halts aligned herr ht hl hab

private theorem wf_ite {p : Prop} [Decidable p] {a b : Expr} {n : Nat}
    (ha : a.WellFormed n) (hb : b.WellFormed n) : (if p then a else b).WellFormed n := by
  split <;> assumption

private theorem callPrice_wf (fork : Fork) (kind : CallKind) :
    (callPrice fork kind).WellFormed (if kind.sendsValue then 7 else 6) := by
  have h1 : 1 < (if kind.sendsValue then 7 else 6) := by cases kind <;> decide
  have h2 : 2 < (if kind.sendsValue then 7 else 6) := by cases kind <;> decide
  have hbase0 : (if .berlin ≤ fork then
      Expr.add (.num 100) (.ite (.num 2500) (.term (.app .cold addressT)))
      else .num (callBaseCost fork false)).WellFormed (if kind.sendsValue then 7 else 6) :=
    wf_ite ⟨trivial, trivial, by decide, h1⟩ trivial
  have hbase1 : (if kind.sendsValue then
      Expr.add (if .berlin ≤ fork then
        .add (.num 100) (.ite (.num 2500) (.term (.app .cold addressT)))
        else .num (callBaseCost fork false)) (.ite (.num 9000) (.ne (opd 2) (.num 0)))
      else if .berlin ≤ fork then
        .add (.num 100) (.ite (.num 2500) (.term (.app .cold addressT)))
        else .num (callBaseCost fork false)).WellFormed (if kind.sendsValue then 7 else 6) :=
    wf_ite ⟨hbase0, trivial, h2, trivial⟩ hbase0
  have hbase2 : (if kind = .call then
      Expr.add _ (.ite (.num 25000) (if .spuriousDragon ≤ fork then
        .and (.ne (opd 2) (.num 0)) (.term (.app .dead addressT))
        else .not (.term (.app .present addressT))))
      else _).WellFormed (if kind.sendsValue then 7 else 6) :=
    wf_ite ⟨hbase1, trivial, wf_ite ⟨⟨h2, trivial⟩, by decide, h1⟩ ⟨by decide, h1⟩⟩ hbase1
  have hdel : Term.WellFormed (if kind.sendsValue then 7 else 6) (.app .delegated addressT) :=
    ⟨by decide, h1⟩
  have hdeleg : Term.WellFormed (if kind.sendsValue then 7 else 6) (.app .delegate addressT) :=
    ⟨by decide, h1⟩
  have hbase3 : (if .pectra ≤ fork then
      Expr.add (.add _ (.ite (.num 100) (.term (.app .delegated addressT))))
        (.ite (.num 2500) (.and (.and (.term (.app .delegated addressT))
          (.term (.app .cold (.app .delegate addressT))))
          (.ne (.term (.app .delegate addressT)) (.term addressT))))
      else _).WellFormed (if kind.sendsValue then 7 else 6) :=
    wf_ite ⟨⟨hbase2, trivial, hdel⟩, trivial, ⟨hdel, by decide, hdeleg⟩, hdeleg, h1⟩ hbase2
  have hranges : (Expr.mem (callRanges kind)).WellFormed (if kind.sendsValue then 7 else 6) := by
    cases kind
    case call | callcode =>
      exact ⟨List.cons_ne_nil _ _, (by decide : 3 < 7), (by decide : 4 < 7), (by decide : 5 < 7),
        (by decide : 6 < 7), trivial⟩
    case delegatecall | staticcall =>
      exact ⟨List.cons_ne_nil _ _, (by decide : 2 < 6), (by decide : 3 < 6), (by decide : 4 < 6),
        (by decide : 5 < 6), trivial⟩
  exact ⟨hbase3, hranges⟩

private theorem callExpr_wf (fork : Fork) (kind : CallKind) :
    (callExpr fork kind).WellFormed (if kind.sendsValue then 7 else 6) :=
  have ht : (Expr.add (callPrice fork kind) (.term .used)).WellFormed
      (if kind.sendsValue then 7 else 6) := ⟨callPrice_wf fork kind, trivial⟩
  have h2 : 2 < (if kind.sendsValue then 7 else 6) := by cases kind <;> decide
  wf_ite ⟨ht, trivial, h2, trivial⟩ ht

private theorem callNeed_wf (fork : Fork) (kind : CallKind) :
    (callNeed fork kind).WellFormed (if kind.sendsValue then 7 else 6) :=
  have h0 : 0 < (if kind.sendsValue then 7 else 6) := by cases kind <;> decide
  wf_ite (callPrice_wf fork kind) ⟨callPrice_wf fork kind, h0⟩

private theorem callCond_wf (kind : CallKind) :
    (callCond kind).WellFormed (if kind.sendsValue then 7 else 6) :=
  have h2 : 2 < (if kind.sendsValue then 7 else 6) := by cases kind <;> decide
  wf_ite ⟨trivial, h2, trivial⟩ trivial

private theorem createNeed_wf (fork : Fork) (create2 : Bool) :
    (createNeed fork create2).WellFormed (if create2 then 4 else 3) := by
  have h1 : 1 < (if create2 then 4 else 3) := by cases create2 <;> decide
  have h2 : 2 < (if create2 then 4 else 3) := by cases create2 <;> decide
  have hw : (Expr.divCeil (opd 2) (.num 32)).WellFormed (if create2 then 4 else 3) := ⟨h2, trivial⟩
  have hb1 := wf_ite (p := .shapella ≤ fork) (a := .add (.num 32000) (.mul (.num 2) _))
    (b := .num 32000) ⟨trivial, trivial, hw⟩ trivial
  have hb2 := wf_ite (p := create2 = true) (a := .add _ (.mul (.num 6) _)) (b := _)
    ⟨hb1, trivial, hw⟩ hb1
  exact ⟨hb2, List.cons_ne_nil _ _, h1, h2, trivial⟩

private theorem createExpr_wf (fork : Fork) (create2 : Bool) :
    (createExpr fork create2).WellFormed (if create2 then 4 else 3) :=
  ⟨createNeed_wf fork create2, trivial⟩

private theorem createCond_wf (fork : Fork) {n : Nat} (h2 : 2 < n) :
    (createCond fork).WellFormed n :=
  wf_ite ⟨⟨trivial, h2⟩, trivial⟩ trivial

end Calls

theorem callCost_means [Early fork] {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : callCost fork op = some e) :
    Means fork op e := by
  cases op <;> simp only [callCost, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case call | callcode | delegatecall | staticcall => exact Calls.callExpr_means since rfl
  case create | create2 => exact Calls.createExpr_means since rfl

theorem callCost_wellFormed {op : Op} {e : Expr} (h : callCost fork op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  cases op <;> simp only [callCost, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact Calls.createExpr_wf fork false
  · exact Calls.callExpr_wf fork .call
  · exact Calls.callExpr_wf fork .callcode
  · exact Calls.callExpr_wf fork .delegatecall
  · exact Calls.createExpr_wf fork true
  · exact Calls.callExpr_wf fork .staticcall

theorem callHalt_iff [Early fork] {op : Op} {need cond : Expr} (since : op.since ≤ fork)
    (h : callHalt fork op = some (need, cond)) :
    HaltsIff fork op need cond := by
  cases op <;> simp only [callHalt, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  case call | callcode | delegatecall | staticcall => exact Calls.callExpr_halts since rfl
  case create | create2 => exact Calls.createExpr_halts since rfl

theorem callHalt_wellFormed {op : Op} {need cond : Expr} (h : callHalt fork op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧ cond.WellFormed ((inputs op).getD []).length := by
  cases op <;> simp only [callHalt, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · exact ⟨Calls.createNeed_wf fork false, Calls.createCond_wf fork (by decide)⟩
  · exact ⟨Calls.callNeed_wf fork .call, Calls.callCond_wf .call⟩
  · exact ⟨Calls.callNeed_wf fork .callcode, Calls.callCond_wf .callcode⟩
  · exact ⟨Calls.callNeed_wf fork .delegatecall, Calls.callCond_wf .delegatecall⟩
  · exact ⟨Calls.createNeed_wf fork true, Calls.createCond_wf fork (by decide)⟩
  · exact ⟨Calls.callNeed_wf fork .staticcall, Calls.callCond_wf .staticcall⟩

end EvmComputer.Gas
