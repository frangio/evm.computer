module

public import EthLib.Execution.Proofs.Evm.Instructions.Static
public import EvmComputer.Gas.Costs.Calls
public import EvmComputer.Gas.Costs.State

/-!
# Refunds

The refund that each opcode adds at each fork before Glamsterdam (`refundCost_refunds`). Only SSTORE
and SELFDESTRUCT add a refund of their own. A call or a creation adds the counter that its child
ends with, when the child succeeds.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork Address U256 bind_ok_iff)
open EthLib.Execution.Evm

variable {fork : Fork}

namespace Refunds

open Calls (checkGas_eq callKind createKind step_call step_create kindOf)

/-! ## Opcodes that add none -/

/-- An instruction other than SSTORE and SELFDESTRUCT keeps the refund counter. -/
theorem instruction_refund {Meter : Type} [GasMeter Meter] {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter} (hs : op ≠ .sstore) (hd : op ≠ .selfdestruct)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) :
    refundOf after = refundOf evm := by
  have context : SameContext evm after → refundOf after = refundOf evm := fun h =>
    (StaticStep.of_sameContext h).refund
  apply instruction_cases hrun <;> intro hf
  · exact context (stackOnlyStep_sameContext hf h)
  · exact context (controlFlowStep_sameContext hf h)
  · exact context (memoryDataStep_sameContext hf h)
  · exact (staticStep_returnOpStep hf h).refund
  · exact context (environmentStep_sameContext hf h)
  · exact (staticStep_accountStep hf h).refund
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact (staticStep_sloadStep h).refund
    case sstore => exact absurd rfl hs
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · exact context (tloadStep_sameContext h)
    · obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
      obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
      split at h
      · cases h
      · cases h
        exact (StaticStep.of_sameContext ((popWord_sameContext h1).trans
          ((popWord_sameContext h2).trans (chargeGas_sameContext h3)))).refund
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨log, -, -, -, -, -, hsub⟩ := logStep_eq_ok h
    simp only [refundOf, hsub]
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    exact absurd rfl hd

/-- An opcode whose instruction is `run` starts no child, so it adds what `run` does on each run that
does not halt exceptionally. -/
theorem refunds_of_run {Meter : Type} [GasMeter Meter] {op : Op} {r : Refund} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction (Meter := Meter) fork op = some run)
    (hc : ∀ evm after, run evm = .ok after → (after.error = none ∨ after.error = some .revert) →
      refundOf after = refundOf evm + r.eval (envOf (addressOperand op) evm 0) 0) :
    RefundsExactly fork op r Meter := by
  refine ⟨?_, ?_⟩
  · intro evm after hpc hop hstep herr
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a =>
      simp only [hr, Functor.map, Except.map] at hstep
      cases hstep
      exact hc evm _ hr herr
  · intro evm caller message resume hpc hop hstep
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a => simp only [hr, Functor.map, Except.map] at hstep; cases hstep

/-! ## Calls and creations -/

/-- Each value that a result gives satisfies `P`. -/
def Gives {α : Type} (P : α → Prop) (x : Except EvmError α) : Prop := ∀ a, x = .ok a → P a

namespace Gives

variable {Meter : Type} [GasMeter Meter] {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem ok {a : α} (h : P a) : Gives P (.ok a) := fun _ e => by cases e; exact h

theorem error {e : EvmError} : Gives P (.error e) := fun _ e => by cases e

theorem any (x : Except EvmError α) : Gives (fun _ => True) x := fun _ _ => trivial

theorem bind {x : Except EvmError α} {k : α → Except EvmError β} (h : Gives P x)
    (next : ∀ a, P a → Gives Q (k a)) : Gives Q (x >>= k) := by
  cases x with
  | error e => exact error
  | ok a => exact next a (h a rfl)

theorem map {x : Except EvmError α} {k : α → β} (h : Gives (fun a => Q (k a)) x) :
    Gives Q (k <$> x) := by
  cases x with
  | error e => exact error
  | ok a => exact ok (h a rfl)

theorem keepReads {evm : Evm fork Meter} {halted : Evm fork Meter → α} {x : Except EvmError α}
    (hP : ∀ e, P (halted (exceptionalHalt evm e))) (h : Gives P x) :
    Gives P (EthLib.Execution.Evm.keepReads evm halted x) := by
  cases x with
  | ok a => exact h
  | error e =>
    simp only [EthLib.Execution.Evm.keepReads]
    split
    · exact error
    · exact ok (hP e)

end Gives

variable {Meter : Type} [GasMeter Meter]

/-- A frame has the refund counter `n`. -/
abbrev HasRefund (n : Int) (evm : Evm fork Meter) : Prop := refundOf evm = n

variable {n : Int} {evm : Evm fork Meter}

omit [GasMeter Meter] in
theorem popWord_refund (h : HasRefund n evm) : Gives (fun p => HasRefund n p.2) (popWord evm) := by
  unfold popWord
  exact (Gives.any _).bind fun _ _ => .ok h

omit [GasMeter Meter] in
theorem pushWord_refund (h : HasRefund n evm) (x : U256) :
    Gives (HasRefund n) (pushWord evm x) := by
  unfold pushWord
  exact (Gives.any _).bind fun _ _ => .ok h

theorem chargeGas_refund (h : HasRefund n evm) (m : Nat) :
    Gives (HasRefund n) (chargeGas evm m) := by
  unfold chargeGas
  exact (Gives.any _).bind fun _ _ => .ok h

omit [GasMeter Meter] in
theorem accessAddress_refund (h : HasRefund n evm) (x : Address) :
    HasRefund n (accessAddress evm x).2 := by
  unfold accessAddress
  split <;> exact h

theorem skipCall_refund (h : HasRefund n evm) (m r : Nat) :
    Gives (HasRefund n) (skipCall evm m r) :=
  Gives.bind (P := HasRefund n) (pushWord_refund (by exact h) _) fun _ h => .ok h

omit [GasMeter Meter] in
theorem popCallOperands_refund (kind : CallKind) (h : HasRefund n evm) :
    Gives (fun p => HasRefund n p.2) (popCallOperands kind evm) := by
  refine (popWord_refund h).bind fun p1 h1 => (popWord_refund h1).bind fun p2 h2 => ?_
  have value : Gives (fun p => HasRefund n p.2) (popCallValue kind p2.2) := by
    unfold popCallValue
    split
    · exact popWord_refund h2
    · exact .ok h2
  exact value.bind fun p3 h3 => (popWord_refund h3).bind fun p4 h4 =>
    (popWord_refund h4).bind fun p5 h5 => (popWord_refund h5).bind fun p6 h6 =>
      (popWord_refund h6).bind fun p7 h7 => .ok h7

theorem accessDelegation_refund (h : HasRefund n evm) (x : Address) (m : Nat) :
    Gives (fun p => HasRefund n p.2) (accessDelegation evm x m) := by
  unfold accessDelegation bindDelegation
  refine (Gives.any _).bind fun code _ => ?_
  dsimp only
  split
  · refine (Gives.any _).bind fun _ _ => (Gives.any _).bind fun _ _ => .ok ?_
    exact accessAddress_refund h _
  · exact .ok h

theorem chargeStateGas_refund (h : HasRefund n evm) (m : Nat) :
    Gives (HasRefund n) (chargeStateGas evm m) := by
  unfold chargeStateGas
  exact (Gives.any _).bind fun _ _ => .ok h

theorem payCall_refund (h : HasRefund n evm) (kind : CallKind) (call : CallOperands)
    (m x k : Nat) : Gives (fun p => HasRefund n p.2) (payCall kind call m x k evm) := by
  rw [payCall_eq]
  split
  · exact (chargeGas_refund h _).bind fun _ h => (chargeStateGas_refund h _).bind fun _ h =>
      (chargeGas_refund h _).bind fun _ h => .ok h
  · exact (chargeGas_refund h _).bind fun _ h => .ok h

theorem chargeGasAndMemory_refund (h : HasRefund n evm) (m : Nat) (ranges) :
    Gives (HasRefund n) (chargeGasAndMemory evm m ranges) := by
  unfold chargeGasAndMemory
  exact (chargeGas_refund h _).bind fun _ h => .ok h

/-- A result adds the refund of its child to `n`: the next frame has `n`, and a frame that goes on
from a child has `n` and the counter of the child, if the child succeeds. -/
def Adds (n : Int) : StepResult fork Meter → Prop
  | .next after => HasRefund n after
  | .child _ _ resume => ∀ child after, resume child = .ok after →
      refundOf after = n + if child.error.isNone then refundOf child else 0

theorem resumeCall_refund {caller child after : Evm fork Meter} (hn : HasRefund n caller) {m : Nat}
    {start size : U256} (h : resumeCall fork caller m start size child = .ok after) :
    refundOf after = n + if child.error.isNone then refundOf child else 0 := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  subst hn
  by_cases hc : child.error.isNone <;>
    simp [hc, advance, incorporateChild_eq, refillStateGas, refundOf]

theorem resumeCreate_refund {caller child after : Evm fork Meter} (hn : HasRefund n caller) {m : Nat}
    {address : Address} (h : resumeCreate fork caller m address child = .ok after) :
    refundOf after = n + if child.error.isNone then refundOf child else 0 := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  subst hn
  by_cases hc : child.error.isNone <;>
    simp [hc, advance, incorporateChild_eq, refillStateGas, refundOf]

theorem finishCall_refund (h : HasRefund n evm) (kind : CallKind) (call : CallOperands)
    (c : Callee) (m r e : Nat) : Gives (Adds n) (finishCall kind call c m r e evm) := by
  unfold finishCall finishCallUsing
  split
  · exact .error
  dsimp only
  split
  · exact .map (skipCall_refund (by exact h) _ _)
  unfold genericCall
  split
  · exact .map (skipCall_refund (by exact h) _ _)
  · exact .ok fun _ _ hr => resumeCall_refund (by exact h) hr

theorem callStep_refund (kind : CallKind) (h : HasRefund n evm) :
    Gives (Adds n) (callStep kind evm) := by
  rw [callStep_eq]
  refine (popCallOperands_refund kind h).bind fun p h1 => ?_
  dsimp only
  split
  · exact .error
  refine (Gives.any _).bind fun _ _ => ?_
  have h2 : HasRefund n (recordAccountRead (accessAddress p.2 p.1.address).2 p.1.address) :=
    accessAddress_refund h1 _
  refine .keepReads (fun _ => h2) ((accessDelegation_refund h2 _ _).bind fun q h3 => ?_)
  refine .keepReads (fun _ => h3) ((payCall_refund h3 _ _ _ _ _).bind fun r h4 => ?_)
  exact finishCall_refund h4 _ _ _ _ _ _

theorem launchCreate_refund (h : HasRefund n evm) (value : U256) (code : ByteArray)
    (scheme : CreateScheme) : Gives (Adds n) (launchCreate evm value code scheme) := by
  unfold launchCreate launchCreateUsing
  dsimp only
  split
  · exact .map (skipCall_refund (by exact h) _ _)
  refine (Gives.any _).bind fun address _ => ?_
  have h1 := accessAddress_refund (evm := recordAccountRead { evm with returnData := .empty }
    evm.message.currentTarget) (by exact h) address
  refine .keepReads (fun _ => by exact h1) ?_
  refine Gives.bind (P := HasRefund n) (chargeStateGas_refund (by exact h1) _) fun _ h2 => ?_
  refine (chargeGas_refund h2 _).bind fun _ h3 => ?_
  refine (Gives.any _).bind fun _ _ => ?_
  split
  · exact .ok fun _ _ hr => resumeCreate_refund (by exact h3) hr
  · exact Gives.bind (P := HasRefund n) (pushWord_refund (by exact h3) _) fun _ h => .ok h

theorem createStep_refund (kind : CreateKind) (h : HasRefund n evm) :
    Gives (Adds n) (createStep kind evm) := by
  unfold createStep createStepUsing
  dsimp only
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · rw [ite_eq_left hs]
    exact .error
  rw [ite_eq_right hs]
  refine (popWord_refund h).bind fun _ h1 => (popWord_refund h1).bind fun _ h2 =>
    (popWord_refund h2).bind fun p h3 => ?_
  have salt : Gives (fun p => HasRefund n p.2) (kind.popScheme p.2) := by
    cases kind
    · exact .ok h3
    · exact (popWord_refund h3).bind fun _ h => .ok h
  refine salt.bind fun _ h4 => (chargeGasAndMemory_refund h4 _ _).bind fun _ h5 => ?_
  unfold genericCreateUsing
  split
  · exact .error
  split
  · exact .error
  exact launchCreate_refund h5 _ _ _

/-- An opcode whose step adds only the refund of its child. -/
theorem refunds_child {op : Op} (h : ∀ (evm : Evm fork Meter) (hpc : evm.pc < evm.code.size),
    Op.ofByte fork evm.code[evm.pc] = some op → Gives (Adds (refundOf evm)) (step fork evm)) :
    RefundsExactly fork op .child Meter :=
  ⟨fun evm _ hpc hop hstep _ => (h evm hpc hop _ hstep).trans (Int.add_zero _).symm,
    fun evm _ _ _ hpc hop hstep child after hr => h evm hpc hop _ hstep child after hr⟩

/-! ## SSTORE and SELFDESTRUCT -/

theorem sstoreStep_refund {evm after : Evm fork Nat} [Early fork] (h : sstoreStep evm = .ok after)
    (hok : after.error = none ∨ after.error = some .revert) :
    ∃ key value rest, evm.stack.val = key :: value :: rest ∧
      refundOf after = refundOf evm + sstoreRefund fork
        (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
        (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) value := by
  unfold sstoreStep at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨⟨word, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s1, rfl, hs1⟩ := StateCosts.popWord_frame h1
  obtain ⟨⟨new, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨s2, rfl, hs2⟩ := StateCosts.popWord_frame h2
  clear h1 h2
  dsimp only at hs2 h
  refine ⟨word, new, s2.val, by rw [hs1, hs2], ?_⟩
  split at h
  · cases h
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
  · obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
    obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
    split at h
    · cases h
    obtain ⟨state, -, h⟩ := bind_ok_iff.mp h
    cases h
    simp only [StateCosts.accessStorageKey_eq] at h4
    have r4 := chargeGas_refund (n := refundOf evm) (by
      simp only [HasRefund, refundOf, refillStateGas, recordStorageRead, StateCosts.accessedSlot]
      split <;> rfl) _ _ h4
    have r5 := chargeStateGas_refund r4 _ _ h5
    show e5.substate.refundCounter + _ = _
    rw [show e5.substate.refundCounter = refundOf evm from r5]
  · simp only [id, exceptionalHalt, reduceCtorEq, Option.some.injEq, false_or] at hok
    subst hok
    rcases StateCosts.bind_error he with he | ⟨_, -, he⟩
    · exact absurd (StateCosts.chargeGas_error he) (by decide)
    rcases StateCosts.bind_error he with he | ⟨_, -, he⟩
    · exact absurd (StateCosts.chargeStateGas_error he) (by decide)
    split at he
    · cases he
    rcases StateCosts.bind_error he with he | ⟨_, -, he⟩
    · exact absurd rfl (StateCosts.mapError_state he)
    · cases he

theorem selfdestructStep_refund {evm after : Evm fork Nat} [Early fork]
    (h : selfdestructStep fork evm = .ok after)
    (hok : after.error = none ∨ after.error = some .revert) :
    refundOf after = refundOf evm +
      ((if evm.message.currentTarget ∈ evm.substate.accountsToDelete then 0
        else selfdestructRefund fork : Nat) : Int) := by
  unfold selfdestructStep at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, -⟩ := StateCosts.popWord_frame h1
  clear h1
  simp only [accessAddress_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
  · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
    unfold finishSelfdestruct at h
    split at h
    · cases h
    obtain ⟨st, -, h⟩ := bind_ok_iff.mp h
    cases h
    have r2 := chargeGas_refund (n := refundOf evm) (by
      simp only [HasRefund, refundOf, recordAccountRead, accessedAccount]
      split <;> rfl) _ _ h2
    have r3 := chargeStateGas_refund r2 _ _ h3
    show e3.substate.refundCounter + _ = _
    rw [show e3.substate.refundCounter = refundOf evm from r3]
    by_cases hb : .berlin ≤ fork <;> simp [recordAccountRead, accessedAccount, hb]
  · simp only [id, exceptionalHalt, reduceCtorEq, Option.some.injEq, false_or] at hok
    subst hok
    rcases StateCosts.bind_error he with he | ⟨_, -, he⟩
    · exact absurd (StateCosts.chargeGas_error he) (by decide)
    rcases StateCosts.bind_error he with he | ⟨_, -, he⟩
    · exact absurd (StateCosts.chargeStateGas_error he) (by decide)
    unfold finishSelfdestruct at he
    split at he
    · cases he
    rcases StateCosts.bind_error he with he | ⟨_, -, he⟩
    · exact absurd rfl (StateCosts.mapError_state he)
    · cases he

theorem refunds_call [Early fork] {op : Op} {kind : CallKind} (since : op.since ≤ fork)
    (hk : callKind op = some kind) : RefundsExactly fork op .child :=
  refunds_child fun evm hpc hop => by
    rw [(step_call since hpc hop hk).1]
    exact callStep_refund kind rfl

theorem refunds_create [Early fork] {op : Op} {create2 : Bool} (since : op.since ≤ fork)
    (hk : createKind op = some create2) : RefundsExactly fork op .child :=
  refunds_child fun evm hpc hop => by
    rw [(step_create since hpc hop hk).1]
    exact createStep_refund _ rfl

end Refunds

open Refunds

/-- Each opcode adds the refund of `refundCost` at each fork before Glamsterdam that has it. -/
theorem refundCost_refunds [Early fork] {op : Op} (since : op.since ≤ fork) :
    RefundsExactly fork op (refundCost fork op) := by
  by_cases hs : op = .sstore
  · subst hs
    refine refunds_of_run rfl fun evm after h hok => ?_
    obtain ⟨key, value, rest, hstack, hr⟩ := sstoreStep_refund h hok
    rw [hr]
    exact congrArg _ (StateCosts.sstoreRefund_eval hstack).symm
  by_cases hd : op = .selfdestruct
  · subst hd
    refine refunds_of_run rfl fun evm after h hok => ?_
    rw [selfdestructStep_refund h hok]
    exact congrArg _ (StateCosts.selfdestructRefund_eval evm).symm
  cases hc : Calls.callKind op with
  | some kind =>
    have := refunds_call since hc
    cases op <;> first | exact this | simp only [Calls.callKind, reduceCtorEq] at hc
  | none =>
  cases hk : Calls.createKind op with
  | some kind =>
    have := refunds_create since hk
    cases op <;> first | exact this | simp only [Calls.createKind, reduceCtorEq] at hk
  | none =>
  have hzero : refundCost fork op = .own (.num 0) := by
    cases op <;> first | rfl | exact absurd rfl hs | exact absurd rfl hd |
      simp only [Calls.callKind, Calls.createKind, reduceCtorEq] at hc hk
  rw [hzero]
  cases hi : instruction (Meter := Nat) fork op with
  | some run =>
    exact refunds_of_run hi fun evm after h _ =>
      (instruction_refund hs hd hi h).trans (Int.add_zero _).symm
  | none =>
    have hm : messageInstruction (Meter := Nat) fork op = none := by
      cases op <;> first | rfl | simp only [Calls.callKind, Calls.createKind, reduceCtorEq] at hc hk
    constructor <;> intros <;> rename_i hop hstep _ <;>
      simp_all [step, stepWith, throw, throwThe, MonadExceptOf.throw]

/-- Each refund names only operands that its opcode has. -/
theorem refundCost_wellFormed (fork : Fork) (op : Op) :
    (refundCost fork op).ownExpr.WellFormed ((inputs op).getD []).length := by
  cases op <;> first
    | exact trivial
    | exact StateCosts.sstoreRefundExpr_wf fork
    | exact StateCosts.selfdestructRefundExpr_wf fork

end EvmComputer.Gas
