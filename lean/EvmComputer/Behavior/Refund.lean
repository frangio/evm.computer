module

public import EvmComputer.Behavior.Calls

/-!
# Refunds

Steps that agree with their refunds add the same refund (`sameRefund_of_sameStep`). The calls,
PREVRANDAO and SELFDESTRUCT from London add none, so their refund is the same also at the forks
that change what they do.
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork Address U256 Bytes32)
open EthLib.Execution.Evm
open Gas (Early not_glamsterdam)

variable {fork f g : Fork}

theorem sameRefund_of_sameStep {op : Op} (h : SameStep True f g op) : SameRefund f g op := by
  intro a b hpc hop agree hf hg r r' hr hr'
  rcases h a b hpc hop agree with h | h | h | h | ⟨e, h, -⟩ | ⟨x, y, h, h', hxy⟩
  · exact absurd h hf
  · exact absurd h hg
  · exact absurd (by rw [h]; rfl) hf
  · exact absurd (by rw [h]; rfl) hg
  · rw [h] at hr; cases hr
  · rw [h] at hr; rw [h'] at hr'
    cases hr; cases hr'
    cases r <;> cases r'
    · exact hxy.1 trivial
    · exact hxy.elim
    · exact hxy.elim
    · exact hxy.1.substate.refundCounter trivial

/-! ## Steps that add no refund -/

/-- Each value that a result gives satisfies `P`. -/
def Gives {α : Type} (P : α → Prop) (x : Except EvmError α) : Prop := ∀ a, x = .ok a → P a

namespace Gives

variable {α β : Type} {P : α → Prop} {Q : β → Prop}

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

theorem keepReads {Meter : Type} [GasMeter Meter] {evm : Evm fork Meter}
    {halted : Evm fork Meter → α} {x : Except EvmError α}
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

/-- A frame has the refund counter `n`. -/
abbrev HasRefund (n : Int) (evm : Evm fork Nat) : Prop := evm.substate.refundCounter = n

variable {n : Int} {evm : Evm fork Nat}

theorem popWord_refund (h : HasRefund n evm) : Gives (fun p => HasRefund n p.2) (popWord evm) := by
  unfold popWord
  exact (Gives.any _).bind fun _ _ => .ok h

theorem pushWord_refund (h : HasRefund n evm) (x : U256) :
    Gives (HasRefund n) (pushWord evm x) := by
  unfold pushWord
  exact (Gives.any _).bind fun _ _ => .ok h

theorem chargeGas_refund (h : HasRefund n evm) (m : Nat) :
    Gives (HasRefund n) (chargeGas evm m) := by
  unfold chargeGas
  exact (Gives.any _).bind fun _ _ => .ok h

theorem accessAddress_refund (h : HasRefund n evm) (x : Address) :
    HasRefund n (accessAddress evm x).2 := by
  unfold accessAddress
  split <;> exact h

theorem readFrame_refund (h : HasRefund n evm) (m : Nat) (v : Evm fork Nat → U256) :
    Gives (HasRefund n) (readFrame m v evm) :=
  (chargeGas_refund h m).bind fun _ h => (pushWord_refund h _).bind fun _ h => .ok h

theorem readNumber_refund (h : HasRefund n evm) (m : Nat) (v : Evm fork Nat → Nat) :
    Gives (HasRefund n) (readNumber m v evm) := by
  unfold readNumber
  split
  · exact readFrame_refund h m _
  · exact (chargeGas_refund h m).bind fun _ _ => .error

theorem skipCall_refund (h : HasRefund n evm) (m r : Nat) :
    Gives (HasRefund n) (skipCall evm m r) :=
  Gives.bind (P := HasRefund n) (pushWord_refund (by exact h) _) fun _ h => .ok h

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

theorem payCall_refund [Early fork] (h : HasRefund n evm) (kind : CallKind) (call : CallOperands)
    (m x k : Nat) : Gives (fun p => HasRefund n p.2) (payCall kind call m x k evm) := by
  simp only [payCall_eq, not_glamsterdam, false_and, ↓reduceIte]
  exact (chargeGas_refund h _).bind fun _ h => .ok h

/-- The refund counter after a step is `n`. -/
abbrev StepRefund (n : Int) (r : StepResult fork Nat) : Prop := refundAfter r = n

theorem finishCall_refund (h : HasRefund n evm) (kind : CallKind) (call : CallOperands)
    (c : Callee) (m r e : Nat) : Gives (StepRefund n) (finishCall kind call c m r e evm) := by
  unfold finishCall finishCallUsing
  split
  · exact .error
  dsimp only
  split
  · exact .map (skipCall_refund (by exact h) _ _)
  unfold genericCall
  split
  · exact .map (skipCall_refund (by exact h) _ _)
  · exact .ok h

theorem callStep_refund [Early fork] (kind : CallKind) (h : HasRefund n evm) :
    Gives (StepRefund n) (callStep kind evm) := by
  simp only [callStep_eq, not_glamsterdam, false_and, ↓reduceIte, pure_bind, checkGas_early]
  refine (popCallOperands_refund kind h).bind fun p h1 => ?_
  refine (Gives.any _).bind fun _ _ => ?_
  have h2 : HasRefund n (recordAccountRead (accessAddress p.2 p.1.address).2 p.1.address) :=
    accessAddress_refund h1 _
  refine .keepReads (fun _ => h2) ((accessDelegation_refund h2 _ _).bind fun q h3 => ?_)
  refine .keepReads (fun _ => h3) ((payCall_refund h3 _ _ _ _ _).bind fun r h4 => ?_)
  exact finishCall_refund h4 _ _ _ _ _ _

/-- From London, SELFDESTRUCT adds no refund. -/
theorem selfdestructStep_refund [Early fork] (london : .london ≤ fork) (h : HasRefund n evm) :
    Gives (HasRefund n) (selfdestructStep fork evm) := by
  unfold selfdestructStep
  simp only [not_glamsterdam, false_and, ↓reduceIte, pure_bind, checkGas_early]
  refine (popWord_refund h).bind fun p h1 => ?_
  refine (Gives.any _).bind fun _ _ => ?_
  have h2 := accessAddress_refund h1 (EthLib.Base.toAddressMasked p.1)
  refine .keepReads (fun _ => h2) ?_
  refine Gives.bind (P := HasRefund n) (chargeGas_refund (by exact h2) _) fun _ h3 => ?_
  refine Gives.bind (P := HasRefund n) (chargeGas_refund h3 _) fun _ h4 => ?_
  unfold finishSelfdestruct
  split
  · exact .error
  refine (Gives.any _).bind fun _ _ => .ok ?_
  simp only [HasRefund, selfdestructRefund, ge_iff_le, london, ↓reduceIte, ite_self] at h4 ⊢
  simpa using h4

/-- Steps that add no refund at either fork add the same. -/
theorem sameRefund_of_none {op : Op} (hfg : f ≤ g)
    (hf : ∀ (evm : Evm f Nat) (hpc : evm.pc < evm.code.size),
      Op.ofByte f evm.code[evm.pc] = some op →
        Gives (StepRefund evm.substate.refundCounter) (step f evm))
    (hg : ∀ (evm : Evm g Nat) (hpc : evm.pc < evm.code.size),
      Op.ofByte g evm.code[evm.pc] = some op →
        Gives (StepRefund evm.substate.refundCounter) (step g evm)) : SameRefund f g op := by
  intro a b hpc hop agree _ _ r r' hr hr'
  obtain ⟨hpc', hop'⟩ := ofByte_agree hfg agree hpc hop
  exact (hf a hpc hop r hr).trans
    ((agree.substate.refundCounter trivial).trans (hg b hpc' hop' r' hr').symm)

theorem step_refund_call [Early fork] {op : Op} {kind : CallKind} (hk : callKind op = some kind)
    (hpc : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op) :
    Gives (StepRefund evm.substate.refundCounter) (step fork evm) := by
  obtain ⟨h1, h2⟩ := callInstruction_of_kind hk (Gas.since_of_ofByte hop)
  simp only [step, stepWith, hpc, dite_true, hop, h1, h2]
  exact callStep_refund kind rfl

theorem step_refund_selfdestruct [Early fork] (london : .london ≤ fork)
    (hpc : evm.pc < evm.code.size)
    (hop : Op.ofByte fork evm.code[evm.pc] = some .selfdestruct) :
    Gives (StepRefund evm.substate.refundCounter) (step fork evm) := by
  simp only [step, stepWith, hpc, dite_true, hop, id,
    show instruction (Meter := Nat) fork .selfdestruct = some (selfdestructStep fork) from rfl]
  exact .map (selfdestructStep_refund london rfl)

theorem step_refund_prevrandao (hpc : evm.pc < evm.code.size)
    (hop : Op.ofByte fork evm.code[evm.pc] = some .prevrandao) :
    Gives (StepRefund evm.substate.refundCounter) (step fork evm) := by
  by_cases h : .paris ≤ fork
  · simp only [step, stepWith, hpc, dite_true, hop, id, instruction, environmentStep, h]
    exact .map (readFrame_refund rfl _ _)
  · simp only [step, stepWith, hpc, dite_true, hop, id, instruction, environmentStep, h, dite_false]
    exact .map (readNumber_refund rfl _ _)

/-! ## SSTORE -/

/-- The rule for the refund of SSTORE is the same at two forks on the same side of Istanbul, Berlin
and London. -/
theorem sstoreRefund_eq [Early f] [Early g] (istanbul : .istanbul ≤ f ↔ .istanbul ≤ g)
    (berlin : .berlin ≤ f ↔ .berlin ≤ g) (london : .london ≤ f ↔ .london ≤ g) (o c n : U256) :
    sstoreRefund f o c n = sstoreRefund g o c n := by
  by_cases h : .istanbul ≤ f
  · have h' := istanbul.mp h
    have old : ∀ {x : Fork}, x ≤ .istanbul → x ≤ f ∧ x ≤ g := fun hx =>
      ⟨Nat.le_trans hx h, Nat.le_trans hx h'⟩
    simp only [sstoreRefund, sstoreCase, storageClearRefund, sstoreReadCost, sstoreResetCost,
      sloadCost, ge_iff_le, h, h', berlin, london, not_glamsterdam, old, ↓reduceIte]
  · have h' : ¬.istanbul ≤ g := fun k => h (istanbul.mpr k)
    simp only [sstoreRefund, sstoreCase, storageClearRefund, ge_iff_le, h, h', london,
      not_glamsterdam, ↓reduceIte, Bool.false_eq_true]

end EvmComputer.Behavior
