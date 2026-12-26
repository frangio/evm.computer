module

public import EvmComputer.Behavior.Meaning
public import EvmComputer.Gas.Steps

/-!
# Steps from agreeing frames

The parts that instructions are made of keep frames in agreement, and `ResultAgree` passes
through `bind`. So an instruction with no other fork rule than its price behaves the same at two
forks.
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork Address U256 Bytes32)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open Gas (Early not_glamsterdam)

variable {f g : Fork} {ρ : Prop} {σ : TransactionState → TransactionState → Prop}
variable {M N : Type} [GasMeter M] [GasMeter N] [LawfulGasMeter M] [LawfulGasMeter N]

/-! ## Results -/

namespace ResultAgree

variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem ok {a : α} {b : β} (h : R a b) : ResultAgree R (.ok a) (.ok b) :=
  .inr (.inr (.inr ⟨a, b, rfl, rfl, h⟩))

theorem error (e : EvmError) : ResultAgree R (.error e) (.error e) :=
  .inr (.inr (.inl ⟨e, rfl, rfl⟩))

theorem bind {x : Except EvmError α} {y : Except EvmError β} {k : α → Except EvmError γ}
    {l : β → Except EvmError δ} (h : ResultAgree R x y)
    (next : ∀ a b, R a b → ResultAgree S (k a) (l b)) : ResultAgree S (x >>= k) (y >>= l) := by
  rcases h with rfl | rfl | ⟨e, rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact error e
  · exact next a b h

theorem mono {R' : α → β → Prop} {x : Except EvmError α} {y : Except EvmError β}
    (h : ResultAgree R x y) (weaker : ∀ a b, R a b → R' a b) : ResultAgree R' x y := by
  rcases h with h | h | h | ⟨a, b, hx, hy, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨a, b, hx, hy, weaker a b h⟩))

/-- A value that both sides compute the same. -/
theorem of_eq {x y : Except EvmError α} (h : x = y) : ResultAgree Eq x y := by
  subst h
  cases x with
  | error e => exact error e
  | ok a => exact ok rfl

end ResultAgree

/-! ## Frames -/

theorem StateAgree.refl (s : TransactionState) : StateAgree f g s s := .inl rfl

theorem FrameAgree.weaken {a : Evm f M} {b : Evm g N} (h : FrameAgree Eq ρ a b) :
    FrameAgree (StateAgree f g) ρ a b :=
  { h with state := .inl h.state }

theorem FrameAgree.next {a : Evm f M} {b : Evm g N} (h : FrameAgree (StateAgree f g) ρ a b) :
    NextAgree ρ a b := ⟨h.substate.refundCounter, fun _ => h⟩

/-- A pair of a value and a frame agrees when the values are equal and the frames agree. -/
abbrev WithFrame (σ : TransactionState → TransactionState → Prop) (ρ : Prop) {α : Type}
    (x : α × Evm f M) (y : α × Evm g N) : Prop :=
  x.1 = y.1 ∧ FrameAgree σ ρ x.2 y.2

variable {a : Evm f M} {b : Evm g N}

theorem popWord_agree (h : FrameAgree σ ρ a b) :
    ResultAgree (WithFrame σ ρ) (popWord a) (popWord b) := by
  unfold popWord
  rw [h.stack]
  refine (ResultAgree.of_eq rfl).bind fun x y e => ?_
  subst e
  exact .ok ⟨rfl, { h with stack := rfl }⟩

theorem pushWord_agree (h : FrameAgree σ ρ a b) (x : U256) :
    ResultAgree (FrameAgree σ ρ) (pushWord a x) (pushWord b x) := by
  unfold pushWord
  rw [h.stack]
  refine (ResultAgree.of_eq rfl).bind fun x y e => ?_
  subst e
  exact .ok { h with stack := rfl }

theorem advance_agree (h : FrameAgree σ ρ a b) (n : Nat := 1) :
    FrameAgree σ ρ (advance a n) (advance b n) :=
  { h with pc := by simp only [advance, h.pc] }

/-- Two charges, of any amounts: either runs out of gas, or both frames go on. -/
theorem chargeGas_agree (h : FrameAgree σ ρ a b) (m n : Nat) :
    ResultAgree (FrameAgree σ ρ) (chargeGas a m) (chargeGas b n) := by
  unfold chargeGas
  cases h1 : GasMeter.charge a.gas m with
  | error e => cases LawfulGasMeter.charge_error h1; exact .inl rfl
  | ok x =>
    cases h2 : GasMeter.charge b.gas n with
    | error e => cases LawfulGasMeter.charge_error h2; exact .inr (.inl rfl)
    | ok y => exact .ok { h with }

theorem chargeStateGas_agree (h : FrameAgree σ ρ a b) (m n : Nat) :
    ResultAgree (FrameAgree σ ρ) (chargeStateGas a m) (chargeStateGas b n) := by
  unfold chargeStateGas
  cases h1 : GasMeter.chargeState a.gas m with
  | error e => cases LawfulGasMeter.chargeState_error h1; exact .inl rfl
  | ok x =>
    cases h2 : GasMeter.chargeState b.gas n with
    | error e => cases LawfulGasMeter.chargeState_error h2; exact .inr (.inl rfl)
    | ok y => exact .ok { h with }

theorem chargeGasAndMemory_agree (h : FrameAgree σ ρ a b) (m n : Nat) (ranges) :
    ResultAgree (FrameAgree σ ρ) (chargeGasAndMemory a m ranges)
      (chargeGasAndMemory b n ranges) := by
  unfold chargeGasAndMemory
  refine (chargeGas_agree h _ _).bind fun a' b' h' => .ok ?_
  exact { h' with memory := by simp only [h'.memory, h.memory] }

theorem refill_agree (h : FrameAgree σ ρ a b) (m n : Nat) :
    FrameAgree σ ρ (refillStateGas a m) (refillStateGas b n) := { h with }

theorem recordAccountRead_agree (h : FrameAgree Eq ρ a b) (x : Address) :
    FrameAgree Eq ρ (recordAccountRead a x) (recordAccountRead b x) :=
  { h with state := by simp only [recordAccountRead, h.state] }

theorem recordStorageRead_agree (h : FrameAgree Eq ρ a b) (x : Address) (k : Bytes32) :
    FrameAgree Eq ρ (recordStorageRead a x k) (recordStorageRead b x k) :=
  { h with state := by simp only [recordStorageRead, h.state] }

/-- The access joins the accessed set at the forks that have one. -/
theorem accessAddress_agree (h : FrameAgree σ ρ a b) (x : Address) :
    FrameAgree σ ρ (accessAddress a x).2 (accessAddress b x).2 := by
  have s := h.substate
  unfold accessAddress
  by_cases hf : .berlin ≤ f <;> by_cases hg : .berlin ≤ g <;>
    simp only [ge_iff_le, hf, hg, ↓reduceIte] <;>
    first
    | exact h
    | exact { h with substate := { s with
        accessedAddresses := fun h1 h2 => by
          first | exact absurd h1 hf | exact absurd h2 hg | simp only [s.accessedAddresses h1 h2] } }

theorem accessStorageKey_agree (h : FrameAgree σ ρ a b) (x : Address) (k : Bytes32) :
    FrameAgree σ ρ (accessStorageKey a x k).2 (accessStorageKey b x k).2 := by
  have s := h.substate
  unfold accessStorageKey
  by_cases hf : .berlin ≤ f <;> by_cases hg : .berlin ≤ g <;>
    simp only [ge_iff_le, hf, hg, ↓reduceIte] <;>
    first
    | exact h
    | exact { h with substate := { s with
        accessedStorageKeys := fun h1 h2 => by
          first
          | exact absurd h1 hf | exact absurd h2 hg | simp only [s.accessedStorageKeys h1 h2] } }

theorem checkGas_early {fork : Fork} [Early fork] (evm : Evm fork M) (n : Nat) :
    checkGas evm n = .ok () := by
  simp [checkGas, not_glamsterdam, pure, Except.pure]

/-- Two checks of the gas left: either runs out of gas, or both frames go on. -/
theorem checkGas_agree (a : Evm f M) (b : Evm g N) (m n : Nat) :
    ResultAgree (fun _ _ => True) (checkGas a m) (checkGas b n) := by
  unfold checkGas
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  · exact .ok trivial

theorem exceptionalHalt_agree (h : FrameAgree σ ρ a b) (e : EvmError) :
    FrameAgree σ ρ (exceptionalHalt a e) (exceptionalHalt b e) :=
  { h with running := rfl, output := rfl, error := rfl }

/-! ## Results that may run out of gas

An instruction that records a read of the state ends in a frame that halted, rather than in an
error, when it fails after the read (`keepReads`). So it runs out of gas in two ways. -/

/-- Two results agree, unless `p` says that the first runs out of gas, or `q` that the second
does. -/
def EndsAgree {α β : Type} (p : Except EvmError α → Prop) (q : Except EvmError β → Prop)
    (R : α → β → Prop) (x : Except EvmError α) (y : Except EvmError β) : Prop :=
  p x ∨ q y ∨ ResultAgree R x y

namespace EndsAgree

variable {α β γ δ : Type} {p : Except EvmError α → Prop} {q : Except EvmError β → Prop}
  {R : α → β → Prop} {S : γ → δ → Prop}

theorem of_result {x : Except EvmError α} {y : Except EvmError β} (h : ResultAgree R x y) :
    EndsAgree p q R x y := .inr (.inr h)

theorem bind (hp : p (.error .outOfGas)) (hq : q (.error .outOfGas)) {x : Except EvmError γ}
    {y : Except EvmError δ} {k : γ → Except EvmError α} {l : δ → Except EvmError β}
    (h : ResultAgree S x y) (next : ∀ a b, S a b → EndsAgree p q R (k a) (l b)) :
    EndsAgree p q R (x >>= k) (y >>= l) := by
  rcases h with rfl | rfl | ⟨e, rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩
  · exact .inl hp
  · exact .inr (.inl hq)
  · exact of_result (.error e)
  · exact next a b h

/-- Both sides keep their reads: from agreeing frames, the frames that halt with the same error are
related. -/
theorem keepReads {a : Evm f M} {b : Evm g N} {halted : Evm f M → α} {halted' : Evm g N → β}
    (hp : ∀ x, p x → p (EthLib.Execution.Evm.keepReads a halted x)) (hq : ∀ x, q x → q (EthLib.Execution.Evm.keepReads b halted' x))
    (hp' : p (.error .outOfGas)) (hq' : q (.error .outOfGas))
    (hR : ∀ e, R (halted (exceptionalHalt a e)) (halted' (exceptionalHalt b e)))
    {x : Except EvmError α} {y : Except EvmError β} (h : EndsAgree p q R x y) :
    EndsAgree p q R (EthLib.Execution.Evm.keepReads a halted x) (EthLib.Execution.Evm.keepReads b halted' y) := by
  rcases h with h | h | h | h | ⟨e, rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩
  · exact .inl (hp x h)
  · exact .inr (.inl (hq y h))
  · exact .inl (hp x (h ▸ hp'))
  · exact .inr (.inl (hq y (h ▸ hq')))
  · simp only [EthLib.Execution.Evm.keepReads]
    by_cases ha : e.aborts = true
    · simp only [ha, ↓reduceIte]
      exact of_result (.error e)
    · simp only [ha, ↓reduceIte]
      exact of_result (.ok (hR e))
  · exact of_result (.ok h)

end EndsAgree

/-! ## Instructions -/

/-- An instruction runs out of gas: it fails so, or it gives a frame that halted so. -/
def RanOut {fork : Fork} : Except EvmError (Evm fork M) → Prop
  | .error e => e = .outOfGas
  | .ok after => after.error = some .outOfGas

theorem RanOut.keepReads {fork : Fork} (a : Evm fork M) (x : Except EvmError (Evm fork M))
    (h : RanOut x) : RanOut (EthLib.Execution.Evm.keepReads a id x) := by
  cases x with
  | ok => exact h
  | error e => cases h; rfl

/-- `EndsAgree.bind` for instructions. -/
theorem EndsAgree.thenAgree {γ δ : Type} {S : γ → δ → Prop} {R : Evm f M → Evm g N → Prop}
    {x : Except EvmError γ} {y : Except EvmError δ} {k : γ → Except EvmError (Evm f M)}
    {l : δ → Except EvmError (Evm g N)} (h : ResultAgree S x y)
    (next : ∀ a b, S a b → EndsAgree RanOut RanOut R (k a) (l b)) :
    EndsAgree RanOut RanOut R (x >>= k) (y >>= l) :=
  .bind (p := RanOut) (q := RanOut) rfl rfl h next

theorem OutOfGas.keepReads {fork : Fork} (a : Evm fork M)
    (x : Except EvmError (StepResult fork M)) (h : OutOfGas x) :
    OutOfGas (EthLib.Execution.Evm.keepReads a .next x) := by
  cases x with
  | ok => exact h
  | error e => cases h; rfl

/-- Two instructions, at `f` and at `g`, agree: from agreeing frames, unless one of them runs out of
gas, they give next frames that agree. -/
def InstructionAgree (ρ : Prop) (r : Evm f M → Except EvmError (Evm f M))
    (r' : Evm g N → Except EvmError (Evm g N)) : Prop :=
  ∀ a b, FrameAgree Eq ρ a b → EndsAgree RanOut RanOut (NextAgree ρ) (r a) (r' b)

/-- Instructions that keep frames in agreement agree. -/
theorem InstructionAgree.of_frames {r : Evm f M → Except EvmError (Evm f M)}
    {r' : Evm g N → Except EvmError (Evm g N)}
    (h : ∀ a b, FrameAgree Eq ρ a b → ResultAgree (FrameAgree Eq ρ) (r a) (r' b)) :
    InstructionAgree ρ r r' :=
  fun a b agree => .of_result ((h a b agree).mono fun _ _ h => h.weaken.next)

/-- The opcode of the frame at `f` is the opcode of an agreeing frame at a later fork. -/
theorem ofByte_agree {op : Op} (hfg : f ≤ g) (h : FrameAgree σ ρ a b) (hpc : a.pc < a.code.size)
    (hop : Op.ofByte f a.code[a.pc] = some op) :
    ∃ hpc' : b.pc < b.code.size, Op.ofByte g b.code[b.pc] = some op := by
  have hc := h.code
  have hp := h.pc
  refine ⟨by rw [← hc, ← hp]; exact hpc, ?_⟩
  have : b.code[b.pc]'(by rw [← hc, ← hp]; exact hpc) = a.code[a.pc] := by simp only [hc, hp]
  rw [this]
  simp only [Op.ofByte, Option.filter_eq_some_iff, decide_eq_true_eq] at hop ⊢
  exact ⟨hop.1, Nat.le_trans hop.2 hfg⟩

theorem outOfGas_next {fork : Fork} {x : Except EvmError (Evm fork M)} :
    OutOfGas (StepResult.next <$> x) ↔ RanOut x := by
  cases x <;> rfl

/-- The step of an opcode runs its instruction. -/
theorem step_instruction {fork : Fork} {op : Op} {a : Evm fork M}
    {r : Evm fork M → Except EvmError (Evm fork M)} (hpc : a.pc < a.code.size)
    (hop : Op.ofByte fork a.code[a.pc] = some op) (hr : instruction fork op = some r) :
    step fork a = StepResult.next <$> r a := by
  simp only [step, stepWith, hpc, dite_true, hop, hr, id]

/-- Two instructions that agree on two frames give steps that agree. -/
theorem steps_of_ends {r : Except EvmError (Evm f M)} {r' : Except EvmError (Evm g N)}
    (h : EndsAgree RanOut RanOut (NextAgree ρ) r r') :
    OutOfGas (StepResult.next <$> r) ∨ OutOfGas (StepResult.next <$> r') ∨
      ResultAgree (StepAgree ρ) (StepResult.next <$> r) (StepResult.next <$> r') := by
  rcases h with h | h | h | h | ⟨e, rfl, rfl⟩ | ⟨x, y, rfl, rfl, hxy⟩
  · exact .inl (outOfGas_next.mpr h)
  · exact .inr (.inl (outOfGas_next.mpr h))
  · exact .inl (outOfGas_next.mpr (h ▸ rfl))
  · exact .inr (.inl (outOfGas_next.mpr (h ▸ rfl)))
  · exact .inr (.inr (.error e))
  · exact .inr (.inr (.ok hxy))

/-- An opcode with instructions that agree has steps that agree. -/
theorem sameStep_of_instruction {op : Op} (hfg : f ≤ g)
    {r : Evm f M → Except EvmError (Evm f M)} {r' : Evm g N → Except EvmError (Evm g N)}
    (hf : instruction f op = some r) (hg : instruction g op = some r')
    (h : InstructionAgree ρ r r') : SameStep ρ f g op M N := by
  intro a b hpc hop agree
  obtain ⟨hpc', hop'⟩ := ofByte_agree hfg agree hpc hop
  rw [step_instruction hpc hop hf, step_instruction hpc' hop' hg]
  exact (steps_of_ends (h a b agree)).imp_right (·.imp_right .inr)

end EvmComputer.Behavior
