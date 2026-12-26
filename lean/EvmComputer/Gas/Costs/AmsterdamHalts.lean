module

public import EvmComputer.Gas.Costs.AmsterdamCreate

/-!
# Error conditions at Glamsterdam

When each opcode halts at Glamsterdam, with proofs that EthLib's interpreter halts exactly then.

A step pays its execution gas out of the gas left, and then its state gas out of the reservoir and,
past it, out of the gas left. So a step that pays state gas needs
`execution + max(0, state − reservoir)` of gas left (`withState`).
-/

@[expose] public section

namespace EvmComputer.Gas.Amsterdam

open EthLib.Base (Fork U256 Address toAddressMasked bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open StateCosts (ok_bind popWord_of_pos pushWord_ok pop_lt)

/-! ## Steps that halt and steps that go on -/

/-- The result of a step at Glamsterdam. -/
abbrev Result := Except EvmError (StepResult .glamsterdam StateGasMeter)

/-- A step goes on: it aborts the whole run, or starts a child, or gives a frame without an error. -/
def Goes (r : Result) : Prop :=
  (∃ e, r = .error e ∧ e.aborts = true) ∨ ∃ s, r = .ok s ∧ ∀ after, s = .next after → after.error = none

/-- An opcode that halts when `need` or `cond` says so, and goes on otherwise. -/
theorem haltsIff_of_step {op : Op} {need cond : Expr}
    (h : ∀ (evm : Frame) (hpc : evm.pc < evm.code.size),
      Op.ofByte .glamsterdam evm.code[evm.pc] = some op → evm.memory.size % 32 = 0 →
        evm.error = none → StackFits op evm →
        (∀ e, step .glamsterdam evm = .error e → e.aborts = false) →
        let short := (evm.gas.gasLeft : Int) < need.eval (envOf (addressOperand op) evm 0) ∨
          cond.eval (envOf (addressOperand op) evm 0) ≠ 0
        (short → Halts (step .glamsterdam evm)) ∧ (¬short → Goes (step .glamsterdam evm))) :
    HaltsIff .glamsterdam op need cond StateGasMeter := by
  refine ⟨since_le op, fun evm hpc hop hm he hf hab => ?_⟩
  obtain ⟨h1, h2⟩ := h evm hpc hop hm he hf hab
  refine ⟨fun hh => ?_, h1⟩
  by_contra hn
  rcases h2 hn with ⟨e, hr, ha⟩ | ⟨s, hr, hs⟩
  · rw [hab e hr] at ha; cases ha
  · rw [hr] at hh
    rcases hh with ⟨_, h, -⟩ | ⟨after, e, h, he', -⟩
    · cases h
    · cases h; rw [hs after rfl] at he'; cases he'

/-- `haltsIff_of_step` for an opcode whose instruction is `run`. -/
theorem haltsIff_of_run {op : Op} {need cond : Expr} {run : Frame → Except EvmError Frame}
    (hrun : instruction .glamsterdam op = some run)
    (h : ∀ evm : Frame, evm.memory.size % 32 = 0 → evm.error = none → StackFits op evm →
      let short := (evm.gas.gasLeft : Int) < need.eval (envOf (addressOperand op) evm 0) ∨
        cond.eval (envOf (addressOperand op) evm 0) ≠ 0
      (short → Halts (StepResult.next <$> run evm)) ∧ (¬short → Goes (StepResult.next <$> run evm))) :
    HaltsIff .glamsterdam op need cond StateGasMeter := by
  refine haltsIff_of_step fun evm hpc hop hm he hf _ => ?_
  have hstep : step .glamsterdam evm = (StepResult.next <$> run evm) := by
    simp only [step, stepWith, hpc, dite_true, hop, hrun, id]
  rw [hstep]
  exact h evm hm he hf

theorem halts_error {e : EvmError} (h : e.aborts = false) :
    Halts (Meter := StateGasMeter) (StepResult.next (fork := .glamsterdam) <$> .error e) :=
  .inl ⟨e, rfl, h⟩

/-- A halt that keeps the reads of the frame is a halt. -/
theorem halts_keep {evm : Frame} {e : EvmError} (h : e.aborts = false) (hr : e ≠ .revert) :
    Halts (StepResult.next <$> keepReads evm id (.error e)) := by
  refine .inr ⟨exceptionalHalt evm e, e, ?_, rfl, hr⟩
  simp only [keepReads, h, Bool.false_eq_true, ↓reduceIte]; rfl

theorem goes_ok {after : Frame} (h : after.error = none) : Goes (StepResult.next <$> .ok after) :=
  .inr ⟨_, rfl, fun _ h' => by cases h'; exact h⟩

theorem goes_abort {e : EvmError} (h : e.aborts = true) :
    Goes (StepResult.next <$> (.error e : Except EvmError Frame)) := .inl ⟨e, rfl, h⟩

theorem goes_keep {evm : Frame} {r : Except EvmError Frame} (h : Goes (StepResult.next <$> r)) :
    Goes (StepResult.next <$> keepReads evm id r) := by
  cases r with
  | ok a => exact h
  | error e =>
    rcases h with ⟨e', h, ha⟩ | ⟨_, h, -⟩
    · cases h
      exact .inl ⟨e, by simp only [keepReads, ha, ↓reduceIte]; rfl, ha⟩
    · cases h

/-- A read or a write of the state fails only with an error that aborts the run. -/
theorem goes_state {α : Type} {x : Except EthLib.Execution.State.StateError α}
    {f : α → Except EvmError Frame} (h : ∀ a, Goes (StepResult.next <$> f a)) :
    Goes (StepResult.next <$> (x.mapError EvmError.state >>= f)) := by
  cases x with
  | error e => exact goes_abort rfl
  | ok a => exact h a

theorem chargeGas_short {evm : Frame} {n : Nat} (h : evm.gas.gasLeft < n) :
    chargeGas evm n = .error .outOfGas := by
  simp [chargeGas, GasMeter.charge, StateGasMeter.charge, h, bind, Except.bind]

theorem chargeGas_fits {evm : Frame} {n : Nat} (h : n ≤ evm.gas.gasLeft) :
    chargeGas evm n = .ok { evm with gas := { evm.gas with gasLeft := evm.gas.gasLeft - n } } := by
  simp [chargeGas, GasMeter.charge, StateGasMeter.charge, Nat.not_lt.mpr h, bind, Except.bind, pure,
    Except.pure]

theorem chargeStateGas_short {evm : Frame} {n : Nat} (h : evm.gas.reservoir + evm.gas.gasLeft < n) :
    chargeStateGas evm n = .error .outOfGas := by
  have h1 : ¬n ≤ evm.gas.reservoir := by omega
  simp [chargeStateGas, GasMeter.chargeState, StateGasMeter.chargeState, h1, Nat.not_le.mpr h, bind,
    Except.bind]

theorem chargeStateGas_fits {evm : Frame} {n : Nat} (h : n ≤ evm.gas.reservoir + evm.gas.gasLeft) :
    ∃ gas, chargeStateGas evm n = .ok { evm with gas } := by
  by_cases h1 : n ≤ evm.gas.reservoir <;>
    simp [chargeStateGas, GasMeter.chargeState, StateGasMeter.chargeState, h1, h, bind, Except.bind,
      pure, Except.pure]

/-- The gas left is short of `withState` exactly when it is short of the execution gas, or what is left
after that and the reservoir are short of the state gas. -/
theorem withState_short {evm : Frame} {env : Env} {x s : Expr} {F S : Nat}
    (hr : env .reservoir = evm.gas.reservoir) (hx : x.eval env = F) (hs : s.eval env = S) :
    (evm.gas.gasLeft : Int) < (withState x s).eval env ↔
      evm.gas.gasLeft < F ∨ evm.gas.reservoir + (evm.gas.gasLeft - F) < S := by
  have : (withState x s).eval env = F + max 0 ((S : Int) - evm.gas.reservoir) := by
    show x.eval env + max ((0 : Nat) : Int) (s.eval env - (env .reservoir : Int)) = _
    rw [hx, hs, hr]; rfl
  rw [this]; omega

/-- An opcode without a condition of its own, which pays `n`, halts when the gas left is short of it. -/
theorem halts_of_price {evm : Frame} {env : Env} {n : Nat} {r : Result}
    (short : evm.gas.gasLeft < n → Halts r) (fits : n ≤ evm.gas.gasLeft → Goes r) :
    ((evm.gas.gasLeft : Int) < (n : Int) ∨ (Expr.num 0).eval env ≠ 0 → Halts r) ∧
      (¬((evm.gas.gasLeft : Int) < (n : Int) ∨ (Expr.num 0).eval env ≠ 0) → Goes r) := by
  have zero : (Expr.num 0).eval env = 0 := rfl
  rw [zero]
  exact ⟨fun h => short (by omega), fun h => fits (by omega)⟩

theorem checkGas_short {evm : Frame} {n : Nat} (h : evm.gas.gasLeft < n) :
    checkGas evm n = .error .outOfGas := by
  have hg : Fork.glamsterdam ≥ .glamsterdam := Nat.le_refl _
  exact ite_eq_left (show Fork.glamsterdam ≥ .glamsterdam ∧ GasMeter.gasLeft evm.gas < n from ⟨hg, h⟩)

theorem checkGas_fits {evm : Frame} {n : Nat} (h : n ≤ evm.gas.gasLeft) : checkGas evm n = .ok () :=
  ite_eq_right fun h' : Fork.glamsterdam ≥ .glamsterdam ∧ evm.gas.gasLeft < n => by omega

/-- A charge of execution gas and then of state gas fails when either is short. -/
theorem pay_short {evm : Frame} {F S : Nat} {α : Type} {k : Frame → Except EvmError α}
    (h : evm.gas.gasLeft < F ∨ evm.gas.reservoir + (evm.gas.gasLeft - F) < S) :
    (chargeGas evm F >>= fun e => chargeStateGas e S >>= k) = .error .outOfGas := by
  by_cases hF : evm.gas.gasLeft < F
  · rw [chargeGas_short hF]; rfl
  · rw [chargeGas_fits (Nat.not_lt.mp hF), ok_bind, chargeStateGas_short (h.resolve_left hF)]; rfl

theorem pay_fits {evm : Frame} {F S : Nat}
    (h : ¬(evm.gas.gasLeft < F ∨ evm.gas.reservoir + (evm.gas.gasLeft - F) < S)) :
    ∃ gas, ∀ {α : Type} (k : Frame → Except EvmError α),
      (chargeGas evm F >>= fun e => chargeStateGas e S >>= k) = k { evm with gas } := by
  obtain ⟨gas, hg⟩ := chargeStateGas_fits (n := S)
    (evm := { evm with gas := { evm.gas with gasLeft := evm.gas.gasLeft - F } })
    (by dsimp only; omega)
  exact ⟨gas, fun k => by rw [chargeGas_fits (by omega), ok_bind, hg, ok_bind]⟩

theorem goes_pay {evm : Frame} {F S : Nat} {k : Frame → Except EvmError Frame}
    (h : ¬(evm.gas.gasLeft < F ∨ evm.gas.reservoir + (evm.gas.gasLeft - F) < S))
    (hk : ∀ gas, Goes (StepResult.next <$> k { evm with gas })) :
    Goes (StepResult.next <$> (chargeGas evm F >>= fun e => chargeStateGas e S >>= k)) := by
  obtain ⟨gas, hpay⟩ := pay_fits h
  rw [hpay]; exact hk gas

/-! ## Accesses -/

theorem balance_halts : HaltsIff .glamsterdam .balance accountAccess (.num 0) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, _⟩ => ?_
  cases hw
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  dsimp only
  rw [accountAccess_eval rfl hs]
  unfold balanceStep
  rw [h1]
  simp only [ok_bind, coldAccount_eq]
  refine halts_of_price (fun h => ?_) (fun h => ?_)
  · rw [chargeGas_short (by exact h)]; exact halts_error rfl
  · rw [chargeGas_fits (by exact h)]
    simp only [ok_bind]
    rw [pushWord_ok (pop_lt hs)]
    exact goes_ok he

theorem extcodehash_halts : HaltsIff .glamsterdam .extcodehash accountAccess (.num 0) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, _⟩ => ?_
  cases hw
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  dsimp only
  rw [accountAccess_eval rfl hs]
  unfold extcodehashStep
  rw [h1]
  simp only [ok_bind, coldAccount_eq]
  refine halts_of_price (fun h => ?_) (fun h => ?_)
  · rw [chargeGas_short (by exact h)]; exact halts_error rfl
  · rw [chargeGas_fits (by exact h)]
    simp only [ok_bind]
    rw [pushWord_ok (pop_lt hs)]
    exact goes_ok he

theorem extcodesize_halts : HaltsIff .glamsterdam .extcodesize codeAccess (.num 0) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, _⟩ => ?_
  cases hw
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  dsimp only
  rw [codeAccess_eval rfl hs]
  unfold extcodesizeStep
  rw [h1]
  simp only [ok_bind, coldAccount_eq]
  refine halts_of_price (fun h => ?_) (fun h => ?_)
  · rw [chargeGas_short (by exact h)]; exact halts_error rfl
  · rw [chargeGas_fits (by exact h)]
    simp only [ok_bind]
    refine goes_state fun code => ?_
    rw [pushWord_ok (pop_lt hs)]
    exact goes_ok he

theorem sload_halts : HaltsIff .glamsterdam .sload sloadExecution (.num 0) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, _⟩ => ?_
  cases hw
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  have key := coldSlot_eq { evm with stack := s } w.toBeBytes
  dsimp only at key ⊢
  rw [sload_eval hs]
  unfold sloadStep
  rw [h1]
  simp only [ok_bind]
  rw [key]
  dsimp only
  refine halts_of_price (fun h => ?_) (fun h => ?_)
  · rw [chargeGas_short (by exact h)]; exact halts_error rfl
  · rw [chargeGas_fits (by exact h)]
    simp only [ok_bind]
    rw [pushWord_ok (pop_lt hs)]
    exact goes_ok he

theorem extcodecopy_halts :
    HaltsIff .glamsterdam .extcodecopy extcodecopyExecution (.num 0) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm hm he ⟨t, l, hw, ht, _⟩ => ?_
  cases hw
  obtain ⟨w, s1, hs1, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  obtain ⟨start, s2, hs2, h2⟩ := popWord_of_pos (evm := { evm with stack := s1 })
    (by simp only [hs1, List.length_cons] at ht ⊢; omega)
  dsimp only at hs2
  obtain ⟨offset, s3, hs3, h3⟩ := popWord_of_pos (evm := { evm with stack := s2 })
    (by simp only [hs1, hs2, List.length_cons] at ht ⊢; omega)
  dsimp only at hs3
  obtain ⟨size, s4, hs4, h4⟩ := popWord_of_pos (evm := { evm with stack := s3 })
    (by simp only [hs1, hs2, hs3, List.length_cons] at ht ⊢; omega)
  dsimp only at hs4 h2 h3 h4 ⊢
  rw [extcodecopy_eval hm (by rw [hs1, hs2, hs3, hs4])]
  unfold extcodecopyStep
  simp only [h1, h2, h3, h4, ok_bind, coldAccount_eq, chargeGasAndMemory]
  refine halts_of_price (fun h => ?_) (fun h => ?_)
  · rw [chargeGas_short (by exact h)]; exact halts_error rfl
  · rw [chargeGas_fits (by exact h)]
    simp only [ok_bind, pure, Except.pure]
    exact goes_state fun code => goes_ok he

/-! ## SSTORE and SELFDESTRUCT -/

private theorem sstoreCond_ne {evm : Frame} :
    (StateCosts.sstoreCond .glamsterdam).eval (envOf (addressOperand .sstore) evm 0) ≠ 0 ↔
      evm.gas.gasLeft ≤ 2300 ∨ evm.message.isStatic = true := by
  have hi : Fork.istanbul ≤ .glamsterdam := by decide
  have hg : envOf (addressOperand .sstore) evm 0 .gasleft = evm.gas.gasLeft := rfl
  have hst : envOf (addressOperand .sstore) evm 0 .static = bit evm.message.isStatic := rfl
  by_cases h : evm.gas.gasLeft ≤ 2300 <;> cases h' : evm.message.isStatic <;>
    simp [StateCosts.sstoreCond, hi, Expr.eval, hg, hst, bit, ofBool, h', h] <;> omega

/-- A write that gets state gas back pays none, and costs less than the 2300 that SSTORE must have. -/
theorem sstoreRefill_cases (o c n : U256) (cold : Bool) : sstoreStateRefill .glamsterdam o c n = 0 ∨
    sstoreCost .glamsterdam o c n cold ≤ 2300 ∧ sstoreStateGas .glamsterdam o c n = 0 := by
  have hi : Fork.istanbul ≤ .glamsterdam := by decide
  have hg : Fork.glamsterdam ≤ .glamsterdam := by decide
  by_cases hr : o = 0 ∧ ¬c = 0 ∧ n = 0
  · obtain ⟨rfl, h, rfl⟩ := hr
    have h : ¬c = 0#256 := h
    have h' : ¬0#256 = c := fun e => h e.symm
    right
    cases cold <;>
      simp [sstoreStateGas, sstoreCost, sstoreCase, hi, h, h', COLD_STORAGE_ACCESS, WARM_ACCESS]
  · left
    have none : (sstoreCase .glamsterdam o c n).refills = false := by
      simp only [sstoreCase, ge_iff_le, hi, hg, ↓reduceIte, true_and, ne_eq]
      exact decide_eq_false hr
    simp [sstoreStateRefill, none]

theorem sstore_halts :
    HaltsIff .glamsterdam .sstore sstoreNeed (StateCosts.sstoreCond .glamsterdam) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, _⟩ => ?_
  cases hw
  obtain ⟨word, s1, hs1, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  obtain ⟨new, s2, hs2, h2⟩ := popWord_of_pos (evm := { evm with stack := s1 })
    (by simp only [hs1, List.length_cons] at ht ⊢; omega)
  dsimp only at hs2 h2 ⊢
  have hs : evm.stack.val = word :: new :: s2.val := by rw [hs1, hs2]
  have key := coldSlot_eq { evm with stack := s2 } word.toBeBytes
  dsimp only at key
  rw [sstoreCond_ne, sstoreNeed, withState_short rfl (sstore_eval hs).1 (sstoreFill_eval hs)]
  unfold sstoreStep
  have hg : Fork.glamsterdam ≥ .glamsterdam := Nat.le_refl _
  have hi : Fork.glamsterdam ≥ .istanbul := by decide
  cases hst : evm.message.isStatic
  case true =>
    simp only [hg, true_and, ↓reduceIte]
    exact ⟨fun _ => halts_error rfl, fun h => absurd (.inr (.inr trivial)) h⟩
  simp only [Bool.false_eq_true, and_false, ↓reduceIte, h1, h2, ok_bind, hi, true_and, or_false]
  by_cases hstip : evm.gas.gasLeft ≤ 2300
  · rw [ite_eq_left (show GasMeter.gasLeft evm.gas ≤ CALL_STIPEND from hstip)]
    exact ⟨fun _ => halts_error rfl, fun h => absurd (.inr hstip) h⟩
  rw [ite_eq_right (show ¬GasMeter.gasLeft evm.gas ≤ CALL_STIPEND from hstip), key]
  dsimp only [recordStorageRead, refillStateGas]
  generalize evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes = o
  generalize evm.state.getStorage evm.message.currentTarget word.toBeBytes = c
  generalize decide (word.toBeBytes ∉
    evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅) = cold
  -- The refill makes no difference: a write that has one costs at most 2100, and no state gas.
  have same : (evm.gas.gasLeft < sstoreCost .glamsterdam o c new cold ∨
        evm.gas.reservoir + (evm.gas.gasLeft - sstoreCost .glamsterdam o c new cold) <
          sstoreStateGas .glamsterdam o c new) ↔
      ((evm.gas.refill (sstoreStateRefill .glamsterdam o c new)).gasLeft <
          sstoreCost .glamsterdam o c new cold ∨
        (evm.gas.refill (sstoreStateRefill .glamsterdam o c new)).reservoir +
          ((evm.gas.refill (sstoreStateRefill .glamsterdam o c new)).gasLeft -
            sstoreCost .glamsterdam o c new cold) < sstoreStateGas .glamsterdam o c new) := by
    rcases sstoreRefill_cases o c new cold with hr | ⟨h1, h2⟩
    · rw [hr]; simp [StateGasMeter.refill]
    · rw [h2]; simp only [StateGasMeter.refill]; omega
  rw [same]
  constructor
  · rintro (h | h)
    · rw [pay_short (by exact h)]
      exact halts_keep rfl (by decide)
    · exact absurd h hstip
  · intro h
    refine goes_keep (goes_pay (fun h' => h (.inl (by exact h'))) fun gas => ?_)
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
    exact goes_state fun st => goes_ok he

theorem selfdestruct_halts : HaltsIff .glamsterdam .selfdestruct selfdestructNeed
    StateCosts.selfdestructCond StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, _⟩ => ?_
  cases hw
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  dsimp only
  have hcond : StateCosts.selfdestructCond.eval (envOf (addressOperand .selfdestruct) evm 0) ≠ 0 ↔
      evm.message.isStatic = true := by
    show ((bit evm.message.isStatic : Nat) : Int) ≠ 0 ↔ _
    cases evm.message.isStatic <;> simp [bit]
  rw [hcond, selfdestructNeed,
    withState_short rfl (selfdestruct_eval hs).1 (selfdestruct_eval hs).2]
  unfold selfdestructStep
  have hg : Fork.glamsterdam ≥ .glamsterdam := Nat.le_refl _
  cases hst : evm.message.isStatic
  case true =>
    simp only [hg, true_and, ↓reduceIte]
    exact ⟨fun _ => halts_error rfl, fun h => absurd (.inr trivial) h⟩
  simp only [Bool.false_eq_true, and_false, ↓reduceIte, h1, ok_bind, or_false, coldAccount_eq,
    recordAccountRead, StateCosts.selfdestructCreatesAccount_record]
  generalize selfdestructCreatesAccount .glamsterdam evm.state evm.message.currentTarget
    (toAddressMasked w) = creates
  generalize decide (toAddressMasked w ∉ evm.substate.accessedAddresses) = cold
  have le : selfdestructCost .glamsterdam cold false ≤ selfdestructCost .glamsterdam cold creates := by
    cases cold <;> cases creates <;> decide
  by_cases hk : evm.gas.gasLeft < selfdestructCost .glamsterdam cold false
  · rw [checkGas_short (by exact hk)]
    exact ⟨fun _ => halts_error rfl, fun h => absurd (.inl (by omega)) h⟩
  rw [checkGas_fits (by exact Nat.not_lt.mp hk)]
  simp only [ok_bind]
  constructor
  · intro h
    rw [pay_short (by exact h)]
    exact halts_keep rfl (by decide)
  · intro h
    refine goes_keep (goes_pay (by exact h) fun gas => ?_)
    simp only [finishSelfdestruct, hst, Bool.false_eq_true, ↓reduceIte]
    exact goes_state fun st => goes_ok he

/-! ## DUPN, SWAPN and EXCHANGE

An immediate byte that encodes no depth halts these too. `HaltsIff` leaves it out, as it leaves out a
short stack: such a byte takes no number of words, so no stack fits it. -/

theorem dupn_halts : HaltsIff .glamsterdam .dupn (.num 3) (.num 0) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, hl⟩ => ?_
  obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.mp hw
  cases h
  have pos : 1 ≤ t := by
    have := (immediateByte evm.code evm.pc).toNat_lt
    unfold decodeSingle at hn
    split at hn
    · cases hn
    · cases hn; omega
  refine halts_of_price (n := 3) (fun h => ?_) (fun h => ?_)
  · unfold dupnStep
    rw [show OPCODE_DUPN = 3 from rfl, chargeGas_short h]; exact halts_error rfl
  · unfold dupnStep
    rw [show OPCODE_DUPN = 3 from rfl, chargeGas_fits h]
    simp only [ok_bind, hn, List.getElem?_eq_getElem (show t - 1 < evm.stack.val.length by omega)]
    rw [pushWord_ok (by show evm.stack.val.length < 1024; omega)]
    exact goes_ok he

theorem exchangeItems_ok {s : Stack} {i j : Nat} (hi : i < s.val.length) (hj : j < s.val.length) :
    ∃ t, exchangeItems s i j = some t := by
  unfold exchangeItems
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  exact ⟨_, rfl⟩

theorem swapn_halts : HaltsIff .glamsterdam .swapn (.num 3) (.num 0) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, hl⟩ => ?_
  obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.mp hw
  cases h
  refine halts_of_price (n := 3) (fun h => ?_) (fun h => ?_)
  · unfold swapnStep
    rw [show OPCODE_SWAPN = 3 from rfl, chargeGas_short h]; exact halts_error rfl
  · unfold swapnStep
    obtain ⟨s, hs⟩ := exchangeItems_ok (s := evm.stack) (i := 0) (j := n) (by omega) (by omega)
    rw [show OPCODE_SWAPN = 3 from rfl, chargeGas_fits h]
    simp only [ok_bind, hn, hs]
    exact goes_ok he

theorem decodePair_lt {x : UInt8} {n m : Nat} (h : decodePair x = some (n, m)) : n < m := by
  have all : ∀ k : Fin 256, ∀ p ∈ decodePair (UInt8.ofNat k.val), p.1 < p.2 := by decide +kernel
  have hx : UInt8.ofNat x.toNat = x := by simp
  exact all ⟨x.toNat, x.toNat_lt⟩ (n, m) (by rw [hx]; exact h)

theorem exchange_halts : HaltsIff .glamsterdam .exchange (.num 3) (.num 0) StateGasMeter := by
  refine haltsIff_of_run rfl fun evm _ he ⟨t, l, hw, ht, hl⟩ => ?_
  obtain ⟨⟨n, m⟩, hn, h⟩ := Option.map_eq_some_iff.mp hw
  cases h
  have lt := decodePair_lt hn
  refine halts_of_price (n := 3) (fun h => ?_) (fun h => ?_)
  · unfold exchangeStep
    rw [show OPCODE_EXCHANGE = 3 from rfl, chargeGas_short h]; exact halts_error rfl
  · unfold exchangeStep
    obtain ⟨s, hs⟩ := exchangeItems_ok (s := evm.stack) (i := n) (j := m) (by omega) (by omega)
    rw [show OPCODE_EXCHANGE = 3 from rfl, chargeGas_fits h]
    simp only [ok_bind, hn, hs]
    exact goes_ok he

end EvmComputer.Gas.Amsterdam
