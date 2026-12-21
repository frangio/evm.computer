import EvmComputer.Gas.Meaning

/-!
# Lemmas about steps

The parts that instructions are made of, and how much gas each takes, for the proofs that each
opcode pays its cost. Every proof of an instruction that runs no child ends with
`means_of_instruction`.
-/

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 bind_ok_iff)
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A charge of the `Nat` meter takes the amount from the gas left. -/
theorem charge_nat {gas after amount : Nat} (h : GasMeter.charge gas amount = .ok after) :
    (after : Int) = gas - amount := by
  simp only [GasMeter.charge] at h
  split at h
  · cases h
  · cases h; omega

/-- An instruction takes exactly `cost` of the frame it starts from: each run that succeeds
leaves `cost evm` less gas. -/
abbrev TakesBy (run : Evm fork Nat → Except EvmError (Evm fork Nat))
    (cost : Evm fork Nat → Int) : Prop :=
  ∀ evm after, run evm = .ok after → (after.gas : Int) = evm.gas - cost evm

/-- A step of an opcode that has an instruction runs that instruction, and starts no child. So the
opcode pays what its instruction takes, with `used` 0. -/
theorem means_of_instruction {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : ∃ run, instruction (Meter := Nat) fork op = some run ∧
      TakesBy run fun evm => e.eval (envOf (addressOperand op) evm 0)) :
    Means fork op e := by
  obtain ⟨run, hrun, hc⟩ := h
  refine ⟨since, ?_, ?_⟩
  · intro evm after hpc hop _ hstep _
    have hb : burned (stepWithCharges fork evm).2 = 0 := by
      simp only [stepWithCharges, stepWith, hpc, dite_true, hop, hrun]; rfl
    rw [hb]
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a =>
      simp only [hr, Functor.map, Except.map] at hstep
      cases hstep
      exact hc evm _ hr
  · intro evm caller message resume hpc hop _ hstep
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a => simp only [hr, Functor.map, Except.map] at hstep; cases hstep

/-! ## Parts of instructions -/

theorem popWord_gas {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : after.gas = evm.gas := by
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

theorem popWord_stack {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : evm.stack.val = x :: after.stack.val := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact Stack.pop_eq_ok_iff.mp h1

theorem pushWord_gas {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) : after.gas = evm.gas := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

theorem chargeGas_gas {evm after : Evm fork Meter} {n : Nat}
    (h : chargeGas evm n = .ok after) : GasMeter.charge evm.gas n = .ok after.gas := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h; exact h1

/-- A charge of the `Nat` meter in a frame takes the amount from its gas left. -/
theorem chargeGas_nat {evm after : Evm fork Nat} {n : Nat}
    (h : chargeGas evm n = .ok after) : (after.gas : Int) = evm.gas - n :=
  charge_nat (chargeGas_gas h)

/-! ## Instructions that pay one price -/

/-- An instruction that takes `n` from every frame. -/
abbrev TakesExactly (run : Evm fork Nat → Except EvmError (Evm fork Nat)) (n : Nat) : Prop :=
  TakesBy run fun _ => n

theorem unaryOp_takes {cost : Nat} {f : U256 → U256} :
    TakesExactly (unaryOp (fork := fork) (Meter := Nat) cost f) cost := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have h2 := chargeGas_nat h2
  rw [popWord_gas h1] at h2
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3]
  exact h2

end EvmComputer.Gas
