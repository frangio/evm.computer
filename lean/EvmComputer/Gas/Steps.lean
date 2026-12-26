module

public import EvmComputer.Gas.Meaning

/-!
# Lemmas about steps

The parts that instructions are made of, and how much gas each takes, for the proofs that each
opcode pays its cost. Every proof of an instruction that runs no child ends with
`means_of_instruction`.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address bind_ok_iff)
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The fork is before Glamsterdam, so it charges no state gas and checks no price before a read. -/
class Early (fork : Fork) : Prop where
  lt : fork < .glamsterdam

instance : Early .fusaka := ⟨by decide⟩

instance : Early gasFork := ⟨by decide⟩

theorem not_glamsterdam [Early fork] : ¬fork ≥ .glamsterdam := Nat.not_le.mpr Early.lt

/-- A byte decodes at a fork only to an opcode that the fork has. -/
theorem since_of_ofByte {byte : UInt8} {op : Op} (h : Op.ofByte fork byte = some op) :
    op.since ≤ fork := by
  simp only [Op.ofByte, Option.filter_eq_some_iff, decide_eq_true_eq] at h
  exact h.2

/-- A fork is from every fork that an earlier bound names. -/
theorem from_earlier {a b : Fork} (h : b ≤ fork) (hab : a ≤ b := by decide) : a ≤ fork :=
  Nat.le_trans hab h

/-- Reduces an `Option.orElse` whose left branch is an `ite` whose condition holds. -/
theorem orElse_ite_pos {α : Type _} {p : Prop} [Decidable p] {a : α} {b : Option α}
    {c : Unit → Option α} (hp : p) : Option.orElse (if p then some a else b) c = some a := by
  simp [hp]

/-- Reduces an `Option.orElse` whose left branch is a `dite` whose condition holds. -/
theorem orElse_dite_pos {α : Type _} {p : Prop} [Decidable p] {a : p → α} {b : ¬p → Option α}
    {c : Unit → Option α} (hp : p) :
    Option.orElse (if h : p then some (a h) else b h) c = some (a hp) := by
  simp [hp]

/-- Reduces an `Option.orElse` whose left branch is a `dite` whose condition fails. -/
theorem orElse_dite_neg {α : Type _} {p : Prop} [Decidable p] {a : p → Option α} {b : ¬p → α}
    {c : Unit → Option α} (hp : ¬p) :
    Option.orElse (if h : p then a h else some (b h)) c = some (b hp) := by
  simp [hp]

/-- Closes `instruction fork op = some _` from `since : op.since ≤ fork`, for one opcode `op`: a
group that adds the opcode at a fork gives its instruction from that fork on. PREVRANDAO has two
instructions, and takes instead whether the fork is from Paris. -/
macro "instruction_from " since:ident : tactic => `(tactic|
  first
  | rfl
  | exact orElse_ite_pos $since
  | exact orElse_dite_pos $since
  | exact orElse_dite_neg $since)

/-- A charge of the `Nat` meter takes the amount from the gas left. -/
theorem charge_nat {gas after amount : Nat} (h : GasMeter.charge gas amount = .ok after) :
    (after : Int) = gas - amount := by
  simp only [GasMeter.charge] at h
  split at h
  · cases h
  · cases h; omega

/-- The meter after a charge of execution gas that it can pay. -/
def paid (meter : Meter) (amount : Nat) : Meter :=
  match GasMeter.charge meter amount with
  | .ok after => after
  | .error _ => meter

/-- A meter whose charges of execution gas are exact: one fails exactly when the gas left is short,
takes the amount from the gas held, and uses no state gas. EthLib's laws of a meter give only a
bound. -/
class ExactGasMeter (Meter : Type) [GasMeter Meter] : Prop where
  charge_eq (meter : Meter) (amount : Nat) : GasMeter.charge meter amount =
    if GasMeter.gasLeft meter < amount then .error .outOfGas else .ok (paid meter amount)
  held {meter after : Meter} {amount : Nat} : GasMeter.charge meter amount = .ok after →
    (GasMeter.gasHeld after : Int) = GasMeter.gasHeld meter - amount
  used {meter after : Meter} {amount : Nat} : GasMeter.charge meter amount = .ok after →
    GasMeter.stateGasUsed after = GasMeter.stateGasUsed meter

instance : ExactGasMeter Nat where
  charge_eq meter amount := by
    by_cases h : meter < amount <;> simp [paid, GasMeter.charge, GasMeter.gasLeft, h]
  held := charge_nat
  used _ := rfl

instance : ExactGasMeter StateGasMeter where
  charge_eq meter amount := by
    by_cases h : meter.gasLeft < amount <;>
      simp [paid, GasMeter.charge, StateGasMeter.charge, GasMeter.gasLeft, h]
  held {meter after amount} h := by
    simp only [GasMeter.charge, StateGasMeter.charge] at h
    split at h
    · cases h
    · cases h; simp only [GasMeter.gasHeld, StateGasMeter.gasHeld]; omega
  used {meter after amount} h := by
    simp only [GasMeter.charge, StateGasMeter.charge] at h
    split at h
    · cases h
    · cases h; rfl

/-- An instruction takes exactly `cost` of the frame it starts from: each run that succeeds
leaves `cost evm` less execution gas. -/
abbrev TakesBy (run : Evm fork Meter → Except EvmError (Evm fork Meter))
    (cost : Evm fork Meter → Int) : Prop :=
  ∀ evm after, run evm = .ok after →
    (GasMeter.gasHeld after.gas : Int) = GasMeter.gasHeld evm.gas - cost evm

/-- A step of an opcode that has an instruction runs that instruction, and starts no child. So the
opcode pays what its instruction takes, with `used` 0. -/
theorem means_of_instruction {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : ∃ run, instruction (Meter := Meter) fork op = some run ∧
      TakesBy run fun evm => e.eval (envOf (addressOperand op) evm 0)) :
    Means fork op e Meter := by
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

omit [GasMeter Meter] in
theorem popWord_gas {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : after.gas = evm.gas := by
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

omit [GasMeter Meter] in
theorem popWord_stack {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : evm.stack.val = x :: after.stack.val := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact Stack.pop_eq_ok_iff.mp h1

omit [GasMeter Meter] in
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

/-- A charge in a frame takes the amount from the execution gas it holds. -/
theorem chargeGas_held [ExactGasMeter Meter] {evm after : Evm fork Meter} {n : Nat}
    (h : chargeGas evm n = .ok after) :
    (GasMeter.gasHeld after.gas : Int) = GasMeter.gasHeld evm.gas - n :=
  ExactGasMeter.held (chargeGas_gas h)

/-! ## Accesses to accounts -/

/-- Whether an access to an account is cold: never before Berlin. -/
abbrev coldAccount (evm : Evm fork Meter) (a : Address) : Bool :=
  decide (.berlin ≤ fork ∧ a ∉ evm.substate.accessedAddresses)

/-- The substate after an access to an account, which joins the accessed set from Berlin. -/
abbrev accessedAccount (evm : Evm fork Meter) (a : Address) : Substate :=
  if .berlin ≤ fork then
    { evm.substate with accessedAddresses := evm.substate.accessedAddresses.insert a }
  else evm.substate

omit [GasMeter Meter] in
theorem accessAddress_eq (evm : Evm fork Meter) (a : Address) :
    accessAddress evm a = (coldAccount evm a, { evm with substate := accessedAccount evm a }) := by
  by_cases h : .berlin ≤ fork <;> simp [accessAddress, coldAccount, accessedAccount, h]

/-! ## Instructions that pay one price -/

/-- An instruction that takes `n` from every frame. -/
abbrev TakesExactly (run : Evm fork Meter → Except EvmError (Evm fork Meter)) (n : Nat) : Prop :=
  TakesBy run fun _ => n

theorem unaryOp_takes [ExactGasMeter Meter] {cost : Nat} {f : U256 → U256} :
    TakesExactly (unaryOp (fork := fork) (Meter := Meter) cost f) cost := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have h2 := chargeGas_held h2
  rw [popWord_gas h1] at h2
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3]
  exact h2

end EvmComputer.Gas
