import EvmComputer.Formula.Precompiles
import EvmComputer.Formula.Proofs.Agreement
import Mathlib.Tactic.Linarith

namespace EvmComputer.Formula

open EthLib.Base (Fork)
open Precompiles (envOf read gasCost gasCost_priceIs)

section Names

variable (reads : Reads Read)

theorem name_max (a b : Int) : Name.value reads (.short .max) ![a, b] = Max.max a b :=
  Expr.value_max ..

theorem name_ceilDiv (a b : Int) : Name.value reads (.short .ceilDiv) ![a, b] = -Int.fdiv (-a) b :=
  Expr.value_ceilDiv ..

end Names

structure PriceAgrees (cost : Cost n) (old : Gas.Expr) : Prop where
  gas (reads : Reads Read) (xs : List Nat) : cost.gasPaid (fun _ _ => Name.value reads)
    (.ofOperands fun i => ((xs.getD i 0 : Nat) : Int)) = old.eval (envOf xs)
  refund (reads : Reads Name) (env) : cost.refund reads env = 0
  state (reads : Reads Name) (env) : cost.statePaid reads env = 0

def PriceRow (fork : Fork) (address : Nat) : Prop := ∃ cost old,
  precompileCostAt fork address = some cost ∧ gasCost fork address = some old ∧ PriceAgrees cost old

macro "evaluate_price" : tactic => `(tactic|
  simp only [Cost.gasPaid, Cost.refund, Cost.statePaid, Expr.added, Expr.value,
    Var.value, args₀, args₁, args₂, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    Binary.apply, Env.ofOperands, reduceCtorEq, ite_false, ite_true, Int.zero_add,
    Int.add_zero, ite_self, name_max, name_ceilDiv, fdiv_ofNat, Fin.val_zero, Fin.val_succ,
    Nat.zero_add, Nat.reduceAdd, cast_ofNat, Gas.Expr.eval, envOf, Gas.ofBool, fact_ne,
    decide_eq_true_eq])

elab "fix_price_arity" : tactic => do
  let goal ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some arity ← (Lean.Meta.evalNat (← Lean.Meta.reduce (goal.getArg! 0))).run |
    throwError "no arity"
  let args := goal.getAppArgs.set! 0 (Lean.mkNatLit arity)
  Lean.Elab.Tactic.replaceMainGoal
    [← (← Lean.Elab.Tactic.getMainGoal).change (Lean.mkAppN goal.getAppFn args)]

macro "price_row" fork:term:max address:num : tactic => `(tactic| (
  refine ⟨_, _, found% (precompileCostAt $fork $address), reduced% (gasCost $fork $address), ?_⟩
  fix_price_arity
  constructor
  · intro reads xs; evaluate_price; try first | omega | grind
  · intro reads env; evaluate_price
  · intro reads env; evaluate_price))

set_option maxRecDepth 100000
theorem precompile1_frontier : PriceRow .frontier 1 := by price_row .frontier 1
theorem precompile2_frontier : PriceRow .frontier 2 := by price_row .frontier 2
theorem precompile3_frontier : PriceRow .frontier 3 := by price_row .frontier 3
theorem precompile4_frontier : PriceRow .frontier 4 := by price_row .frontier 4
theorem precompile5_byzantium : PriceRow .byzantium 5 := by price_row .byzantium 5
theorem precompile6_byzantium : PriceRow .byzantium 6 := by price_row .byzantium 6
theorem precompile7_byzantium : PriceRow .byzantium 7 := by price_row .byzantium 7
theorem precompile8_byzantium : PriceRow .byzantium 8 := by price_row .byzantium 8
theorem precompile6_istanbul : PriceRow .istanbul 6 := by price_row .istanbul 6
theorem precompile7_istanbul : PriceRow .istanbul 7 := by price_row .istanbul 7
theorem precompile8_istanbul : PriceRow .istanbul 8 := by price_row .istanbul 8
theorem precompile9_istanbul : PriceRow .istanbul 9 := by price_row .istanbul 9
theorem precompile5_berlin : PriceRow .berlin 5 := by price_row .berlin 5
theorem precompile10_dencun : PriceRow .dencun 10 := by price_row .dencun 10
theorem precompile11_pectra : PriceRow .pectra 11 := by price_row .pectra 11
theorem precompile13_pectra : PriceRow .pectra 13 := by price_row .pectra 13
theorem precompile15_pectra : PriceRow .pectra 15 := by price_row .pectra 15
theorem precompile16_pectra : PriceRow .pectra 16 := by price_row .pectra 16
theorem precompile17_pectra : PriceRow .pectra 17 := by price_row .pectra 17
theorem precompile5_fusaka : PriceRow .fusaka 5 := by
  refine ⟨_, _, found% (precompileCostAt .fusaka 5), reduced% (gasCost .fusaka 5), ?_⟩
  fix_price_arity
  refine ⟨fun reads xs => ?_, fun reads env => by evaluate_price, fun reads env => by evaluate_price⟩
  evaluate_price
  congr 2
  obtain ⟨length, h⟩ : ∃ length, Max.max ((xs.getD 0 0 : Nat) : Int) (xs.getD 2 0 : Nat) = length :=
    ⟨_, rfl⟩
  simp only [h]
  clear h
  by_cases h : 32 < length
  · have words : 5 ≤ -(-length / 8) := by omega
    generalize -(-length / 8) = w at words ⊢
    have : 16 ≤ 2 * w * w := by nlinarith
    simp only [h, ite_true, Bool.false_eq_true, ite_false, decide_true]
    omega
  · simp [h]
theorem precompile256_fusaka : PriceRow .fusaka 256 := by price_row .fusaka 256

theorem PriceRow.move (row : PriceRow since a) (_ : since ≤ fork)
    (hc : precompileCostAt fork a = precompileCostAt since a)
    (ho : gasCost fork a = gasCost since a) : PriceRow fork a := by
  unfold PriceRow at *; rw [hc, ho]; exact row

open Lean in
macro "price_rows" ids:ident* : tactic => do
  let moves ← ids.mapM fun row => `(tacticSeq| exact PriceRow.move $row (by decide) rfl rfl)
  `(tactic| (cases ‹Fork› <;> intro h <;> first | exact absurd h (by decide) $[| $moves]*))

theorem priceRow (h : (gasCost fork a).isSome) (ha : a ∈ Precompiles.addresses) :
    PriceRow fork a := by
  revert h
  simp only [Precompiles.addresses, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · price_rows precompile1_frontier
  · price_rows precompile2_frontier
  · price_rows precompile3_frontier
  · price_rows precompile4_frontier
  · price_rows precompile5_fusaka precompile5_berlin precompile5_byzantium
  · price_rows precompile6_istanbul precompile6_byzantium
  · price_rows precompile7_istanbul precompile7_byzantium
  · price_rows precompile8_istanbul precompile8_byzantium
  · price_rows precompile9_istanbul
  · price_rows precompile10_dencun
  · price_rows precompile11_pectra
  · price_rows
  · price_rows precompile13_pectra
  · price_rows
  · price_rows precompile15_pectra
  · price_rows precompile16_pectra
  · price_rows precompile17_pectra
  · price_rows precompile256_fusaka

/-- The text of each precompile that has a formula parses to EthLib's price at that fork. -/
theorem precompiles_price (h : (gasCost fork a).isSome) (ha : a ∈ Precompiles.addresses) :
    ∃ cost, precompileCostAt fork a = some cost ∧ Prices fork a cost := by
  obtain ⟨cost, old, hc, ho, agrees⟩ := priceRow h ha
  obtain ⟨exists_, price⟩ := gasCost_priceIs ha ho
  refine ⟨cost, hc, exists_, fun reads data => ?_, agrees.refund, agrees.state⟩
  rw [agrees.gas]; exact price data

end EvmComputer.Formula
