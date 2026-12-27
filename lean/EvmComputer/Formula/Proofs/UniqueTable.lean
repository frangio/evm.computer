import EvmComputer.Formula.Proofs.Unique
import EvmComputer.Formula.Table
import Mathlib.Tactic.FinCases

/-! The formulas of the site meet the hypotheses of the theorems in `Unique.lean`. -/

namespace EvmComputer.Formula.Unique

/-- `Valid` without the number of `let`s. -/
def ValidNames (names : List String) : Prop := (∀ x ∈ names, IsName x) ∧ names.Nodup

theorem valid_of {names lets : List String} {e : Expr Name Ref Γ t} (h : ValidNames (lets ++ names)) (hd : depth e ≤ lets.length) :
    Valid names lets e := ⟨h.1, h.2, hd⟩

/-- `Valid` for a list of formulas without `let`. -/
theorem valid_plain {α} {names : List String} {entries : List (α × Named (Expr Name Ref Γ t))}
    (h : ValidNames names) (hd : ∀ entry ∈ entries, entry.2.lets = [] ∧ depth entry.2.formula = 0) :
    ∀ entry ∈ entries, Valid names entry.2.lets entry.2.formula := by
  intro entry he
  obtain ⟨h1, h2⟩ := hd entry he
  rw [h1]
  exact ⟨h.1, h.2, h2.le⟩

theorem letters_eq (h : k ≤ 17) : letters k =
    ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q"].take k := by
  rw [← show letters 17 = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q"]
    from by decide]
  simp [letters, ← List.map_take, List.take_range, h]

theorem letters_valid (h : k ≤ 17) : ValidNames (letters k) := by
  rw [letters_eq h]
  refine ⟨fun x hx => ?_, List.Nodup.sublist (List.take_sublist _ _) (by simp)⟩
  have := List.mem_of_mem_take hx
  clear hx h
  revert x
  simp [IsName, words, refs]

theorem names_valid (op : EthLib.Execution.Evm.Op) : ValidNames (names op) := by
  cases op with
  | dup n => exact letters_valid (by omega)
  | swap n => exact letters_valid (by omega)
  | log n => fin_cases n <;> simp [names, inputs, ValidNames, IsName, words, refs]
  | push n => simp [names, inputs, ValidNames]
  | _ => simp [names, inputs, ValidNames, IsName, words, refs]

/-- Every entry of `costs` is valid, at every fork. -/
theorem costs_valid (op : EthLib.Execution.Evm.Op) : ∀ entry ∈ costs op, Valid (names op) entry.2.lets entry.2.formula := by
  have h := names_valid op
  cases op with
  | sstore =>
    have h1 : ValidNames (["now"] ++ names .sstore) := by
      simp [names, inputs, ValidNames, IsName, words, refs]
    have h2 : ValidNames (["now", "before"] ++ names .sstore) := by
      simp [names, inputs, ValidNames, IsName, words, refs]
    simp only [costs, List.forall_mem_cons]
    exact ⟨valid_of h1 (by decide), valid_of h2 (by decide), valid_of h2 (by decide), valid_of h2 (by decide),
      valid_of h2 (by decide), by simp⟩
  | push n | dup n | swap n | log n => exact valid_plain h (by clear h; revert n; decide)
  | _ => exact valid_plain h (by decide)

/-- Every entry of `halts` is valid, at every fork. -/
theorem halts_valid (op : EthLib.Execution.Evm.Op) : ∀ entry ∈ halts op, Valid (names op) entry.2.lets entry.2.formula := by
  have h := names_valid op
  cases op with
  | push n | dup n | swap n | log n => exact valid_plain h (by clear h; revert n; decide)
  | _ => exact valid_plain h (by decide)

/-- Every entry of `outputFormulas` is valid. -/
theorem outputs_valid (op : EthLib.Execution.Evm.Op) : ∀ entry ∈ outputFormulas op, ValidOutput (names op) entry.lets entry.formula := by
  have h := names_valid op
  cases op with
  | signextend =>
    have h1 : ValidNames (["shift"] ++ names .signextend) := by
      simp [names, inputs, ValidNames, IsName, words, refs]
    rintro _ ⟨⟩
    exact valid_of h1 (by decide)
  | _ => first | (rintro _ ⟨⟩; done) | (rintro _ ⟨⟩; exact ⟨h.1, h.2, by decide⟩)

/-- Every entry of `precompileCosts` is valid, at every fork. -/
theorem precompileCosts_valid (address : Nat) : ∀ entry ∈ precompileCosts address,
    Valid (Precompiles.inputs address) entry.2.lets entry.2.formula := by
  have h : ValidNames ["size"] := by simp [ValidNames, IsName, words, refs]
  have h5 : ValidNames (["length", "words", "iterations", "complexity"] ++ Precompiles.inputs 5) := by
    simp [Precompiles.inputs, ValidNames, IsName, words, refs]
  have h9 : ValidNames (Precompiles.inputs 9) := by
    simp [Precompiles.inputs, ValidNames, IsName, words, refs]
  unfold precompileCosts
  split
  case h_5 =>
    simp only [List.forall_mem_cons]
    refine ⟨valid_of ?_ (by decide), valid_of ?_ (by decide), valid_of h5 (by decide), by simp⟩ <;>
      simp [Precompiles.inputs, ValidNames, IsName, words, refs]
  all_goals first | exact valid_plain h (by decide) | exact valid_plain h9 (by decide) | simp

end EvmComputer.Formula.Unique
