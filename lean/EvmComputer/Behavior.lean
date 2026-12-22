module

public import EvmComputer.Behavior.Changes
public import EvmComputer.Behavior.Data
public import EvmComputer.Behavior.Precompiles
public import EvmComputer.Behavior.Refund

/-!
# Behavior

The forks that `behaviorForks` and `refundForks` list for an opcode, and `Precompiles.behaviorForks`
for a precompile, are exactly those that change its behavior or its refund, among the forks before
Glamsterdam: between two forks with none of them in between, nothing changes (`sameBehavior`,
`sameRefund`, `samePrecompile_unlisted`), and each of them differs from the fork before it
(`mem_behaviorForks`, `mem_refundForks`, `mem_precompile_behaviorForks`).

`EvmComputer.Behavior.Meaning` says what is compared.
-/

public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork)
open EthLib.Execution.Evm (Op)
open Gas (Early)

variable {f g : Fork}

/-- No fork of a list comes after `f` and at or before `g`. -/
def NoneBetween (changes : List Fork) (f g : Fork) : Prop := ∀ x ∈ changes, ¬(f < x ∧ x ≤ g)

theorem NoneBetween.side {changes : List Fork} (h : NoneBetween changes f g) (hfg : f ≤ g)
    {x : Fork} (hx : x ∈ changes) : x ≤ f ↔ x ≤ g :=
  ⟨fun k => Nat.le_trans k hfg, fun k => Nat.not_lt.mp fun lt => h x hx ⟨lt, k⟩⟩

/-- `g` is the fork right after `f`. -/
def Next (f g : Fork) : Prop := f < g ∧ ∀ x, f < x → g ≤ x

/-- A change listed at `g` is the only one that a range from the fork before `g` can hold. -/
theorem Next.noneBetween {changes : List Fork} (h : Next f g) (hg : g ∉ changes) :
    NoneBetween changes f g := fun x hx ⟨hfx, hxg⟩ => by
  have e : x = g := by
    have := h.2 x hfx
    revert this hxg
    cases x <;> cases g <;> decide
  exact hg (e ▸ hx)

private theorem next_eq {f' : Fork} (h : Next f g) (h' : Next f' g) : f = f' := by
  have : ∀ a b : Fork, a < b ∨ a = b ∨ b < a := by intro a b; cases a <;> cases b <;> decide
  rcases this f f' with lt | e | lt
  · exact absurd (h.2 f' lt) (Nat.not_le.mpr h'.1)
  · exact e
  · exact absurd (h'.2 f lt) (Nat.not_le.mpr h.1)

private theorem next_of {a b : Fork} (lt : a < b) (h : b.ctorIdx = a.ctorIdx + 1) : Next a b :=
  ⟨lt, fun x hx => by
    revert hx lt h
    cases a <;> cases b <;> first
      | (intro _ h; cases h; done)
      | (cases x <;> decide)⟩

/-! ## Opcodes -/

/-- An opcode behaves the same at two forks with no listed change after the first and up to the
second. -/
theorem sameBehavior [Early f] [Early g] {op : Op} (since : op.since ≤ f) (hfg : f ≤ g)
    (none : NoneBetween (behaviorForks op) f g) : SameBehavior f g op := by
  by_cases plain : IsSpecial op = false
  · refine ⟨sameStep_plain plain since hfg, ?_⟩
    rintro (rfl | rfl) <;> cases plain
  cases op <;> simp only [IsSpecial, not_true_eq_false, not_false_eq_true] at plain
  case prevrandao =>
    exact ⟨sameStep_prevrandao hfg (none.side hfg (by simp [behaviorForks])), by simp⟩
  case sstore => exact ⟨sameStep_sstore hfg False.elim, by simp⟩
  case selfdestruct =>
    exact ⟨sameStep_selfdestruct hfg (none.side hfg (by simp [behaviorForks])) False.elim, by simp⟩
  case create =>
    exact ⟨sameStep_create hfg, fun _ => sameCreation hfg (none.side hfg (by simp [behaviorForks]))
      (none.side hfg (by simp [behaviorForks])) (none.side hfg (by simp [behaviorForks]))⟩
  case create2 =>
    -- CREATE2 comes after Homestead and Spurious Dragon.
    have old : ∀ {x : Fork}, x ≤ Op.create2.since → (x ≤ f ↔ x ≤ g) := fun h =>
      ⟨fun _ => Nat.le_trans h (Nat.le_trans since hfg), fun _ => Nat.le_trans h since⟩
    exact ⟨sameStep_create2 since hfg, fun _ => sameCreation hfg (old (by decide)) (old (by decide))
      (none.side hfg (by simp [behaviorForks]))⟩
  all_goals
    exact ⟨sameStep_call rfl since hfg (none.side hfg (by simp [behaviorForks])), by simp⟩

/-- The forks that `behaviorForks` lists are those that change the behavior of an opcode. -/
theorem mem_behaviorForks [Early f] [Early g] {op : Op} (since : op.since ≤ f) (next : Next f g) :
    g ∈ behaviorForks op ↔ ¬SameBehavior f g op := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have at_ : ∀ {a b : Fork}, g = b → Next a b → ¬SameBehavior a b op → ¬SameBehavior f g op := by
      rintro a b rfl n h
      rwa [next_eq next n]
    cases op <;> simp only [behaviorForks, List.mem_cons, List.not_mem_nil, or_false] at h
    case prevrandao => exact at_ h (next_of (by decide) rfl) fun h => prevrandao_paris h.1
    case selfdestruct => exact at_ h (next_of (by decide) rfl) fun h => selfdestruct_dencun h.1
    case create =>
      rcases h with h | h | h
      · exact at_ h (next_of (by decide) rfl) fun h => creation_homestead (h.2 (.inl rfl))
      · exact at_ h (next_of (by decide) rfl) fun h => creation_spuriousDragon (h.2 (.inl rfl))
      · exact at_ h (next_of (by decide) rfl) fun h => creation_london (h.2 (.inl rfl))
    case create2 =>
      exact at_ h (next_of (by decide) rfl) fun h => creation_london (h.2 (.inr rfl))
    all_goals exact at_ h (next_of (by decide) rfl) fun h => call_pectra (by simp) h.1
  · by_contra k
    exact h (sameBehavior since (Nat.le_of_lt next.1) (next.noneBetween k))

/-- An opcode adds the same refund at two forks with no listed change after the first and up to the
second. -/
theorem sameRefund [Early f] [Early g] {op : Op} (since : op.since ≤ f) (hfg : f ≤ g)
    (none : NoneBetween (refundForks op) f g) : SameRefund f g op := by
  by_cases plain : IsSpecial op = false
  · exact sameRefund_of_sameStep (sameStep_plain plain since hfg)
  cases op <;> simp only [IsSpecial, not_true_eq_false, not_false_eq_true] at plain
  case prevrandao =>
    exact sameRefund_of_none hfg (fun _ hpc hop => step_refund_prevrandao hpc hop)
      fun _ hpc hop => step_refund_prevrandao hpc hop
  case sstore =>
    exact sameRefund_of_sameStep (sameStep_sstore hfg fun _ =>
      sstoreRefund_eq (none.side hfg (by simp [refundForks])) (none.side hfg (by simp [refundForks]))
        (none.side hfg (by simp [refundForks])))
  case selfdestruct =>
    have side := none.side hfg (x := .london) (by simp [refundForks])
    by_cases london : .london ≤ f
    · exact sameRefund_of_none hfg
        (fun _ hpc hop => step_refund_selfdestruct london hpc hop)
        fun _ hpc hop => step_refund_selfdestruct (side.mp london) hpc hop
    · -- Both forks are before London, so before Dencun.
      have london' : ¬.london ≤ g := fun h => london (side.mpr h)
      refine sameRefund_of_sameStep (sameStep_selfdestruct hfg ⟨fun h => ?_, fun h => ?_⟩ fun _ => ?_)
      · exact absurd (Nat.le_trans (by decide) h) london
      · exact absurd (Nat.le_trans (by decide) h) london'
      · simp only [EthLib.Execution.Evm.selfdestructRefund, ge_iff_le, london, london', ↓reduceIte]
  case create => exact sameRefund_of_sameStep (sameStep_create hfg)
  case create2 => exact sameRefund_of_sameStep (sameStep_create2 since hfg)
  all_goals
    exact sameRefund_of_none hfg (fun _ hpc hop => step_refund_call rfl hpc hop)
      fun _ hpc hop => step_refund_call rfl hpc hop

/-- The forks that `refundForks` lists are those that change the refund of an opcode. -/
theorem mem_refundForks [Early f] [Early g] {op : Op} (since : op.since ≤ f) (next : Next f g) :
    g ∈ refundForks op ↔ ¬SameRefund f g op := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have at_ : ∀ {a b : Fork}, g = b → Next a b → ¬SameRefund a b op → ¬SameRefund f g op := by
      rintro a b rfl n h
      rwa [next_eq next n]
    cases op <;> simp only [refundForks, List.mem_cons, List.not_mem_nil, or_false] at h
    case sstore =>
      rcases h with h | h | h
      · exact at_ h (next_of (by decide) rfl) sstore_istanbul
      · exact at_ h (next_of (by decide) rfl) sstore_berlin
      · exact at_ h (next_of (by decide) rfl) sstore_london
    case selfdestruct => exact at_ h (next_of (by decide) rfl) selfdestruct_london
  · by_contra k
    exact h (sameRefund since (Nat.le_of_lt next.1) (next.noneBetween k))

/-! ## Precompiles -/

open EthLib.Execution.Evm.Precompiles (isPrecompile)

/-- A precompile gives the same outputs at two forks with no listed change after the first and up to
the second. -/
theorem samePrecompile_unlisted {address : Nat} (has : isPrecompile f address = true) (hfg : f ≤ g)
    (none : NoneBetween (Precompiles.behaviorForks address) f g) : SamePrecompile f g address := by
  refine samePrecompile has ?_ ?_
  · unfold isPrecompile at has ⊢
    split at has
    · simp only [decide_eq_true_eq] at has ⊢
      exact Nat.le_trans has hfg
    · cases has
  · rintro rfl
    exact none.side hfg (by simp [Precompiles.behaviorForks])

/-- The forks that `Precompiles.behaviorForks` lists are those that change the outputs of a
precompile. -/
theorem mem_precompile_behaviorForks {address : Nat} (has : isPrecompile f address = true)
    (next : Next f g) : g ∈ Precompiles.behaviorForks address ↔ ¬SamePrecompile f g address := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold Precompiles.behaviorForks at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      rw [next_eq next (next_of (a := .pectra) (by decide) rfl)]
      exact modexp_fusaka
    · cases h
  · by_contra k
    exact h (samePrecompile_unlisted has (Nat.le_of_lt next.1) (next.noneBetween k))

end EvmComputer.Behavior
