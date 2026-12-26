module

public import EvmComputer.Behavior.Changes
public import EvmComputer.Behavior.Data
public import EvmComputer.Behavior.Precompiles

/-!
# Behavior

The forks that `behaviorForks` lists for an opcode, and `Precompiles.behaviorForks` for a precompile,
are exactly those that change its behavior, among the forks up to Glamsterdam: between two forks with
none of them in between, nothing changes (`sameBehavior`, `samePrecompile_unlisted`), and each of them
differs from the fork before it (`mem_behaviorForks`, `mem_precompile_behaviorForks`).

`EvmComputer.Behavior.Meaning` says what is compared.
-/

public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork)
open EthLib.Execution.Evm (Op CallKind StateGasMeter)
open Gas (Early not_glamsterdam)

variable {f g : Fork}

/-- No fork of a list comes after `f` and at or before `g`. -/
def NoneBetween (changes : List Fork) (f g : Fork) : Prop := ∀ x ∈ changes, ¬(f < x ∧ x ≤ g)

theorem NoneBetween.side {changes : List Fork} (h : NoneBetween changes f g) (hfg : f ≤ g)
    {x : Fork} (hx : x ∈ changes) : x ≤ f ↔ x ≤ g :=
  ⟨fun k => Nat.le_trans k hfg, fun k => Nat.not_lt.mp fun lt => h x hx ⟨lt, k⟩⟩

/-- `g` is the fork right after `f`. -/
def Next (f g : Fork) : Prop := f < g ∧ ∀ x, f < x → g ≤ x

private theorem fork_ofNat_ctorIdx (a : Fork) : Fork.ofNat a.ctorIdx = a := by
  cases a <;> rfl

private theorem fork_eq_of_ctorIdx_eq {a b : Fork} (h : a.ctorIdx = b.ctorIdx) : a = b := by
  rw [← fork_ofNat_ctorIdx a, ← fork_ofNat_ctorIdx b, h]

/-- A change listed at `g` is the only one that a range from the fork before `g` can hold. -/
theorem Next.noneBetween {changes : List Fork} (h : Next f g) (hg : g ∉ changes) :
    NoneBetween changes f g := fun x hx ⟨hfx, hxg⟩ =>
  hg (fork_eq_of_ctorIdx_eq (Nat.le_antisymm hxg (h.2 x hfx)) ▸ hx)

private theorem next_eq {f' : Fork} (h : Next f g) (h' : Next f' g) : f = f' := by
  rcases Nat.lt_trichotomy f.ctorIdx f'.ctorIdx with lt | e | lt
  · exact absurd (h.2 f' lt) (Nat.not_le.mpr h'.1)
  · exact fork_eq_of_ctorIdx_eq e
  · exact absurd (h'.2 f lt) (Nat.not_le.mpr h.1)

private theorem next_of {a b : Fork} (lt : a < b) (h : b.ctorIdx = a.ctorIdx + 1) : Next a b :=
  ⟨lt, fun _ hx => show b.ctorIdx ≤ _ from h ▸ Nat.succ_le_of_lt hx⟩

/-! ## Opcodes -/

/-- The steps of an opcode before Glamsterdam, and for a creation its start and end. -/
theorem SameBehavior.early {op : Op} (h : SameBehavior f g op) (lt : g < .glamsterdam) :
    SameStep False f g op ∧ (op = .create ∨ op = .create2 → SameCreation f g) := by
  have h := h.2
  rwa [ite_eq_left lt] at h

/-- An opcode behaves the same at two forks before Glamsterdam with no listed change after the first
and up to the second. -/
private theorem sameBehavior_early [Early f] [Early g] {op : Op} (since : op.since ≤ f) (hfg : f ≤ g)
    (none : NoneBetween (behaviorForks op) f g) :
    SameStep False f g op ∧ (op = .create ∨ op = .create2 → SameCreation f g) := by
  by_cases plain : IsSpecial op = false
  · refine ⟨sameStep_plain plain since hfg, ?_⟩
    rintro (rfl | rfl) <;> cases plain
  have old : ∀ {fork : Fork} [Early fork] {kind}, OldCall fork kind := fun h => not_glamsterdam h.1
  unfold IsSpecial at plain
  split at plain
  · exact ⟨sameStep_prevrandao hfg (none.side hfg (by simp [behaviorForks])), by simp⟩
  · exact ⟨sameStep_sstore hfg False.elim, by simp⟩
  · exact ⟨sameStep_selfdestruct hfg (none.side hfg (by simp [behaviorForks])) False.elim, by simp⟩
  · exact ⟨sameStep_call rfl old old since hfg (none.side hfg (by simp [behaviorForks])), by simp⟩
  · exact ⟨sameStep_call rfl old old since hfg (none.side hfg (by simp [behaviorForks])), by simp⟩
  · exact ⟨sameStep_call rfl old old since hfg (none.side hfg (by simp [behaviorForks])), by simp⟩
  · exact ⟨sameStep_call rfl old old since hfg (none.side hfg (by simp [behaviorForks])), by simp⟩
  · exact ⟨sameStep_create hfg, fun _ => sameCreation hfg (none.side hfg (by simp [behaviorForks]))
      (none.side hfg (by simp [behaviorForks])) (none.side hfg (by simp [behaviorForks]))⟩
  · -- CREATE2 comes after Homestead and Spurious Dragon.
    have old : ∀ {x : Fork}, x ≤ Op.create2.since → (x ≤ f ↔ x ≤ g) := fun h =>
      ⟨fun _ => Nat.le_trans h (Nat.le_trans since hfg), fun _ => Nat.le_trans h since⟩
    exact ⟨sameStep_create2 since hfg, fun _ => sameCreation hfg (old (by decide)) (old (by decide))
      (none.side hfg (by simp [behaviorForks]))⟩
  · exact absurd rfl plain

/-- An opcode that moves ether changes at Glamsterdam. -/
private theorem glamsterdam_mem {op : Op} (h : MovesEther op) : .glamsterdam ∈ behaviorForks op := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [behaviorForks]

/-- An opcode behaves the same at a fork before Glamsterdam and a later one, with no listed change after
the first and up to the second. -/
theorem sameBehavior [Early f] {op : Op} (since : op.since ≤ f) (hfg : f ≤ g)
    (none : NoneBetween (behaviorForks op) f g) : SameBehavior f g op := by
  by_cases lt : g < .glamsterdam
  · have : Early g := ⟨lt⟩
    refine ⟨fun _ => sameTransferLog, ?_⟩
    rw [ite_eq_left lt]
    exact sameBehavior_early since hfg none
  · have still : ¬MovesEther op := fun h =>
      none _ (glamsterdam_mem h) ⟨Early.lt, Nat.not_lt.mp lt⟩
    refine ⟨fun h => absurd h still, ?_⟩
    rw [ite_eq_right lt]
    by_cases plain : IsSpecial op = false
    · exact sameStep_plain plain since hfg
    unfold IsSpecial at plain
    have call {op : Op} {kind : CallKind} (hk : callKind op = some kind) (new : kind ≠ .call)
        (since : op.since ≤ f) (pectra : .pectra ≤ f ↔ .pectra ≤ g) :
        SameStep False f g op Nat StateGasMeter :=
      sameStep_call hk (fun h => new h.2) (fun h => new h.2) since hfg pectra
    split at plain
    · exact sameStep_prevrandao hfg (none.side hfg (by simp [behaviorForks]))
    · exact sameStep_sstore hfg False.elim
    · exact absurd (.inr (.inr (.inr rfl))) still
    · exact absurd (.inl rfl) still
    · exact call rfl (by decide) since (none.side hfg (by simp [behaviorForks]))
    · exact call rfl (by decide) since (none.side hfg (by simp [behaviorForks]))
    · exact call rfl (by decide) since (none.side hfg (by simp [behaviorForks]))
    · exact absurd (.inr (.inl rfl)) still
    · exact absurd (.inr (.inr (.inl rfl))) still
    · exact absurd rfl plain

/-- The forks that `behaviorForks` lists are those that change the behavior of an opcode, up to
Glamsterdam. -/
theorem mem_behaviorForks [Early f] {op : Op} (since : op.since ≤ f) (next : Next f g) :
    g ∈ behaviorForks op ↔ ¬SameBehavior f g op := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have at_ : ∀ {a b : Fork}, g = b → Next a b → b < .glamsterdam →
        ¬(SameStep False a b op ∧ (op = .create ∨ op = .create2 → SameCreation a b)) →
          ¬SameBehavior f g op := by
      rintro a b rfl n lt h k
      rw [next_eq next n] at k
      exact h (k.early lt)
    have log : g = .glamsterdam → MovesEther op → ¬SameBehavior f g op := by
      rintro rfl m h
      exact transferLog_glamsterdam (h.1 m)
    unfold behaviorForks at h
    split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with h | h | h | h
      · exact at_ h (next_of (by decide) rfl) (by decide) fun h => creation_homestead (h.2 (.inl rfl))
      · exact at_ h (next_of (by decide) rfl) (by decide)
          fun h => creation_spuriousDragon (h.2 (.inl rfl))
      · exact at_ h (next_of (by decide) rfl) (by decide) fun h => creation_london (h.2 (.inl rfl))
      · exact log h (by simp [MovesEther])
    · rcases h with h | h
      · exact at_ h (next_of (by decide) rfl) (by decide) fun h => creation_london (h.2 (.inr rfl))
      · exact log h (by simp [MovesEther])
    · exact at_ h (next_of (by decide) rfl) (by decide) fun h => prevrandao_paris h.1
    · rcases h with h | h
      · exact at_ h (next_of (by decide) rfl) (by decide) fun h => selfdestruct_dencun h.1
      · exact log h (by simp [MovesEther])
    · rcases h with h | h
      · exact at_ h (next_of (by decide) rfl) (by decide) fun h => call_pectra (by simp) h.1
      · exact log h (by simp [MovesEther])
    · exact at_ h (next_of (by decide) rfl) (by decide) fun h => call_pectra (by simp) h.1
    · exact at_ h (next_of (by decide) rfl) (by decide) fun h => call_pectra (by simp) h.1
    · exact at_ h (next_of (by decide) rfl) (by decide) fun h => call_pectra (by simp) h.1
  · by_contra k
    exact h (sameBehavior since (Nat.le_of_lt next.1) (next.noneBetween k))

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
