import EvmComputer.Gas.Expr
import Mathlib.Tactic.Ring
import EvmComputer.Gas.Wasm.Log
import Interpreter.Wasm.SmallStep
import Interpreter.Wasm.Decoder.Wat
import Interpreter.Wasm.Validate

/-!
# Gas formulas in WebAssembly

The gas calculator runs each formula as a WebAssembly function. This file compiles a formula to a
Talos `Wasm.Function`, puts the formulas of a page in one module, prints that module as WAT text,
and proves against Talos's small-step semantics that the function computes the formula.

Values are natural numbers below `2^63` in `i64`s. `Expr.fits` is the bounded evaluation: it is
`some v` when every intermediate value is in `[0, 2^63)` and no division is by zero, and then
`v` is the value (`Expr.eval_of_fits`). A comparison `a = b` or `a ≠ b` of two address terms
(`Expr.addressPair`) is an input of its own, the bit `.same a b`: no code reads an address, and
`fits` does not bound the addresses. The function returns `v` then, and traps otherwise
(`gasModule_runs`, `gasModule_terminates`, `gasModule_traps`); by Talos's determinism no run ends
any other way (`gasModule_outcome_unique`, `gasModule_returns_eval`). `gasWat` prints the module as
WAT, and `watMatches` checks that Talos's decoder reads it back to a module with the same code
(`decoded_runs`).

The code is straight line: no blocks and no branches. A check that fails traps by dividing by
zero (`i32.const 1; ok; i32.div_u; drop`).

`mem` is the abbreviation `Expr.memExpand`: every function over formulas here is a fold over the
operations of the language (`Alg`), where `mem` is the fold of its expansion, so the compiled
`mem` is the compiled expansion and the proofs treat `mem` through `Expr.induction_mem`.
-/

namespace EvmComputer.Gas

/-! ## Folds over formulas -/

/-- The operations of the gas language other than `mem`, on values of type `β`. `eq` and `ne` also
see the formulas they compare, since a comparison of two addresses is an input of its own. -/
structure Alg (β : Type) where
  num : Nat → β
  term : Term → β
  add : β → β → β
  sub : β → β → β
  mul : β → β → β
  divFloor : β → β → β
  divCeil : β → β → β
  log256 : β → β
  max : β → β → β
  ite : β → β → β
  eq : Expr → Expr → β → β → β
  ne : Expr → Expr → β → β → β
  lt : β → β → β
  le : β → β → β
  and : β → β → β
  or : β → β → β
  not : β → β

/-- `mem` over the ranges `ranges` (the offset's value, and the size and its value), written with
the other operations exactly as `Expr.memExpand` writes it. -/
def Alg.mem {β : Type} (A : Alg β) (ranges : List (β × Expr × β)) : β :=
  let before : β := A.divFloor (A.term .msize) (A.num 32)
  let price (a : β) : β := A.add (A.mul (A.num 3) a) (A.divFloor (A.mul a a) (A.num 512))
  let grown := ranges.foldl
    (fun words (o, se, s) => A.max words
      (A.ite (A.divCeil (A.add o s) (A.num 32)) (A.ne se (.num 0) s (A.num 0))))
    before
  A.sub (price grown) (price before)

mutual

/-- The fold of a formula, with `mem` folded as its expansion. -/
def Expr.fold {β : Type} (A : Alg β) : Expr → β
  | .num n => A.num n
  | .term t => A.term t
  | .add a b => A.add (a.fold A) (b.fold A)
  | .sub a b => A.sub (a.fold A) (b.fold A)
  | .mul a b => A.mul (a.fold A) (b.fold A)
  | .divFloor a b => A.divFloor (a.fold A) (b.fold A)
  | .divCeil a b => A.divCeil (a.fold A) (b.fold A)
  | .log256 a => A.log256 (a.fold A)
  | .max a b => A.max (a.fold A) (b.fold A)
  | .ite a c => A.ite (a.fold A) (c.fold A)
  | .eq a b => A.eq a b (a.fold A) (b.fold A)
  | .ne a b => A.ne a b (a.fold A) (b.fold A)
  | .lt a b => A.lt (a.fold A) (b.fold A)
  | .le a b => A.le (a.fold A) (b.fold A)
  | .or a b => A.or (a.fold A) (b.fold A)
  | .not a => A.not (a.fold A)
  | .and a b => A.and (a.fold A) (b.fold A)
  | .mem ranges => A.mem (Expr.foldRanges A ranges)

/-- The folds of the ranges of a `mem`. -/
def Expr.foldRanges {β : Type} (A : Alg β) : List (Expr × Expr) → List (β × Expr × β)
  | [] => []
  | (o, s) :: rest => (o.fold A, s, s.fold A) :: Expr.foldRanges A rest

end

/-- Folding the expansion of `mem` is folding `mem`. -/
theorem Expr.fold_memExpand {β : Type} (A : Alg β) (ranges : List (Expr × Expr)) :
    (Expr.memExpand ranges).fold A = (Expr.mem ranges).fold A := by
  have hgrown : ∀ (words : Expr),
      (ranges.foldl (fun words (p : Expr × Expr) => Expr.max words
          (Expr.ite (Expr.divCeil (Expr.add p.1 p.2) (Expr.num 32))
            (Expr.ne p.2 (Expr.num 0)))) words).fold A =
        (Expr.foldRanges A ranges).foldl (fun words (p : β × Expr × β) => A.max words
          (A.ite (A.divCeil (A.add p.1 p.2.2) (A.num 32)) (A.ne p.2.1 (.num 0) p.2.2 (A.num 0))))
          (words.fold A) := by
    induction ranges with
    | nil => intro; rfl
    | cons p rest ih =>
      intro words
      obtain ⟨o, s⟩ := p
      simp only [List.foldl_cons, Expr.foldRanges]
      rw [ih]
      rfl
  simp only [Expr.memExpand, Expr.fold, Alg.mem]
  have := hgrown (.divFloor (.term .msize) (.num 32))
  rw [this]
  rfl

/-- A property of formulas that holds for the parts of the ranges of a `mem` and is kept by the
operations of `Expr.memExpand` holds for the expansion. -/
theorem Expr.memExpand_closed {P : Expr → Prop} (ranges : List (Expr × Expr))
    (num : ∀ n, P (.num n)) (msize : P (.term .msize))
    (add : ∀ a b, P a → P b → P (.add a b)) (sub : ∀ a b, P a → P b → P (.sub a b))
    (mul : ∀ a b, P a → P b → P (.mul a b))
    (divFloor : ∀ a b, P a → P b → P (.divFloor a b))
    (divCeil : ∀ a b, P a → P b → P (.divCeil a b))
    (max : ∀ a b, P a → P b → P (.max a b)) (ite : ∀ a b, P a → P b → P (.ite a b))
    (ne : ∀ a, P a → P (.ne a (.num 0)))
    (hr : ∀ p ∈ ranges, P p.1 ∧ P p.2) : P (Expr.memExpand ranges) := by
  simp only [Expr.memExpand]
  have hbefore : P (.divFloor (.term .msize) (.num 32)) := divFloor _ _ msize (num _)
  have price : ∀ a, P a → P (.add (.mul (.num 3) a) (.divFloor (.mul a a) (.num 512))) :=
    fun a ha => add _ _ (mul _ _ (num _) ha) (divFloor _ _ (mul _ _ ha ha) (num _))
  refine sub _ _ (price _ ?_) (price _ hbefore)
  generalize Expr.divFloor (.term .msize) (.num 32) = words at hbefore
  induction ranges generalizing words with
  | nil => exact hbefore
  | cons p rest ih =>
    obtain ⟨o, s⟩ := p
    have hp := hr (o, s) (by simp)
    apply ih (fun q hq => hr q (by simp [hq]))
    exact max _ _ hbefore (ite _ _ (divCeil _ _ (add _ _ hp.1 hp.2) (num _))
      (ne _ hp.2))

/-- Induction over formulas in which `mem` is proved through its expansion. -/
theorem Expr.induction_mem {P : Expr → Prop}
    (num : ∀ n, P (.num n)) (term : ∀ t, P (.term t))
    (add : ∀ a b, P a → P b → P (.add a b)) (sub : ∀ a b, P a → P b → P (.sub a b))
    (mul : ∀ a b, P a → P b → P (.mul a b))
    (divFloor : ∀ a b, P a → P b → P (.divFloor a b))
    (divCeil : ∀ a b, P a → P b → P (.divCeil a b))
    (log256 : ∀ a, P a → P (.log256 a))
    (max : ∀ a b, P a → P b → P (.max a b)) (ite : ∀ a b, P a → P b → P (.ite a b))
    (eq : ∀ a b, P a → P b → P (.eq a b)) (ne : ∀ a b, P a → P b → P (.ne a b))
    (lt : ∀ a b, P a → P b → P (.lt a b)) (le : ∀ a b, P a → P b → P (.le a b))
    (and : ∀ a b, P a → P b → P (.and a b)) (or : ∀ a b, P a → P b → P (.or a b))
    (not : ∀ a, P a → P (.not a))
    (mem : ∀ ranges, P (Expr.memExpand ranges) → P (.mem ranges)) (e : Expr) : P e := by
  induction e using Expr.rec
    (motive_2 := fun ranges => ∀ p ∈ ranges, P p.1 ∧ P p.2)
    (motive_3 := fun p => P p.1 ∧ P p.2) with
  | num n => exact num n
  | term t => exact term t
  | add a b ha hb => exact add a b ha hb
  | sub a b ha hb => exact sub a b ha hb
  | mul a b ha hb => exact mul a b ha hb
  | divFloor a b ha hb => exact divFloor a b ha hb
  | divCeil a b ha hb => exact divCeil a b ha hb
  | log256 a ha => exact log256 a ha
  | max a b ha hb => exact max a b ha hb
  | ite a b ha hb => exact ite a b ha hb
  | eq a b ha hb => exact eq a b ha hb
  | ne a b ha hb => exact ne a b ha hb
  | lt a b ha hb => exact lt a b ha hb
  | le a b ha hb => exact le a b ha hb
  | and a b ha hb => exact and a b ha hb
  | or a b ha hb => exact or a b ha hb
  | not a ha => exact not a ha
  | mem ranges hr =>
    exact mem _ (Expr.memExpand_closed ranges num (term _) add sub mul divFloor divCeil max ite
      (fun a ha => ne a _ ha (num _)) hr)
  | nil p hp => simp at hp
  | cons p rest hp hrest q hq =>
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hp
    · exact hrest q hq
  | mk a b ha hb => exact ⟨ha, hb⟩

/-! ## Value -/

/-- `mem` has the value of its expansion. -/
theorem Expr.eval_mem (env : Env) (ranges : List (Expr × Expr)) :
    (Expr.mem ranges).eval env = (Expr.memExpand ranges).eval env := by
  have hgrown : ∀ (words : Expr),
      (ranges.foldl (fun words (p : Expr × Expr) => Expr.max words
          (Expr.ite (Expr.divCeil (Expr.add p.1 p.2) (Expr.num 32))
            (Expr.ne p.2 (Expr.num 0)))) words).eval env =
        Expr.memWords env (words.eval env) ranges := by
    induction ranges with
    | nil => intro; simp [Expr.memWords]
    | cons p rest ih =>
      intro words
      obtain ⟨o, s⟩ := p
      simp only [List.foldl_cons]
      rw [ih]
      simp only [Expr.memWords, Expr.eval, ofBool]
      congr 2
      by_cases h : s.eval env = 0 <;> simp [h]
  simp only [Expr.memExpand, Expr.eval]
  have := hgrown (.divFloor (.term .msize) (.num 32))
  rw [this]
  simp [Expr.eval, memPrice]

/-! ## Bounded value -/

/-- `some v` when `v` is below `2^63`. -/
def bound (v : Nat) : Option Nat := if v < 2 ^ 63 then some v else none

/-- Both values, combined by `f`, or `none` when either is `none`. -/
def bind2 (a b : Option Nat) (f : Nat → Nat → Option Nat) : Option Nat :=
  a.bind fun x => b.bind fun y => f x y

/-- 1 when a condition holds, and 0 otherwise, as a natural number. -/
def natOfBool (b : Bool) : Nat := if b then 1 else 0

/-- `a = b` is the bit `natOfBool (env x = env y)` of two address terms `x` and `y`, which the
calculator asks as one input: their values need not be below `2^63`. -/
theorem Expr.addressPair_some {addr : Nat → Bool} {a b : Expr} {x y : Term}
    (h : Expr.addressPair addr a b = some (x, y)) : a = .term x ∧ b = .term y := by
  cases a <;> cases b <;> simp only [Expr.addressPair, reduceCtorEq] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · cases h

theorem Expr.addressPair_num (addr : Nat → Bool) (a : Expr) (n : Nat) :
    Expr.addressPair addr a (.num n) = none := by
  cases a <;> rfl

/-- The operations on bounded values: `none` when a value leaves `[0, 2^63)` or a divisor is 0.
Both operands are always evaluated, as in the compiled code; `(a if c)` too. A comparison of two
address terms (`Expr.addressPair`) is the bit of its input, with no bound on the addresses. -/
def fitsAlg (addr : Nat → Bool) (env : Env) : Alg (Option Nat) where
  num n := bound n
  term t := bound (env t)
  add a b := bind2 a b fun x y => bound (x + y)
  sub a b := bind2 a b fun x y => if y ≤ x then some (x - y) else none
  mul a b := bind2 a b fun x y => bound (x * y)
  divFloor a b := bind2 a b fun x y => if y = 0 then none else some (x / y)
  divCeil a b := bind2 a b fun x y =>
    if y = 0 then none else some (x / y + natOfBool (x % y ≠ 0))
  log256 a := a.bind fun x => some (Nat.clog 256 x)
  max a b := bind2 a b fun x y => some (Max.max x y)
  ite a c := bind2 a c fun x y => some (if y ≠ 0 then x else 0)
  eq ea eb a b := match Expr.addressPair addr ea eb with
    | some (x, y) => some (natOfBool (env x = env y))
    | none => bind2 a b fun x y => some (natOfBool (x = y))
  ne ea eb a b := match Expr.addressPair addr ea eb with
    | some (x, y) => some (natOfBool (env x ≠ env y))
    | none => bind2 a b fun x y => some (natOfBool (x ≠ y))
  lt a b := bind2 a b fun x y => some (natOfBool (x < y))
  le a b := bind2 a b fun x y => some (natOfBool (x ≤ y))
  or a b := bind2 a b fun x y => some (natOfBool (x ≠ 0 ∨ y ≠ 0))
  not a := a.bind fun x => some (natOfBool (x = 0))
  and a b := bind2 a b fun x y => some (natOfBool (x ≠ 0 ∧ y ≠ 0))

/-- The bounded value of a cost, when `addr` says which operands are addresses: `some v` exactly
when every intermediate value of `eval`, `mem` written out as `Expr.memExpand`, is an integer in
`[0, 2^63)` and no divisor is 0; the two addresses that an address comparison compares are not
intermediate values, only the comparison's bit is. Then `v` is the value (`Expr.eval_of_fits`). -/
def Expr.fits (addr : Nat → Bool) (env : Env) (e : Expr) : Option Nat := e.fold (fitsAlg addr env)

theorem Expr.fits_mem (addr : Nat → Bool) (env : Env) (ranges : List (Expr × Expr)) :
    (Expr.mem ranges).fits addr env = (Expr.memExpand ranges).fits addr env :=
  (Expr.fold_memExpand _ ranges).symm

theorem bind2_eq_some {a b : Option Nat} {f : Nat → Nat → Option Nat} {v : Nat} :
    bind2 a b f = some v ↔ ∃ x y, a = some x ∧ b = some y ∧ f x y = some v := by
  cases a <;> cases b <;> simp [bind2]

theorem bound_eq_some {x v : Nat} : bound x = some v ↔ x < 2 ^ 63 ∧ x = v := by
  unfold bound; split <;> simp_all

theorem natOfBool_le (b : Bool) : natOfBool b ≤ 1 := by cases b <;> simp [natOfBool]

theorem divCeil_le {x y : Nat} (hy : y ≠ 0) : x / y + natOfBool (x % y ≠ 0) ≤ x := by
  by_cases h : x % y = 0
  · simp [h, natOfBool, Nat.div_le_self]
  · have hx : 0 < x := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hy1 : 1 < y := by
      rcases Nat.lt_or_ge 1 y with h1 | h1
      · exact h1
      · exact absurd (by rw [show y = 1 by omega, Nat.mod_one]) h
    have := Nat.div_lt_self hx hy1
    simp only [h, ne_eq, not_false_eq_true, decide_true, natOfBool, ite_true]
    omega

theorem Expr.fits_lt {addr : Nat → Bool} {env : Env} {e : Expr} {v : Nat}
    (h : e.fits addr env = some v) : v < 2 ^ 63 := by
  induction e using Expr.induction_mem generalizing v with
  | mem ranges ih => rw [Expr.fits_mem] at h; exact ih h
  | eq a b ha hb | ne a b ha hb =>
    simp only [Expr.fits, Expr.fold, fitsAlg] at h ha hb
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact lt_of_le_of_lt (natOfBool_le _) (by norm_num)
    · obtain ⟨x, y, -, -, h⟩ := bind2_eq_some.1 h
      simp only [Option.some.injEq] at h; subst h
      exact lt_of_le_of_lt (natOfBool_le _) (by norm_num)
  | num n => exact (bound_eq_some.1 h).2 ▸ (bound_eq_some.1 h).1
  | term t => exact (bound_eq_some.1 h).2 ▸ (bound_eq_some.1 h).1
  | log256 a ha =>
    simp only [Expr.fits, Expr.fold, fitsAlg, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    have : Nat.clog 256 x ≤ 8 :=
      Nat.clog_le_of_le_pow (le_of_lt (lt_trans (ha hx) (by norm_num)))
    exact lt_of_le_of_lt this (by norm_num)
  | not a ha =>
    simp only [Expr.fits, Expr.fold, fitsAlg, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, -, rfl⟩ := h
    exact lt_of_le_of_lt (natOfBool_le _) (by norm_num)
  | add a b ha hb | sub a b ha hb | mul a b ha hb | divFloor a b ha hb | divCeil a b ha hb
  | max a b ha hb | ite a b ha hb | lt a b ha hb | le a b ha hb
  | and a b ha hb | or a b ha hb =>
    simp only [Expr.fits, Expr.fold, fitsAlg] at h ha hb
    obtain ⟨x, y, hx, hy, h⟩ := bind2_eq_some.1 h
    have hx := ha hx
    have hy := hb hy
    have h1 := natOfBool_le
    have hd := Nat.div_le_self x y
    have hc := @divCeil_le x y
    first
      | exact (bound_eq_some.1 h).2 ▸ (bound_eq_some.1 h).1
      | (simp only [Option.some.injEq] at h; subst h; grind)
      | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h; grind)

private theorem neg_ediv_neg (x y : Nat) (hy : y ≠ 0) :
    -(-(x : Int) / (y : Int)) = ((x / y + natOfBool (x % y ≠ 0) : Nat) : Int) := by
  have hxy := Nat.div_add_mod x y
  have hlt := Nat.mod_lt x (Nat.pos_of_ne_zero hy)
  have hy' : (y : Int) ≠ 0 := by exact_mod_cast hy
  have hx : (x : Int) = (y : Int) * ((x / y : Nat) : Int) + ((x % y : Nat) : Int) := by
    exact_mod_cast hxy.symm
  generalize x / y = q at hx ⊢
  generalize hr : x % y = r at hx hlt ⊢
  by_cases h0 : r = 0
  · subst h0
    have : -(x : Int) = (y : Int) * (-(q : Int)) := by rw [hx]; ring
    rw [this, Int.mul_ediv_cancel_left _ hy']
    simp [natOfBool]
  · have : -(x : Int) = ((y : Int) - r) + (-((q : Int) + 1)) * (y : Int) := by rw [hx]; ring
    rw [this, Int.add_mul_ediv_right _ _ hy', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp [natOfBool, h0]

/-- A bounded value is the value. -/
theorem Expr.eval_of_fits {addr : Nat → Bool} {env : Env} {e : Expr} {v : Nat}
    (h : e.fits addr env = some v) : e.eval env = v := by
  induction e using Expr.induction_mem generalizing v with
  | mem ranges ih => rw [Expr.fits_mem] at h; rw [Expr.eval_mem]; exact ih h
  | eq a b ha hb | ne a b ha hb =>
    simp only [Expr.fits, Expr.fold, fitsAlg] at h ha hb
    split at h
    · rename_i x y hp
      obtain ⟨rfl, rfl⟩ := Expr.addressPair_some hp
      simp only [Option.some.injEq] at h; subst h
      simp only [Expr.eval, ofBool, natOfBool]
      split <;> simp_all
    · obtain ⟨x, y, hx, hy, h⟩ := bind2_eq_some.1 h
      simp only [Expr.eval, ha hx, hb hy, ofBool, Option.some.injEq] at h ⊢
      subst h
      simp only [natOfBool]
      split <;> split <;> simp_all
  | num n => obtain ⟨-, rfl⟩ := bound_eq_some.1 h; rfl
  | term t => obtain ⟨-, rfl⟩ := bound_eq_some.1 h; rfl
  | log256 a ha =>
    simp only [Expr.fits, Expr.fold, fitsAlg, Option.bind_eq_some_iff, Option.some.injEq] at h ha
    obtain ⟨x, hx, rfl⟩ := h
    simp [Expr.eval, ha hx]
  | not a ha =>
    simp only [Expr.fits, Expr.fold, fitsAlg, Option.bind_eq_some_iff, Option.some.injEq] at h ha
    obtain ⟨x, hx, rfl⟩ := h
    by_cases h0 : x = 0 <;> simp [Expr.eval, ha hx, ofBool, natOfBool, h0]
  | add a b ha hb | sub a b ha hb | mul a b ha hb | divFloor a b ha hb | divCeil a b ha hb
  | max a b ha hb | ite a b ha hb | lt a b ha hb | le a b ha hb
  | and a b ha hb | or a b ha hb =>
    simp only [Expr.fits, Expr.fold, fitsAlg] at h ha hb
    obtain ⟨x, y, hx, hy, h⟩ := bind2_eq_some.1 h
    simp only [Expr.eval, ha hx, hb hy]
    clear ha hb hx hy
    try simp only [ofBool, bound] at h ⊢
    first
      | (simp only [Option.some.injEq] at h; subst h)
      | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h)
    first
      | (push_cast; rfl)
      | omega
      | exact neg_ediv_neg x y ‹_›
      | (simp only [natOfBool]; split <;> split <;> simp_all)
      | (split <;> simp_all)

/-! ## The compiler -/

open Wasm

/-- `2^63 − 1`, the largest value. -/
def maxValue : UInt64 := 0x7FFFFFFFFFFFFFFF

section Code

variable (n : Nat)

/-! The scratch locals `x` (index `n`) and `y` (index `n + 1`) follow the `n` parameters. -/

/-- Pop the operands into the scratch locals: `x` the lower, `y` the top. -/
def saveXY : Program := [.localSet (n + 1), .localSet n]

/-- Trap, by dividing 1 by 0, unless the i32 that `ok` pushes is not 0. -/
def assert (ok : Program) : Program := [.const 1] ++ ok ++ [.divU, .drop]

/-- `x + y < 2^63`: the sum's top bit is 0. -/
def addOk : Program :=
  [.localGet n, .localGet (n + 1), .addI64, .constI64 63, .shrUI64, .eqzI64]
/-- `y ≤ x`. -/
def subOk : Program := [.localGet (n + 1), .localGet n, .leUI64]
/-- `x ≤ (2^63 − 1) / max(y, 1)`, that is `x × y < 2^63`. -/
def mulOk : Program :=
  [.localGet n, .constI64 maxValue, .localGet (n + 1), .localGet (n + 1), .eqzI64, .extendUI32,
    .orI64, .divUI64, .leUI64]

def addTail : Program :=
  saveXY n ++ assert (addOk n) ++ [.localGet n, .localGet (n + 1), .addI64]
def subTail : Program :=
  saveXY n ++ assert (subOk n) ++ [.localGet n, .localGet (n + 1), .subI64]
def mulTail : Program :=
  saveXY n ++ assert (mulOk n) ++ [.localGet n, .localGet (n + 1), .mulI64]
def divFloorTail : Program := [.divUI64]
/-- `x / y + (x % y ≠ 0)`. -/
def divCeilTail : Program :=
  saveXY n ++ [.localGet n, .localGet (n + 1), .divUI64, .localGet n, .localGet (n + 1), .remUI64,
    .constI64 0, .neI64, .extendUI32, .addI64]
/-- `(71 − clz(x − 1)) / 8` when `x ≠ 0`, and 0 when `x = 0`. -/
def log256Tail : Program :=
  [.localSet n, .constI64 71, .localGet n, .constI64 1, .subI64, .clzI64, .subI64, .constI64 8,
    .divUI64, .constI64 0, .localGet n, .constI64 0, .neI64, .select]
def maxTail : Program :=
  saveXY n ++ [.localGet n, .localGet (n + 1), .localGet n, .localGet (n + 1), .gtUI64, .select]
def iteTail : Program :=
  saveXY n ++ [.localGet n, .constI64 0, .localGet (n + 1), .constI64 0, .neI64, .select]
def eqTail : Program := [.eqI64, .extendUI32]
def neTail : Program := [.neI64, .extendUI32]
def ltTail : Program := [.ltUI64, .extendUI32]
def leTail : Program := [.leUI64, .extendUI32]
/-- `(x | y) ≠ 0`. -/
def orTail : Program := [.orI64, .constI64 0, .neI64, .extendUI32]
/-- `x = 0`. -/
def notTail : Program := [.eqzI64, .extendUI32]
def andTail : Program :=
  saveXY n ++ [.localGet n, .constI64 0, .neI64, .localGet (n + 1), .constI64 0, .neI64, .and,
    .extendUI32]

/-- The code of a constant: it, or a trap when it is `2^63` or more (the trap is extended to
an i64 so that the code type-checks). -/
def numCode (v : Nat) : Program :=
  if v < 2 ^ 63 then [.constI64 (UInt64.ofNat v)] else [.const 1, .const 0, .divU, .extendUI32]

/-- The code of `a = b` (`ne := false`) or `a ≠ b` (`ne := true`): the input `.same x y` when `a`
and `b` are the address terms `x` and `y`, so that no code reads an address, and otherwise the
code of the operands `ca` and `cb` and a comparison. -/
def cmpCode (addr : Nat → Bool) (ix : Input → Nat) (ne : Bool) (a b : Expr) (ca cb : Program) :
    Program :=
  match Expr.addressPair addr a b with
  | some (x, y) => [.localGet (ix (.same x y))] ++ (if ne then [.eqzI64, .extendUI32] else [])
  | none => ca ++ cb ++ (if ne then neTail else eqTail)

/-- The code of the operations, with the input `i` in local `ix i` and the scratch locals at
`n` and `n + 1`. Each pushes one i64. -/
def compileAlg (addr : Nat → Bool) (ix : Input → Nat) : Alg Program where
  num v := numCode v
  term t := [.localGet (ix (.term t))]
  add a b := a ++ b ++ addTail n
  sub a b := a ++ b ++ subTail n
  mul a b := a ++ b ++ mulTail n
  divFloor a b := a ++ b ++ divFloorTail
  divCeil a b := a ++ b ++ divCeilTail n
  log256 a := a ++ log256Tail n
  max a b := a ++ b ++ maxTail n
  ite a c := a ++ c ++ iteTail n
  eq ea eb a b := cmpCode addr ix false ea eb a b
  ne ea eb a b := cmpCode addr ix true ea eb a b
  lt a b := a ++ b ++ ltTail
  le a b := a ++ b ++ leTail
  or a b := a ++ b ++ orTail
  not a := a ++ notTail
  and a b := a ++ b ++ andTail n

end Code

/-- The code of a cost, when `addr` says which operands are addresses, with the input `i` in local
`ix i` and the scratch locals at `n` and `n + 1`: it pushes the cost's value as an i64, or
traps. -/
def compileCode (addr : Nat → Bool) (ix : Input → Nat) (n : Nat) (e : Expr) : Program :=
  e.fold (compileAlg n addr ix)

/-- The local that holds an input: its position in the inputs. -/
def Expr.inputIndex (addr : Nat → Bool) (e : Expr) (i : Input) : Nat := (e.inputs addr).idxOf i

/-- The function of a cost, when `addr` says which operands are addresses: one i64 parameter per
input, in the order of `Expr.inputs addr`, two i64 scratch locals, and one i64 result. -/
def compile (addr : Nat → Bool) (e : Expr) : Function where
  params := (e.inputs addr).map fun _ => .i64
  locals := [.i64, .i64]
  body := compileCode addr (e.inputIndex addr) (e.inputs addr).length e
  results := [.i64]

/-- The module of the costs of a page, each a name, the operands that are addresses, and a
formula: function `k` is the `k`th cost, exported under its name. -/
def gasModule (costs : List (String × (Nat → Bool) × Expr)) : Module where
  funcs := costs.map fun c => compile c.2.1 c.2.2
  exports := costs.mapIdx fun i c => { name := c.1, funcIdx := i }

/-- The parameters of the function of `e` for the values `env`: the value of each input, a term's
value or the bit of an address comparison. -/
def Expr.args (addr : Nat → Bool) (e : Expr) (env : Env) : List Value :=
  (e.inputs addr).map fun i => .i64 (UInt64.ofNat (i.value env))

/-! ## Running the code

The invariant is about the operand stack only: the code of a cost, run on a stack `s` before
code `k`, reaches the stack `v :: s` before `k`, or traps. The parameters, the control frames
and the store do not change; the scratch locals may. -/

namespace Run

open Wasm.SmallStep

variable {α : Type}

/-- What stays fixed while a cost's code runs. -/
structure Frame (α : Type) where
  params : List Value
  arity : Nat
  rem : List Value
  ctl : List ControlFrame
  calls : List CallFrame
  store : MachineStore α

/-- The machine running `code` on `stack`, with scratch locals `x` and `y`. -/
abbrev Frame.at (F : Frame α) (x y : Value) (stack : List Value) (code : Program) : Config α :=
  ⟨.running ⟨⟨F.params, [x, y], stack⟩, code, F.arity, F.rem, F.ctl, F.calls⟩, F.store⟩

/-- The machine trapped on a division by zero. -/
abbrev Frame.trap (F : Frame α) : Config α := ⟨.trapped .integerDivideByZero, F.store⟩

/-- `code` runs from `stack` to `stack'`, whatever follows it. -/
def Reaches (F : Frame α) (x y : Value) (stack : List Value) (code : Program)
    (x' y' : Value) (stack' : List Value) : Prop :=
  ∀ k, ∃ tr, Steps (F.at x y stack (code ++ k)) tr (F.at x' y' stack' k)

/-- `code` traps, whatever follows it. -/
def Traps (F : Frame α) (x y : Value) (stack : List Value) (code : Program) : Prop :=
  ∀ k, ∃ tr, Steps (F.at x y stack (code ++ k)) tr F.trap

theorem Reaches.trans {F : Frame α} {x y x' y' x'' y'' : Value} {s s' s'' : List Value}
    {c c' : Program} (h : Reaches F x y s c x' y' s') (h' : Reaches F x' y' s' c' x'' y'' s'') :
    Reaches F x y s (c ++ c') x'' y'' s'' := by
  intro k
  obtain ⟨tr, h⟩ := h (c' ++ k)
  obtain ⟨tr', h'⟩ := h' k
  exact ⟨tr ++ tr', by rw [List.append_assoc]; exact h.trans h'⟩

theorem Reaches.traps {F : Frame α} {x y x' y' : Value} {s s' : List Value}
    {c c' : Program} (h : Reaches F x y s c x' y' s') (h' : Traps F x' y' s' c') :
    Traps F x y s (c ++ c') := by
  intro k
  obtain ⟨tr, h⟩ := h (c' ++ k)
  obtain ⟨tr', h'⟩ := h' k
  exact ⟨tr ++ tr', by rw [List.append_assoc]; exact h.trans h'⟩

theorem Traps.append {F : Frame α} {x y : Value} {s : List Value} {c : Program}
    (h : Traps F x y s c) (c' : Program) : Traps F x y s (c ++ c') := by
  intro k
  obtain ⟨tr, h⟩ := h (c' ++ k)
  exact ⟨tr, by rw [List.append_assoc]; exact h⟩

theorem Reaches.of_eq {F : Frame α} {x y x' y' : Value} {s s' : List Value} {c : Program}
    (h : Reaches F x y s c x' y' s') (hs : s' = s'') : Reaches F x y s c x' y' s'' :=
  hs ▸ h

/-! ### Steps of single instructions in a frame -/

section
variable {F : Frame α} {n : Nat} (hn : F.params.length = n) {x y v : Value} {s : List Value}
  {k : Program}
include hn

theorem step_getX :
    Step (F.at x y s (.localGet n :: k)) (.instruction (.localGet n)) (F.at x y (x :: s) k) :=
  Step.localGet (by simp [hn])

theorem step_getY :
    Step (F.at x y s (.localGet (n + 1) :: k)) (.instruction (.localGet (n + 1)))
      (F.at x y (y :: s) k) :=
  Step.localGet (by simp [hn])

theorem step_setX :
    Step (F.at x y (v :: s) (.localSet n :: k)) (.instruction (.localSet n)) (F.at v y s k) :=
  Step.localSet (locals' := ⟨F.params, [v, y], v :: s⟩) (by simp [hn])

theorem step_setY :
    Step (F.at x y (v :: s) (.localSet (n + 1) :: k)) (.instruction (.localSet (n + 1)))
      (F.at x v s k) :=
  Step.localSet (locals' := ⟨F.params, [x, v], v :: s⟩) (by simp [hn])

theorem reaches_saveXY : Reaches F x y (v' :: v :: s) (saveXY n) v v' s := fun _ =>
  ⟨_, .cons (step_setY hn) (.cons (step_setX hn) (.refl _))⟩

end

theorem step_getParam {F : Frame α} {i : Nat} {v x y : Value} {s : List Value} {k : Program}
    (h : F.params[i]? = some v) :
    Step (F.at x y s (.localGet i :: k)) (.instruction (.localGet i)) (F.at x y (v :: s) k) :=
  Step.localGet (by
    have hi : i < F.params.length := by
      rcases Nat.lt_or_ge i F.params.length with hi | hi
      · exact hi
      · simp [List.getElem?_eq_none hi] at h
    simp only [Locals.get, hi, ite_true]; exact h)

theorem reaches_assert {F : Frame α} {x y : Value} {s : List Value} {ok : Program} {c : UInt32}
    (hok : Reaches F x y (.i32 1 :: s) ok x y (.i32 c :: .i32 1 :: s)) (hc : c ≠ 0) :
    Reaches F x y s (assert ok) x y s := by
  intro k
  obtain ⟨tr, h⟩ := hok ([.divU, .drop] ++ k)
  rw [show assert ok ++ k = .const 1 :: (ok ++ ([.divU, .drop] ++ k)) by simp [assert]]
  exact ⟨_, .cons Step.const (h.trans (.cons (Step.divU hc) (.cons Step.drop (.refl _))))⟩

theorem traps_assert {F : Frame α} {x y : Value} {s : List Value} {ok : Program}
    (hok : Reaches F x y (.i32 1 :: s) ok x y (.i32 0 :: .i32 1 :: s)) :
    Traps F x y s (assert ok) := by
  intro k
  obtain ⟨tr, h⟩ := hok ([.divU, .drop] ++ k)
  rw [show assert ok ++ k = .const 1 :: (ok ++ ([.divU, .drop] ++ k)) by simp [assert]]
  exact ⟨_, .cons Step.const (h.trans (.cons Step.divUZero (.refl _)))⟩

/-! ### Arithmetic on 64-bit values below `2^63` -/

/-- A value as an i64. -/
abbrev nat64 (v : Nat) : Value := .i64 (UInt64.ofNat v)

theorem toNat_of_lt {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a :=
  UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using h)

theorem toNat_of_limit {a : Nat} (h : a < 2 ^ 63) : (UInt64.ofNat a).toNat = a :=
  toNat_of_lt (by omega)

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    UInt64.ofNat a = UInt64.ofNat b ↔ a = b := by
  rw [← UInt64.toNat_inj, toNat_of_limit ha, toNat_of_limit hb]

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    UInt64.ofNat a < UInt64.ofNat b ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, toNat_of_limit ha, toNat_of_limit hb]

theorem ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    UInt64.ofNat a ≤ UInt64.ofNat b ↔ a ≤ b := by
  rw [UInt64.le_iff_toNat_le, toNat_of_limit ha, toNat_of_limit hb]

theorem ofNat_eq_zero_iff {a : Nat} (ha : a < 2 ^ 63) : UInt64.ofNat a = 0 ↔ a = 0 := by
  rw [← UInt64.toNat_inj, toNat_of_limit ha]; simp

theorem ofNat_div {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    UInt64.ofNat a / UInt64.ofNat b = UInt64.ofNat (a / b) := by
  rw [← UInt64.toNat_inj, UInt64.toNat_div, toNat_of_limit ha, toNat_of_limit hb,
    toNat_of_limit (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem extend_ite (p : Prop) [Decidable p] :
    UInt64.ofNat (UInt32.toNat (if p then 1 else 0)) = UInt64.ofNat (natOfBool p) := by
  by_cases h : p <;> simp [h, natOfBool]

/-! ### The code of each operation -/

/-- What code does from the stack `s`: replace it by `v :: s₀` for a bounded value `some v`,
or trap for `none`. -/
def Outcome (F : Frame α) (x y : Value) (s : List Value) (code : Program) (s₀ : List Value) :
    Option Nat → Prop
  | some v => ∃ x' y', Reaches F x y s code x' y' (nat64 v :: s₀)
  | none => Traps F x y s code

/-- The code `tail` of a binary operation, run on the values of the operands, does `f`. -/
def TailOk (n : Nat) (tail : Program) (f : Nat → Nat → Option Nat) : Prop :=
  ∀ (α : Type) (F : Frame α), F.params.length = n → ∀ a b x y s, a < 2 ^ 63 → b < 2 ^ 63 →
    Outcome F x y (nat64 b :: nat64 a :: s) tail s (f a b)

theorem fin {F : Frame α} {x y v v' : Value} {s : List Value} {k : Program} (h : v = v') :
    Steps (F.at x y (v :: s) k) [] (F.at x y (v' :: s) k) := h ▸ .refl _

section
variable {n : Nat}

theorem tail_add : TailOk n (addTail n) (fun a b => bound (a + b)) := by
  intro α F hn a b x y s ha hb
  have hok : ∀ s', Reaches F (nat64 a) (nat64 b) s' (addOk n) (nat64 a) (nat64 b)
      (.i32 (if (UInt64.ofNat a + UInt64.ofNat b) >>> (63 % 64) = 0 then 1 else 0) :: s') :=
    fun s' k => ⟨_, .cons (step_getX hn) (.cons (step_getY hn) (.cons Step.addI64
      (.cons Step.constI64 (.cons Step.shrUI64 (.cons (Step.eqzI64 rfl) (.refl _))))))⟩
  have hres : Reaches F (nat64 a) (nat64 b) s [.localGet n, .localGet (n + 1), .addI64]
      (nat64 a) (nat64 b) (nat64 (a + b) :: s) := fun k =>
    ⟨_, .cons (step_getX hn) (.cons (step_getY hn) (.cons Step.addI64
      (fin (by simp [nat64, UInt64.ofNat_add]))))⟩
  have hshift : (UInt64.ofNat a + UInt64.ofNat b) >>> (63 % 64) = 0 ↔ a + b < 2 ^ 63 := by
    rw [← UInt64.ofNat_add, ← UInt64.toNat_inj, UInt64.toNat_shiftRight,
      toNat_of_lt (by omega)]
    simp [Nat.shiftRight_eq_div_pow]
  dsimp only [bound]
  split
  · exact ⟨_, _, (reaches_saveXY hn).trans
      ((reaches_assert (hok _) (by simp only [hshift.2 ‹_›, ite_true]; decide)).trans hres)⟩
  · exact (reaches_saveXY hn).traps ((traps_assert (by
      have := hok (.i32 1 :: s); rwa [ite_eq_right_iff.2 (fun h => absurd (hshift.1 h) ‹_›)] at this)).append _)


theorem tail_sub : TailOk n (subTail n) (fun a b => if b ≤ a then some (a - b) else none) := by
  intro α F hn a b x y s ha hb
  have hok : ∀ s', Reaches F (nat64 a) (nat64 b) s' (subOk n) (nat64 a) (nat64 b)
      (.i32 (if UInt64.ofNat b ≤ UInt64.ofNat a then 1 else 0) :: s') :=
    fun s' k => ⟨_, .cons (step_getY hn) (.cons (step_getX hn) (.cons (Step.leUI64 rfl) (.refl _)))⟩
  have hle := ofNat_le_iff hb ha
  dsimp only
  split
  · have hres : Reaches F (nat64 a) (nat64 b) s [.localGet n, .localGet (n + 1), .subI64]
        (nat64 a) (nat64 b) (nat64 (a - b) :: s) := fun k =>
      ⟨_, .cons (step_getX hn) (.cons (step_getY hn) (.cons Step.subI64 (fin (by
        simp only [nat64, Value.i64.injEq]
        rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (hle.2 ‹_›), toNat_of_limit ha,
          toNat_of_limit hb, toNat_of_limit (by omega)]))))⟩
    exact ⟨_, _, (reaches_saveXY hn).trans
      ((reaches_assert (hok _) (by simp only [hle.2 ‹_›, ite_true]; decide)).trans hres)⟩
  · exact (reaches_saveXY hn).traps ((traps_assert (by
      have := hok (.i32 1 :: s); rwa [ite_eq_right_iff.2 (fun h => absurd (hle.1 h) ‹_›)] at this)).append _)

theorem tail_mul : TailOk n (mulTail n) (fun a b => bound (a * b)) := by
  intro α F hn a b x y s ha hb
  have hd : (UInt64.ofNat b ||| UInt64.ofNat (UInt32.toNat (if UInt64.ofNat b = 0 then 1 else 0))).toNat
      = if b = 0 then 1 else b := by
    by_cases h0 : b = 0
    · subst h0; decide
    · simp [h0, (ofNat_eq_zero_iff hb).not.2 h0, toNat_of_limit hb]
  have hd0 : (UInt64.ofNat b ||| UInt64.ofNat (UInt32.toNat (if UInt64.ofNat b = 0 then 1 else 0)))
      ≠ 0 := by
    intro h; rw [h] at hd; split at hd <;> simp_all
  have hok : ∀ s', Reaches F (nat64 a) (nat64 b) s' (mulOk n) (nat64 a) (nat64 b)
      (.i32 (if UInt64.ofNat a ≤ maxValue / (UInt64.ofNat b |||
        UInt64.ofNat (UInt32.toNat (if UInt64.ofNat b = 0 then 1 else 0))) then 1 else 0) :: s') :=
    fun s' k => ⟨_, .cons (step_getX hn) (.cons Step.constI64 (.cons (step_getY hn)
      (.cons (step_getY hn) (.cons (Step.eqzI64 rfl) (.cons Step.extendUI32
      (.cons Step.orI64 (.cons (Step.divUI64 hd0) (.cons (Step.leUI64 rfl) (by
        rw [SmallStep.extendUnsigned32To64_eq]; exact .refl _)))))))))⟩
  have hcond : UInt64.ofNat a ≤ maxValue / (UInt64.ofNat b |||
      UInt64.ofNat (UInt32.toNat (if UInt64.ofNat b = 0 then 1 else 0))) ↔ a * b < 2 ^ 63 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, hd, toNat_of_limit ha]
    have : maxValue.toNat = 2 ^ 63 - 1 := rfl
    rw [this]
    split
    · subst_vars; simp; omega
    · rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hres : Reaches F (nat64 a) (nat64 b) s [.localGet n, .localGet (n + 1), .mulI64]
      (nat64 a) (nat64 b) (nat64 (a * b) :: s) := fun k =>
    ⟨_, .cons (step_getX hn) (.cons (step_getY hn) (.cons Step.mulI64
      (fin (by simp [nat64, UInt64.ofNat_mul]))))⟩
  dsimp only [bound]
  split
  · exact ⟨_, _, (reaches_saveXY hn).trans
      ((reaches_assert (hok _) (by simp only [hcond.2 ‹_›, ite_true]; decide)).trans hres)⟩
  · exact (reaches_saveXY hn).traps ((traps_assert (by
      have := hok (.i32 1 :: s)
      rwa [ite_eq_right_iff.2 (fun h => absurd (hcond.1 h) ‹_›)] at this)).append _)

theorem tail_divFloor : TailOk n divFloorTail (fun a b => if b = 0 then none else some (a / b)) := by
  intro α F hn a b x y s ha hb
  dsimp only
  split <;> rename_i hb0
  · subst hb0
    exact fun k => ⟨_, .cons Step.divUI64Zero (.refl _)⟩
  · refine ⟨x, y, fun k => ⟨_, .cons (Step.divUI64 ((ofNat_eq_zero_iff hb).not.2 hb0)) (fin ?_)⟩⟩
    rw [ofNat_div ha hb]

theorem tail_divCeil :
    TailOk n (divCeilTail n)
      (fun a b => if b = 0 then none else some (a / b + natOfBool (a % b ≠ 0))) := by
  intro α F hn a b x y s ha hb
  dsimp only
  split <;> rename_i hb0
  · subst hb0
    exact (reaches_saveXY hn).traps fun k =>
      ⟨_, .cons (step_getX hn) (.cons (step_getY hn) (.cons Step.divUI64Zero (.refl _)))⟩
  · have hb0' := (ofNat_eq_zero_iff hb).not.2 hb0
    refine ⟨_, _, (reaches_saveXY hn).trans fun k => ⟨_, .cons (step_getX hn)
      (.cons (step_getY hn) (.cons (Step.divUI64 hb0') (.cons (step_getX hn) (.cons (step_getY hn)
      (.cons (Step.remUI64 hb0') (.cons Step.constI64 (.cons (Step.neI64 rfl)
      (.cons Step.extendUI32 (.cons Step.addI64 (fin ?_))))))))))⟩⟩
    simp only [nat64]
    rw [SmallStep.extendUnsigned32To64_eq, extend_ite, UInt64.ofNat_add, ofNat_div ha hb]
    have hm : UInt64.ofNat a % UInt64.ofNat b = 0 ↔ a % b = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, toNat_of_limit ha, toNat_of_limit hb]; simp
    simp [hm]


theorem tail_max : TailOk n (maxTail n) (fun a b => some (Max.max a b)) := by
  intro α F hn a b x y s ha hb
  refine ⟨_, _, (reaches_saveXY hn).trans fun k => ⟨_, .cons (step_getX hn)
    (.cons (step_getY hn) (.cons (step_getX hn) (.cons (step_getY hn) (.cons (Step.gtUI64 rfl)
    (.cons (Step.select rfl) (fin ?_))))))⟩⟩
  have hlt := ofNat_lt_iff hb ha
  by_cases h : b < a
  · simp [hlt.2 h, Nat.max_eq_left h.le]
  · simp [show ¬ UInt64.ofNat a > UInt64.ofNat b from fun h' => h (hlt.1 h'),
      Nat.max_eq_right (Nat.le_of_not_lt h)]

theorem tail_ite : TailOk n (iteTail n) (fun a c => some (if c ≠ 0 then a else 0)) := by
  intro α F hn a c x y s ha hc
  refine ⟨_, _, (reaches_saveXY hn).trans fun k => ⟨_, .cons (step_getX hn)
    (.cons Step.constI64 (.cons (step_getY hn) (.cons Step.constI64 (.cons (Step.neI64 rfl)
    (.cons (Step.select rfl) (fin ?_))))))⟩⟩
  by_cases h : c = 0
  · subst h; simp
  · simp [h, (ofNat_eq_zero_iff hc).not.2 h]

theorem tail_eq : TailOk n eqTail (fun a b => some (natOfBool (a = b))) := by
  intro α F hn a b x y s ha hb
  refine ⟨x, y, fun k => ⟨_, .cons (Step.eqI64 rfl) (.cons Step.extendUI32 (fin ?_))⟩⟩
  rw [SmallStep.extendUnsigned32To64_eq, extend_ite]
  simp only [ofNat_eq_iff ha hb]

theorem tail_ne : TailOk n neTail (fun a b => some (natOfBool (a ≠ b))) := by
  intro α F hn a b x y s ha hb
  refine ⟨x, y, fun k => ⟨_, .cons (Step.neI64 rfl) (.cons Step.extendUI32 (fin ?_))⟩⟩
  rw [SmallStep.extendUnsigned32To64_eq, extend_ite]
  simp only [ne_eq, ofNat_eq_iff ha hb]

theorem tail_lt : TailOk n ltTail (fun a b => some (natOfBool (a < b))) := by
  intro α F hn a b x y s ha hb
  refine ⟨x, y, fun k => ⟨_, .cons (Step.ltUI64 rfl) (.cons Step.extendUI32 (fin ?_))⟩⟩
  rw [SmallStep.extendUnsigned32To64_eq, extend_ite]
  simp only [ofNat_lt_iff ha hb]

theorem tail_le : TailOk n leTail (fun a b => some (natOfBool (a ≤ b))) := by
  intro α F hn a b x y s ha hb
  refine ⟨x, y, fun k => ⟨_, .cons (Step.leUI64 rfl) (.cons Step.extendUI32 (fin ?_))⟩⟩
  rw [SmallStep.extendUnsigned32To64_eq, extend_ite]
  simp only [ofNat_le_iff ha hb]

theorem tail_or : TailOk n orTail (fun a b => some (natOfBool (a ≠ 0 ∨ b ≠ 0))) := by
  intro α F hn a b x y s ha hb
  refine ⟨x, y, fun k => ⟨_, .cons Step.orI64 (.cons Step.constI64 (.cons (Step.neI64 rfl)
    (.cons Step.extendUI32 (fin ?_))))⟩⟩
  rw [SmallStep.extendUnsigned32To64_eq, extend_ite]
  have hz : UInt64.ofNat a ||| UInt64.ofNat b = 0 ↔ a = 0 ∧ b = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_or, toNat_of_limit ha, toNat_of_limit hb]
    exact Nat.or_eq_zero_iff
  by_cases h : a = 0 ∧ b = 0
  · simp [h]
  · have : ¬ (UInt64.ofNat a ||| UInt64.ofNat b = 0) := fun h' => h (hz.1 h')
    have h' : a ≠ 0 ∨ b ≠ 0 := by omega
    simp only [ne_eq, this, not_false_eq_true]
    simp only [ne_eq] at h'
    simp [h']

theorem tail_and : TailOk n (andTail n) (fun a b => some (natOfBool (a ≠ 0 ∧ b ≠ 0))) := by
  intro α F hn a b x y s ha hb
  refine ⟨_, _, (reaches_saveXY hn).trans fun k => ⟨_, .cons (step_getX hn)
    (.cons Step.constI64 (.cons (Step.neI64 rfl) (.cons (step_getY hn) (.cons Step.constI64
    (.cons (Step.neI64 rfl) (.cons Step.and (.cons Step.extendUI32 (fin ?_))))))))⟩⟩
  rw [SmallStep.extendUnsigned32To64_eq]
  by_cases h1 : a = 0 <;> by_cases h2 : b = 0 <;>
    simp [h1, h2, (ofNat_eq_zero_iff ha).not, (ofNat_eq_zero_iff hb).not, natOfBool]

theorem tail_log256 (F : Frame α) (hn : F.params.length = n) (a : Nat) (x y : Value)
    (s : List Value) (ha : a < 2 ^ 63) :
    Outcome F x y (nat64 a :: s) (log256Tail n) s (some (Nat.clog 256 a)) := by
  have h8 : (8 : UInt64) ≠ 0 := by decide
  refine ⟨_, _, fun k => ⟨_, .cons (step_setX hn) (.cons Step.constI64 (.cons (step_getX hn)
    (.cons Step.constI64 (.cons Step.subI64 (.cons Step.clzI64 (.cons Step.subI64
    (.cons Step.constI64 (.cons (Step.divUI64 h8) (.cons Step.constI64 (.cons (step_getX hn)
    (.cons Step.constI64 (.cons (Step.neI64 rfl) (.cons (Step.select rfl) (fin ?_))))))))))))))⟩⟩
  by_cases h : a = 0
  · subst h; simp
  · have hu := (ofNat_eq_zero_iff ha).not.2 h
    simp only [hu, ne_eq, not_false_eq_true, ite_true, nat64]
    have hc : Wasm.clz64 64 (UInt64.ofNat a - 1) ≤ 64 := by rw [clz64_eq]; omega
    have hlog := clog256_eq_clz (UInt64.ofNat a) hu
    rw [toNat_of_limit ha] at hlog
    rw [hlog]
    generalize Wasm.clz64 64 (UInt64.ofNat a - 1) = c at hc ⊢
    simp only [show ¬ (1 : UInt32) = 0 by decide, not_false_eq_true, ite_true, Value.i64.injEq]
    have hc' : UInt64.ofNat c ≤ 71 := by
      rw [UInt64.le_iff_toNat_le, toNat_of_lt (by omega)]; simp; omega
    rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hc',
      toNat_of_lt (by omega), toNat_of_lt (by omega)]
    simp

end


/-! ### The code of a cost -/

/-- The input `i` has a value below `2^63`, which is parameter `ix i`. -/
def Avail (ix : Input → Nat) (env : Env) (params : List Value) (i : Input) : Prop :=
  i.value env < 2 ^ 63 ∧ params[ix i]? = some (nat64 (i.value env))

/-- The invariant: when the inputs of `e` are available, the code of `e` pushes the bounded value
of `e` on the stack, or traps when there is none. -/
def Good (addr : Nat → Bool) (ix : Input → Nat) (n : Nat) (env : Env) (e : Expr) : Prop :=
  ∀ (α : Type) (F : Frame α), F.params.length = n →
    (∀ i ∈ e.atoms addr, Avail ix env F.params i) →
    ∀ x y s, Outcome F x y s (compileCode addr ix n e) s (e.fits addr env)

section
variable {addr : Nat → Bool} {ix : Input → Nat} {n : Nat} {env : Env}

theorem good_bin {e a b : Expr} {f : Nat → Nat → Option Nat} {tail : Program}
    (hatoms : e.atoms addr = a.atoms addr ++ b.atoms addr)
    (hfits : e.fits addr env = bind2 (a.fits addr env) (b.fits addr env) f)
    (hcode : compileCode addr ix n e =
      compileCode addr ix n a ++ (compileCode addr ix n b ++ tail))
    (htail : TailOk n tail f) (ha : Good addr ix n env a) (hb : Good addr ix n env b) :
    Good addr ix n env e := by
  intro α F hn hav x y s
  rw [hatoms] at hav
  have oa := ha α F hn (fun t ht => hav t (List.mem_append_left _ ht)) x y s
  rw [hfits, hcode]
  cases hfa : a.fits addr env with
  | none => rw [hfa] at oa; exact Traps.append oa _
  | some va =>
    rw [hfa] at oa
    obtain ⟨x1, y1, ra⟩ := oa
    have ob := hb α F hn (fun t ht => hav t (List.mem_append_right _ ht)) x1 y1 (nat64 va :: s)
    cases hfb : b.fits addr env with
    | none => rw [hfb] at ob; exact ra.traps (Traps.append ob _)
    | some vb =>
      rw [hfb] at ob
      obtain ⟨x2, y2, rb⟩ := ob
      have ot := htail α F hn va vb x2 y2 s (Expr.fits_lt hfa) (Expr.fits_lt hfb)
      simp only [bind2, Option.bind_some]
      cases hf : f va vb with
      | none => rw [hf] at ot; exact ra.traps (rb.traps ot)
      | some v =>
        rw [hf] at ot
        obtain ⟨x3, y3, rt⟩ := ot
        exact ⟨x3, y3, ra.trans (rb.trans rt)⟩

/-- A comparison: of two address terms it reads its own input, and otherwise it is an operation
on the values of its operands. -/
theorem good_cmp {e a b : Expr} (ne : Bool) {f : Nat → Nat → Option Nat}
    {cmp : Nat → Nat → Bool}
    (hcmp : ∀ u w, cmp u w = if ne then !decide (u = w) else decide (u = w))
    (hatoms : e.atoms addr = match Expr.addressPair addr a b with
      | some (x, y) => [.same x y]
      | none => a.atoms addr ++ b.atoms addr)
    (hfits : e.fits addr env = match Expr.addressPair addr a b with
      | some (x, y) => some (natOfBool (cmp (env x) (env y)))
      | none => bind2 (a.fits addr env) (b.fits addr env) f)
    (hcode : compileCode addr ix n e =
      cmpCode addr ix ne a b (compileCode addr ix n a) (compileCode addr ix n b))
    (htail : TailOk n (if ne then neTail else eqTail) f)
    (ha : Good addr ix n env a) (hb : Good addr ix n env b) : Good addr ix n env e := by
  cases hp : Expr.addressPair addr a b with
  | none =>
    rw [hp] at hatoms hfits
    exact good_bin hatoms hfits (by rw [hcode, cmpCode, hp, List.append_assoc]) htail ha hb
  | some p =>
    obtain ⟨x, y⟩ := p
    rw [hp] at hatoms hfits
    intro α F hn hav x' y' s
    rw [hatoms] at hav
    obtain ⟨-, hget⟩ := hav _ (List.mem_singleton_self _)
    rw [hfits, hcode, cmpCode, hp]
    refine ⟨x', y', fun k => ?_⟩
    simp only [Input.value] at hget
    rw [hcmp]
    cases ne with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.append_nil, List.singleton_append]
      exact ⟨_, .cons (step_getParam hget)
        (fin (by by_cases h : env x = env y <;> simp [h, natOfBool]))⟩
    | true =>
      simp only [ite_true, List.cons_append, List.nil_append]
      refine ⟨_, .cons (step_getParam hget) (.cons (Step.eqzI64 rfl) (.cons Step.extendUI32
        (fin ?_)))⟩
      rw [SmallStep.extendUnsigned32To64_eq]
      by_cases h : env x = env y <;> simp [h, natOfBool]

theorem good_num (v : Nat) : Good addr ix n env (.num v) := by
  intro α F hn hav x y s
  show Outcome F x y s (numCode v) s (bound v)
  unfold numCode bound
  split
  · exact ⟨x, y, fun k => ⟨_, .cons Step.constI64 (.refl _)⟩⟩
  · exact fun k => ⟨_, .cons Step.const (.cons Step.const (.cons Step.divUZero (.refl _)))⟩

theorem good_term (t : Term) : Good addr ix n env (.term t) := by
  intro α F hn hav x y s
  obtain ⟨hlt, hget⟩ := hav (.term t) (by simp [Expr.atoms])
  simp only [Input.value] at hlt hget
  show Outcome F x y s [.localGet (ix (.term t))] s (bound (env t))
  unfold bound
  simp only [hlt, ite_true]
  exact ⟨x, y, fun k => ⟨_, .cons (step_getParam hget) (.refl _)⟩⟩

theorem good_log256 {a : Expr} (ha : Good addr ix n env a) : Good addr ix n env (.log256 a) := by
  intro α F hn hav x y s
  have oa := ha α F hn (fun t ht => hav t (by simpa [Expr.atoms] using ht)) x y s
  show Outcome F x y s (compileCode addr ix n a ++ log256Tail n) s
    ((a.fits addr env).bind fun x => some (Nat.clog 256 x))
  cases hfa : a.fits addr env with
  | none => rw [hfa] at oa; exact Traps.append oa _
  | some va =>
    rw [hfa] at oa
    obtain ⟨x1, y1, ra⟩ := oa
    obtain ⟨x2, y2, rt⟩ := tail_log256 F hn va x1 y1 s (Expr.fits_lt hfa)
    exact ⟨x2, y2, ra.trans rt⟩

theorem good_not {a : Expr} (ha : Good addr ix n env a) : Good addr ix n env (.not a) := by
  intro α F hn hav x y s
  have oa := ha α F hn (fun t ht => hav t (by simpa [Expr.atoms] using ht)) x y s
  show Outcome F x y s (compileCode addr ix n a ++ notTail) s
    ((a.fits addr env).bind fun x => some (natOfBool (x = 0)))
  cases hfa : a.fits addr env with
  | none => rw [hfa] at oa; exact Traps.append oa _
  | some va =>
    rw [hfa] at oa
    obtain ⟨x1, y1, ra⟩ := oa
    refine ⟨x1, y1, ra.trans fun k => ⟨_, .cons (Step.eqzI64 rfl) (.cons Step.extendUI32
      (fin ?_))⟩⟩
    rw [SmallStep.extendUnsigned32To64_eq, extend_ite]
    simp only [ofNat_eq_zero_iff (Expr.fits_lt hfa)]

theorem atoms_mem_of_memExpand {ranges : List (Expr × Expr)} {i : Input}
    (h : i ∈ (Expr.memExpand ranges).atoms addr) : i ∈ (Expr.mem ranges).atoms addr := by
  have hr : ∀ p ∈ ranges, (∀ i ∈ p.1.atoms addr, i ∈ (Expr.mem ranges).atoms addr) ∧
      ∀ i ∈ p.2.atoms addr, i ∈ (Expr.mem ranges).atoms addr := by
    intro p hp
    simp only [Expr.atoms, List.mem_cons]
    have : ∀ (rs : List (Expr × Expr)), p ∈ rs →
        (∀ i ∈ p.1.atoms addr, i ∈ Expr.rangeAtoms addr rs) ∧
          ∀ i ∈ p.2.atoms addr, i ∈ Expr.rangeAtoms addr rs := by
      intro rs hrs
      induction rs with
      | nil => simp at hrs
      | cons q rest ih =>
        obtain ⟨o, s⟩ := q
        simp only [List.mem_cons] at hrs
        simp only [Expr.rangeAtoms, List.mem_append]
        rcases hrs with rfl | hrs
        · exact ⟨fun t ht => .inl (.inl ht), fun t ht => .inl (.inr ht)⟩
        · exact ⟨fun t ht => .inr ((ih hrs).1 t ht), fun t ht => .inr ((ih hrs).2 t ht)⟩
    exact ⟨fun t ht => .inr ((this ranges hp).1 t ht), fun t ht => .inr ((this ranges hp).2 t ht)⟩
  refine Expr.memExpand_closed
    (P := fun e => ∀ i ∈ e.atoms addr, i ∈ (Expr.mem ranges).atoms addr) ranges
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr i h
  · intro _ t ht; simp [Expr.atoms] at ht
  · intro t ht; simp only [Expr.atoms, List.mem_singleton] at ht; subst ht; simp [Expr.atoms]
  rotate_left 7
  · intro a ha t ht
    simp only [Expr.atoms, Expr.addressPair_num, List.mem_append] at ht
    exact ht.elim (ha t) (by simp [Expr.atoms])
  all_goals
    intro a b ha hb t ht
    simp only [Expr.atoms, List.mem_append] at ht
    exact ht.elim (ha t) (hb t)

theorem good_mem {ranges : List (Expr × Expr)}
    (h : Good addr ix n env (Expr.memExpand ranges)) : Good addr ix n env (.mem ranges) := by
  intro α F hn hav x y s
  have := h α F hn (fun t ht => hav t (atoms_mem_of_memExpand ht)) x y s
  rwa [Expr.fits_mem, compileCode, ← Expr.fold_memExpand]

/-- The code of every cost pushes its bounded value, or traps. -/
theorem good (e : Expr) : Good addr ix n env e := by
  induction e using Expr.induction_mem with
  | num v => exact good_num v
  | term t => exact good_term t
  | log256 a ha => exact good_log256 ha
  | mem ranges h => exact good_mem h
  | eq a b ha hb =>
    exact good_cmp false (cmp := fun u w => decide (u = w)) (fun _ _ => rfl)
      (by simp only [Expr.atoms]; split <;> simp_all) rfl rfl tail_eq ha hb
  | ne a b ha hb =>
    exact good_cmp true (cmp := fun u w => decide (u ≠ w)) (fun _ _ => by simp)
      (by simp only [Expr.atoms]; split <;> simp_all) rfl rfl tail_ne ha hb
  | add a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_add ha hb
  | sub a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_sub ha hb
  | mul a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_mul ha hb
  | divFloor a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_divFloor ha hb
  | divCeil a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_divCeil ha hb
  | max a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_max ha hb
  | ite a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_ite ha hb
  | lt a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_lt ha hb
  | and a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_and ha hb
  | le a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_le ha hb
  | or a b ha hb =>
    exact good_bin (by simp only [Expr.atoms]) rfl
      (by simp [compileCode, Expr.fold, compileAlg]) tail_or ha hb
  | not a ha => exact good_not ha

end

end Run


/-! ## Correctness of the shipped module -/

section Correct

open Wasm.SmallStep Run

variable {α : Type}

/-- The result of a cost's function: its bounded value, or a trap on the division by zero that
a failed check performs. -/
def Expr.outcome (addr : Nat → Bool) (e : Expr) (env : Env) : ObservableOutcome :=
  match e.fits addr env with
  | some v => .done [.i64 (UInt64.ofNat v)]
  | none => .trapped .integerDivideByZero

theorem avail_args {addr : Nat → Bool} {e : Expr} {env : Env}
    (henv : ∀ i ∈ e.inputs addr, i.value env < 2 ^ 63) :
    ∀ i ∈ e.atoms addr, Avail (e.inputIndex addr) env (e.args addr env) i := by
  intro t ht
  have hin : t ∈ e.inputs addr := List.mem_eraseDups.2 ht
  refine ⟨henv t hin, ?_⟩
  have hlt := List.idxOf_lt_length_of_mem hin
  simp [Expr.args, Expr.inputIndex, hlt, List.getElem_idxOf hlt]

/-- The machine that calls function `k` of the module `m` on the parameters `params`, given in
the order of the function's parameters (`initConfig` takes them as a stack, the last on top). -/
def callConfig (inst : ModuleInstance α) (k : Nat) (store : Store α) (params : List Value) :
    Except InternalError (Config α) :=
  initConfig inst k store params.reverse

/-- Two functions with the same parameters, locals, body and results; they may differ in the
recorded type index, which a direct call does not read. -/
def SameCode (f g : Function) : Prop :=
  f.params = g.params ∧ f.locals = g.locals ∧ f.body = g.body ∧ f.results = g.results

/-- Function `k` of a module without imports whose function `k` is the function of `e`, called on
the inputs of `e`, ends in `e.outcome addr env`. -/
theorem call_compile {inst : ModuleInstance α} {k : Nat} {addr : Nat → Bool} {e : Expr}
    {f : Function}
    (himports : inst.module.imports = []) (hk : inst.module.funcs[k]? = some f)
    (hf : SameCode f (compile addr e))
    (store : Store α) (env : Env) (henv : ∀ i ∈ e.inputs addr, i.value env < 2 ^ 63) :
    ∃ config, callConfig inst k store (e.args addr env) = .ok config ∧
      ∃ trace final, Steps config trace ⟨(e.outcome addr env).toExpr, final⟩ := by
  rcases f with ⟨params, locals, body, results, typeIdx⟩
  obtain ⟨hp, hl, hb, hr⟩ := hf
  dsimp only at hp hl hb hr
  subst hp hl hb hr
  have hlen : (e.args addr env).length = (compile addr e).params.length := by
    simp [Expr.args, compile]
  refine ⟨_, by
    simp only [callConfig, initConfig, himports, List.length_nil, Nat.not_lt_zero, ite_false,
      Nat.sub_zero, hk]
    rfl, ?_⟩
  let F : Frame α :=
    { params := e.args addr env, arity := 1, rem := [], ctl := [], calls := []
      store := { runtime := { instances := #[inst], entry := ⟨0⟩ }, wasm := store } }
  have hF : F.params.length = (e.inputs addr).length := by simp [F, Expr.args]
  have hgood := good (addr := addr) (ix := e.inputIndex addr) (n := (e.inputs addr).length)
    (env := env) e α F hF
    (avail_args henv) (.i64 0) (.i64 0) []
  have htake : ((e.args addr env).reverse.take (compile addr e).params.length).reverse = e.args addr env := by
    rw [← hlen, ← List.length_reverse, List.take_length, List.reverse_reverse]
  have hdrop : (e.args addr env).reverse.drop (compile addr e).params.length = [] := by
    rw [← hlen, ← List.length_reverse, List.drop_length]
  simp only [Function.numParams, htake, hdrop, Function.toLocals]
  unfold Expr.outcome
  revert hgood
  cases e.fits addr env with
  | none =>
    intro hgood
    obtain ⟨tr, h⟩ := hgood []
    rw [List.append_nil] at h
    exact ⟨tr, _, h⟩
  | some v =>
    intro hgood
    obtain ⟨x', y', h⟩ := hgood
    obtain ⟨tr, h⟩ := h []
    rw [List.append_nil] at h
    exact ⟨tr ++ [.administrative .finish], _, h.trans (.cons Step.finish (.refl _))⟩


theorem gasModule_imports (costs : List (String × (Nat → Bool) × Expr)) :
    (gasModule costs).imports = [] := rfl

theorem gasModule_func {costs : List (String × (Nat → Bool) × Expr)} {k : Nat} {name : String}
    {addr : Nat → Bool} {e : Expr}
    (hk : costs[k]? = some (name, addr, e)) :
    (gasModule costs).funcs[k]? = some (compile addr e) := by
  simp [gasModule, hk]

/-- With distinct names, the export named after the `k`th cost is function `k`. -/
theorem gasModule_findExport {costs : List (String × (Nat → Bool) × Expr)} {k : Nat} {name : String}
    {addr : Nat → Bool} {e : Expr}
    (hnames : (costs.map (·.1)).Nodup) (hk : costs[k]? = some (name, addr, e)) :
    (gasModule costs).findExport name = some k := by
  have key : ∀ (l : List (String × (Nat → Bool) × Expr)) (off k : Nat), (l.map (·.1)).Nodup →
      l[k]? = some (name, addr, e) →
      (l.mapIdx fun i c => ({ name := c.1, funcIdx := i + off } : Export)).find?
        (·.name = name) = some { name := name, funcIdx := k + off } := by
    intro l
    induction l with
    | nil => simp
    | cons c rest ih =>
      intro off k hnd hk
      rw [List.mapIdx_cons, List.find?_cons]
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        have hne : c.1 ≠ name := by
          rintro rfl
          exact hnd.1 ⟨(c.1, addr, e), List.mem_of_getElem? hk, rfl⟩
        simp only [hne, decide_false]
        have := ih (off + 1) k hnd.2 hk
        simp only [Nat.add_assoc, Nat.add_comm 1 off] at this ⊢
        rw [← this]
  have := key costs 0 k hnames hk
  simp only [Nat.add_zero] at this
  simp [Module.findExport, gasModule, this]

/-- **The shipped module computes the costs.** Function `k` of `gasModule costs` (exported under
the name of the `k`th cost `(name, addr, e)`), called on the values of the inputs of `e` in the
order `e.inputs addr`, each below `2^63`, reaches `e.outcome addr env`: it returns exactly `[v]`
when `e.fits addr env = some v`, and traps when `e.fits addr env = none`. -/
theorem gasModule_runs {costs : List (String × (Nat → Bool) × Expr)} {k : Nat} {name : String}
    {addr : Nat → Bool} {e : Expr}
    (hk : costs[k]? = some (name, addr, e)) (inst : ModuleInstance α)
    (hinst : inst.module = gasModule costs) (store : Store α) (env : Env)
    (henv : ∀ i ∈ e.inputs addr, i.value env < 2 ^ 63) :
    ∃ config, callConfig inst k store (e.args addr env) = .ok config ∧
      ∃ trace final, Steps config trace ⟨(e.outcome addr env).toExpr, final⟩ :=
  call_compile (by rw [hinst]; rfl) (by rw [hinst]; exact gasModule_func hk)
    ⟨rfl, rfl, rfl, rfl⟩ store env henv

theorem gasModule_terminates {costs : List (String × (Nat → Bool) × Expr)} {k : Nat} {name : String}
    {addr : Nat → Bool} {e : Expr} (hk : costs[k]? = some (name, addr, e))
    (inst : ModuleInstance α)
    (hinst : inst.module = gasModule costs) (store : Store α) (env : Env)
    (henv : ∀ i ∈ e.inputs addr, i.value env < 2 ^ 63) {v : Nat}
    (hv : e.fits addr env = some v) :
    ∃ config, callConfig inst k store (e.args addr env) = .ok config ∧
      TerminatesWith config (fun values _ => values = [.i64 (UInt64.ofNat v)]) := by
  obtain ⟨config, hc, trace, final, h⟩ := gasModule_runs hk inst hinst store env henv
  simp only [Expr.outcome, hv] at h
  exact ⟨config, hc, trace, _, final, h, rfl⟩

theorem gasModule_traps {costs : List (String × (Nat → Bool) × Expr)} {k : Nat} {name : String}
    {addr : Nat → Bool} {e : Expr} (hk : costs[k]? = some (name, addr, e))
    (inst : ModuleInstance α)
    (hinst : inst.module = gasModule costs) (store : Store α) (env : Env)
    (henv : ∀ i ∈ e.inputs addr, i.value env < 2 ^ 63) (hv : e.fits addr env = none) :
    ∃ config, callConfig inst k store (e.args addr env) = .ok config ∧
      TrapsWith config .integerDivideByZero (fun _ => True) := by
  obtain ⟨config, hc, trace, final, h⟩ := gasModule_runs hk inst hinst store env henv
  simp only [Expr.outcome, hv] at h
  exact ⟨config, hc, trace, final, h, trivial⟩

/-- By Talos's determinism, every run of the call that ends, ends in `e.outcome addr env`. -/
theorem gasModule_outcome_unique {costs : List (String × (Nat → Bool) × Expr)} {k : Nat} {name : String}
    {addr : Nat → Bool} {e : Expr} (hk : costs[k]? = some (name, addr, e))
    (inst : ModuleInstance α)
    (hinst : inst.module = gasModule costs) (store : Store α) (env : Env)
    (henv : ∀ i ∈ e.inputs addr, i.value env < 2 ^ 63) {config : Config α}
    (hconfig : callConfig inst k store (e.args addr env) = .ok config)
    {trace : List StepKind} {outcome : ObservableOutcome} {final : MachineStore α}
    (h : Steps config trace ⟨outcome.toExpr, final⟩) : outcome = e.outcome addr env := by
  obtain ⟨config', hc, trace', final', h'⟩ := gasModule_runs hk inst hinst store env henv
  rw [hconfig] at hc
  cases hc
  exact (steps_outcome_deterministic h h').1

/-- Whatever an engine that follows the semantics computes: a number that the call returns is
the value of the cost. -/
theorem gasModule_returns_eval {costs : List (String × (Nat → Bool) × Expr)} {k : Nat} {name : String}
    {addr : Nat → Bool} {e : Expr} (hk : costs[k]? = some (name, addr, e))
    (inst : ModuleInstance α)
    (hinst : inst.module = gasModule costs) (store : Store α) (env : Env)
    (henv : ∀ i ∈ e.inputs addr, i.value env < 2 ^ 63) {config : Config α}
    (hconfig : callConfig inst k store (e.args addr env) = .ok config)
    {trace : List StepKind} {values : List Value} {final : MachineStore α}
    (h : Steps config trace ⟨.done values, final⟩) :
    ∃ v : Nat, values = [.i64 (UInt64.ofNat v)] ∧ e.eval env = v := by
  have := gasModule_outcome_unique hk inst hinst store env henv hconfig
    (outcome := .done values) h
  unfold Expr.outcome at this
  split at this
  · rename_i v hv
    cases this
    exact ⟨v, rfl, Expr.eval_of_fits hv⟩
  · cases this

end Correct


/-! ## WebAssembly text -/

/-- The instructions that the compiler emits. -/
inductive Op where
  | localGet (i : Nat)
  | localSet (i : Nat)
  | i32Const (v : UInt32)
  | i64Const (v : UInt64)
  | i32DivU
  | i32And
  | drop
  | select
  | i64Add
  | i64Sub
  | i64Mul
  | i64DivU
  | i64RemU
  | i64ShrU
  | i64Or
  | i64Clz
  | i64Eqz
  | i64Eq
  | i64Ne
  | i64LtU
  | i64GtU
  | i64LeU
  | i64ExtendI32U
  deriving DecidableEq, Repr

/-- The Talos instruction. -/
def Op.instr : Op → Instruction
  | .localGet i => .localGet i
  | .localSet i => .localSet i
  | .i32Const v => .const v
  | .i64Const v => .constI64 v
  | .i32DivU => .divU
  | .i32And => .and
  | .drop => .drop
  | .select => .select none
  | .i64Add => .addI64
  | .i64Sub => .subI64
  | .i64Mul => .mulI64
  | .i64DivU => .divUI64
  | .i64RemU => .remUI64
  | .i64ShrU => .shrUI64
  | .i64Or => .orI64
  | .i64Clz => .clzI64
  | .i64Eqz => .eqzI64
  | .i64Eq => .eqI64
  | .i64Ne => .neI64
  | .i64LtU => .ltUI64
  | .i64GtU => .gtUI64
  | .i64LeU => .leUI64
  | .i64ExtendI32U => .extendUI32

/-- The text of the instruction. -/
def Op.wat : Op → String
  | .localGet i => s!"local.get {i}"
  | .localSet i => s!"local.set {i}"
  | .i32Const v => s!"i32.const {v.toNat}"
  | .i64Const v => s!"i64.const {v.toNat}"
  | .i32DivU => "i32.div_u"
  | .i32And => "i32.and"
  | .drop => "drop"
  | .select => "select"
  | .i64Add => "i64.add"
  | .i64Sub => "i64.sub"
  | .i64Mul => "i64.mul"
  | .i64DivU => "i64.div_u"
  | .i64RemU => "i64.rem_u"
  | .i64ShrU => "i64.shr_u"
  | .i64Or => "i64.or"
  | .i64Clz => "i64.clz"
  | .i64Eqz => "i64.eqz"
  | .i64Eq => "i64.eq"
  | .i64Ne => "i64.ne"
  | .i64LtU => "i64.lt_u"
  | .i64GtU => "i64.gt_u"
  | .i64LeU => "i64.le_u"
  | .i64ExtendI32U => "i64.extend_i32_u"

/-- The instruction as one the compiler emits, if it is one. -/
def opOf? : Instruction → Option Op
  | .localGet i => some (.localGet i)
  | .localSet i => some (.localSet i)
  | .const v => some (.i32Const v)
  | .constI64 v => some (.i64Const v)
  | .divU => some .i32DivU
  | .and => some .i32And
  | .drop => some .drop
  | .select none => some .select
  | .addI64 => some .i64Add
  | .subI64 => some .i64Sub
  | .mulI64 => some .i64Mul
  | .divUI64 => some .i64DivU
  | .remUI64 => some .i64RemU
  | .shrUI64 => some .i64ShrU
  | .orI64 => some .i64Or
  | .clzI64 => some .i64Clz
  | .eqzI64 => some .i64Eqz
  | .eqI64 => some .i64Eq
  | .neI64 => some .i64Ne
  | .ltUI64 => some .i64LtU
  | .gtUI64 => some .i64GtU
  | .leUI64 => some .i64LeU
  | .extendUI32 => some .i64ExtendI32U
  | _ => none

theorem opOf?_sound {i : Instruction} {o : Op} (h : opOf? i = some o) : o.instr = i := by
  cases i <;> simp only [opOf?, reduceCtorEq, Option.some.injEq] at h <;> try (subst h; rfl)
  rename_i r
  cases r with
  | none => simp only [Option.some.injEq] at h; subst h; rfl
  | some _ => simp at h


/-- A string in WAT text, with `"`, `\` and control characters escaped. -/
def watString (s : String) : String :=
  let hex (n : Nat) : String := String.singleton (Nat.digitChar n)
  let esc (c : Char) : String :=
    if c = '"' then "\\\"" else if c = '\\' then "\\\\"
    else if c.toNat < 0x20 ∨ c.toNat = 0x7f then "\\" ++ hex (c.toNat / 16) ++ hex (c.toNat % 16)
    else String.singleton c
  "\"" ++ String.join (s.toList.map esc) ++ "\""

/-- The text of an instruction; `unreachable` for one the compiler does not emit, which
`watMatches` then rejects. -/
def instrWat (i : Instruction) : String :=
  match opOf? i with
  | some o => o.wat
  | none => "unreachable"

def valueTypeWat : ValueType → String
  | .i32 => "i32"
  | .i64 => "i64"
  | .f32 => "f32"
  | .f64 => "f64"
  | _ => "unsupported"

def typesWat (keyword : String) (ts : List ValueType) : String :=
  if ts.isEmpty then "" else " (" ++ keyword ++ String.join (ts.map (" " ++ valueTypeWat ·)) ++ ")"

def funcWat (f : Function) : String :=
  "  (func" ++ typesWat "param" f.params ++ typesWat "result" f.results ++
    typesWat "local" f.locals ++ "\n" ++
    String.join (f.body.map fun i => "    " ++ instrWat i ++ "\n") ++ "  )\n"

/-- The WAT text of a module of functions and exports, as `wat2wasm` reads it. -/
def moduleWat (m : Module) : String :=
  "(module\n" ++ String.join (m.funcs.map funcWat) ++
    String.join (m.exports.map fun x =>
      "  (export " ++ watString x.name ++ " (func " ++ toString x.funcIdx ++ "))\n") ++ ")\n"

/-- The WAT text of the module of the costs of a page. -/
def gasWat (costs : List (String × (Nat → Bool) × Expr)) : String := moduleWat (gasModule costs)

/-! ### Reading the text back -/

def instrMatches (a b : Instruction) : Bool :=
  match opOf? a, opOf? b with
  | some x, some y => x == y
  | _, _ => false

def funcMatches (f g : Function) : Bool :=
  decide (f.params = g.params) && decide (f.locals = g.locals) &&
    decide (f.results = g.results) &&
    f.body.length == g.body.length && (f.body.zip g.body).all fun p => instrMatches p.1 p.2

/-- `m` has no imports, the exports of `m'`, and functions with the code of those of `m'`. -/
def moduleMatches (m m' : Module) : Bool :=
  m.imports.isEmpty && decide (m.exports = m'.exports) && m.funcs.length == m'.funcs.length &&
    (m.funcs.zip m'.funcs).all fun p => funcMatches p.1 p.2

/-- Talos's WAT decoder reads `gasWat costs` back to a module with the code of
`gasModule costs`, which Talos's validator (with its operand-stack type check) accepts. The
export program fails unless this holds. -/
def watMatches (costs : List (String × (Nat → Bool) × Expr)) : Bool :=
  match Wasm.Decoder.Wat.decodeForVerification (gasWat costs) with
  | .ok m => moduleMatches m (gasModule costs) && m.validate.toBool
  | .error _ => false

theorem instrMatches_sound {a b : Instruction} (h : instrMatches a b = true) : a = b := by
  unfold instrMatches at h
  split at h
  · rename_i x y hx hy
    have := beq_iff_eq.1 h
    subst this
    rw [← opOf?_sound hx, ← opOf?_sound hy]
  · cases h

theorem list_eq_of_all_zip {p : α → α → Bool} (hp : ∀ a b, p a b = true → a = b) :
    ∀ {l l' : List α}, l.length = l'.length → (l.zip l').all (fun q => p q.1 q.2) = true → l = l'
  | [], [], _, _ => rfl
  | a :: l, b :: l', hlen, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rw [hp a b h.1, list_eq_of_all_zip hp (by simpa using hlen) h.2]

theorem funcMatches_sound {f g : Function} (h : funcMatches f g = true) : SameCode f g := by
  simp only [funcMatches, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hl⟩, hr⟩, hlen⟩, hb⟩ := h
  exact ⟨hp, hl, list_eq_of_all_zip (fun _ _ => instrMatches_sound) hlen hb, hr⟩

theorem moduleMatches_sound {m m' : Module} (h : moduleMatches m m' = true) :
    m.imports = [] ∧ m.exports = m'.exports ∧
      ∀ (k : Nat) (g : Function), m'.funcs[k]? = some g →
        ∃ f, m.funcs[k]? = some f ∧ SameCode f g := by
  simp only [moduleMatches, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨himp, hexp⟩, hlen⟩, hall⟩ := h
  refine ⟨himp, hexp, fun k g hg => ?_⟩
  have hk : k < m.funcs.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.1 hg).1
  refine ⟨m.funcs[k], List.getElem?_eq_getElem hk, ?_⟩
  rw [List.all_eq_true] at hall
  have hmem : (m.funcs[k], g) ∈ m.funcs.zip m'.funcs := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem hk, hg]⟩
  exact funcMatches_sound (hall _ hmem)

open Wasm.SmallStep in
/-- When `watMatches costs` holds, the module that Talos's decoder reads from the shipped text
`gasWat costs` computes the costs as `gasModule_runs` says. -/
theorem decoded_runs {costs : List (String × (Nat → Bool) × Expr)}
    (hcheck : watMatches costs = true) :
    ∃ m, Wasm.Decoder.Wat.decodeForVerification (gasWat costs) = .ok m ∧
      m.exports = (gasModule costs).exports ∧
      ∀ {α : Type} {k : Nat} {name : String} {addr : Nat → Bool} {e : Expr},
        costs[k]? = some (name, addr, e) →
        ∀ (inst : ModuleInstance α), inst.module = m → ∀ (store : Store α) (env : Env),
          (∀ i ∈ e.inputs addr, i.value env < 2 ^ 63) →
          ∃ config, callConfig inst k store (e.args addr env) = .ok config ∧
            ∃ trace final, Steps config trace ⟨(e.outcome addr env).toExpr, final⟩ := by
  unfold watMatches at hcheck
  split at hcheck
  · rename_i m hm
    simp only [Bool.and_eq_true] at hcheck
    obtain ⟨himp, hexp, hfun⟩ := moduleMatches_sound hcheck.1
    refine ⟨m, hm, hexp, fun hk inst hinst store env henv => ?_⟩
    obtain ⟨f, hf, hsame⟩ := hfun _ _ (gasModule_func hk)
    exact call_compile (by rw [hinst]; exact himp) (by rw [hinst]; exact hf) hsame store env henv
  · cases hcheck

end EvmComputer.Gas
