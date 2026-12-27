import EvmComputer.Formula.Semantics
import EvmComputer.Formula.Short
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EvmComputer.Formula.Expr

private theorem land_facts (a : Int) : ∀ b : Int,
    a.lor b = a + b - a.land b ∧ a.xor b = a + b - 2 * a.land b := by
  induction h : a.natAbs using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    intro b
    by_cases h0 : a = 0 ∨ a = -1
    · have h1 (n : Nat) : Nat.ldiff n 0 = n := by
        refine Nat.eq_of_testBit_eq fun i => ?_
        simp [Nat.testBit_ldiff]
      have h2 (n : Nat) : Nat.ldiff 0 n = 0 := by
        refine Nat.eq_of_testBit_eq fun i => ?_
        simp [Nat.testBit_ldiff]
      rcases h0 with rfl | rfl
      · change (Int.ofNat 0).lor b = 0 + b - (Int.ofNat 0).land b ∧
          (Int.ofNat 0).xor b = 0 + b - 2 * (Int.ofNat 0).land b
        cases b <;> simp [Int.lor, Int.land, Int.xor, h1, h2]
      · change (Int.negSucc 0).lor b = -1 + b - (Int.negSucc 0).land b ∧
          (Int.negSucc 0).xor b = -1 + b - 2 * (Int.negSucc 0).land b
        cases b <;> simp [Int.lor, Int.land, Int.xor, h1, h2, Int.negSucc_eq] <;> omega
    · rw [← Int.bit_decomp a, ← Int.bit_decomp b, Int.lor_bit, Int.land_bit, Int.lxor_bit]
      have := ih a.div2.natAbs (by rw [Int.div2_val]; omega) a.div2 rfl b.div2
      simp only [Int.bit_val, this.1, this.2]
      cases a.bodd <;> cases b.bodd <;> simp <;> omega

private theorem clog_eq (n : Nat) : Nat.clog 256 (n + 2) = Nat.log 2 (n + 1) / 8 + 1 := by
  have h1 := Nat.pow_log_le_self 2 (x := n + 1) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by omega) (n + 1)
  generalize Nat.log 2 (n + 1) = l at *
  have hp (k : Nat) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by omega), hp]
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show l + 1 ≤ 8 * (l / 8 + 1) by omega)
    simp only [Nat.succ_eq_add_one] at h2
    omega
  · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by omega), hp]
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 8 * (l / 8) ≤ l by omega)
    omega

variable {s : Ty} (reads : Reads Read)

private theorem lift_value {f : ∀ {t}, Var Γ t → Var Δ t} {env : Env Γ} {env' : Env Δ}
    (h : ∀ {t} (v : Var Γ t), (f v).value env' = v.value env) (x : s.Value) :
    (v : Var (s :: Γ) t) → (lift f v).value (.cons x env') = v.value (.cons x env)
  | .here => rfl
  | .there v => h v

theorem value_rename (f : ∀ {t}, Var Γ t → Var Δ t) {env : Env Γ} {env' : Env Δ}
    (h : ∀ {t} (v : Var Γ t), (f v).value env' = v.value env) :
    (e : Expr Read Ref Γ t) → (e.rename f).value reads env' = e.value reads env
  | .unit => rfl
  | .num _ => rfl
  | .bool _ => rfl
  | .var v => h v
  | .read r args => by
    simp only [rename, value]; congr 1; funext i; exact value_rename f h (args i)
  | .log2 a => by simp only [rename, value, value_rename f h a]
  | .binary _ a b => by
    simp only [rename, value, value_rename f h a, value_rename f h b]
  | .bind a b => by
    simp only [rename, value, value_rename f h a]
    exact value_rename (lift f) (lift_value h _) b
  | .seq _ b => by simp only [rename, value, value_rename f h b]
  | .ite c a b => by
    simp only [rename, value, value_rename f h a, value_rename f h b, value_rename f h c]
  | .addTo _ _ => rfl

theorem added_rename [DecidableEq Ref] (ref : Ref) (f : ∀ {t}, Var Γ t → Var Δ t)
    {env : Env Γ} {env' : Env Δ}
    (h : ∀ {t} (v : Var Γ t), (f v).value env' = v.value env) :
    (e : Expr Read Ref Γ t) →
    (e.rename f).added reads ref env' = e.added reads ref env
  | .unit => rfl
  | .num _ => rfl
  | .bool _ => rfl
  | .var _ => rfl
  | .read r args => by
    simp only [rename, added]; congr 1; funext i; exact added_rename ref f h (args i)
  | .log2 a => by simp only [rename, added, added_rename ref f h a]
  | .binary _ a b => by
    simp only [rename, added, added_rename ref f h a, added_rename ref f h b]
  | .bind a b => by
    simp only [rename, added, added_rename ref f h a, value_rename reads f h a]
    congr 1
    exact added_rename ref (lift f) (lift_value h _) b
  | .seq a b => by
    simp only [rename, added, added_rename ref f h a, added_rename ref f h b]
  | .ite c a b => by
    simp only [rename, added, added_rename ref f h a, added_rename ref f h b,
      added_rename ref f h c, value_rename reads f h c]
  | .addTo _ a => by
    simp only [rename, added, added_rename ref f h a, value_rename reads f h a]

@[simp] theorem value_weaken (a : Expr Read Ref Γ t) (x : s.Value) (env : Env Γ) :
    (a.weaken (s := s)).value reads (.cons x env) = a.value reads env :=
  value_rename reads .there (fun _ => rfl) a

@[simp] theorem added_weaken [DecidableEq Ref] (ref : Ref) (a : Expr Read Ref Γ t) (x : s.Value)
    (env : Env Γ) : (a.weaken (s := s)).added reads ref (.cons x env) = a.added reads ref env :=
  added_rename reads ref .there (fun _ => rfl) a

section Value

variable (a b : Expr Read Ref Γ .num) (env : Env Γ)

@[simp] theorem value_num (n : Nat) :
    (no_index (OfNat.ofNat n) : Expr Read Ref Γ .num).value reads env =
    ((OfNat.ofNat n : Nat) : Int) := rfl
@[simp] theorem value_add : (a + b).value reads env =
    (a.value reads env + b.value reads env : Int) := rfl
@[simp] theorem value_sub : (a - b).value reads env =
    (a.value reads env - b.value reads env : Int) := rfl
@[simp] theorem value_mul : (a * b).value reads env =
    (a.value reads env * b.value reads env : Int) := rfl
@[simp] theorem value_div : (a / b).value reads env =
    Int.fdiv (a.value reads env) (b.value reads env) := rfl
@[simp] theorem value_pow :
    (pow a b).value reads env = (a.value reads env ^ Int.toNat (b.value reads env) : Int) := rfl
@[simp] theorem value_bitAnd :
    (bitAnd a b).value reads env = Int.land (a.value reads env) (b.value reads env) := rfl
@[simp] theorem value_log2 :
    (Expr.log2 a).value reads env = (Nat.log 2 (Int.toNat (a.value reads env)) : Int) := rfl
@[simp] theorem value_lt :
    (lt a b).value reads env = decide ((a.value reads env : Int) < b.value reads env) := rfl
@[simp] theorem value_eq :
    (eq a b).value reads env = decide ((a.value reads env : Int) = b.value reads env) := rfl
@[simp] theorem value_ite (c : Expr Read Ref Γ .bool) (x y : Expr Read Ref Γ t) :
    (Expr.ite c x y).value reads env =
    if c.value reads env then x.value reads env else y.value reads env := rfl

@[simp] theorem value_bool (x : Bool) : (Expr.bool x : Expr Read Ref Γ .bool).value reads env =
    x := rfl

@[simp] theorem value_not (c : Expr Read Ref Γ .bool) :
    (not c).value reads env = !c.value reads env := by
  simp only [not, value_ite, value_bool]; cases c.value reads env <;> rfl
@[simp] theorem value_and (c d : Expr Read Ref Γ .bool) :
    (and c d).value reads env = (c.value reads env && d.value reads env) := by
  simp only [and, value_ite, value_bool]; cases c.value reads env <;> rfl
@[simp] theorem value_or (c d : Expr Read Ref Γ .bool) :
    (or c d).value reads env = (c.value reads env || d.value reads env) := by
  simp only [or, value_ite, value_bool]; cases c.value reads env <;> rfl

@[simp] theorem value_bind₂ (f : Expr Read Ref (.num :: .num :: Γ) .num →
    Expr Read Ref (.num :: .num :: Γ) .num →
    Expr Read Ref (.num :: .num :: Γ) .num) : (bind₂ a b f).value reads env =
      (f (.var (.there .here)) (.var .here)).value reads
        (.cons (b.value reads env) (.cons (a.value reads env) env)) := by
  simp [bind₂, value]

@[simp] theorem value_bind₁ (f : Expr Read Ref (.num :: Γ) .num → Expr Read Ref (.num :: Γ) .num) :
    (bind₁ a f).value reads env =
    (f (.var .here)).value reads (.cons (a.value reads env) env) := rfl

@[simp] theorem value_here (x : s.Value) :
    (Expr.var (Read := Read) (Ref := Ref) (.here (Γ := Γ))).value reads (.cons x env) = x := rfl
@[simp] theorem value_there (v : Var Γ t) (x : s.Value) :
    (Expr.var (Read := Read) (Ref := Ref) (.there v)).value reads (.cons x env) =
    (Expr.var (Read := Read) (Ref := Ref) v).value reads env := rfl

theorem value_gt : (gt a b).value reads env =
    decide ((a.value reads env : Int) > b.value reads env) := rfl

theorem value_le : (le a b).value reads env =
    decide ((a.value reads env : Int) ≤ b.value reads env) := by
  simp [le, ← decide_not]

theorem value_ne : (ne a b).value reads env =
    decide ((a.value reads env : Int) ≠ b.value reads env) := by
  simp [ne]

theorem value_ceilDiv : (ceilDiv a b).value reads env =
    (-Int.fdiv (-a.value reads env) (b.value reads env) : Int) := by
  simp [ceilDiv]

theorem value_ceilDiv_of_pos (hb : (0 : Int) < b.value reads env) : (ceilDiv a b).value reads env =
    ((a.value reads env + b.value reads env - 1) / b.value reads env : Int) := by
  have key (x y : Int) (hy : 0 < y) : -Int.fdiv (-x) y = (x + y - 1) / y := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ hy.le]
    symm
    rw [Int.ediv_eq_iff_of_pos hy]
    have h1 := Int.emod_add_mul_ediv (-x) y
    have h2 := Int.emod_nonneg (-x) hy.ne'
    have h3 := Int.emod_lt_of_pos (-x) hy
    rw [Int.neg_mul, mul_comm (-x / y) y]
    constructor <;> omega
  rw [value_ceilDiv]; exact key _ _ hb

theorem value_bitNot : (bitNot a).value reads env = Int.lnot (a.value reads env) := by
  have key (x : Int) : 0 - x - 1 = Int.lnot x := by
    cases x <;> simp [Int.lnot, Int.negSucc_eq]; omega
  exact key _

theorem value_shl : (shl a b).value reads env =
    (a.value reads env * 2 ^ Int.toNat (b.value reads env) : Int) := by simp [shl]

theorem value_shr : (shr a b).value reads env =
    (a.value reads env / 2 ^ Int.toNat (b.value reads env) : Int) := by
  simp only [shr, value_div, value_pow, value_num]
  exact Int.fdiv_eq_ediv_of_nonneg _ (by positivity)

@[simp] theorem value_abs : (abs a).value reads env = |(a.value reads env : Int)| := by
  have key (x : Int) : (if decide (x < 0) = true then 0 - x else x) = |x| := by
    simp only [decide_eq_true_eq, abs_eq_max_neg]; split_ifs <;> omega
  simp only [abs, value_bind₁]
  exact key _

@[simp] theorem value_max :
    (max a b).value reads env = (Max.max (a.value reads env) (b.value reads env) : Int) := by
  have key (x y : Int) : (if decide (x < y) = true then y else x) = Max.max x y := by
    simp only [decide_eq_true_eq]; split_ifs <;> omega
  simp only [max, value_bind₂]
  exact key _ _

theorem value_bitOr : (bitOr a b).value reads env =
    Int.lor (a.value reads env) (b.value reads env) := by
  simp [bitOr, land_facts]

theorem value_bitXor : (bitXor a b).value reads env =
    Int.xor (a.value reads env) (b.value reads env) := by
  simp [bitXor, land_facts]

theorem value_signed : (signed a).value reads env = Int.bmod (a.value reads env) (2 ^ 256) := by
  simp only [signed, value_bind₁, value_sub, value_mul, value_div, value_add, value_pow, value_num,
    value_here, Int.bmod]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  change @Eq Int _ _
  norm_num
  split_ifs <;> omega

theorem value_ceilLog256 :
    (ceilLog256 a).value reads env = (Nat.clog 256 (Int.toNat (a.value reads env)) : Int) := by
  have key (x : Int) : (if decide (1 < x) = true then
      Int.fdiv (Nat.log 2 (x - 1).toNat) 8 + 1 else 0) = (Nat.clog 256 x.toNat : Int) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    by_cases h : 1 < x
    · obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n + 2 := ⟨(x - 2).toNat, by omega⟩
      have h1 : ((n : Int) + 2 - 1).toNat = n + 1 := by omega
      have h2 : ((n : Int) + 2).toNat = n + 2 := by omega
      simp [h1, h2, clog_eq, h]
    · have : x.toNat ≤ 1 := by omega
      simp [h, Nat.clog_of_right_le_one this]
  exact key _

private theorem tdiv_eq (x y : Int) :
    (if x * y < 0 then 0 - Int.fdiv |x| |y|
      else Int.fdiv |x| |y|) = x.tdiv y := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (abs_nonneg y), Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  obtain ⟨m, rfl | rfl⟩ := x.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := y.eq_nat_or_neg <;>
    rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos n with rfl | hn <;>
    simp [Int.neg_tdiv, Int.tdiv_neg, Int.tdiv_eq_ediv_of_nonneg]
  all_goals
    have : (0 : Int) < m * n := Int.mul_pos (by omega) (by omega)
    omega

@[simp] theorem value_truncDiv :
    (truncDiv a b).value reads env = Int.tdiv (a.value reads env) (b.value reads env) := by
  rw [← tdiv_eq]
  simp [truncDiv]

theorem value_rem : (rem a b).value reads env =
    Int.tmod (a.value reads env) (b.value reads env) := by
  simp [rem, Int.tmod_def]

@[simp] theorem value_endWord : (endWord a b).value reads env =
    (if (b.value reads env : Int) = 0 then 0
      else (a.value reads env + b.value reads env + 31) / 32 : Int) := by
  have key (x y : Int) : (if decide (y = 0) = true then 0 else -Int.fdiv (-(x + y)) 32) =
      if y = 0 then 0 else (x + y + 31) / 32 := by
    simp only [decide_eq_true_eq, Int.fdiv_eq_ediv_of_nonneg _ (show (0 : Int) ≤ 32 by omega)]
    split_ifs <;> omega
  have h : (endWord a b).value reads env = (if decide ((b.value reads env : Int) = 0) = true then 0
      else -Int.fdiv (-(a.value reads env + b.value reads env)) 32 : Int) := by
    simp [endWord, value_ceilDiv]
  rw [h]; exact key _ _

theorem value_maxEnd : ∀ (ranges : List (Expr Read Ref Γ .num × Expr Read Ref Γ .num))
    (words : Expr Read Ref Γ .num),
    (maxEnd words ranges).value reads env = (ranges.foldl (fun (w : Int) range =>
      Max.max w ((endWord range.1 range.2).value reads env)) (words.value reads env) : Int)
  | [], _ => rfl
  | (_, _) :: rest, _ => by simp only [maxEnd, value_maxEnd rest, value_max, List.foldl_cons]

def memoryPrice (words : Int) : Int := 3 * words + words * words / 512

theorem value_memoryCost (ranges : List (Expr Read Ref Γ .num × Expr Read Ref Γ .num)) :
    let old : Int := a.value reads env / 32
    let new : Int := ranges.foldl (fun (w : Int) range =>
      Max.max w ((endWord range.1 range.2).value reads env)) old
    (memoryCost a ranges).value reads env = (memoryPrice new - memoryPrice old : Int) := by
  have h : (a / 32).value reads env = (a.value reads env / 32 : Int) := by
    rw [value_div, Int.fdiv_eq_ediv_of_nonneg _ (by simp)]; rfl
  simp only [memoryCost, value_bind₁, value_sub, value_add, value_mul, value_div, value_num,
    value_here, value_weaken, value_maxEnd, List.foldl_map, value_endWord, h, memoryPrice]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by simp), Int.fdiv_eq_ediv_of_nonneg _ (by simp)]
  push_cast
  ring

end Value

section Added

variable [DecidableEq Ref] (ref : Ref) (a b : Expr Read Ref Γ .num) (env : Env Γ)

theorem added_subtractFrom (q : Ref) : (subtractFrom q a).added reads ref env =
    a.added reads ref env - if q = ref then a.value reads env else 0 := by
  have : (subtractFrom q a).added reads ref env = (0 + a.added reads ref env) +
    if q = ref then (0 - a.value reads env : Int) else 0 := rfl
  rw [this]; split_ifs <;> omega

theorem added_when (c : Expr Read Ref Γ .bool) (x : Expr Read Ref Γ .unit) :
    (when c x).added reads ref env =
      c.added reads ref env + if c.value reads env then x.added reads ref env else 0 := rfl

theorem added_and (c d : Expr Read Ref Γ .bool) : (and c d).added reads ref env =
    c.added reads ref env + if c.value reads env then d.added reads ref env else 0 := rfl

theorem added_or (c d : Expr Read Ref Γ .bool) : (or c d).added reads ref env =
    c.added reads ref env + if c.value reads env then 0 else d.added reads ref env := rfl

@[simp] theorem added_bind₁ (f : Expr Read Ref (.num :: Γ) .num → Expr Read Ref (.num :: Γ) .num) :
    (bind₁ a f).added reads ref env = a.added reads ref env +
      (f (.var .here)).added reads ref (.cons (a.value reads env) env) := rfl

@[simp] theorem added_bind₂ (f : Expr Read Ref (.num :: .num :: Γ) .num →
    Expr Read Ref (.num :: .num :: Γ) .num → Expr Read Ref (.num :: .num :: Γ) .num) :
    (bind₂ a b f).added reads ref env = a.added reads ref env + (b.added reads ref env +
      (f (.var (.there .here)) (.var .here)).added reads ref
        (.cons (b.value reads env) (.cons (a.value reads env) env))) := by
  simp [bind₂, added]

end Added

end EvmComputer.Formula.Expr
