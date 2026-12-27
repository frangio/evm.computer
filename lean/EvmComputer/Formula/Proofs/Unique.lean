import EvmComputer.Formula.Print
import EvmComputer.Formula.Proofs.UniqueGrammar

/-! No two formulas print the same text. -/

namespace EvmComputer.Formula.Unique

/-- The names that `+=` and `−=` can follow. -/
def refs : List String := ["gas", "gasAfter", "refund", "state", "stateAfter"]

/-- The words that no operand and no `let` can have as its name. -/
def words : List String :=
  ["let", "if", "then", "else", "and", "or", "not", "true", "false", "log2", "log256",
    "max", "truncDiv", "signed", "mem",
    "this", "msize", "gasleft", "reservoir", "depth", "returndatasize", "created", "childgas",
    "childrefund", "childstate", "childsucceeds", "static", "balance", "nonce", "original",
    "current", "delegate", "cold", "coldSlot", "dead", "exists", "delegated", "deleted",
    "jumpdest"] ++ refs

/-- A letter, then letters and digits, and not one of `words`. -/
def IsName (x : String) : Prop :=
  x.toList.head?.any Char.isAlpha ∧ x.toList.all Char.isAlphanum ∧ x ∉ words

/-- The largest number of `let`s that are around one part of a formula. -/
def depth : Expr Name Ref Γ t → Nat
  | .unit | .num _ | .bool _ | .var _ => 0
  | .read _ args => (List.ofFn fun i => depth (args i)).foldr max 0
  | .log2 a | .addTo _ a => depth a
  | .binary _ a b | .seq a b => max (depth a) (depth b)
  | .bind a b => max (depth a) (depth b + 1)
  | .ite c a b => max (depth c) (max (depth a) (depth b))

/-- The names of the operands and the `let`s are names, no two are equal, and there are enough. -/
def Valid (names lets : List String) (e : Expr Name Ref Γ t) : Prop :=
  (∀ x ∈ lets ++ names, IsName x) ∧ (lets ++ names).Nodup ∧ depth e ≤ lets.length

instance : Decidable (IsName x) := by unfold IsName; infer_instance
instance (e : Expr Name Ref Γ t) : Decidable (Valid names lets e) := by unfold Valid; infer_instance

/-! ### The syntax tree of a formula -/

open Raw (print)
open Print (Text Level)

def digits (n : Nat) : List Char := (toString n).toList

def paren (l : Level) (x : Raw) : Raw := if x.level < 2 * l.ctorIdx then .call [] x else x

section

variable (f : Level → Raw → Raw)

def comma (a b : Raw) : Raw := .bin .comma a (f .or b)

def named : {n : Nat} → {t : Ty} → Name n t → (Fin n → Raw) → Raw
  | _, _, .short .max, a => .call "max".toList (comma f (f .or (a 0)) (a 1))
  | _, _, .short .truncDiv, a => .call "truncDiv".toList (comma f (f .or (a 0)) (a 1))
  | _, _, .short .signed, a => .call "signed".toList (f .or (a 0))
  | _, _, .short .mem, a => .call "mem".toList (comma f (f .or (a 0)) (a 1))
  | _, _, .short .mem₂, a =>
    .call "mem".toList (comma f (comma f (comma f (f .or (a 0)) (a 1)) (a 2)) (a 3))
  | _, _, .short .ceilDiv, a => .ceil (.bin .slash (f .sum (a 0)) (f .sum (a 1)))
  | _, _, .short .rem, a => .bin .rem (f .atom (a 0)) (f .atom (a 1))
  | _, _, .short .bitOr, a => .bin .bitOr (f .atom (a 0)) (f .atom (a 1))
  | _, _, .short .bitXor, a => .bin .bitXor (f .atom (a 0)) (f .atom (a 1))
  | _, _, .short .ceilLog256, a => .ceil (.call "log256".toList (f .or (a 0)))
  | 0, _, .read r, _ => .word (Print.read r).toList
  | _ + 1, _, .read r, a => .call (Print.read r).toList (f .or (a 0))

def binary : Binary t → Raw → Raw → Raw
  | .add, a, b => .bin .add (f .sum a) (f .product b)
  | .sub, a, b => .bin .sub (f .sum a) (f .product b)
  | .mul, a, b => .bin .mul (f .product a) (f .operator b)
  | .div, a, b => .floor (.bin .slash (f .sum a) (f .sum b))
  | .pow, a, b => .bin .pow (f .atom a) (f .atom b)
  | .bitAnd, a, b => .bin .bitAnd (f .atom a) (f .atom b)
  | .lt, a, b => .bin .lt (f .sum a) (f .sum b)
  | .gt, a, b => .bin .gt (f .sum a) (f .sum b)
  | .eq, a, b => .bin .eq (f .sum a) (f .sum b)

end

section

variable (ref : Ref → String)

/-- The tree of the printed text. -/
def raw (names lets : List String) : Expr Name Ref Γ t → Raw
  | .unit => .unit
  | .num n => .word (digits n)
  | .bool b => .word (toString b).toList
  | .var v => .word (Print.var names v).toList
  | .read r args => named paren r fun i => raw names lets (args i)
  | .log2 a => .floor (.call "log2".toList (paren .or (raw names lets a)))
  | .binary .sub (.binary .sub (.num 0) a) (.num 1) => .flip (paren .atom (raw names lets a))
  | .binary .mul a (.binary .pow (.num 2) b) =>
    .bin .shl (paren .atom (raw names lets a)) (paren .atom (raw names lets b))
  | .binary .div a (.binary .pow (.num 2) b) =>
    .bin .shr (paren .atom (raw names lets a)) (paren .atom (raw names lets b))
  | .binary op a b => binary paren op (raw names lets a) (raw names lets b)
  | .bind a b => .bind (lets.headD "").toList (raw names lets a) (raw (lets.headD "" :: names) lets.tail b)
  | .seq a b => .seq (paren .action (raw names lets a)) (raw names lets b)
  | .ite (.binary .eq a b) (.bool false) (.bool true) =>
    .bin .ne (paren .sum (raw names lets a)) (paren .sum (raw names lets b))
  | .ite (.binary .lt b a) (.bool false) (.bool true) =>
    .bin .le (paren .sum (raw names lets a)) (paren .sum (raw names lets b))
  | .ite a (.bool false) (.bool true) => .not (paren .atom (raw names lets a))
  | .ite a b (.bool false) => .bin .and (paren .and (raw names lets a)) (paren .compare (raw names lets b))
  | .ite a (.bool true) b => .bin .or (paren .or (raw names lets a)) (paren .and (raw names lets b))
  | .ite c a .unit => .when (paren .or (raw names lets c)) (raw names lets a)
  | .ite c a b => .ite (paren .or (raw names lets c)) (raw names lets a) (raw names lets b)
  | .addTo r (.binary .sub (.num 0) a) => .addTo true (ref r).toList (paren .or (raw names lets a))
  | .addTo r a => .addTo false (ref r).toList (paren .or (raw names lets a))

/-- The tree of the formula, without parentheses and short forms. -/
def core (names lets : List String) : Expr Name Ref Γ t → Raw
  | .unit => .unit
  | .num n => .word (digits n)
  | .bool b => .word (toString b).toList
  | .var v => .word (Print.var names v).toList
  | .read r args => named (fun _ x => x) r fun i => core names lets (args i)
  | .log2 a => .floor (.call "log2".toList (core names lets a))
  | .binary op a b => binary (fun _ x => x) op (core names lets a) (core names lets b)
  | .bind a b => .bind (lets.headD "").toList (core names lets a) (core (lets.headD "" :: names) lets.tail b)
  | .seq a b => .seq (core names lets a) (core names lets b)
  | .ite c a b => .ite (core names lets c) (core names lets a) (core names lets b)
  | .addTo r a => .addTo false (ref r).toList (core names lets a)

@[simp] theorem toString_false : toString false = "false" := rfl
@[simp] theorem toString_true : toString true = "true" := rfl

abbrev falseWord : Raw := .word (toString false).toList
abbrev trueWord : Raw := .word (toString true).toList

/-- Takes parentheses and short forms away. -/
def long : Raw → Raw
  | .unit => .unit
  | .word w => .word w
  | .call w x => if w = [] then long x else .call w (long x)
  | .floor x => .floor (long x)
  | .ceil x => .ceil (long x)
  | .flip x => .bin .sub (.bin .sub (.word (digits 0)) (long x)) (.word (digits 1))
  | .not x => .ite (long x) falseWord trueWord
  | .bin .ne a b => .ite (.bin .eq (long a) (long b)) falseWord trueWord
  | .bin .le a b => .ite (.bin .lt (long b) (long a)) falseWord trueWord
  | .bin .and a b => .ite (long a) (long b) falseWord
  | .bin .or a b => .ite (long a) trueWord (long b)
  | .bin .shl a b => .bin .mul (long a) (.bin .pow (.word (digits 2)) (long b))
  | .bin .shr a b => .floor (.bin .slash (long a) (.bin .pow (.word (digits 2)) (long b)))
  | .bin o a b => .bin o (long a) (long b)
  | .addTo false w a => .addTo false w (long a)
  | .addTo true w a => .addTo false w (.bin .sub (.word (digits 0)) (long a))
  | .bind w a b => .bind w (long a) (long b)
  | .seq a b => .seq (long a) (long b)
  | .when c a => .ite (long c) (long a) .unit
  | .ite c a b => .ite (long c) (long a) (long b)

@[simp] theorem long_paren : long (paren l x) = long x := by
  unfold paren; split <;> simp [long]

theorem long_named (r : Name n t) (a : Fin n → Raw) :
    long (named paren r a) = named (fun _ x => x) r fun i => long (a i) := by
  rcases r with r | r <;> cases r <;> simp [named, comma, long, Print.read]

theorem long_binary (op : Binary t) (a b : Raw) :
    long (binary paren op a b) = binary (fun _ x => x) op (long a) (long b) := by
  cases op <;> simp [binary, long]

theorem long_raw (names lets : List String) (e : Expr Name Ref Γ t) :
    long (raw ref names lets e) = core ref names lets e := by
  fun_induction raw ref names lets e <;>
    first
    | (simp_all [core, long, long_named, long_binary]; done)
    | simp_all [core, long, binary]

/-! ### The printed text is the text of the tree -/

structure Rep (t : Text) (x : Raw) : Prop where
  text : t.text.toList = print 0 x
  level : x.level = 2 * t.level.ctorIdx
  ok : x.Ok

theorem ctorIdx_le (l : Level) : l.ctorIdx ≤ 9 := by cases l <;> decide

theorem level_le (x : Raw) : x.level ≤ 18 := by
  cases x with
  | bin o => cases o <;> simp [Raw.level, Op.level]
  | _ => simp [Raw.level]

theorem level_paren (l : Level) (x : Raw) : 2 * l.ctorIdx ≤ (paren l x).level := by
  have := ctorIdx_le l
  unfold paren; split
  · exact Nat.mul_le_mul_left 2 this
  · omega

theorem level_atom (x : Raw) : (paren .atom x).level = 18 :=
  le_antisymm (level_le _) (level_paren .atom x)

variable {ref}

namespace Rep

variable {a b c : Text} {x y z : Raw}

theorem at_ (h : Rep a x) (l : Level) : (a.at l).toList = print 0 (paren l x) := by
  have : (x.level < 2 * l.ctorIdx) ↔ a.level.ctorIdx < l.ctorIdx := by rw [h.level]; omega
  unfold Text.at paren
  simp only [this]
  split <;> simp [print, h.text]

theorem ok_paren (h : Rep a x) (l : Level) : (paren l x).Ok := by
  unfold paren; split
  · exact ⟨.inl rfl, h.ok⟩
  · exact h.ok

theorem indented (h : Rep a x) : a.indented.toList = Raw.line 1 ++ print 1 x := by
  have : ("\n" ++ a.text).toList = '\n' :: print 0 x := by simp [h.text]
  rw [Raw.print_succ x h.ok]
  simp [Text.indented, this, Raw.line, Raw.indent, List.replicate]

theorem bound (h : Rep a x) : a.bound.toList =
    if x.level < 5 then Raw.line 1 ++ print 1 x else ' ' :: print 0 x := by
  have : (x.level < 5) ↔ a.level.ctorIdx < Level.or.ctorIdx := by
    rw [h.level]; change _ ↔ _ < 3; omega
  unfold Text.bound
  simp only [this]
  split <;> simp [h.indented, h.text]

theorem otherwise (h : Rep a x) : a.otherwise.toList =
    if x.level = 4 then ' ' :: print 0 x else Raw.line 1 ++ print 1 x := by
  have : (x.level = 4) ↔ a.level.ctorIdx = Level.branch.ctorIdx := by
    rw [h.level]; change _ ↔ _ = 2; omega
  unfold Text.otherwise
  simp only [this]
  split <;> simp [h.indented, h.text]

theorem between {level left right : Level} (o : Op) (hs : (" " ++ symbol ++ " ").toList = o.sym)
    (h1 : o.level = 2 * level.ctorIdx) (h2 : level.ctorIdx ≤ left.ctorIdx) (h3 : level.ctorIdx < right.ctorIdx)
    (ha : Rep a x) (hb : Rep b y) :
    Rep (Print.between level left right symbol a b) (.bin o (paren left x) (paren right y)) := by
  refine ⟨?_, h1, ?_, ?_, ha.ok_paren _, hb.ok_paren _⟩
  · simp only [String.toList_append] at hs
    simp [Print.between, print, ha.at_, hb.at_, ← hs]
  · have := level_paren left x; omega
  · have := level_paren right y; omega

theorem quotient (ha : Rep a x) (hb : Rep b y) :
    Rep (Print.quotient "⌊" "⌋" a b) (.floor (.bin .slash (paren .sum x) (paren .sum y))) ∧
    Rep (Print.quotient "⌈" "⌉" a b) (.ceil (.bin .slash (paren .sum x) (paren .sum y))) := by
  have h1 : 12 ≤ _ := level_paren .sum x
  have h2 : 12 ≤ _ := level_paren .sum y
  have h : (Raw.bin .slash (paren .sum x) (paren .sum y)).Ok :=
    ⟨by simp only [Op.level]; omega, by simp only [Op.level]; omega, ha.ok_paren _, hb.ok_paren _⟩
  exact ⟨⟨by simp [Print.quotient, print, ha.at_, hb.at_, Op.sym], rfl, by simp [Raw.level, Op.level], h⟩,
    ⟨by simp [Print.quotient, print, ha.at_, hb.at_, Op.sym], rfl, by simp [Raw.level, Op.level], h⟩⟩

theorem inner (ha : Rep a x) : 5 ≤ (paren .or x).level ∧ (paren .or x).Ok := by
  have h1 : 6 ≤ _ := level_paren .or x
  exact ⟨by omega, ha.ok_paren _⟩

theorem comma (h : 5 ≤ x.level ∧ x.Ok) (hb : Rep b y) :
    5 ≤ (Unique.comma paren x y).level ∧ (Unique.comma paren x y).Ok := by
  have h1 : 6 ≤ _ := level_paren .or y
  exact ⟨le_rfl, h.1, by simp only [Op.level]; omega, h.2, hb.ok_paren _⟩

end Rep

theorem isWord_read (r : Read n t) : Raw.IsWord (Print.read r).toList := by
  cases r <;> simp [Print.read, Raw.IsWord]

theorem rep_named (r : Name n t) (a : Fin n → Text) (x : Fin n → Raw) (h : ∀ i, Rep (a i) (x i)) :
    Rep (Print.name r a) (named paren r x) := by
  rcases r with r | r
  · have hw := isWord_read r
    cases r
    all_goals first
      | exact ⟨by simp [Print.name, Print.call, named, print], rfl, hw⟩
      | exact ⟨by simp [Print.name, Print.call, named, print, (h 0).at_], rfl, .inr hw, (h 0).inner.2⟩
  · cases r with
    | ceilDiv => exact ((h 0).quotient (h 1)).2
    | rem => exact .between .rem (by simp [Op.sym]) rfl (by decide) (by decide) (h 0) (h 1)
    | bitOr => exact .between .bitOr (by simp [Op.sym]) rfl (by decide) (by decide) (h 0) (h 1)
    | bitXor => exact .between .bitXor (by simp [Op.sym]) rfl (by decide) (by decide) (h 0) (h 1)
    | ceilLog256 =>
      exact ⟨by simp [Print.name, named, print, (h 0).at_], rfl, by simp [Raw.level], .inr (by simp [Raw.IsWord]), (h 0).inner.2⟩
    | signed =>
      exact ⟨by simp [Print.name, Print.call, named, print, (h 0).at_], rfl, .inr (by simp [Raw.IsWord]), (h 0).inner.2⟩
    | max | truncDiv | mem =>
      exact ⟨by simp [Print.name, Print.call, named, comma, print, (h _).at_, Op.sym], rfl, .inr (by simp [Raw.IsWord]),
        (Rep.comma (h 0).inner (h 1)).2⟩
    | mem₂ =>
      exact ⟨by simp [Print.name, Print.call, named, comma, print, (h _).at_, Op.sym, List.ofFn_succ], rfl,
        .inr (by simp [Raw.IsWord]), (Rep.comma (Rep.comma (Rep.comma (h 0).inner (h 1)) (h 2)) (h 3)).2⟩

theorem rep_binary (op : Binary t) (ha : Rep a x) (hb : Rep b y) :
    Rep (Print.binary op a b) (binary paren op x y) := by
  cases op with
  | div => exact (ha.quotient hb).1
  | add => exact .between .add (by simp [Op.sym]) rfl (by decide) (by decide) ha hb
  | sub => exact .between .sub (by simp [Op.sym]) rfl (by decide) (by decide) ha hb
  | mul => exact .between .mul (by simp [Op.sym]) rfl (by decide) (by decide) ha hb
  | pow => exact .between .pow (by simp [Op.sym]) rfl (by decide) (by decide) ha hb
  | bitAnd => exact .between .bitAnd (by simp [Op.sym]) rfl (by decide) (by decide) ha hb
  | lt => exact .between .lt (by simp [Op.sym]) rfl (by decide) (by decide) ha hb
  | gt => exact .between .gt (by simp [Op.sym]) rfl (by decide) (by decide) ha hb
  | eq => exact .between .eq (by simp [Op.sym]) rfl (by decide) (by decide) ha hb

/-! ### Words -/

theorem digits_eq (n : Nat) : digits n = Nat.toDigits 10 n := Nat.toList_repr

theorem digits_injective (h : digits n = digits m) : n = m := by
  rw [digits_eq, digits_eq] at h
  rw [← Nat.ofDigitChars_toDigits (n := n) (b := 10) (by decide) (by decide), h,
    Nat.ofDigitChars_toDigits (by decide) (by decide)]

theorem digits_isDigit (n : Nat) : ∀ c ∈ digits n, c.isDigit = true := by
  rw [digits_eq]; exact fun c h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- A word that starts with a letter is not a number. -/
theorem digits_ne (hc : c.isDigit = false) (w : List Char) : digits n ≠ c :: w := by
  intro h
  have := digits_isDigit n c (by simp [h])
  simp [hc] at this

theorem isWord_digits (n : Nat) : Raw.IsWord (digits n) := by
  refine ⟨by rw [digits_eq]; exact Nat.toDigits_ne_nil, fun c h => ?_, digits_ne (by decide) _,
    digits_ne (by decide) _, digits_ne (by decide) _, digits_ne (by decide) _⟩
  simp [Char.isAlphanum, digits_isDigit n c h]

theorem IsName.isWord (h : IsName x) : Raw.IsWord x.toList := by
  obtain ⟨h0, h1, h2⟩ := h
  have key : ∀ y ∈ words, x.toList ≠ y.toList := fun y hy e => h2 (String.toList_injective e ▸ hy)
  refine ⟨fun e => by simp [e] at h0, by simpa using h1, ?_, ?_, ?_, ?_⟩
  · simpa using key "let" (by decide)
  · simpa using key "if" (by decide)
  · simpa using key "else" (by decide)
  · simpa using key "not" (by decide)

theorem var_mem (v : Var Γ t) (h : names.length = Γ.length) : Print.var names v ∈ names := by
  induction v generalizing names with
  | here => cases names <;> simp_all [Print.var]
  | there v ih => cases names <;> simp_all [Print.var]

/-- `Valid` in any scope. -/
structure Fits (Γ : Scope) (names lets : List String) (k : Nat) : Prop where
  length : names.length = Γ.length
  good : ∀ x ∈ lets ++ names, IsName x
  nodup : (lets ++ names).Nodup
  enough : k ≤ lets.length

theorem Fits.le (h : Fits Γ names lets k) (hk : j ≤ k) : Fits Γ names lets j :=
  ⟨h.length, h.good, h.nodup, hk.trans h.enough⟩

theorem Fits.bind (h : Fits Γ names lets (max j (k + 1))) (s : Ty) :
    Fits (s :: Γ) (lets.headD "" :: names) lets.tail k ∧ IsName (lets.headD "") := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases lets with
  | nil => simp at h4
  | cons x lets =>
    refine ⟨⟨by simp [h1], ?_, ?_, ?_⟩, h2 x (by simp)⟩
    · intro y hy; apply h2; simp at hy ⊢; tauto
    · exact (List.perm_middle (l₁ := lets) (a := x) (l₂ := names)).nodup_iff.2 h3
    · simp at h4; simp; omega

theorem depth_arg (args : Fin n → Expr Name Ref Γ .num) (i : Fin n) :
    depth (args i) ≤ (List.ofFn fun i => depth (args i)).foldr max 0 := by
  have : ∀ (l : List Nat), ∀ k ∈ l, k ≤ l.foldr max 0 := by
    intro l; induction l <;> simp_all
  exact this _ _ (by simp)

theorem rep (hr : ∀ r, ref r ∈ refs) (names lets : List String) (e : Expr Name Ref Γ t)
    (h : Fits Γ names lets (depth e)) : Rep (Print.expr ref names lets e) (raw ref names lets e) := by
  have hr : ∀ r, Raw.IsWord (ref r).toList := by
    have : ∀ x ∈ refs, Raw.IsWord x.toList := by simp [refs, Raw.IsWord]
    exact fun r => this _ (hr r)
  induction names, lets, e using Print.expr.induct
  case case1 => exact ⟨by simp [Print.expr, raw, print], rfl, trivial⟩
  case case2 n => exact ⟨rfl, rfl, isWord_digits n⟩
  case case3 b => exact ⟨rfl, rfl, by cases b <;> simp [raw, Raw.Ok, Raw.IsWord]⟩
  case case4 v => exact ⟨rfl, rfl, (h.good _ (List.mem_append_right _ (var_mem v h.length))).isWord⟩
  case case5 r args ih =>
    simp only [Print.expr, raw]
    exact rep_named r _ _ fun i => ih i (h.le (depth_arg args i))
  case case6 a ih =>
    have ih := ih h
    exact ⟨by simp [Print.expr, raw, print, ih.at_], rfl, by simp [Raw.level], .inr (by simp [Raw.IsWord]), ih.inner.2⟩
  case case7 a ih =>
    have ih := ih (h.le (by simp only [depth]; omega))
    exact ⟨by simp [Print.expr, raw, print, ih.at_], rfl, level_atom _, ih.ok_paren _⟩
  case case8 a b iha ihb =>
    simp only [Print.expr, raw]
    exact .between .shl (by simp [Op.sym]) rfl (by decide) (by decide)
      (iha (h.le (by simp only [depth]; omega))) (ihb (h.le (by simp only [depth]; omega)))
  case case9 a b iha ihb =>
    simp only [Print.expr, raw]
    exact .between .shr (by simp [Op.sym]) rfl (by decide) (by decide)
      (iha (h.le (by simp only [depth]; omega))) (ihb (h.le (by simp only [depth]; omega)))
  case case10 op a b h1 h2 h3 iha ihb =>
    have := rep_binary op (iha (h.le (by simp only [depth]; omega))) (ihb (h.le (by simp only [depth]; omega)))
    simp_all only [Print.expr, raw]
  case case11 names lets _ s a b _ iha ihb =>
    have iha := iha (h.le (by simp only [depth]; omega))
    have hb := Fits.bind h s
    have ihb : Rep (Print.expr ref (lets.headD "" :: names) lets.tail b)
        (raw ref (lets.headD "" :: names) lets.tail b) := ihb hb.1
    exact ⟨by simp [Print.expr, raw, print, iha.bound, ihb.text, Raw.line, -List.headD_eq_head?_getD], rfl, hb.2.isWord, iha.ok, ihb.ok⟩
  case case12 a b iha ihb =>
    have iha := iha (h.le (by simp only [depth]; omega))
    have ihb := ihb (h.le (by simp only [depth]; omega))
    exact ⟨by simp [Print.expr, raw, print, iha.at_, ihb.text, Raw.line], rfl, level_paren .action _,
      iha.ok_paren _, ihb.ok⟩
  case case13 a b iha ihb =>
    simp only [Print.expr, raw]
    exact .between .ne (by simp [Op.sym]) rfl (by decide) (by decide)
      (iha (h.le (by simp only [depth]; omega))) (ihb (h.le (by simp only [depth]; omega)))
  case case14 b a iha ihb =>
    simp only [Print.expr, raw]
    exact .between .le (by simp [Op.sym]) rfl (by decide) (by decide)
      (iha (h.le (by simp only [depth]; omega))) (ihb (h.le (by simp only [depth]; omega)))
  case case15 names lets a h1 h2 ih =>
    have ih := ih (h.le (by simp only [depth]; omega))
    have : Rep ⟨.atom, "not " ++ (Print.expr ref names lets a).at .atom⟩ (.not (paren .atom (raw ref names lets a))) :=
      ⟨by simp [print, ih.at_], rfl, level_atom _, ih.ok_paren _⟩
    simp_all only [Print.expr, raw]
  case case16 names lets a b iha ihb =>
    have := Rep.between (symbol := "and") (level := .and) .and (by simp [Op.sym]) rfl (left := .and) (right := .compare) (by decide)
      (by decide) (iha (h.le (by simp only [depth]; omega))) (ihb (h.le (by simp only [depth]; omega)))
    simp_all only [Print.expr, raw]
  case case17 names lets a b h1 iha ihb =>
    have := Rep.between (symbol := "or") (level := .or) .or (by simp [Op.sym]) rfl (left := .or) (right := .and) (by decide)
      (by decide) (iha (h.le (by simp only [depth]; omega))) (ihb (h.le (by simp only [depth]; omega)))
    simp_all only [Print.expr, raw]
  case case18 c a ihc iha =>
    have ihc := ihc (h.le (by simp only [depth]; omega))
    have iha := iha (h.le (by simp only [depth]; omega))
    exact ⟨by simp [Print.expr, raw, print, ihc.at_, iha.indented], rfl, ihc.inner.1, ihc.inner.2, iha.ok⟩
  case case19 names lets _ c a b h1 h2 h3 h4 h5 h6 ihc iha ihb =>
    have ihc := ihc (h.le (by simp only [depth]; omega))
    have iha := iha (h.le (by simp only [depth]; omega))
    have ihb := ihb (h.le (by simp only [depth]; omega))
    have : Rep ⟨.branch, "if " ++ (Print.expr ref names lets c).at .or ++ " then" ++ (Print.expr ref names lets a).indented ++
        "\nelse" ++ (Print.expr ref names lets b).otherwise⟩
        (.ite (paren .or (raw ref names lets c)) (raw ref names lets a) (raw ref names lets b)) :=
      ⟨by simp [print, ihc.at_, iha.indented, ihb.otherwise, Raw.line], rfl, ihc.inner.1, ihc.inner.2, iha.ok, ihb.ok⟩
    simp_all only [Print.expr, raw]
  case case20 r a ih =>
    have ih := ih (h.le (by simp only [depth]; omega))
    exact ⟨by simp [Print.expr, raw, print, ih.at_, Raw.assign], rfl, hr r, ih.inner⟩
  case case21 names lets r a h1 ih =>
    have ih := ih h
    have : Rep ⟨.action, ref r ++ " += " ++ (Print.expr ref names lets a).at .or⟩
        (.addTo false (ref r).toList (paren .or (raw ref names lets a))) :=
      ⟨by simp [print, ih.at_, Raw.assign], rfl, hr r, ih.inner⟩
    simp_all only [Print.expr, raw]

/-! ### The tree determines the formula -/

theorem read_injective {r : Read n t} {r' : Read n' t'} (h : (Print.read r).toList = (Print.read r').toList) :
    n = n' ∧ t = t' ∧ r ≍ r' := by
  cases r <;> cases r' <;> first | exact ⟨rfl, rfl, .rfl⟩ | simp [Print.read] at h

abbrev plain : Level → Raw → Raw := fun _ x => x

def NotComma (x : Raw) : Prop := ∀ a b, x ≠ .bin .comma a b

theorem named_injective {r : Name n t} {r' : Name n' t'} {a : Fin n → Raw} {a' : Fin n' → Raw}
    (ha : ∀ i, NotComma (a i)) (ha' : ∀ i, NotComma (a' i))
    (h : named plain r a = named plain r' a') : n = n' ∧ t = t' ∧ r ≍ r' ∧ a ≍ a' := by
  rcases r with r | r <;> rcases r' with r' | r'
  · have : n = n' ∧ t = t' ∧ r ≍ r' := by
      apply read_injective
      cases r <;> cases r' <;> simp_all [named]
    obtain ⟨rfl, rfl, e⟩ := this
    cases e
    refine ⟨rfl, rfl, .rfl, heq_of_eq ?_⟩
    funext i
    cases r <;> first | exact i.elim0 | simpa [named, Fin.fin_one_eq_zero i] using h
  · cases r <;> cases r' <;> simp [named, comma, Print.read] at h
  · cases r <;> cases r' <;> simp [named, comma, Print.read] at h
  · cases r <;> cases r' <;> simp [named, comma] at h
    all_goals first
      | exact ⟨rfl, rfl, .rfl, heq_of_eq (funext (Fin.forall_fin_one.2 h))⟩
      | exact ⟨rfl, rfl, .rfl, heq_of_eq (funext (Fin.forall_fin_two.2 h))⟩
      | exact absurd h.1 (ha 0 _ _)
      | exact absurd h.1.symm (ha' 0 _ _)
      | exact ⟨rfl, rfl, .rfl, heq_of_eq (funext fun
          | 0 => h.1.1.1 | 1 => h.1.1.2 | 2 => h.1.2 | 3 => h.2)⟩

theorem core_notComma (names lets : List String) (e : Expr Name Ref Γ t) : NotComma (core ref names lets e) := by
  intro x y
  cases e with
  | read r => rcases r with r | r <;> cases r <;> simp [core, named]
  | binary op => cases op <;> simp [core, binary]
  | _ => simp [core]

/-- The trees of reads and of short forms with a name of their own. -/
def IsNamed : Raw → Prop
  | .word w => ∃ (t : Ty) (r : Read 0 t), w = (Print.read r).toList
  | .call .. | .ceil _ | .bin .rem .. | .bin .bitOr .. | .bin .bitXor .. => True
  | _ => False

theorem isNamed_named (r : Name n t) (a : Fin n → Raw) : IsNamed (named plain r a) := by
  rcases r with r | r <;> cases r <;> first | trivial | exact ⟨_, _, rfl⟩

theorem digits_ne_bool (b : Bool) : digits n ≠ (toString b).toList := by
  cases b
  · exact digits_ne (by decide) _
  · exact digits_ne (by decide) _

theorem digits_ne_name {x : String} (h : x.toList.head?.any Char.isAlpha) : digits n ≠ x.toList := by
  cases e : x.toList with
  | nil => simp [e] at h
  | cons c w =>
    refine digits_ne ?_ w
    simp only [e, List.head?_cons, Option.any_some] at h
    simp only [Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    simp only [UInt32.le_iff_toNat_le, ge_iff_le] at h ⊢
    simp at h ⊢
    omega

theorem name_ne (h : IsName x) (hy : y ∈ words) : x.toList ≠ y.toList :=
  fun e => h.2.2 (String.toList_injective e ▸ hy)

theorem bool_mem (b : Bool) : toString b ∈ words := by cases b <;> decide
theorem read_mem (r : Read n t) : Print.read r ∈ words := by cases r <;> simp [Print.read, words]

theorem not_isNamed (e : Expr Name Ref Γ t) (h : Fits Γ names lets k)
    (hr : ∀ (n : Nat) (r : Name n t) args, e ≠ .read r args) : ¬ IsNamed (core ref names lets e) := by
  cases e with
  | read r args => exact absurd rfl (hr _ r args)
  | num n =>
    rintro ⟨t, r, e⟩
    exact digits_ne_name (by cases r <;> simp [Print.read]) e
  | bool b => rintro ⟨t, r, e⟩; cases b <;> cases r <;> simp [Print.read] at e
  | var v =>
    rintro ⟨t, r, e⟩
    exact name_ne (h.good _ (List.mem_append_right _ (var_mem v h.length))) (read_mem r) e
  | binary op => cases op <;> simp [core, binary, IsNamed]
  | _ => simp [core, IsNamed]

theorem read_ne {r : Name n t} {args : Fin n → Expr Name Ref Γ .num} (e : Expr Name Ref Γ t')
    (h : Fits Γ names lets k) (hr : ∀ (n : Nat) (r : Name n t') args, e ≠ .read r args) :
    core ref names lets' (.read r args) ≠ core ref names lets e :=
  fun same => not_isNamed e h hr (by rw [← same]; exact isNamed_named r _)

theorem var_injective {v : Var Γ t} {v' : Var Γ t'} (hl : names.length = Γ.length) (hn : names.Nodup)
    (h : Print.var names v = Print.var names v') : t = t' ∧ v ≍ v' := by
  induction v generalizing names with
  | here =>
    cases names with
    | nil => simp at hl
    | cons x names =>
      cases v' with
      | here => exact ⟨rfl, .rfl⟩
      | there v' =>
        exact absurd (show x ∈ names from (show x = Print.var names v' from h) ▸ var_mem v' (by simpa using hl)) (List.nodup_cons.1 hn).1
  | there v ih =>
    cases names with
    | nil => simp at hl
    | cons x names =>
      cases v' with
      | here => exact absurd (show x ∈ names from (show Print.var names v = x from h) ▸ var_mem v (by simpa using hl)) (List.nodup_cons.1 hn).1
      | there v' =>
        obtain ⟨rfl, e⟩ := ih (by simpa using hl) (List.nodup_cons.1 hn).2 h
        cases e; exact ⟨rfl, .rfl⟩

theorem binary_injective {op : Binary t} {op' : Binary t'}
    (h : binary plain op a b = binary plain op' a' b') : t = t' ∧ op ≍ op' ∧ a = a' ∧ b = b' := by
  cases op <;> cases op' <;> simp_all [binary]

theorem core_injective (hi : Function.Injective ref) (e : Expr Name Ref Γ t) (e' : Expr Name Ref Γ t')
    (h : Fits Γ names lets (depth e)) (h' : Fits Γ names lets' (depth e'))
    (same : core ref names lets e = core ref names lets' e') : t = t' ∧ e ≍ e' := by
  have name {t} (v : Var Γ t) : IsName (Print.var names v) :=
    h.good _ (List.mem_append_right _ (var_mem v h.length))
  induction e generalizing names lets lets' t' with
  | read r args ih =>
    cases e' with
    | read r' args' =>
      obtain ⟨rfl, rfl, hr, ha⟩ := named_injective (fun i => core_notComma _ _ (args i))
        (fun i => core_notComma _ _ (args' i)) same
      cases hr
      refine ⟨rfl, heq_of_eq (congrArg _ (funext fun i => ?_))⟩
      exact eq_of_heq (ih i _ (h.le (depth_arg args i)) (h'.le (depth_arg args' i))
        (congrFun (eq_of_heq ha) i) name).2
    | _ => exact absurd same (read_ne _ h' (by simp))
  | unit =>
    cases e' with
    | unit => exact ⟨rfl, .rfl⟩
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same
  | num n =>
    cases e' with
    | num n' => cases digits_injective (Raw.word.inj same); exact ⟨rfl, .rfl⟩
    | bool b => exact absurd (Raw.word.inj same) (digits_ne_bool b)
    | var v => exact absurd (Raw.word.inj same) (digits_ne_name (name v).1)
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same
  | bool b =>
    cases e' with
    | num n => exact absurd (Raw.word.inj same).symm (digits_ne_bool b)
    | bool b' => cases b <;> cases b' <;> first | exact ⟨rfl, .rfl⟩ | simp [core] at same
    | var v => exact absurd (Raw.word.inj same).symm (name_ne (name v) (bool_mem b))
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same
  | var v =>
    cases e' with
    | num n => exact absurd (Raw.word.inj same).symm (digits_ne_name (name v).1)
    | bool b => exact absurd (Raw.word.inj same) (name_ne (name v) (bool_mem b))
    | var v' =>
      obtain ⟨rfl, e⟩ := var_injective h.length (List.nodup_append.1 h.nodup).2.1
        (String.toList_injective (Raw.word.inj same))
      cases e; exact ⟨rfl, .rfl⟩
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same
  | log2 a ih =>
    cases e' with
    | log2 a' =>
      simp only [core, Raw.floor.injEq, Raw.call.injEq, true_and] at same
      cases (ih a' h h' same name).2; exact ⟨rfl, .rfl⟩
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same
  | binary op a b iha ihb =>
    cases e' with
    | binary op' a' b' =>
      obtain ⟨rfl, ho, ha, hb⟩ := binary_injective same
      cases ho
      cases (iha a' (h.le (by simp only [depth]; omega)) (h'.le (by simp only [depth]; omega)) ha name).2
      cases (ihb b' (h.le (by simp only [depth]; omega)) (h'.le (by simp only [depth]; omega)) hb name).2
      exact ⟨rfl, .rfl⟩
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | _ => cases op <;> simp [core, binary] at same
  | @bind Γ s t a b iha ihb =>
    cases e' with
    | bind a' b' =>
      simp only [core, Raw.bind.injEq] at same
      obtain ⟨hx, ha, hb⟩ := same
      obtain ⟨rfl, ha⟩ := iha a' (h.le (by simp only [depth]; omega)) (h'.le (by simp only [depth]; omega)) ha name
      cases ha
      have h1 := (Fits.bind h s).1
      have h2 := (Fits.bind h' s).1
      rw [← String.toList_injective hx] at h2 hb
      obtain ⟨rfl, hb⟩ := ihb b' h1 h2 hb fun v => h1.good _ (List.mem_append_right _ (var_mem v h1.length))
      cases hb; exact ⟨rfl, .rfl⟩
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same
  | seq a b iha ihb =>
    cases e' with
    | seq a' b' =>
      simp only [core, Raw.seq.injEq] at same
      cases (iha a' (h.le (by simp only [depth]; omega)) (h'.le (by simp only [depth]; omega)) same.1 name).2
      obtain ⟨rfl, hb⟩ :=
        ihb b' (h.le (by simp only [depth]; omega)) (h'.le (by simp only [depth]; omega)) same.2 name
      cases hb; exact ⟨rfl, .rfl⟩
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same
  | ite c a b ihc iha ihb =>
    cases e' with
    | ite c' a' b' =>
      simp only [core, Raw.ite.injEq] at same
      cases (ihc c' (h.le (by simp only [depth]; omega)) (h'.le (by simp only [depth]; omega)) same.1 name).2
      obtain ⟨rfl, ha⟩ :=
        iha a' (h.le (by simp only [depth]; omega)) (h'.le (by simp only [depth]; omega)) same.2.1 name
      cases ha
      cases (ihb b' (h.le (by simp only [depth]; omega)) (h'.le (by simp only [depth]; omega)) same.2.2 name).2
      exact ⟨rfl, .rfl⟩
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same
  | addTo r a ih =>
    cases e' with
    | addTo r' a' =>
      simp only [core, Raw.addTo.injEq, true_and] at same
      cases hi (String.toList_injective same.1)
      cases (ih a' h h' same.2 name).2; exact ⟨rfl, .rfl⟩
    | read r' => exact absurd same.symm (read_ne _ h (by simp))
    | binary op => cases op <;> simp [core, binary] at same
    | _ => simp [core] at same

theorem Valid.fits {names lets : List String} {e : Expr Name Ref (Operands names.length) t}
    (h : Valid names lets e) : Fits (Operands names.length) names lets (depth e) :=
  ⟨by simp, h.1, h.2.1, h.2.2⟩

/-! ### The theorems -/

variable {names lets lets' : List String}

/-- Formulas that print the same text have the same type and are equal. `ref` prints the references. -/
theorem expr_unique {ref : Ref → String} (ref_injective : Function.Injective ref) (ref_mem : ∀ r, ref r ∈ refs)
    {e : Expr Name Ref (Operands names.length) t} {e' : Expr Name Ref (Operands names.length) t'}
    (valid : Valid names lets e) (valid' : Valid names lets' e')
    (same : (Print.expr ref names lets e).text = (Print.expr ref names lets' e').text) :
    t = t' ∧ e ≍ e' := by
  have h := rep ref_mem names lets e valid.fits
  have h' := rep ref_mem names lets' e' valid'.fits
  have := Raw.print_injective h.ok h'.ok (by rw [← h.text, ← h'.text, same])
  apply core_injective ref_injective e e' valid.fits valid'.fits
  rw [← long_raw, ← long_raw, this]

/-- Costs that print the same text are equal. -/
theorem cost_unique {a b : Named (Cost names.length)}
    (valid : Valid names a.lets a.formula) (valid' : Valid names b.lets b.formula)
    (same : Print.cost names a = Print.cost names b) : a.formula = b.formula :=
  eq_of_heq (expr_unique (by intro a b; cases a <;> cases b <;> simp [Print.costRef])
    (by intro r; cases r <;> simp [Print.costRef, refs]) valid valid' same).2

/-- Halt conditions that print the same text are equal. -/
theorem halt_unique {a b : Named (Halt names.length)}
    (valid : Valid names a.lets a.formula) (valid' : Valid names b.lets b.formula)
    (same : Print.halt names a = Print.halt names b) : a.formula = b.formula :=
  eq_of_heq (expr_unique (fun a => a.elim) (fun a => a.elim) valid valid' same).2

/-- `Valid` for the formula of an output. -/
def ValidOutput (names lets : List String) : Output n → Prop
  | .num e | .bool e => Valid names lets e

instance (o : Output n) : Decidable (ValidOutput names lets o) := by
  cases o <;> unfold ValidOutput <;> infer_instance

/-- Outputs that print the same text are equal: both numbers or both conditions, with the same formula. -/
theorem output_unique {a b : Named (Output names.length)}
    (valid : ValidOutput names a.lets a.formula) (valid' : ValidOutput names b.lets b.formula)
    (same : Print.output names a = Print.output names b) : a.formula = b.formula := by
  obtain ⟨lets, a⟩ := a
  obtain ⟨lets', b⟩ := b
  cases a <;> cases b <;>
    obtain ⟨h, e⟩ := expr_unique (fun a => a.elim) (fun a => a.elim) valid valid' same <;> cases h <;> cases e <;> rfl

end

end EvmComputer.Formula.Unique
