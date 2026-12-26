module

public import EvmComputer.Gas.Syntax

/-!
# The text of a cost has one meaning

`Expr.text` prints a cost for the site. This file proves that the printer is injective on well-formed
costs (`Expr.text_injective`): two costs with the same text are the same cost, so the text has
exactly one meaning.

The proof goes through a parser, used only as a proof device: a recursive descent parser over the
characters of the text, with the precedence of `Expr.prec` and `paren`, that reads back every
well-formed cost from its text (`Expr.parse_text`). The parser takes fuel, a bound on the depth of
its recursion, and reads back a cost from its text with any fuel that is large enough. It does not read `childrefund`, so
the text of a refund has one meaning too (`Refund.text_injective`), and that of a state gas
(`StateGas.text_injective`).
-/

public section

namespace EvmComputer.Gas

namespace Parse

/-! ## The parser -/

/-- `s` without the prefix `p`, if it starts with `p`. -/
def eat : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | c :: p, d :: s => if c = d then eat p s else none

/-- The longest prefix of ASCII letters and digits, and what follows it. -/
def span : List Char → List Char × List Char
  | [] => ([], [])
  | c :: s => if c.isAlphanum then ((c :: (span s).1), (span s).2) else ([], c :: s)

/-- The function of one argument with a name. `cold` of two arguments is `coldSlot`. -/
def fnOf (id : List Char) : Option Fn :=
  if id = "balance".toList then some .balance
  else if id = "nonce".toList then some .nonce
  else if id = "original".toList then some .original
  else if id = "current".toList then some .current
  else if id = "delegate".toList then some .delegate
  else if id = "cold".toList then some .cold
  else if id = "dead".toList then some .dead
  else if id = "exists".toList then some .present
  else if id = "delegated".toList then some .delegated
  else if id = "deleted".toList then some .deleted
  else if id = "jumpdest".toList then some .jumpdest
  else none

variable (names : List String)

/-- Reads a term from the start of `s`, with fuel `n`. -/
def term : Nat → List Char → Option (Term × List Char)
  | 0, _ => none
  | n + 1, s =>
    let id := (span s).1
    let s1 := (span s).2
    if id = "this".toList then some (.this, s1)
    else if id = "msize".toList then some (.msize, s1)
    else if id = "childgas".toList then some (.used, s1)
    else if id = "static".toList then some (.static, s1)
    else if id = "gasleft".toList then some (.gasleft, s1)
    else if id = "reservoir".toList then some (.reservoir, s1)
    else if id = "depth".toList then some (.depth, s1)
    else if id = "returndatasize".toList then some (.returndatasize, s1)
    else if id = "created".toList then some (.created, s1)
    else match fnOf id with
      | some f =>
        (eat "(".toList s1).bind fun s2 =>
        (term n s2).bind fun (a, s3) =>
        match eat ")".toList s3 with
        | some s4 => some (.app f a, s4)
        | none =>
          (eat ", ".toList s3).bind fun s4 =>
          (term n s4).bind fun (b, s5) =>
          (eat ")".toList s5).bind fun s6 =>
          if f = .cold then some (.app2 .coldSlot a b, s6) else none
      | none =>
        if names.idxOf (String.ofList id) < names.length then
          some (.operand (names.idxOf (String.ofList id)), s1)
        else none

mutual

/-- Reads an expression that delimits itself: a number, a term, a parenthesized expression, or
one of the forms in brackets. -/
def atom : Nat → List Char → Option (Expr × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: s =>
    if c.isDigit then
      if (span (c :: s)).1.all Char.isDigit then
        some (.num (Nat.ofDigitChars 10 (span (c :: s)).1 0), (span (c :: s)).2)
      else none
    else if c = '⌊' then
      let floor :=
        (e0 n s).bind fun (a, s1) =>
        (eat " / ".toList s1).bind fun s2 =>
        (e0 n s2).bind fun (b, s3) =>
        (eat "⌋".toList s3).bind fun s4 =>
        some (.divFloor a b, s4)
      match floor with
      | some r => some r
      | none =>
        (eat "log2(".toList s).bind fun s1 =>
        (e0 n s1).bind fun (a, s2) =>
        (eat ")⌋".toList s2).bind fun s3 =>
        some (.log2 a, s3)
    else if c = '⌈' then
      let ceil :=
        (e0 n s).bind fun (a, s1) =>
        (eat " / ".toList s1).bind fun s2 =>
        (e0 n s2).bind fun (b, s3) =>
        (eat "⌉".toList s3).bind fun s4 =>
        some (.divCeil a b, s4)
      match ceil with
      | some r => some r
      | none =>
        (eat "log256(".toList s).bind fun s1 =>
        (e0 n s1).bind fun (a, s2) =>
        (eat ")⌉".toList s2).bind fun s3 =>
        some (.log256 a, s3)
    else if c = '(' then
      (e0 n s).bind fun (a, s1) =>
      match eat " if ".toList s1 with
      | some s2 =>
        (e0 n s2).bind fun (b, s3) =>
        (eat ")".toList s3).bind fun s4 =>
        some (.ite a b, s4)
      | none =>
        (eat ")".toList s1).bind fun s2 =>
        some (a, s2)
    else if c = '¬' then
      (atom n s).bind fun (a, s1) => some (.not a, s1)
    else if c.isAlpha then
      if (span (c :: s)).1 = "max".toList then
        (eat "(".toList (span (c :: s)).2).bind fun s2 =>
        (e0 n s2).bind fun (a, s3) =>
        (eat ", ".toList s3).bind fun s4 =>
        (e0 n s4).bind fun (b, s5) =>
        (eat ")".toList s5).bind fun s6 =>
        some (.max a b, s6)
      else if (span (c :: s)).1 = "mem".toList then
        (eat "(".toList (span (c :: s)).2).bind fun s2 =>
        (ranges n s2).bind fun (rs, s3) =>
        (eat ")".toList s3).bind fun s4 =>
        some (.mem rs, s4)
      else
        (term names n (c :: s)).bind fun (t, s2) =>
        some (.term t, s2)
    else none

/-- Reads the ranges of a `mem`, `o, s; o, s`. -/
def ranges : Nat → List Char → Option (List (Expr × Expr) × List Char)
  | 0, _ => none
  | n + 1, s =>
    (e0 n s).bind fun (o, s1) =>
    (eat ", ".toList s1).bind fun s2 =>
    (e0 n s2).bind fun (sz, s3) =>
    match eat "; ".toList s3 with
    | some s4 =>
      (ranges n s4).bind fun (rs, s5) =>
      some ((o, sz) :: rs, s5)
    | none => some ([(o, sz)], s3)

/-- Reads a product `a × b × …`. -/
def e4 : Nat → List Char → Option (Expr × List Char)
  | 0, _ => none
  | n + 1, s => (atom n s).bind fun (a, s1) => t4 n a s1

/-- Reads the rest `× b × …` of a product whose first factors are `acc`. -/
def t4 : Nat → Expr → List Char → Option (Expr × List Char)
  | 0, _, _ => none
  | n + 1, acc, s =>
    match eat " × ".toList s with
    | some s1 => (atom n s1).bind fun (b, s2) => t4 n (.mul acc b) s2
    | none => some (acc, s)

/-- Reads a sum `a + b − …`. -/
def e3 : Nat → List Char → Option (Expr × List Char)
  | 0, _ => none
  | n + 1, s => (e4 n s).bind fun (a, s1) => t3 n a s1

/-- Reads the rest `+ b − …` of a sum whose first terms are `acc`. -/
def t3 : Nat → Expr → List Char → Option (Expr × List Char)
  | 0, _, _ => none
  | n + 1, acc, s =>
    match eat " + ".toList s with
    | some s1 => (e4 n s1).bind fun (b, s2) => t3 n (.add acc b) s2
    | none =>
      match eat " − ".toList s with
      | some s1 => (e4 n s1).bind fun (b, s2) => t3 n (.sub acc b) s2
      | none => some (acc, s)

/-- Reads a comparison `a = b`, `a ≠ b`, `a < b`, `a ≤ b`, or a sum. -/
def e2 : Nat → List Char → Option (Expr × List Char)
  | 0, _ => none
  | n + 1, s =>
    (e3 n s).bind fun (a, s1) =>
    match eat " = ".toList s1 with
    | some s2 => (e3 n s2).bind fun (b, s3) => some (.eq a b, s3)
    | none =>
      match eat " ≠ ".toList s1 with
      | some s2 => (e3 n s2).bind fun (b, s3) => some (.ne a b, s3)
      | none =>
        match eat " < ".toList s1 with
        | some s2 => (e3 n s2).bind fun (b, s3) => some (.lt a b, s3)
        | none =>
          match eat " ≤ ".toList s1 with
          | some s2 => (e3 n s2).bind fun (b, s3) => some (.le a b, s3)
          | none => some (a, s1)

/-- Reads a conjunction `a ∧ b ∧ …`. -/
def e1 : Nat → List Char → Option (Expr × List Char)
  | 0, _ => none
  | n + 1, s => (e2 n s).bind fun (a, s1) => t1 n a s1

/-- Reads the rest `∧ b ∧ …` of a conjunction whose first conjuncts are `acc`. -/
def t1 : Nat → Expr → List Char → Option (Expr × List Char)
  | 0, _, _ => none
  | n + 1, acc, s =>
    match eat " ∧ ".toList s with
    | some s1 => (e2 n s1).bind fun (b, s2) => t1 n (.and acc b) s2
    | none => some (acc, s)

/-- Reads a disjunction `a ∨ b ∨ …`. -/
def e0 : Nat → List Char → Option (Expr × List Char)
  | 0, _ => none
  | n + 1, s => (e1 n s).bind fun (a, s1) => t0 n a s1

/-- Reads the rest `∨ b ∨ …` of a disjunction whose first disjuncts are `acc`. -/
def t0 : Nat → Expr → List Char → Option (Expr × List Char)
  | 0, _, _ => none
  | n + 1, acc, s =>
    match eat " ∨ ".toList s with
    | some s1 => (e1 n s1).bind fun (b, s2) => t0 n (.or acc b) s2
    | none => some (acc, s)

end

end Parse

/-- The cost that a text reads as, with fuel `n`: the parser of the proof that the text has one
meaning. -/
def Expr.parse (names : List String) (n : Nat) (s : String) : Option Expr :=
  match Parse.e0 names n s.toList with
  | some (e, []) => some e
  | _ => none

namespace Parse

/-! ## Reading back the text -/

theorem eat_append (p s : List Char) : eat p (p ++ s) = some s := by
  induction p with
  | nil => simp [eat]
  | cons c p ih => simp [eat, ih]

/-- The text `s` does not start with an ASCII letter or digit, so it ends a name or a number. -/
def NoAl : List Char → Prop
  | [] => True
  | c :: _ => c.isAlphanum = false

theorem span_append {xs ys : List Char} (hx : ∀ c ∈ xs, c.isAlphanum = true) (hy : NoAl ys) :
    span (xs ++ ys) = (xs, ys) := by
  induction xs with
  | nil =>
    cases ys with
    | nil => simp [span]
    | cons c ys => simp_all [span, NoAl]
  | cons c xs ih => simp_all [span]

theorem isAlpha_isDigit {c : Char} (h : c.isAlpha = true) : c.isDigit = false := by
  revert h
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, UInt32.le_iff_toNat_le]
  simp
  omega

theorem isAlpha_isAlphanum {c : Char} (h : c.isAlpha = true) : c.isAlphanum = true := by
  simp [Char.isAlphanum, h]

theorem isDigit_isAlphanum {c : Char} (h : c.isDigit = true) : c.isAlphanum = true := by
  simp [Char.isAlphanum, h]

/-- What may follow a product: not `×`, nor a letter or a digit. -/
def S4 (s : List Char) : Prop := NoAl s ∧ eat [' ', '×', ' '] s = none
/-- What may follow a sum. -/
def S3 (s : List Char) : Prop :=
  S4 s ∧ eat [' ', '+', ' '] s = none ∧ eat [' ', '−', ' '] s = none
/-- What may follow a comparison. -/
def S2 (s : List Char) : Prop :=
  S3 s ∧ eat [' ', '=', ' '] s = none ∧ eat [' ', '≠', ' '] s = none ∧
    eat [' ', '<', ' '] s = none ∧ eat [' ', '≤', ' '] s = none
/-- What may follow a conjunction. -/
def S1 (s : List Char) : Prop := S2 s ∧ eat [' ', '∧', ' '] s = none
/-- What may follow a disjunction. -/
def S0 (s : List Char) : Prop := S1 s ∧ eat [' ', '∨', ' '] s = none

/-- The text of `e` in an operand slot that needs binding strength `L`. -/
def P (names : List String) (L : Nat) (e : Expr) : List Char := (paren L e (e.text names)).toList

theorem P_zero (names : List String) (e : Expr) : P names 0 e = (e.text names).toList := by
  simp [P, paren]

theorem P_eq {names : List String} {e : Expr} {L L' : Nat} (h : e.prec < L ↔ e.prec < L') :
    P names L e = P names L' e := by
  simp only [P, paren, h]

variable (names : List String)

/-- `atom` reads `e` back. -/
def RT5 (e : Expr) : Prop := ∀ rest, NoAl rest →
  ∃ N, ∀ n ≥ N, atom names n (P names 5 e ++ rest) = some (e, rest)
/-- `e4` reads `e` back as the first factors of a product. -/
def TL4 (e : Expr) : Prop := ∀ rest r N0, NoAl rest → (∀ m ≥ N0, t4 names m e rest = some r) →
  ∃ N, ∀ n ≥ N, e4 names n (P names 4 e ++ rest) = some r
def RT4 (e : Expr) : Prop := ∀ rest, S4 rest →
  ∃ N, ∀ n ≥ N, e4 names n (P names 4 e ++ rest) = some (e, rest)
/-- `e3` reads `e` back as the first terms of a sum. -/
def TL3 (e : Expr) : Prop := ∀ rest r N0, S4 rest → (∀ m ≥ N0, t3 names m e rest = some r) →
  ∃ N, ∀ n ≥ N, e3 names n (P names 3 e ++ rest) = some r
def RT3 (e : Expr) : Prop := ∀ rest, S3 rest →
  ∃ N, ∀ n ≥ N, e3 names n (P names 3 e ++ rest) = some (e, rest)
def RT2 (e : Expr) : Prop := ∀ rest, S2 rest →
  ∃ N, ∀ n ≥ N, e2 names n (P names 2 e ++ rest) = some (e, rest)
/-- `e1` reads `e` back as the first conjuncts of a conjunction. -/
def TL1 (e : Expr) : Prop := ∀ rest r N0, S2 rest → (∀ m ≥ N0, t1 names m e rest = some r) →
  ∃ N, ∀ n ≥ N, e1 names n (P names 1 e ++ rest) = some r
def RT1 (e : Expr) : Prop := ∀ rest, S1 rest →
  ∃ N, ∀ n ≥ N, e1 names n (P names 1 e ++ rest) = some (e, rest)
/-- `e0` reads `e` back as the first disjuncts of a disjunction. -/
def TL0 (e : Expr) : Prop := ∀ rest r N0, S1 rest → (∀ m ≥ N0, t0 names m e rest = some r) →
  ∃ N, ∀ n ≥ N, e0 names n (P names 0 e ++ rest) = some r
def RT0 (e : Expr) : Prop := ∀ rest, S0 rest →
  ∃ N, ∀ n ≥ N, e0 names n (P names 0 e ++ rest) = some (e, rest)

variable {names}

theorem succ_of_ge {n N : Nat} (h : n ≥ N + 1) : ∃ k, n = k + 1 ∧ k ≥ N :=
  ⟨n - 1, by omega, by omega⟩

theorem rt4_of_tl4 {e : Expr} (h : TL4 names e) : RT4 names e := fun rest hr =>
  h rest (e, rest) 1 hr.1 fun m hm => by
    obtain ⟨k, rfl, -⟩ := succ_of_ge hm
    simp [t4, hr.2]

theorem rt3_of_tl3 {e : Expr} (h : TL3 names e) : RT3 names e := fun rest hr =>
  h rest (e, rest) 1 hr.1 fun m hm => by
    obtain ⟨k, rfl, -⟩ := succ_of_ge hm
    simp [t3, hr.2.1, hr.2.2]

theorem rt1_of_tl1 {e : Expr} (h : TL1 names e) : RT1 names e := fun rest hr =>
  h rest (e, rest) 1 hr.1 fun m hm => by
    obtain ⟨k, rfl, -⟩ := succ_of_ge hm
    simp [t1, hr.2]

theorem rt0_of_tl0 {e : Expr} (h : TL0 names e) : RT0 names e := fun rest hr =>
  h rest (e, rest) 1 hr.1 fun m hm => by
    obtain ⟨k, rfl, -⟩ := succ_of_ge hm
    simp [t0, hr.2]

theorem tl4_of_rt5 {e : Expr} (hP : P names 4 e = P names 5 e) (h : RT5 names e) :
    TL4 names e := by
  intro rest r N0 hr hT
  obtain ⟨N, hN⟩ := h rest hr
  refine ⟨max N N0 + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  rw [hP]
  simp [e4, hN k (by omega), hT k (by omega)]

theorem tl3_of_rt4 {e : Expr} (hP : P names 3 e = P names 4 e) (h : RT4 names e) :
    TL3 names e := by
  intro rest r N0 hr hT
  obtain ⟨N, hN⟩ := h rest hr
  refine ⟨max N N0 + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  rw [hP]
  simp [e3, hN k (by omega), hT k (by omega)]

theorem tl1_of_rt2 {e : Expr} (hP : P names 1 e = P names 2 e) (h : RT2 names e) :
    TL1 names e := by
  intro rest r N0 hr hT
  obtain ⟨N, hN⟩ := h rest hr
  refine ⟨max N N0 + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  rw [hP]
  simp [e1, hN k (by omega), hT k (by omega)]

theorem tl0_of_rt1 {e : Expr} (hP : P names 0 e = P names 1 e) (h : RT1 names e) :
    TL0 names e := by
  intro rest r N0 hr hT
  obtain ⟨N, hN⟩ := h rest hr
  refine ⟨max N N0 + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  rw [hP]
  simp [e0, hN k (by omega), hT k (by omega)]

theorem rt2_of_rt3 {e : Expr} (hP : P names 2 e = P names 3 e) (h : RT3 names e) :
    RT2 names e := by
  intro rest hr
  obtain ⟨N, hN⟩ := h rest hr.1
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  rw [hP]
  simp [e2, hN k hk, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]

theorem rt5_of_rt0 {e : Expr} (hp : e.prec < 5) (h : RT0 names e) : RT5 names e := by
  intro rest hr
  obtain ⟨N, hN⟩ := h (')' :: rest) (by simp [S0, S1, S2, S3, S4, NoAl, eat])
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have := hN k hk
  rw [P_zero] at this
  have h5 : P names 5 e ++ rest = '(' :: ((e.text names).toList ++ ')' :: rest) := by
    simp [P, paren, hp]
  rw [h5]
  simp [atom, this, eat]

variable (names) in
/-- Every way the parser reads back `e`, at each binding strength. -/
structure Good (e : Expr) : Prop where
  rt5 : RT5 names e
  tl4 : TL4 names e
  tl3 : TL3 names e
  rt2 : RT2 names e
  tl1 : TL1 names e
  tl0 : TL0 names e

theorem Good.rt4 {e : Expr} (h : Good names e) : RT4 names e := rt4_of_tl4 h.tl4
theorem Good.rt3 {e : Expr} (h : Good names e) : RT3 names e := rt3_of_tl3 h.tl3
theorem Good.rt1 {e : Expr} (h : Good names e) : RT1 names e := rt1_of_tl1 h.tl1
theorem Good.rt0 {e : Expr} (h : Good names e) : RT0 names e := rt0_of_tl0 h.tl0

theorem good_of_rt5 {e : Expr} (hp : e.prec = 5) (h : RT5 names e) : Good names e :=
  have tl4 := tl4_of_rt5 (P_eq (by simp [hp])) h
  have tl3 := tl3_of_rt4 (P_eq (by simp [hp])) (rt4_of_tl4 tl4)
  have rt2 := rt2_of_rt3 (P_eq (by simp [hp])) (rt3_of_tl3 tl3)
  have tl1 := tl1_of_rt2 (P_eq (by simp [hp])) rt2
  ⟨h, tl4, tl3, rt2, tl1, tl0_of_rt1 (P_eq (by simp [hp])) (rt1_of_tl1 tl1)⟩

theorem good_of_tl4 {e : Expr} (hp : e.prec = 4) (h : TL4 names e) : Good names e :=
  have tl3 := tl3_of_rt4 (P_eq (by simp [hp])) (rt4_of_tl4 h)
  have rt2 := rt2_of_rt3 (P_eq (by simp [hp])) (rt3_of_tl3 tl3)
  have tl1 := tl1_of_rt2 (P_eq (by simp [hp])) rt2
  have tl0 := tl0_of_rt1 (P_eq (by simp [hp])) (rt1_of_tl1 tl1)
  ⟨rt5_of_rt0 (by omega) (rt0_of_tl0 tl0), h, tl3, rt2, tl1, tl0⟩

theorem good_of_tl3 {e : Expr} (hp : e.prec = 3) (h : TL3 names e) : Good names e :=
  have rt2 := rt2_of_rt3 (P_eq (by simp [hp])) (rt3_of_tl3 h)
  have tl1 := tl1_of_rt2 (P_eq (by simp [hp])) rt2
  have tl0 := tl0_of_rt1 (P_eq (by simp [hp])) (rt1_of_tl1 tl1)
  have rt5 := rt5_of_rt0 (by omega) (rt0_of_tl0 tl0)
  ⟨rt5, tl4_of_rt5 (P_eq (by simp [hp])) rt5, h, rt2, tl1, tl0⟩

theorem good_of_rt2 {e : Expr} (hp : e.prec = 2) (h : RT2 names e) : Good names e :=
  have tl1 := tl1_of_rt2 (P_eq (by simp [hp])) h
  have tl0 := tl0_of_rt1 (P_eq (by simp [hp])) (rt1_of_tl1 tl1)
  have rt5 := rt5_of_rt0 (by omega) (rt0_of_tl0 tl0)
  have tl4 := tl4_of_rt5 (P_eq (by simp [hp])) rt5
  ⟨rt5, tl4, tl3_of_rt4 (P_eq (by simp [hp])) (rt4_of_tl4 tl4), h, tl1, tl0⟩

theorem good_of_tl1 {e : Expr} (hp : e.prec = 1) (h : TL1 names e) : Good names e :=
  have tl0 := tl0_of_rt1 (P_eq (by simp [hp])) (rt1_of_tl1 h)
  have rt5 := rt5_of_rt0 (by omega) (rt0_of_tl0 tl0)
  have tl4 := tl4_of_rt5 (P_eq (by simp [hp])) rt5
  have tl3 := tl3_of_rt4 (P_eq (by simp [hp])) (rt4_of_tl4 tl4)
  ⟨rt5, tl4, tl3, rt2_of_rt3 (P_eq (by simp [hp])) (rt3_of_tl3 tl3), h, tl0⟩

theorem good_of_tl0 {e : Expr} (hp : e.prec = 0) (h : TL0 names e) : Good names e :=
  have rt5 := rt5_of_rt0 (by omega) (rt0_of_tl0 h)
  have tl4 := tl4_of_rt5 (P_eq (by simp [hp])) rt5
  have tl3 := tl3_of_rt4 (P_eq (by simp [hp])) (rt4_of_tl4 tl4)
  have rt2 := rt2_of_rt3 (P_eq (by simp [hp])) (rt3_of_tl3 tl3)
  ⟨rt5, tl4, tl3, rt2, tl1_of_rt2 (P_eq (by simp [hp])) rt2, h⟩

/-! ### Operators -/

theorem tl4_mul {a b : Expr} (ha : TL4 names a) (hb : RT5 names b) : TL4 names (.mul a b) := by
  intro rest r N0 hr hT
  obtain ⟨Nb, hNb⟩ := hb rest hr
  obtain ⟨N, hN⟩ := ha (' ' :: '×' :: ' ' :: (P names 5 b ++ rest)) r (max Nb N0 + 1)
    (by simp [NoAl]) fun m hm => by
      obtain ⟨k, rfl, hk⟩ := succ_of_ge hm
      simp [t4, eat, hNb k (by omega), hT k (by omega)]
  refine ⟨N, fun n hn => ?_⟩
  have : P names 4 (.mul a b) ++ rest = P names 4 a ++ (' ' :: '×' :: ' ' :: (P names 5 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  exact hN n hn

theorem tl3_add {a b : Expr} (ha : TL3 names a) (hb : RT4 names b) : TL3 names (.add a b) := by
  intro rest r N0 hr hT
  obtain ⟨Nb, hNb⟩ := hb rest hr
  obtain ⟨N, hN⟩ := ha (' ' :: '+' :: ' ' :: (P names 4 b ++ rest)) r (max Nb N0 + 1)
    (by simp [S4, NoAl, eat]) fun m hm => by
      obtain ⟨k, rfl, hk⟩ := succ_of_ge hm
      simp [t3, eat, hNb k (by omega), hT k (by omega)]
  refine ⟨N, fun n hn => ?_⟩
  have : P names 3 (.add a b) ++ rest = P names 3 a ++ (' ' :: '+' :: ' ' :: (P names 4 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  exact hN n hn

theorem tl3_sub {a b : Expr} (ha : TL3 names a) (hb : RT4 names b) : TL3 names (.sub a b) := by
  intro rest r N0 hr hT
  obtain ⟨Nb, hNb⟩ := hb rest hr
  obtain ⟨N, hN⟩ := ha (' ' :: '−' :: ' ' :: (P names 4 b ++ rest)) r (max Nb N0 + 1)
    (by simp [S4, NoAl, eat]) fun m hm => by
      obtain ⟨k, rfl, hk⟩ := succ_of_ge hm
      simp [t3, eat, hNb k (by omega), hT k (by omega)]
  refine ⟨N, fun n hn => ?_⟩
  have : P names 3 (.sub a b) ++ rest = P names 3 a ++ (' ' :: '−' :: ' ' :: (P names 4 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  exact hN n hn

theorem tl1_and {a b : Expr} (ha : TL1 names a) (hb : RT2 names b) : TL1 names (.and a b) := by
  intro rest r N0 hr hT
  obtain ⟨Nb, hNb⟩ := hb rest hr
  obtain ⟨N, hN⟩ := ha (' ' :: '∧' :: ' ' :: (P names 2 b ++ rest)) r (max Nb N0 + 1)
    (by simp [S2, S3, S4, NoAl, eat]) fun m hm => by
      obtain ⟨k, rfl, hk⟩ := succ_of_ge hm
      simp [t1, eat, hNb k (by omega), hT k (by omega)]
  refine ⟨N, fun n hn => ?_⟩
  have : P names 1 (.and a b) ++ rest = P names 1 a ++ (' ' :: '∧' :: ' ' :: (P names 2 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  exact hN n hn

theorem rt2_eq {a b : Expr} (ha : RT3 names a) (hb : RT3 names b) : RT2 names (.eq a b) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (' ' :: '=' :: ' ' :: (P names 3 b ++ rest)) (by simp [S3, S4, NoAl, eat])
  obtain ⟨Nb, hNb⟩ := hb rest hr.1
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 2 (.eq a b) ++ rest = P names 3 a ++ (' ' :: '=' :: ' ' :: (P names 3 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [e2, eat, hNa k (by omega), hNb k (by omega)]

theorem rt2_ne {a b : Expr} (ha : RT3 names a) (hb : RT3 names b) : RT2 names (.ne a b) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (' ' :: '≠' :: ' ' :: (P names 3 b ++ rest)) (by simp [S3, S4, NoAl, eat])
  obtain ⟨Nb, hNb⟩ := hb rest hr.1
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 2 (.ne a b) ++ rest = P names 3 a ++ (' ' :: '≠' :: ' ' :: (P names 3 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [e2, eat, hNa k (by omega), hNb k (by omega)]

theorem rt2_lt {a b : Expr} (ha : RT3 names a) (hb : RT3 names b) : RT2 names (.lt a b) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (' ' :: '<' :: ' ' :: (P names 3 b ++ rest)) (by simp [S3, S4, NoAl, eat])
  obtain ⟨Nb, hNb⟩ := hb rest hr.1
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 2 (.lt a b) ++ rest = P names 3 a ++ (' ' :: '<' :: ' ' :: (P names 3 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [e2, eat, hNa k (by omega), hNb k (by omega)]

theorem rt2_le {a b : Expr} (ha : RT3 names a) (hb : RT3 names b) : RT2 names (.le a b) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (' ' :: '≤' :: ' ' :: (P names 3 b ++ rest)) (by simp [S3, S4, NoAl, eat])
  obtain ⟨Nb, hNb⟩ := hb rest hr.1
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 2 (.le a b) ++ rest = P names 3 a ++ (' ' :: '≤' :: ' ' :: (P names 3 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [e2, eat, hNa k (by omega), hNb k (by omega)]

theorem tl0_or {a b : Expr} (ha : TL0 names a) (hb : RT1 names b) : TL0 names (.or a b) := by
  intro rest r N0 hr hT
  obtain ⟨Nb, hNb⟩ := hb rest hr
  obtain ⟨N, hN⟩ := ha (' ' :: '∨' :: ' ' :: (P names 1 b ++ rest)) r (max Nb N0 + 1)
    (by simp [S1, S2, S3, S4, NoAl, eat]) fun m hm => by
      obtain ⟨k, rfl, hk⟩ := succ_of_ge hm
      simp [t0, eat, hNb k (by omega), hT k (by omega)]
  refine ⟨N, fun n hn => ?_⟩
  have : P names 0 (.or a b) ++ rest = P names 0 a ++ (' ' :: '∨' :: ' ' :: (P names 1 b ++ rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  exact hN n hn

theorem rt5_not {a : Expr} (ha : RT5 names a) : RT5 names (.not a) := by
  intro rest hr
  obtain ⟨N, hN⟩ := ha rest hr
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.not a) ++ rest = '¬' :: (P names 5 a ++ rest) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [atom, hN k hk]

/-! ### Forms that delimit themselves -/

theorem s0_of {c : Char} {s : List Char} (h : c ≠ ' ') (hc : c.isAlphanum = false) :
    S0 (c :: s) := by
  simp [S0, S1, S2, S3, S4, NoAl, eat, hc, Ne.symm h]

theorem rt5_divFloor {a b : Expr} (ha : RT0 names a) (hb : RT0 names b) :
    RT5 names (.divFloor a b) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (' ' :: '/' :: ' ' :: ((b.text names).toList ++ '⌋' :: rest))
    (by simp [S0, S1, S2, S3, S4, NoAl, eat])
  obtain ⟨Nb, hNb⟩ := hb ('⌋' :: rest) (s0_of (by decide) (by decide))
  simp only [P_zero] at hNa hNb
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.divFloor a b) ++ rest =
      '⌊' :: ((a.text names).toList ++ ' ' :: '/' :: ' ' :: ((b.text names).toList ++ '⌋' :: rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [atom, eat, hNa k (by omega), hNb k (by omega)]

theorem rt5_divCeil {a b : Expr} (ha : RT0 names a) (hb : RT0 names b) :
    RT5 names (.divCeil a b) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (' ' :: '/' :: ' ' :: ((b.text names).toList ++ '⌉' :: rest))
    (by simp [S0, S1, S2, S3, S4, NoAl, eat])
  obtain ⟨Nb, hNb⟩ := hb ('⌉' :: rest) (s0_of (by decide) (by decide))
  simp only [P_zero] at hNa hNb
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.divCeil a b) ++ rest =
      '⌈' :: ((a.text names).toList ++ ' ' :: '/' :: ' ' :: ((b.text names).toList ++ '⌉' :: rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [atom, eat, hNa k (by omega), hNb k (by omega)]

theorem rt5_max {a b : Expr} (ha : RT0 names a) (hb : RT0 names b) :
    RT5 names (.max a b) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (',' :: ' ' :: ((b.text names).toList ++ ')' :: rest))
    (s0_of (by decide) (by decide))
  obtain ⟨Nb, hNb⟩ := hb (')' :: rest) (s0_of (by decide) (by decide))
  simp only [P_zero] at hNa hNb
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.max a b) ++ rest =
      'm' :: 'a' :: 'x' :: '(' ::
        ((a.text names).toList ++ ',' :: ' ' :: ((b.text names).toList ++ ')' :: rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [atom, span, eat, hNa k (by omega), hNb k (by omega)]

theorem rt5_ite {a b : Expr} (ha : RT0 names a) (hb : RT0 names b) :
    RT5 names (.ite a b) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (' ' :: 'i' :: 'f' :: ' ' :: ((b.text names).toList ++ ')' :: rest))
    (by simp [S0, S1, S2, S3, S4, NoAl, eat])
  obtain ⟨Nb, hNb⟩ := hb (')' :: rest) (s0_of (by decide) (by decide))
  simp only [P_zero] at hNa hNb
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.ite a b) ++ rest =
      '(' :: ((a.text names).toList ++ ' ' :: 'i' :: 'f' :: ' ' ::
        ((b.text names).toList ++ ')' :: rest)) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [atom, eat, hNa k (by omega), hNb k (by omega)]

/-- No expression starts with `log256(`, as `log256` is not an operand name. -/
theorem e0_log256 (hl : "log256" ∉ names) (k : Nat) (s : List Char) :
    e0 names k ('l' :: 'o' :: 'g' :: '2' :: '5' :: '6' :: '(' :: s) = none := by
  have hs : String.ofList ['l', 'o', 'g', '2', '5', '6'] = "log256" := by
    rw [← String.ofList_toList (s := "log256")]
    simp
  have ht : ∀ k, term names k ('l' :: 'o' :: 'g' :: '2' :: '5' :: '6' :: '(' :: s) = none := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp [term, span, fnOf, hs, List.idxOf_eq_length hl]
  have ha : ∀ k, atom names k ('l' :: 'o' :: 'g' :: '2' :: '5' :: '6' :: '(' :: s) = none := by
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [atom, span, ht]
  have h3 : ∀ k, e4 names k ('l' :: 'o' :: 'g' :: '2' :: '5' :: '6' :: '(' :: s) = none := by
    intro k; cases k <;> simp [e4, ha]
  have h2 : ∀ k, e3 names k ('l' :: 'o' :: 'g' :: '2' :: '5' :: '6' :: '(' :: s) = none := by
    intro k; cases k <;> simp [e3, h3]
  have h1 : ∀ k, e2 names k ('l' :: 'o' :: 'g' :: '2' :: '5' :: '6' :: '(' :: s) = none := by
    intro k; cases k <;> simp [e2, h2]
  have h0 : ∀ k, e1 names k ('l' :: 'o' :: 'g' :: '2' :: '5' :: '6' :: '(' :: s) = none := by
    intro k; cases k <;> simp [e1, h1]
  cases k <;> simp [e0, h0]

theorem rt5_log256 (hl : "log256" ∉ names) {a : Expr} (ha : RT0 names a) :
    RT5 names (.log256 a) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (')' :: '⌉' :: rest) (s0_of (by decide) (by decide))
  simp only [P_zero] at hNa
  refine ⟨Na + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.log256 a) ++ rest =
      '⌈' :: 'l' :: 'o' :: 'g' :: '2' :: '5' :: '6' :: '(' ::
        ((a.text names).toList ++ ')' :: '⌉' :: rest) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [atom, eat, e0_log256 hl, hNa k hk]

/-- No expression starts with `log2(`, as `log2` is not an operand name. -/
theorem e0_log2 (hl : "log2" ∉ names) (k : Nat) (s : List Char) :
    e0 names k ('l' :: 'o' :: 'g' :: '2' :: '(' :: s) = none := by
  have hs : String.ofList ['l', 'o', 'g', '2'] = "log2" := by
    rw [← String.ofList_toList (s := "log2")]
    simp
  have ht : ∀ k, term names k ('l' :: 'o' :: 'g' :: '2' :: '(' :: s) = none := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp [term, span, fnOf, hs, List.idxOf_eq_length hl]
  have ha : ∀ k, atom names k ('l' :: 'o' :: 'g' :: '2' :: '(' :: s) = none := by
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [atom, span, ht]
  have h3 : ∀ k, e4 names k ('l' :: 'o' :: 'g' :: '2' :: '(' :: s) = none := by
    intro k; cases k <;> simp [e4, ha]
  have h2 : ∀ k, e3 names k ('l' :: 'o' :: 'g' :: '2' :: '(' :: s) = none := by
    intro k; cases k <;> simp [e3, h3]
  have h1 : ∀ k, e2 names k ('l' :: 'o' :: 'g' :: '2' :: '(' :: s) = none := by
    intro k; cases k <;> simp [e2, h2]
  have h0 : ∀ k, e1 names k ('l' :: 'o' :: 'g' :: '2' :: '(' :: s) = none := by
    intro k; cases k <;> simp [e1, h1]
  cases k <;> simp [e0, h0]

theorem rt5_log2 (hl : "log2" ∉ names) {a : Expr} (ha : RT0 names a) :
    RT5 names (.log2 a) := by
  intro rest hr
  obtain ⟨Na, hNa⟩ := ha (')' :: '⌋' :: rest) (s0_of (by decide) (by decide))
  simp only [P_zero] at hNa
  refine ⟨Na + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.log2 a) ++ rest =
      '⌊' :: 'l' :: 'o' :: 'g' :: '2' :: '(' :: ((a.text names).toList ++ ')' :: '⌋' :: rest) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [atom, eat, e0_log2 hl, hNa k hk]

theorem rt5_num (n : Nat) : RT5 names (.num n) := by
  intro rest hr
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl, -⟩ := succ_of_ge hm
  have hP : P names 5 (.num n) = Nat.toDigits 10 n := by
    simp [P, paren, Expr.prec, Expr.text]
  have hd : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun c hc =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hs := span_append (fun c hc => isDigit_isAlphanum (hd c hc)) hr
  have hall : (Nat.toDigits 10 n).all Char.isDigit = true := List.all_eq_true.2 hd
  have hv := Nat.ofDigitChars_ten_toDigits (n := n)
  obtain ⟨d, ds, hds⟩ : ∃ d ds, Nat.toDigits 10 n = d :: ds := by
    cases h : Nat.toDigits 10 n with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hd0 := hd d (by simp [hds])
  rw [hP, hds]
  rw [hds] at hs hall hv
  simp only [List.cons_append] at hs ⊢
  simp [atom, hd0, hs, hall, hv]

/-! ### Terms -/

theorem names_ne (hn : NamesOk names) {i : Nat} (hi : i < names.length) :
    ∀ w ∈ reserved, names[i].toList ≠ w.toList := fun _ hw h =>
  (hn.2 _ (List.getElem_mem hi)).2 (String.toList_inj.mp h ▸ hw)

theorem name_split (hn : NamesOk names) {i : Nat} (hi : i < names.length) :
    ∃ c cs, names[i].toList = c :: cs ∧ c.isAlpha = true ∧ ∀ d ∈ c :: cs, d.isAlphanum = true := by
  obtain ⟨c, cs, hcs, hc, hcs'⟩ := (hn.2 _ (List.getElem_mem hi)).1
  refine ⟨c, cs, hcs, hc, fun d hd => ?_⟩
  simp only [List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact isAlpha_isAlphanum hc
  · exact hcs' d hd

theorem fnOf_name {f : Fn} (hf : f ≠ .coldSlot) : fnOf f.name.toList = some f := by
  cases f <;> simp_all [fnOf, Fn.name]

theorem term_rt (hn : NamesOk names) : ∀ t : Term, t.WellFormed names.length → ∀ rest, NoAl rest →
    ∃ N, ∀ n ≥ N, term names n ((t.text names).toList ++ rest) = some (t, rest)
  | .operand i, hi, rest, hr => by
    simp only [Term.WellFormed] at hi
    obtain ⟨c, cs, hcs, hc, hal⟩ := name_split hn hi
    have hsp := span_append (hcs ▸ hal) hr
    have hne := names_ne hn hi
    have htext : (Term.operand i).text names = names[i] := by simp [Term.text, hi]
    have h1 := hne "this" (by simp [reserved])
    have h2 := hne "msize" (by simp [reserved])
    have h3 := hne "childgas" (by simp [reserved])
    have h4 := hne "balance" (by simp [reserved])
    have h5 := hne "original" (by simp [reserved])
    have h6 := hne "current" (by simp [reserved])
    have h7 := hne "delegate" (by simp [reserved])
    have h8 := hne "cold" (by simp [reserved])
    have h9 := hne "dead" (by simp [reserved])
    have h10 := hne "delegated" (by simp [reserved])
    have h11 := hne "jumpdest" (by simp [reserved])
    have h12 := hne "static" (by simp [reserved])
    have h13 := hne "gasleft" (by simp [reserved])
    have h14 := hne "returndatasize" (by simp [reserved])
    have h15 := hne "exists" (by simp [reserved])
    have h16 := hne "deleted" (by simp [reserved])
    have h17 := hne "created" (by simp [reserved])
    have h18 := hne "nonce" (by simp [reserved])
    have h19 := hne "reservoir" (by simp [reserved])
    have h20 := hne "depth" (by simp [reserved])
    simp at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    refine ⟨1, fun m hm => ?_⟩
    obtain ⟨k, rfl, -⟩ := succ_of_ge hm
    rw [htext]
    simp [term, hsp, fnOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, String.ofList_toList,
      List.Nodup.idxOf_getElem hn.1 i hi, hi]
  | .this, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "this".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .msize, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "msize".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .used, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "childgas".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .static, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "static".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .gasleft, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "gasleft".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .reservoir, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "reservoir".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .depth, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "depth".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .returndatasize, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "returndatasize".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .created, _, rest, hr => ⟨1, fun m hm => by
      obtain ⟨k, rfl, -⟩ := succ_of_ge hm
      have hsp := span_append (xs := "created".toList) (by simp) hr
      simp only [Term.text]
      simp_all [term]⟩
  | .app f a, ⟨hf, ha⟩, rest, hr => by
    obtain ⟨N, hN⟩ := term_rt hn a ha (')' :: rest) (by simp [NoAl])
    have hsp : span (f.name.toList ++ '(' :: ((a.text names).toList ++ ')' :: rest)) =
        (f.name.toList, '(' :: ((a.text names).toList ++ ')' :: rest)) :=
      span_append (by cases f <;> simp [Fn.name]) (by simp [NoAl])
    have hw : f.name.toList ≠ "this".toList ∧ f.name.toList ≠ "msize".toList ∧
        f.name.toList ≠ "childgas".toList ∧ f.name.toList ≠ "static".toList ∧
        f.name.toList ≠ "gasleft".toList ∧ f.name.toList ≠ "returndatasize".toList ∧
        f.name.toList ≠ "created".toList ∧ f.name.toList ≠ "reservoir".toList ∧
        f.name.toList ≠ "depth".toList := by
      cases f <;> simp [Fn.name]
    simp at hw
    refine ⟨N + 1, fun m hm => ?_⟩
    obtain ⟨k, rfl, hk⟩ := succ_of_ge hm
    simp only [Term.text, String.toList_append]
    simp [term, hsp, hw, fnOf_name hf, eat, hN k hk]
  | .app2 f a b, ⟨hf, ha, hb⟩, rest, hr => by
    subst hf
    obtain ⟨Na, hNa⟩ := term_rt hn a ha (',' :: ' ' :: ((b.text names).toList ++ ')' :: rest))
      (by simp [NoAl])
    obtain ⟨Nb, hNb⟩ := term_rt hn b hb (')' :: rest) (by simp [NoAl])
    refine ⟨max Na Nb + 1, fun m hm => ?_⟩
    obtain ⟨k, rfl, hk⟩ := succ_of_ge hm
    simp only [Term.text, String.toList_append]
    simp [term, span, Fn.name, fnOf, eat, hNa k (by omega), hNb k (by omega)]

theorem atom_alpha {c : Char} {s : List Char} {k : Nat} (hc : c.isAlpha = true)
    (h1 : (span (c :: s)).1 ≠ "max".toList) (h2 : (span (c :: s)).1 ≠ "mem".toList) :
    atom names (k + 1) (c :: s) = (term names k (c :: s)).bind fun p => some (.term p.1, p.2) := by
  have hd := isAlpha_isDigit hc
  have e2 : c ≠ '⌊' := by rintro rfl; simp at hc
  have e3 : c ≠ '⌈' := by rintro rfl; simp at hc
  have e4 : c ≠ '(' := by rintro rfl; simp at hc
  have e5 : c ≠ '¬' := by rintro rfl; simp at hc
  simp at h1 h2
  simp [atom, hd, e2, e3, e4, e5, hc, h1, h2]

theorem term_head (hn : NamesOk names) (t : Term) (ht : t.WellFormed names.length)
    (rest : List Char) (hr : NoAl rest) :
    ∃ c s, (t.text names).toList ++ rest = c :: s ∧ c.isAlpha = true ∧
      (span (c :: s)).1 ≠ "max".toList ∧ (span (c :: s)).1 ≠ "mem".toList := by
  cases t with
  | operand i =>
    simp only [Term.WellFormed] at ht
    obtain ⟨c, cs, hcs, hc, hal⟩ := name_split hn ht
    have hsp := span_append (hcs ▸ hal) hr
    have htext : (Term.operand i).text names = names[i] := by simp [Term.text, ht]
    have hne := names_ne hn ht
    refine ⟨c, cs ++ rest, by rw [htext, hcs]; rfl, hc, ?_, ?_⟩
    · rw [← List.cons_append, ← hcs, hsp]
      exact hne "max" (by simp [reserved])
    · rw [← List.cons_append, ← hcs, hsp]
      exact hne "mem" (by simp [reserved])
  | this =>
    have hsp := span_append (xs := "this".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | msize =>
    have hsp := span_append (xs := "msize".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | used =>
    have hsp := span_append (xs := "childgas".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | static =>
    have hsp := span_append (xs := "static".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | gasleft =>
    have hsp := span_append (xs := "gasleft".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | reservoir =>
    have hsp := span_append (xs := "reservoir".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | depth =>
    have hsp := span_append (xs := "depth".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | returndatasize =>
    have hsp := span_append (xs := "returndatasize".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | created =>
    have hsp := span_append (xs := "created".toList) (by simp) hr
    simp at hsp
    simp only [Term.text]
    simp
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [hsp]⟩
  | app f a =>
    cases f <;> (simp [Term.text, Fn.name]; exact ⟨_, _, ⟨rfl, rfl⟩, by simp [span]⟩)
  | app2 f a b =>
    cases f <;> (simp [Term.text, Fn.name]; exact ⟨_, _, ⟨rfl, rfl⟩, by simp [span]⟩)

theorem rt5_term (hn : NamesOk names) (t : Term) (ht : t.WellFormed names.length) :
    RT5 names (.term t) := by
  intro rest hr
  obtain ⟨c, s, hcs, hc, h1, h2⟩ := term_head hn t ht rest hr
  obtain ⟨N, hN⟩ := term_rt hn t ht rest hr
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.term t) ++ rest = (t.text names).toList ++ rest := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this, hcs, atom_alpha hc h1 h2, ← hcs, hN k hk]
  rfl

/-! ### Memory -/

theorem ranges_rt : ∀ rs : List (Expr × Expr), rs ≠ [] →
    (∀ p ∈ rs, RT0 names p.1 ∧ RT0 names p.2) → ∀ rest,
    ∃ N, ∀ n ≥ N, ranges names n ((Expr.rangesText names rs).toList ++ ')' :: rest) =
      some (rs, ')' :: rest)
  | [], h, _, _ => absurd rfl h
  | [(o, s)], _, h, rest => by
    obtain ⟨No, hNo⟩ := (h (o, s) (by simp)).1 (',' :: ' ' :: ((s.text names).toList ++ ')' :: rest))
      (s0_of (by decide) (by decide))
    obtain ⟨Ns, hNs⟩ := (h (o, s) (by simp)).2 (')' :: rest) (s0_of (by decide) (by decide))
    simp only [P_zero] at hNo hNs
    refine ⟨max No Ns + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
    simp [Expr.rangesText, ranges, eat, hNo k (by omega), hNs k (by omega)]
  | (o, s) :: p :: ps, _, h, rest => by
    obtain ⟨Nr, hNr⟩ := ranges_rt (p :: ps) (by simp) (fun q hq => h q (by simp_all)) rest
    obtain ⟨No, hNo⟩ := (h (o, s) (by simp)).1 (',' :: ' ' :: ((s.text names).toList ++ ';' :: ' ' ::
      ((Expr.rangesText names (p :: ps)).toList ++ ')' :: rest))) (s0_of (by decide) (by decide))
    obtain ⟨Ns, hNs⟩ := (h (o, s) (by simp)).2 (';' :: ' ' ::
      ((Expr.rangesText names (p :: ps)).toList ++ ')' :: rest)) (s0_of (by decide) (by decide))
    simp only [P_zero] at hNo hNs
    refine ⟨max (max No Ns) Nr + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
    have : Expr.rangesText names ((o, s) :: p :: ps) =
        o.text names ++ ", " ++ s.text names ++ "; " ++ Expr.rangesText names (p :: ps) := by
      rw [Expr.rangesText]; simp
    rw [this]
    simp [ranges, eat, hNo k (by omega), hNs k (by omega), hNr k (by omega)]

theorem rt5_mem {rs : List (Expr × Expr)} (hne : rs ≠ [])
    (h : ∀ p ∈ rs, RT0 names p.1 ∧ RT0 names p.2) : RT5 names (.mem rs) := by
  intro rest hr
  obtain ⟨N, hN⟩ := ranges_rt rs hne h rest
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl, hk⟩ := succ_of_ge hn
  have : P names 5 (.mem rs) ++ rest =
      'm' :: 'e' :: 'm' :: '(' :: ((Expr.rangesText names rs).toList ++ ')' :: rest) := by
    simp [P, paren, Expr.prec, Expr.text]
  rw [this]
  simp [atom, span, eat, hN k hk]

/-! ### Every well-formed cost -/

theorem rangesWF_mem {k : Nat} : ∀ {rs : List (Expr × Expr)}, Expr.RangesWellFormed k rs →
    ∀ p ∈ rs, p.1.WellFormed k ∧ p.2.WellFormed k
  | [], _, _, hp => by simp at hp
  | (o, s) :: rs, h, p, hp => by
    simp only [Expr.RangesWellFormed] at h
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨h.1, h.2.1⟩
    · exact rangesWF_mem h.2.2 p hp

theorem good (hn : NamesOk names) :
    ∀ N (e : Expr), sizeOf e < N → e.WellFormed names.length → Good names e
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | N + 1, e, hs, hw => by
    have ih := good hn N
    cases e with
    | num n => exact good_of_rt5 rfl (rt5_num n)
    | term t => exact good_of_rt5 rfl (rt5_term hn t (by simpa [Expr.WellFormed] using hw))
    | add a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_tl3 rfl (tl3_add (ih a (by omega) hw.1).tl3 (ih b (by omega) hw.2).rt4)
    | sub a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_tl3 rfl (tl3_sub (ih a (by omega) hw.1).tl3 (ih b (by omega) hw.2).rt4)
    | mul a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_tl4 rfl (tl4_mul (ih a (by omega) hw.1).tl4 (ih b (by omega) hw.2).rt5)
    | divFloor a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt5 rfl (rt5_divFloor (ih a (by omega) hw.1).rt0 (ih b (by omega) hw.2).rt0)
    | divCeil a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt5 rfl (rt5_divCeil (ih a (by omega) hw.1).rt0 (ih b (by omega) hw.2).rt0)
    | log256 a =>
      simp only [Expr.WellFormed] at hw; simp at hs
      have hl : "log256" ∉ names := fun h => (hn.2 _ h).2 (by simp [reserved])
      exact good_of_rt5 rfl (rt5_log256 hl (ih a (by omega) hw).rt0)
    | log2 a =>
      simp only [Expr.WellFormed] at hw; simp at hs
      have hl : "log2" ∉ names := fun h => (hn.2 _ h).2 (by simp [reserved])
      exact good_of_rt5 rfl (rt5_log2 hl (ih a (by omega) hw).rt0)
    | max a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt5 rfl (rt5_max (ih a (by omega) hw.1).rt0 (ih b (by omega) hw.2).rt0)
    | ite a c =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt5 rfl (rt5_ite (ih a (by omega) hw.1).rt0 (ih c (by omega) hw.2).rt0)
    | eq a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt2 rfl (rt2_eq (ih a (by omega) hw.1).rt3 (ih b (by omega) hw.2).rt3)
    | ne a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt2 rfl (rt2_ne (ih a (by omega) hw.1).rt3 (ih b (by omega) hw.2).rt3)
    | lt a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt2 rfl (rt2_lt (ih a (by omega) hw.1).rt3 (ih b (by omega) hw.2).rt3)
    | and a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_tl1 rfl (tl1_and (ih a (by omega) hw.1).tl1 (ih b (by omega) hw.2).rt2)
    | le a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt2 rfl (rt2_le (ih a (by omega) hw.1).rt3 (ih b (by omega) hw.2).rt3)
    | or a b =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_tl0 rfl (tl0_or (ih a (by omega) hw.1).tl0 (ih b (by omega) hw.2).rt1)
    | not a =>
      simp only [Expr.WellFormed] at hw; simp at hs
      exact good_of_rt5 rfl (rt5_not (ih a (by omega) hw).rt5)
    | mem rs =>
      simp only [Expr.WellFormed] at hw; simp at hs
      refine good_of_rt5 rfl (rt5_mem hw.1 fun p hp => ?_)
      have hlt := List.sizeOf_lt_of_mem hp
      obtain ⟨o, s⟩ := p
      have hwp := rangesWF_mem hw.2 _ hp
      simp at hlt
      exact ⟨(ih o (by omega) hwp.1).rt0, (ih s (by omega) hwp.2).rt0⟩

end Parse

open Parse in
/-- The parser reads back every well-formed cost from its text, with any fuel that is large
enough. -/
theorem Expr.parse_text {names : List String} (hn : NamesOk names) {e : Expr}
    (he : e.WellFormed names.length) : ∃ N, ∀ n ≥ N, Expr.parse names n (e.text names) = some e := by
  obtain ⟨N, hN⟩ := (good hn (sizeOf e + 1) e (by omega) he).rt0 [] (by simp [S0, S1, S2, S3, S4, NoAl, eat])
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [P_zero, List.append_nil] at this
  simp [Expr.parse, this]

/-- The text of a cost has one meaning: well-formed costs with the same text are the same cost. -/
theorem Expr.text_injective {names : List String} (hn : NamesOk names) {e f : Expr}
    (he : e.WellFormed names.length) (hf : f.WellFormed names.length)
    (h : e.text names = f.text names) : e = f := by
  obtain ⟨Ne, hNe⟩ := Expr.parse_text hn he
  obtain ⟨Nf, hNf⟩ := Expr.parse_text hn hf
  have h1 := hNe (Ne + Nf) (by omega)
  rw [h, hNf (Ne + Nf) (by omega)] at h1
  exact (Option.some.inj h1).symm

open Parse in
/-- No operand is named `childrefund`, so no formula has that text. -/
private theorem parse_childrefund {names : List String} (hn : NamesOk names) (n : Nat) :
    Expr.parse names (n + 8) "childrefund" = none := by
  have absent : "childrefund" ∉ names := fun h => (hn.2 _ h).2 (by simp [reserved])
  simp [Expr.parse, e0, e1, e2, e3, e4, atom, term, span, fnOf, List.idxOf_lt_length_iff, absent]

/-- The text of a refund has one meaning too. -/
theorem Refund.text_injective {names : List String} (hn : NamesOk names) {r q : Refund}
    (hr : r.ownExpr.WellFormed names.length) (hq : q.ownExpr.WellFormed names.length)
    (h : r.text names = q.text names) : r = q := by
  have own : ∀ {e : Expr}, e.WellFormed names.length → e.text names ≠ "childrefund" := by
    intro e he text
    obtain ⟨N, hN⟩ := Expr.parse_text hn he
    have := hN (N + 8) (by omega)
    rw [text, parse_childrefund hn] at this
    cases this
  cases r <;> cases q
  · exact congrArg _ (Expr.text_injective hn hr hq h)
  · exact absurd h (own hr)
  · exact absurd h.symm (own hq)
  · rfl

open Parse in
/-- No operand is named `childstate`, so no formula starts with it. -/
private theorem parse_childstate {names : List String} (hn : NamesOk names) (n : Nat) (rest : String) :
    Expr.parse names (n + 8) "childstate" = none ∧
      Expr.parse names (n + 8) ("childstate + (" ++ rest) = none := by
  have absent : "childstate" ∉ names := fun h => (hn.2 _ h).2 (by simp [reserved])
  constructor <;>
    simp [Expr.parse, e0, e1, e2, e3, e4, atom, term, span, fnOf, List.idxOf_lt_length_iff, absent]

/-- The text of a state gas has one meaning too. -/
theorem StateGas.text_injective {names : List String} (hn : NamesOk names) {s t : StateGas}
    (hs : s.ownExpr.WellFormed names.length) (ht : t.ownExpr.WellFormed names.length)
    (h : s.text names = t.text names) : s = t := by
  have child : ∀ e, (StateGas.child e).text names = "childstate" ∧ e = .num 0 ∨
      (StateGas.child e).text names = "childstate + (" ++ (e.text names ++ " if childsucceeds)") := by
    intro e
    unfold StateGas.text
    split
    · contradiction
    · rename_i h; cases h; exact .inl ⟨rfl, rfl⟩
    · rename_i h; cases h; exact .inr (by rw [String.append_assoc])
  have own : ∀ {e f : Expr}, e.WellFormed names.length → e.text names ≠ (StateGas.child f).text names := by
    intro e f he text
    obtain ⟨N, hN⟩ := Expr.parse_text hn he
    have := hN (N + 8) (by omega)
    rcases child f with ⟨hf, -⟩ | hf
    · rw [text, hf, (parse_childstate hn N "").1] at this; cases this
    · rw [text, hf, (parse_childstate hn N _).2] at this; cases this
  cases s <;> cases t
  · exact congrArg _ (Expr.text_injective hn hs ht h)
  · exact absurd h (own hs)
  · exact absurd h.symm (own ht)
  · rename_i e f
    have short : ∀ s : String, "childstate" ≠ "childstate + (" ++ s := fun s h => by
      have := congrArg String.length h
      have a : "childstate".length = 10 := by decide +kernel
      have b : "childstate + (".length = 14 := by decide +kernel
      rw [String.length_append] at this
      omega
    rcases child e with ⟨he, rfl⟩ | he <;> rcases child f with ⟨hf, rfl⟩ | hf
    · rfl
    · rw [he, hf] at h; exact absurd h (short _)
    · rw [he, hf] at h; exact absurd h.symm (short _)
    · rw [he, hf] at h
      have h := congrArg String.toList h
      simp only [String.toList_append, List.append_cancel_left_eq, List.append_cancel_right_eq] at h
      exact congrArg _ (Expr.text_injective hn hs ht (String.toList_inj.mp h))

end EvmComputer.Gas
