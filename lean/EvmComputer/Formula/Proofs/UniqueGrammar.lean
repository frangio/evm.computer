import Mathlib.Tactic.Common
import Mathlib.Data.Nat.Basic

/-! The text of an untyped syntax tree determines the tree, because a parser gets it back.
Only proofs use this file: no theorem that an auditor reads mentions it. -/

namespace EvmComputer.Formula.Unique

inductive Op where
  | comma | or | and | eq | ne | lt | gt | le | slash | add | sub | mul
  | pow | bitAnd | shl | shr | rem | bitOr | bitXor

/-- Twice the index of the printer's level. A comma is between a branch and `or`. -/
def Op.level : Op → Nat
  | .comma => 5
  | .or => 6
  | .and => 8
  | .eq | .ne | .lt | .gt | .le | .slash => 10
  | .add | .sub => 12
  | .mul => 14
  | _ => 16

def Op.sym : Op → List Char
  | .comma => [',', ' ']
  | .or => [' ', 'o', 'r', ' ']
  | .and => [' ', 'a', 'n', 'd', ' ']
  | .eq => [' ', '=', ' ']
  | .ne => [' ', '≠', ' ']
  | .lt => [' ', '<', ' ']
  | .gt => [' ', '>', ' ']
  | .le => [' ', '≤', ' ']
  | .slash => [' ', '/', ' ']
  | .add => [' ', '+', ' ']
  | .sub => [' ', '−', ' ']
  | .mul => [' ', '×', ' ']
  | .pow => [' ', '*', '*', ' ']
  | .bitAnd => [' ', '&', ' ']
  | .shl => [' ', '<', '<', ' ']
  | .shr => [' ', '>', '>', ' ']
  | .rem => [' ', '%', ' ']
  | .bitOr => [' ', '|', ' ']
  | .bitXor => [' ', '^', ' ']

def Op.all : List Op :=
  [.comma, .or, .and, .eq, .ne, .lt, .gt, .le, .slash, .add, .sub, .mul,
    .pow, .bitAnd, .shl, .shr, .rem, .bitOr, .bitXor]

/-- `call [] x` is `x` in parentheses. -/
inductive Raw where
  | unit
  | word (w : List Char)
  | call (w : List Char) (x : Raw)
  | floor (x : Raw)
  | ceil (x : Raw)
  | flip (x : Raw)
  | not (x : Raw)
  | bin (o : Op) (a b : Raw)
  | addTo (minus : Bool) (w : List Char) (a : Raw)
  | bind (w : List Char) (a b : Raw)
  | seq (a b : Raw)
  | when (c a : Raw)
  | ite (c a b : Raw)

namespace Raw

def level : Raw → Nat
  | .bind .. | .seq .. => 0
  | .addTo .. => 2
  | .when .. | .ite .. => 4
  | .bin o _ _ => o.level
  | _ => 18

def line (d : Nat) : List Char := '\n' :: List.replicate (2 * d) ' '

def assign : Bool → List Char
  | false => [' ', '+', '=', ' ']
  | true => [' ', '−', '=', ' ']

def print : Nat → Raw → List Char
  | _, .unit => ['(', ')']
  | _, .word w => w
  | d, .call w x => w ++ '(' :: (print d x ++ [')'])
  | d, .floor x => '⌊' :: (print d x ++ ['⌋'])
  | d, .ceil x => '⌈' :: (print d x ++ ['⌉'])
  | d, .flip x => '~' :: print d x
  | d, .not x => 'n' :: 'o' :: 't' :: ' ' :: print d x
  | d, .bin o a b => print d a ++ (o.sym ++ print d b)
  | d, .addTo m w a => w ++ (assign m ++ print d a)
  | d, .bind w a b => 'l' :: 'e' :: 't' :: ' ' :: (w ++ ' ' :: '=' ::
      ((if a.level < 5 then line (d + 1) ++ print (d + 1) a else ' ' :: print d a) ++
        (line d ++ print d b)))
  | d, .seq a b => print d a ++ (line d ++ print d b)
  | d, .when c a => 'i' :: 'f' :: ' ' :: (print d c ++ ' ' :: 't' :: 'h' :: 'e' :: 'n' ::
      (line (d + 1) ++ print (d + 1) a))
  | d, .ite c a b => 'i' :: 'f' :: ' ' :: (print d c ++ ' ' :: 't' :: 'h' :: 'e' :: 'n' ::
      (line (d + 1) ++ (print (d + 1) a ++ (line d ++ 'e' :: 'l' :: 's' :: 'e' ::
        (if b.level = 4 then ' ' :: print d b else line (d + 1) ++ print (d + 1) b)))))

def IsWord (w : List Char) : Prop :=
  w ≠ [] ∧ (∀ c ∈ w, c.isAlphanum = true) ∧
    w ≠ ['l', 'e', 't'] ∧ w ≠ ['i', 'f'] ∧ w ≠ ['e', 'l', 's', 'e'] ∧ w ≠ ['n', 'o', 't']

def Ok : Raw → Prop
  | .unit => True
  | .word w => IsWord w
  | .call w x => (w = [] ∨ IsWord w) ∧ x.Ok
  | .floor x | .ceil x => 5 ≤ x.level ∧ x.Ok
  | .flip x | .not x => x.level = 18 ∧ x.Ok
  | .bin o a b => o.level ≤ a.level ∧ o.level < b.level ∧ a.Ok ∧ b.Ok
  | .addTo _ w a => IsWord w ∧ 5 ≤ a.level ∧ a.Ok
  | .bind w a b => IsWord w ∧ a.Ok ∧ b.Ok
  | .seq a b => 2 ≤ a.level ∧ a.Ok ∧ b.Ok
  | .when c a => 5 ≤ c.level ∧ c.Ok ∧ a.Ok
  | .ite c a b => 5 ≤ c.level ∧ c.Ok ∧ a.Ok ∧ b.Ok

/-! ### The parser -/

def strip : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | c :: p, c' :: s => if c = c' then strip p s else none

def op? (s : List Char) : Option (Op × List Char) :=
  Op.all.findSome? fun o => (strip o.sym s).map (o, ·)

abbrev first (s : List Char) : List Char := s.takeWhile Char.isAlphanum
abbrev after (s : List Char) : List Char := s.dropWhile Char.isAlphanum

abbrev Result := Option (Raw × List Char)

def next (s : Result) (f : Raw → List Char → Result) : Result := s.bind fun p => f p.1 p.2

def close (c : Char) (f : Raw → Raw) (x : Raw) (s : List Char) : Result :=
  (strip [c] s).map (f x, ·)

mutual

def atom : (fuel d : Nat) → List Char → Result
  | 0, _, _ => none
  | n + 1, d, s =>
    match s with
    | '(' :: ')' :: s => some (.unit, s)
    | '~' :: s => next (atom n d s) fun x s => some (.flip x, s)
    | '⌊' :: s => next (next (atom n d s) (loop n d 5)) (close '⌋' .floor)
    | '⌈' :: s => next (next (atom n d s) (loop n d 5)) (close '⌉' .ceil)
    | s =>
      if first s = ['n', 'o', 't'] then
        (strip [' '] (after s)).bind fun s => next (atom n d s) fun x s => some (.not x, s)
      else match strip ['('] (after s) with
        | some s' => next (block n d s') (close ')' (.call (first s)))
        | none => some (.word (first s), after s)

def loop : (fuel d level : Nat) → Raw → List Char → Result
  | 0, _, _, _, _ => none
  | n + 1, d, l, a, s =>
    match op? s with
    | none => some (a, s)
    | some (o, s') =>
      if l ≤ o.level then
        next (next (atom n d s') (loop n d (o.level + 1))) fun b s => loop n d l (.bin o a b) s
      else some (a, s)

def stmt : (fuel d : Nat) → List Char → Result
  | 0, _, _ => none
  | n + 1, d, s =>
    if first s = ['i', 'f'] then
      (strip [' '] (after s)).bind fun s => next (next (atom n d s) (loop n d 5)) fun c s =>
        (strip (' ' :: 't' :: 'h' :: 'e' :: 'n' :: line (d + 1)) s).bind fun s =>
          next (block n (d + 1) s) fun a s =>
            match strip (line d) s with
            | none => some (.when c a, s)
            | some s' =>
              if first s' = ['e', 'l', 's', 'e'] then
                match strip [' '] (after s') with
                | some s => next (stmt n d s) fun b s => some (.ite c a b, s)
                | none => (strip (line (d + 1)) (after s')).bind fun s =>
                  next (block n (d + 1) s) fun b s => some (.ite c a b, s)
              else some (.when c a, s)
    else match strip (assign false) (after s), strip (assign true) (after s) with
      | some s', _ => next (next (atom n d s') (loop n d 5)) fun a s'' => some (.addTo false (first s) a, s'')
      | _, some s' => next (next (atom n d s') (loop n d 5)) fun a s'' => some (.addTo true (first s) a, s'')
      | _, _ => next (atom n d s) (loop n d 5)

def block : (fuel d : Nat) → List Char → Result
  | 0, _, _ => none
  | n + 1, d, s =>
    if first s = ['l', 'e', 't'] then
      (strip [' '] (after s)).bind fun s => (strip [' ', '='] (after s)).bind fun s' =>
        next (match strip [' '] s' with
          | some s => next (atom n d s) (loop n d 5)
          | none => (strip (line (d + 1)) s').bind (block n (d + 1))) fun a s' =>
          (strip (line d) s').bind fun s' => next (block n d s') fun b s' => some (.bind (first s) a b, s')
    else next (stmt n d s) fun a s =>
      match strip (line d) s with
      | none => some (a, s)
      | some s => next (block n d s) fun b s => some (.seq a b, s)

end

def expr (n d l : Nat) (s : List Char) : Result := next (atom n d s) (loop n d l)

/-! ### What can come after a tree -/

@[simp] theorem strip_append (p s : List Char) : strip p (p ++ s) = some s := by
  induction p <;> simp_all [strip]

@[simp] theorem strip_line_line (s : List Char) : strip (line d) (line d ++ s) = some s :=
  strip_append _ _

@[simp] theorem strip_space_line : strip [' '] (line d ++ s) = none := by simp [strip, line]

theorem strip_line_lt (h : d' < d) (hs : s.head? ≠ some ' ') : strip (line d) (line d' ++ s) = none := by
  have key : ∀ (m k : Nat), m < k →
      strip (List.replicate k ' ') (List.replicate m ' ' ++ s) = none := by
    intro m
    induction m with
    | zero =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      cases s with
      | nil => simp [List.replicate_succ, strip]
      | cons c s => simp at hs; simp [List.replicate_succ, strip, Ne.symm hs]
    | succ m ih =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simpa [List.replicate_succ, strip] using ih k (by omega)
  simpa [line, strip] using key (2 * d') (2 * d) (by omega)

@[simp] theorem op?_sym (o : Op) (s : List Char) : op? (o.sym ++ s) = some (o, s) := by
  cases o <;> simp [op?, Op.all, Op.sym, strip]

/-- What can come after an expression of a level. -/
inductive Fol (l : Nat) : List Char → Prop where
  | op (o : Op) (h : o.level ≤ l) (s) : Fol l (o.sym ++ s)
  | nil : Fol l []
  | close (c : Char) (h : c = ')' ∨ c = '⌋' ∨ c = '⌉') (s) : Fol l (c :: s)
  | then (s) : Fol l (' ' :: 't' :: 'h' :: 'e' :: 'n' :: s)
  | line (d s) : Fol l (line d ++ s)

/-- What can come after a block. -/
inductive End (d : Nat) : List Char → Prop where
  | nil : End d []
  | close (s) : End d (')' :: s)
  | line (d' s) (h : d' < d) (hs : s.head? ≠ some ' ') : End d (line d' ++ s)

/-- What can come after a statement. -/
inductive Next (d : Nat) : List Char → Prop where
  | done (h : End d s) : Next d s
  | line (s) (hs : s.head? ≠ some ' ') (he : first s ≠ ['e', 'l', 's', 'e']) : Next d (line d ++ s)

theorem Fol.mono (h : Fol l s) (hl : l ≤ l') : Fol l' s := by
  cases h with
  | op o h s => exact .op o (Nat.le_trans h hl) s
  | nil => exact .nil
  | close c h s => exact .close c h s
  | «then» s => exact .then s
  | line d s => exact .line d s

theorem End.fol (h : End d s) : Fol l s := by
  cases h with
  | nil => exact .nil
  | close s => exact .close _ (.inl rfl) s
  | line d s => exact .line d s

theorem Next.fol (h : Next d s) : Fol l s := by
  cases h with
  | done h => exact h.fol
  | line s => exact .line d s

theorem Next.end (h : Next d s) : End (d + 1) s := by
  cases h with
  | done h =>
    cases h with
    | nil => exact .nil
    | close s => exact .close s
    | line d' s h hs => exact .line d' s (by omega) hs
  | line s hs => exact .line d s (by omega) hs

theorem End.strip (h : End d s) : Raw.strip (Raw.line d) s = none := by
  cases h with
  | nil => simp [Raw.line, Raw.strip]
  | close s => simp [Raw.line, Raw.strip]
  | line d' s h hs => exact strip_line_lt h hs

theorem Fol.op? (h : Fol l s) : Raw.op? s = none ∨ ∃ o s', Raw.op? s = some (o, s') ∧ o.level ≤ l := by
  cases h with
  | op o h s => exact .inr ⟨o, s, op?_sym o s, h⟩
  | nil => left; simp [Raw.op?, Op.all, Op.sym, Raw.strip]
  | close c h s => left; rcases h with rfl | rfl | rfl <;> simp [Raw.op?, Op.all, Op.sym, Raw.strip]
  | «then» s => left; simp [Raw.op?, Op.all, Op.sym, Raw.strip]
  | line d s => left; simp [Raw.op?, Op.all, Op.sym, Raw.strip, Raw.line]

theorem Fol.plain (h : Fol l s) : (∃ c t, s = c :: t ∧ c.isAlphanum = false ∧ c ≠ '(') ∨ s = [] := by
  cases h with
  | op o h s => left; cases o <;> exact ⟨_, _, rfl, by decide, by decide⟩
  | nil => right; rfl
  | close c h s => left; exact ⟨c, s, rfl, by rcases h with rfl | rfl | rfl <;> decide,
      by rcases h with rfl | rfl | rfl <;> decide⟩
  | «then» s => left; exact ⟨_, _, rfl, by decide, by decide⟩
  | line d s => left; exact ⟨_, _, rfl, by decide, by decide⟩

theorem Fol.first (h : Fol l s) : Raw.first s = [] := by
  rcases h.plain with ⟨c, t, rfl, hc, -⟩ | rfl <;> simp [*]

theorem Fol.after (h : Fol l s) : Raw.after s = s := by
  rcases h.plain with ⟨c, t, rfl, hc, -⟩ | rfl <;> simp [*]

theorem Fol.paren (h : Fol l s) : Raw.strip ['('] s = none := by
  rcases h.plain with ⟨c, t, rfl, -, hc⟩ | rfl <;> simp [Raw.strip, Ne.symm, *]

theorem Fol.assign (h : Fol l s) (m : Bool) : Raw.strip (Raw.assign m) s = none := by
  cases h with
  | op o h s => cases o <;> cases m <;> simp [Op.sym, Raw.assign, Raw.strip]
  | nil => cases m <;> simp [Raw.assign, Raw.strip]
  | close c h s => rcases h with rfl | rfl | rfl <;> cases m <;> simp [Raw.assign, Raw.strip]
  | «then» s => cases m <;> simp [Raw.assign, Raw.strip]
  | line d s => cases m <;> simp [Raw.assign, Raw.strip, Raw.line]

theorem first_word (h : ∀ c ∈ w, c.isAlphanum = true) (s) : first (w ++ s) = w ++ first s :=
  List.takeWhile_append_of_pos h

theorem after_word (h : ∀ c ∈ w, c.isAlphanum = true) (s) : after (w ++ s) = after s :=
  List.dropWhile_append_of_pos h

@[simp] theorem first_line : first (line d ++ s) = [] := by simp [line]
@[simp] theorem after_line : after (line d ++ s) = line d ++ s := by simp [line]
@[simp] theorem first_assign : first (assign m ++ s) = [] := by cases m <;> simp [assign]
@[simp] theorem after_assign : after (assign m ++ s) = assign m ++ s := by cases m <;> simp [assign]

theorem word_head (h : IsWord w) (s) : ∃ c t, w ++ s = c :: t ∧ c.isAlphanum = true := by
  obtain ⟨h0, h1, -⟩ := h
  cases w with
  | nil => exact absurd rfl h0
  | cons c w => exact ⟨c, w ++ s, rfl, h1 c (by simp)⟩

/-! ### How a tree starts -/

structure Start (s : List Char) : Prop where
  space : s.head? ≠ some ' '
  plus : s.head? ≠ some '+'
  minus : s.head? ≠ some '−'
  close : s.head? ≠ some ')'
  else_ : first s ≠ ['e', 'l', 's', 'e']

structure ExprStart (s : List Char) : Prop extends Start s where
  let_ : first s ≠ ['l', 'e', 't']
  if_ : first s ≠ ['i', 'f']
  assign : ∀ m, strip (Raw.assign m) (after s) = none

theorem start_of_alnum (h : c.isAlphanum = true) (he : first (c :: s) ≠ ['e', 'l', 's', 'e']) :
    Start (c :: s) := by
  refine ⟨?_, ?_, ?_, ?_, he⟩ <;> (rintro ⟨⟩; revert h; decide)

theorem exprStart (x : Raw) (hx : x.Ok) (hl : 5 ≤ x.level) (d : Nat) (h : Fol l r) :
    ExprStart (print d x ++ r) := by
  induction x generalizing l r with
  | unit => constructor <;> simp [print, strip, assign]; constructor <;> simp
  | word w =>
    obtain ⟨c, t, e, hc⟩ := word_head hx r
    have hf : first (w ++ r) = w := by rw [first_word hx.2.1, h.first, List.append_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [print]
      rw [e]; exact start_of_alnum hc (by rw [← e, hf]; exact hx.2.2.2.2.1)
    · simp only [print, hf]; exact hx.2.2.1
    · simp only [print, hf]; exact hx.2.2.2.1
    · intro m; simp only [print]; rw [after_word hx.2.1, h.after]; exact h.assign m
  | call w x =>
    rcases hx.1 with rfl | hw
    · constructor <;> simp [print, strip, Raw.assign]; constructor <;> simp
    · simp only [print, List.append_assoc, List.cons_append]
      generalize print d x ++ (')' :: ([] ++ r)) = u
      obtain ⟨c, t, e, hc⟩ := word_head hw ('(' :: u)
      have hf : first (w ++ '(' :: u) = w := by rw [first_word hw.2.1]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e]; exact start_of_alnum hc (by rw [← e, hf]; exact hw.2.2.2.2.1)
      · rw [hf]; exact hw.2.2.1
      · rw [hf]; exact hw.2.2.2.1
      · intro m; rw [after_word hw.2.1]; cases m <;> simp [Raw.assign, strip]
  | floor x => constructor <;> simp [print, strip, Raw.assign]; constructor <;> simp
  | ceil x => constructor <;> simp [print, strip, Raw.assign]; constructor <;> simp
  | flip x => constructor <;> simp [print, strip, Raw.assign]; constructor <;> simp
  | not x ih =>
    have := (ih hx.2 (by rw [hx.1]; omega) h).toStart
    refine ⟨⟨by simp [print], by simp [print], by simp [print], by simp [print], by simp [print]⟩,
      by simp [print], by simp [print], ?_⟩
    have h1 := this.plus
    have h2 := this.minus
    intro m
    revert h1 h2
    simp only [print, List.cons_append]
    cases print d x ++ r <;> cases m <;> simp +contextual [Raw.assign, strip, eq_comm]
  | bin o a b iha =>
    simp only [print, List.append_assoc]
    exact iha hx.2.2.1 (le_trans hl hx.1) (Fol.op o le_rfl _)
  | addTo | bind | seq | when | ite => simp [level] at hl

theorem start (x : Raw) (hx : x.Ok) (d : Nat) (h : Fol 18 r) : Start (print d x ++ r) := by
  induction x generalizing r with
  | addTo m w a =>
    simp only [print, List.append_assoc]
    obtain ⟨c, t, e, hc⟩ := word_head hx.1 (assign m ++ (print d a ++ r))
    rw [e]
    refine start_of_alnum hc ?_
    rw [← e, first_word hx.1.2.1]
    simpa using hx.1.2.2.2.2.1
  | bind | when | ite => constructor <;> simp [print]
  | seq a b iha =>
    simp only [print, List.append_assoc]
    exact iha hx.2.1 (.line _ _)
  | bin o a b => exact (exprStart _ hx (by cases o <;> simp [level, Op.level]) d h).toStart
  | _ => exact (exprStart _ hx (by simp [level]) d h).toStart

theorem start_ne_let (x : Raw) (hx : x.Ok) (h2 : 2 ≤ x.level) (d : Nat) (h : Fol 18 r) :
    first (print d x ++ r) ≠ ['l', 'e', 't'] := by
  cases x with
  | addTo m w a =>
    simp only [print, List.append_assoc]
    rw [first_word hx.1.2.1]
    simpa using hx.1.2.2.1
  | bind | seq => simp [level] at h2
  | when | ite => simp [print]
  | bin o a b => exact (exprStart _ hx (by cases o <;> simp [level, Op.level]) d h).let_
  | _ => exact (exprStart _ hx (by simp [level]) d h).let_

/-! ### The parser gets every tree back -/

def Ev (f : Nat → Result) (r : Raw × List Char) : Prop := ∃ N, ∀ n ≥ N, f n = some r

structure Good (x : Raw) : Prop where
  atom : x.level = 18 → ∀ d r, Fol 18 r → Ev (Raw.atom · d (print d x ++ r)) (x, r)
  expr : 5 ≤ x.level → ∀ d l r res, l ≤ x.level → Fol x.level r →
    Ev (Raw.loop · d l x r) res → Ev (Raw.expr · d l (print d x ++ r)) res
  stmt : 2 ≤ x.level → ∀ d r, Next d r → Ev (Raw.stmt · d (print d x ++ r)) (x, r)
  block : ∀ d r, End d r → Ev (Raw.block · d (print d x ++ r)) (x, r)

theorem loop_stop (h : Fol l' r) (hl : l' < l) : Ev (loop · d l x r) (x, r) := by
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases h.op? with e | ⟨o, s, e, ho⟩
  · simp [loop, e]
  · simp [loop, e, show ¬ l ≤ o.level by omega]

/-- An expression where nothing continues it. -/
theorem Good.whole (h : Good x) (hx : l ≤ x.level) (h5 : 5 ≤ x.level) (hr : Fol l' r) (hl : l' < l) :
    Ev (fun n => next (Raw.atom n d (print d x ++ r)) (loop n d l)) (x, r) :=
  h.expr h5 d l r _ hx (hr.mono (by omega)) (loop_stop hr hl)

theorem good_of_stmt (hx : x.Ok) (h2 : 2 ≤ x.level)
    (ha : x.level = 18 → ∀ d r, Fol 18 r → Ev (Raw.atom · d (print d x ++ r)) (x, r))
    (he : 5 ≤ x.level → ∀ d l r res, l ≤ x.level → Fol x.level r →
      Ev (Raw.loop · d l x r) res → Ev (Raw.expr · d l (print d x ++ r)) res)
    (hs : ∀ d r, Next d r → Ev (Raw.stmt · d (print d x ++ r)) (x, r)) : Good x := by
  refine ⟨ha, he, fun _ => hs, fun d r hr => ?_⟩
  obtain ⟨N, h⟩ := hs d r (.done hr)
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [block, start_ne_let x hx h2 d hr.fol, h n (by omega), next, hr.strip]

theorem good_of_expr (hx : x.Ok) (h5 : 5 ≤ x.level)
    (ha : x.level = 18 → ∀ d r, Fol 18 r → Ev (Raw.atom · d (print d x ++ r)) (x, r))
    (he : ∀ d l r res, l ≤ x.level → Fol x.level r →
      Ev (Raw.loop · d l x r) res → Ev (Raw.expr · d l (print d x ++ r)) res) : Good x := by
  refine good_of_stmt hx (by omega) ha (fun _ => he) ?_
  intro d r hr
  have hs := exprStart x hx h5 d (hr.fol (l := 0))
  obtain ⟨N, h⟩ := he d 5 r _ h5 hr.fol (loop_stop (hr.fol (l := 0)) (by omega))
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := h n (by omega)
  simp only [expr] at this
  simp [stmt, hs.if_, hs.assign, this]

theorem good_of_atom (hx : x.Ok) (h18 : x.level = 18)
    (ha : ∀ d r, Fol 18 r → Ev (Raw.atom · d (print d x ++ r)) (x, r)) : Good x := by
  refine good_of_expr hx (by omega) (fun _ => ha) ?_
  rintro d l r res hl hr ⟨N, h⟩
  obtain ⟨M, h'⟩ := ha d r (h18 ▸ hr)
  exact ⟨N + M, fun n hn => by simp [expr, h' n (by omega), next, h n (by omega)]⟩

theorem atom_word (hs : ∃ c t, s = c :: t ∧ (c.isAlphanum = true ∨ c = '(' ∧ t.head? ≠ some ')')) (n d : Nat) :
    atom (n + 1) d s = if first s = ['n', 'o', 't'] then
        (strip [' '] (after s)).bind fun s => next (atom n d s) fun x s => some (.not x, s)
      else match strip ['('] (after s) with
        | some s' => next (block n d s') (close ')' (.call (first s)))
        | none => some (.word (first s), after s) := by
  obtain ⟨c, t, rfl, hc⟩ := hs
  rw [atom.eq_def]
  split
  · contradiction
  · rename_i e; cases e
    split
    all_goals first | rfl | (rename_i e; cases e; simp at hc)

theorem alnum_or (h : ∃ c t, s = c :: t ∧ c.isAlphanum = true) :
    ∃ c t, s = c :: t ∧ (c.isAlphanum = true ∨ c = '(' ∧ t.head? ≠ some ')') := by
  obtain ⟨c, t, e, h⟩ := h
  exact ⟨c, t, e, .inl h⟩

theorem good (x : Raw) (hx : x.Ok) : Good x := by
  induction x with
  | unit =>
    refine good_of_atom hx rfl fun d r _ => ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [atom, print]
  | word w =>
    refine good_of_atom hx rfl fun d r hr => ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [print]
    rw [atom_word (alnum_or (word_head hx r)), first_word hx.2.1, after_word hx.2.1, hr.first, hr.after, hr.paren]
    simp [hx.2.2.2.2.2]
  | call w x ih =>
    refine good_of_atom hx rfl fun d r hr => ?_
    obtain ⟨N, h⟩ := (ih hx.2).block d (')' :: r) (.close _)
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := h n (by omega)
    simp only [print, List.append_assoc, List.cons_append, List.nil_append]
    rcases hx.1 with rfl | hw
    · have hs := start x hx.2 d (.close ')' (.inl rfl) r)
      rw [List.nil_append, atom_word ⟨_, _, rfl, .inr ⟨rfl, hs.close⟩⟩]
      simp [strip, h, next, close]
    · rw [atom_word (alnum_or (word_head hw _)), first_word hw.2.1, after_word hw.2.1]
      simp [hw.2.2.2.2.2, strip, h, next, close]
  | floor x ih =>
    refine good_of_atom hx rfl fun d r hr => ?_
    obtain ⟨N, h⟩ := (ih hx.2).whole (d := d) hx.1 hx.1 (.close (l := 0) '⌋' (by simp) r) (by omega)
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [print, List.append_assoc, List.cons_append, List.nil_append, atom]
    simp [h n (by omega)]
    simp [next, close, strip]
  | ceil x ih =>
    refine good_of_atom hx rfl fun d r hr => ?_
    obtain ⟨N, h⟩ := (ih hx.2).whole (d := d) hx.1 hx.1 (.close (l := 0) '⌉' (by simp) r) (by omega)
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [print, List.append_assoc, List.cons_append, List.nil_append, atom]
    simp [h n (by omega)]
    simp [next, close, strip]
  | flip x ih =>
    refine good_of_atom hx rfl fun d r hr => ?_
    obtain ⟨N, h⟩ := (ih hx.2).atom hx.1 d r hr
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [atom, print, h n (by omega), next]
  | not x ih =>
    refine good_of_atom hx rfl fun d r hr => ?_
    obtain ⟨N, h⟩ := (ih hx.2).atom hx.1 d r hr
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [print, List.cons_append]
    rw [atom_word ⟨_, _, rfl, .inl (by decide)⟩]
    simp [strip, h n (by omega), next]
  | bin o a b iha ihb =>
    obtain ⟨hla, hlb, hoa, hob⟩ := hx
    have h5 : 5 ≤ o.level := by cases o <;> simp [Op.level]
    refine good_of_expr ⟨hla, hlb, hoa, hob⟩ h5 (fun h => ?_) ?_
    · cases o <;> simp [level, Op.level] at h
    · rintro d l r res hl hr ⟨N, h⟩
      simp only [print, List.append_assoc]
      refine (iha hoa).expr (by omega) d l _ _ (le_trans hl hla) (.op o hla _) ?_
      obtain ⟨M, h'⟩ := (ihb hob).whole (l := o.level + 1) (d := d) hlb (by omega) hr (Nat.lt_succ_self _)
      refine ⟨N + M + 1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hl : l ≤ o.level := hl
      simp only [loop, op?_sym, hl, ite_true, h' n (by omega)]
      simpa [next] using h n (by omega)
  | addTo m w a ih =>
    obtain ⟨hw, ha5, ha⟩ := hx
    refine good_of_stmt ⟨hw, ha5, ha⟩ (by simp [level]) (by simp [level]) (by simp [level]) ?_
    · intro d r hr
      obtain ⟨N, h⟩ := (ih ha).whole (d := d) ha5 ha5 (hr.fol (l := 0)) (by omega)
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := h n (by omega)
      simp only [print, List.append_assoc, stmt]
      rw [first_word hw.2.1, after_word hw.2.1]
      have : strip (assign false) (assign true ++ (print d a ++ r)) = none := by simp [assign, strip]
      cases m <;> simp [hw.2.2.2.1, this, h] <;> simp [next]
  | bind w a b iha ihb =>
    obtain ⟨hw, ha, hb⟩ := hx
    refine ⟨by simp [level], by simp [level], by simp [level], fun d r hr => ?_⟩
    obtain ⟨M, h'⟩ := (ihb hb).block d r hr
    have hs := start b hb d (hr.fol)
    have key : ∃ N, ∀ n ≥ N, (match strip [' '] ((if a.level < 5 then line (d + 1) ++ print (d + 1) a
          else ' ' :: print d a) ++ (line d ++ (print d b ++ r))) with
          | some s => next (atom n d s) (loop n d 5)
          | none => (strip (line (d + 1)) ((if a.level < 5 then line (d + 1) ++ print (d + 1) a
          else ' ' :: print d a) ++ (line d ++ (print d b ++ r)))).bind (block n (d + 1))) =
          some (a, line d ++ (print d b ++ r)) := by
      split_ifs with h5
      · simpa [Ev] using (iha ha).block (d + 1) _ (.line d (print d b ++ r) (by omega) hs.space)
      · simpa [Ev, strip] using (iha ha).whole (d := d) (l := 5) (l' := 0) (by omega) (by omega)
          (.line d (print d b ++ r)) (by omega)
    obtain ⟨N, h⟩ := key
    refine ⟨N + M + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := h n (by omega)
    simp only [print, List.append_assoc, List.cons_append, block]
    generalize (if a.level < 5 then line (d + 1) ++ print (d + 1) a else ' ' :: print d a) ++
      (line d ++ (print d b ++ r)) = u at *
    have h1 : first (w ++ ' ' :: '=' :: u) = w := by rw [first_word hw.2.1]; simp
    have h2 : after (w ++ ' ' :: '=' :: u) = ' ' :: '=' :: u := by rw [after_word hw.2.1]; simp
    simp [strip, h1, h2, h]
    simp [next, h' n (by omega)]
  | seq a b iha ihb =>
    obtain ⟨h2, ha, hb⟩ := hx
    refine ⟨by simp [level], by simp [level], by simp [level], fun d r hr => ?_⟩
    obtain ⟨M, h'⟩ := (ihb hb).block d r hr
    have hs := start b hb d (hr.fol)
    obtain ⟨N, h⟩ := (iha ha).stmt h2 d _ (.line _ hs.space hs.else_)
    refine ⟨N + M + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlet := start_ne_let a ha h2 d (.line d (print d b ++ r))
    simp [print, block, hlet, h n (by omega), next, h' n (by omega)]
  | when c a ihc iha =>
    obtain ⟨h5, hc, ha⟩ := hx
    refine good_of_stmt ⟨h5, hc, ha⟩ (by simp [level]) (by simp [level]) (by simp [level]) ?_
    · intro d r hr
      obtain ⟨N, h⟩ := (ihc hc).whole (d := d) h5 h5
        (.then (l := 0) (line (d + 1) ++ (print (d + 1) a ++ r))) (by omega)
      obtain ⟨M, h'⟩ := (iha ha).block (d + 1) r hr.end
      refine ⟨N + M + 1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := h n (by omega)
      have h' := h' n (by omega)
      simp [print, stmt, strip, h]
      simp only [next, Option.bind_some, strip, strip_line_line, ite_true, h']
      cases hr with
      | done hr => simp [hr.strip]
      | line s hs he => simp [he]
  | ite c a b ihc iha ihb =>
    obtain ⟨h5, hc, ha, hb⟩ := hx
    refine good_of_stmt ⟨h5, hc, ha, hb⟩ (by simp [level]) (by simp [level]) (by simp [level]) ?_
    · intro d r hr
      obtain ⟨u, hu⟩ : ∃ u, u = (if b.level = 4 then ' ' :: print d b
        else line (d + 1) ++ print (d + 1) b) ++ r := ⟨_, rfl⟩
      obtain ⟨N, h⟩ := (ihc hc).whole (d := d) h5 h5
        (.then (l := 0) (line (d + 1) ++ (print (d + 1) a ++ (line d ++ 'e' :: 'l' :: 's' :: 'e' :: u)))) (by omega)
      obtain ⟨M, h'⟩ := (iha ha).block (d + 1) _
        (.line d ('e' :: 'l' :: 's' :: 'e' :: u) (by omega) (by simp))
      have hu1 : first u = [] := by rw [hu]; split_ifs <;> simp
      have hu2 : after u = u := by rw [hu]; split_ifs <;> simp
      have key : ∃ K, ∀ n ≥ K, (match strip [' '] u with
          | some s => next (stmt n d s) fun b s => some (Raw.ite c a b, s)
          | none => (strip (line (d + 1)) u).bind fun s =>
            next (block n (d + 1) s) fun b s => some (Raw.ite c a b, s)) = some (.ite c a b, r) := by
        rw [hu]
        split_ifs with h4
        · obtain ⟨K, hk⟩ := (ihb hb).stmt (by omega) d r hr
          exact ⟨K, fun n hn => by simp [strip, hk n hn, next]⟩
        · obtain ⟨K, hk⟩ := (ihb hb).block (d + 1) r hr.end
          exact ⟨K, fun n hn => by simp [hk n hn, next]⟩
      obtain ⟨K, hk⟩ := key
      refine ⟨N + M + K + 1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := h n (by omega)
      have h' := h' n (by omega)
      have hk := hk n (by omega)
      simp only [print, List.append_assoc, List.cons_append, ← hu]
      simp [stmt, strip, h]
      simp only [next, Option.bind_some, strip, strip_line_line, ite_true, h']
      simpa [hu1, hu2, next] using hk

/-! ### Depth -/

def indent (s : List Char) : List Char := s.flatMap fun c => if c = '\n' then ['\n', ' ', ' '] else [c]

theorem indent_append (s t : List Char) : indent (s ++ t) = indent s ++ indent t := List.flatMap_append

theorem indent_cons (h : c ≠ '\n') (s : List Char) : indent (c :: s) = c :: indent s := by simp [indent, h]

theorem indent_word (h : ∀ c ∈ w, c.isAlphanum = true) : indent w = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [indent_cons (by rintro rfl; exact absurd (h '\n' (by simp)) (by decide)),
      ih fun c hc => h c (by simp [hc])]

theorem indent_line : indent (line d) = line (d + 1) := by
  have : ∀ k, indent (List.replicate k ' ') = List.replicate k ' ' := by
    intro k; induction k <;> simp_all [indent, List.replicate_succ]
  have h2 : line d = '\n' :: List.replicate (2 * d) ' ' := rfl
  rw [h2, show '\n' :: List.replicate (2 * d) ' ' = ['\n'] ++ List.replicate (2 * d) ' ' from rfl, indent_append, this]
  simp [indent, line, show 2 * (d + 1) = 2 * d + 2 by omega, List.replicate_succ]

theorem print_succ (x : Raw) (hx : x.Ok) (d : Nat) : print (d + 1) x = indent (print d x) := by
  have hn : indent [] = [] := rfl
  induction x generalizing d with
  | unit => rfl
  | word w => exact (indent_word hx.2.1).symm
  | call w x ih =>
    have : indent w = w := by
      rcases hx.1 with rfl | hw
      · rfl
      · exact indent_word hw.2.1
    simp [print, indent_append, indent_cons, this, ih hx.2, hn]
  | floor x ih | ceil x ih | flip x ih | not x ih => simp [print, indent_append, indent_cons, ih hx.2, hn]
  | bin o a b iha ihb =>
    have : indent o.sym = o.sym := by cases o <;> simp [indent, Op.sym]
    simp [print, indent_append, this, iha hx.2.2.1, ihb hx.2.2.2]
  | addTo m w a ih =>
    have : indent (assign m) = assign m := by cases m <;> simp [indent, assign]
    simp [print, indent_append, this, indent_word hx.1.2.1, ih hx.2.2]
  | bind w a b iha ihb =>
    simp only [print]
    split_ifs <;> simp [indent_append, indent_cons, indent_word hx.1.2.1, indent_line, iha hx.2.1, ihb hx.2.2]
  | seq a b iha ihb => simp [print, indent_append, indent_line, iha hx.2.1, ihb hx.2.2]
  | when c a ihc iha => simp [print, indent_append, indent_cons, indent_line, ihc hx.2.1, iha hx.2.2]
  | ite c a b ihc iha ihb =>
    simp only [print]
    split_ifs <;> simp [indent_append, indent_cons, indent_line, ihc hx.2.1, iha hx.2.2.1, ihb hx.2.2.2]

theorem print_injective (hx : x.Ok) (hy : y.Ok) (h : print 0 x = print 0 y) : x = y := by
  obtain ⟨N, hN⟩ := (good x hx).block 0 [] .nil
  obtain ⟨M, hM⟩ := (good y hy).block 0 [] .nil
  have h1 := hN (N + M) (by omega)
  have h2 := hM (N + M) (by omega)
  simp only [h] at h1
  simpa using h1.symm.trans h2

end Raw

end EvmComputer.Formula.Unique
