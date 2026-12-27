import EvmComputer.Formula.Quote
import EvmComputer.Formula.Proofs.Agreement
import EvmComputer.Gas.Steps
import EthLib.Execution.Proofs.Evm.Instructions.Arithmetic
import EthLib.Execution.Proofs.Evm.Instructions.Bitwise
import EthLib.Execution.Proofs.Evm.Instructions.Comparison
import EthLib.Base.Proofs.U256
import Mathlib.Tactic.Ring

namespace EvmComputer.Formula

open EthLib.Base (Fork U256 bind_ok_iff)
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Steps -/

/-- What a run of an instruction that replaces the words `xs` by `y` does. -/
def Replaces (evm after : Evm fork Meter) (xs : List U256) (y : U256) : Prop :=
  ∃ rest, evm.stack.val = xs ++ rest ∧ after.stack.val = y :: rest ∧
    after = { evm with stack := after.stack, gas := after.gas, pc := evm.pc + 1 }

omit [GasMeter Meter] in
private theorem popWord_eq {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : after = { evm with stack := after.stack } := by
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

private theorem chargeGas_eq {evm after : Evm fork Meter} {n : Nat}
    (h : chargeGas evm n = .ok after) : after = { evm with gas := after.gas } := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

omit [GasMeter Meter] in
private theorem pushWord_eq {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) :
    after.stack.val = x :: evm.stack.val ∧ after = { evm with stack := after.stack } := by
  obtain ⟨s, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨Stack.push_eq_ok_iff.mp h1 |>.2, rfl⟩

/-- The end of each instruction: pay, push a word, and go on. -/
private theorem finish {evm e after : Evm fork Meter} {n : Nat} {xs : List U256} {y : U256}
    (hs : evm.stack.val = xs ++ e.stack.val) (he : e = { evm with stack := e.stack })
    (h : (do let e ← chargeGas e n; let e ← pushWord e y; return advance e) = .ok after) :
    Replaces evm after xs y := by
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨hs2, h2⟩ := pushWord_eq h2
  have h1 := chargeGas_eq h1
  refine ⟨e.stack.val, hs, ?_, ?_⟩
  · rw [show (advance e2).stack = e2.stack from rfl, hs2, h1]
  · rw [h2, h1, he]; rfl

theorem unaryOp_replaces {cost : Nat} {f : U256 → U256} {evm after : Evm fork Meter}
    (h : unaryOp cost f evm = .ok after) : ∃ x, Replaces evm after [x] (f x) := by
  obtain ⟨⟨x, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  exact ⟨x, finish (Gas.popWord_stack h1) (popWord_eq h1) h⟩

theorem binaryOp_replaces {cost : Nat} {f : U256 → U256 → U256} {evm after : Evm fork Meter}
    (h : binaryOp cost f evm = .ok after) : ∃ x y, Replaces evm after [x, y] (f x y) := by
  obtain ⟨⟨x, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  refine ⟨x, y, finish (by rw [Gas.popWord_stack h1, Gas.popWord_stack h2]; rfl) ?_ h⟩
  rw [popWord_eq h2, popWord_eq h1]

theorem ternaryOp_replaces {cost : Nat} {f : U256 → U256 → U256 → U256}
    {evm after : Evm fork Meter} (h : ternaryOp cost f evm = .ok after) :
    ∃ x y z, Replaces evm after [x, y, z] (f x y z) := by
  obtain ⟨⟨x, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨z, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  refine ⟨x, y, z, finish (by rw [Gas.popWord_stack h1, Gas.popWord_stack h2, Gas.popWord_stack h3]; rfl) ?_ h⟩
  rw [popWord_eq h3, popWord_eq h2, popWord_eq h1]

/-- EXP, whose price depends on its exponent, replaces its operands by the power. -/
theorem expStep_replaces {evm after : Evm fork Meter} (h : expStep fork evm = .ok after) :
    ∃ x y, Replaces evm after [x, y] (EthLib.Execution.Evm.exp x y) := by
  obtain ⟨⟨x, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  refine ⟨x, y, finish (by rw [Gas.popWord_stack h1, Gas.popWord_stack h2]; rfl) ?_ h⟩
  rw [popWord_eq h2, popWord_eq h1]

/-! ## Values -/

private theorem natCast_eq_zero {y : U256} : (y.toNat : Int) = 0 ↔ y = 0 := by
  simp [← BitVec.toNat_inj]

private theorem signed_toNat (x : U256) : (x.toNat : Int).bmod (2 ^ 256) = x.toInt :=
  (BitVec.toInt_eq_toNat_bmod x).symm

private theorem ofInt_natCast_eq {v : Nat} {w : U256} (h : w.toNat = v % 2 ^ 256) :
    BitVec.ofInt 256 (v : Int) = w := by
  rw [BitVec.ofInt_natCast]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, h])

private theorem log_two_mul_add_one (n : Nat) : Nat.log 2 (2 * n + 1) = bitLength n := by
  unfold bitLength
  split
  · simp [*]
  · rw [Nat.log_of_one_lt_of_le (by decide) (by omega), Nat.log2_eq_log_two]
    congr 2; omega

private theorem bmod_mul (y : Int) {h K : Nat} (hh : 0 < h) (hK : 0 < K) :
    (y * K).bmod (2 * h * K) = y.bmod (2 * h) * K := by
  have hy := Int.bmod_eq_self_sub_bdiv_mul y (2 * h)
  have lo := Int.le_bmod (x := y) (m := 2 * h) (by omega)
  have hi := Int.bmod_lt (x := y) (m := 2 * h) (by omega)
  generalize y.bmod (2 * h) = r at *
  generalize y.bdiv (2 * h) = q at *
  have : y * K = r * K + q * ((2 * h * K : Nat) : Int) := by
    rw [hy]; push_cast; ring
  have hK' : (0 : Int) < K := by exact_mod_cast hK
  have e : ((2 * h * K : Nat) : Int) = 2 * ((h : Int) * K) := by push_cast; ring
  have l : -(h : Int) * K ≤ r * K := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have u : r * K < (h : Int) * K := Int.mul_lt_mul_of_pos_right (by omega) hK'
  rw [this, Int.add_mul_bmod_self_right]
  have n : -(h : Int) * K = -((h : Int) * K) := by ring
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bmod_shift (y : Int) {w k : Nat} (hw : 0 < w) :
    (y * 2 ^ k).bmod (2 ^ (w + k)) / 2 ^ k = y.bmod (2 ^ w) := by
  have h := bmod_mul y (h := 2 ^ (w - 1)) (K := 2 ^ k) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rw [show 2 * 2 ^ (w - 1) = 2 ^ w by rw [← Nat.pow_succ']; congr 1; omega, ← Nat.pow_add] at h
  push_cast at h
  rw [h, Int.mul_ediv_cancel _ (Int.ne_of_gt (Int.pow_pos (by decide)))]


/-- The text of `op` parses to a formula whose word is `f` of the words on the stack. -/
def Gives (op : Op) (f : (Nat → U256) → U256) : Prop :=
  ∃ output, outputOf op = some output ∧
    ∀ {Meter} [GasMeter Meter] {fork} (evm : Evm fork Meter) (child : Child) (xs : Nat → U256),
      output.word (namesOf evm child) (.ofOperands fun i => ((xs i).toNat : Int)) = f xs

section Shorts

variable (evm : Evm fork Meter) (child : Child) (env : Env Γ) (a b : Expr Name Empty Γ .num)

theorem read_signed : (Expr.read (.short .signed) ![a]).value (namesOf evm child) env =
    (a.value (namesOf evm child) env : Int).bmod (2 ^ 256) := Expr.value_signed ..

theorem read_signed_word {x : U256} (h : (a.value (namesOf evm child) env : Int) = x.toNat) :
    (Expr.read (.short .signed) ![a]).value (namesOf evm child) env = x.toInt := by
  rw [read_signed, h, signed_toNat]

theorem namesOf_signed (a : Fin 1 → Int) :
    namesOf evm child (.short .signed) a = (a 0).bmod (2 ^ 256) := Expr.value_signed ..

theorem namesOf_signed_word (x : U256) :
    namesOf evm child (.short .signed) ![(x.toNat : Int)] = x.toInt :=
  (namesOf_signed evm child _).trans (signed_toNat x)

theorem namesOf_rem (a b : Int) :
    namesOf evm child (.short .rem) ![a, b] = a.tmod b := Expr.value_rem ..

theorem namesOf_bitOr (a b : Int) :
    namesOf evm child (.short .bitOr) ![a, b] = a.lor b := Expr.value_bitOr ..

theorem namesOf_bitXor (a b : Int) :
    namesOf evm child (.short .bitXor) ![a, b] = a.xor b := Expr.value_bitXor ..

theorem read_truncDiv : (Expr.read (.short .truncDiv) ![a, b]).value (namesOf evm child) env =
    Int.tdiv (a.value (namesOf evm child) env) (b.value (namesOf evm child) env) :=
  Expr.value_truncDiv ..

theorem read_rem : (Expr.read (.short .rem) ![a, b]).value (namesOf evm child) env =
    Int.tmod (a.value (namesOf evm child) env) (b.value (namesOf evm child) env) :=
  Expr.value_rem ..

theorem guarded_eq {env : Env [.num, .num]} {y : U256} (e : Expr Name Empty [.num, .num] .num)
    (hy : ((Var.there .here).value env : Int) = y.toNat) :
    (Expr.ite (.binary .eq (.var (.there .here)) (.num 0)) (.num 0) e).value
      (namesOf evm child) env = if y = 0 then (0 : Int) else e.value (namesOf evm child) env := by
  have : (Expr.binary (Ref := Empty) .eq (.var (.there .here)) (.num 0)).value
      (namesOf evm child) env = decide (((Var.there .here).value env : Int) = 0) := rfl
  rw [Expr.value_ite, this, hy]
  simp only [decide_eq_true_eq, natCast_eq_zero]
  rfl

end Shorts

private theorem word_ite (p : Prop) [Decidable p] (a b : Int) :
    word (if p then a else b) = if p then word a else word b := by split <;> rfl

theorem fdiv_two_pow (a : Int) (n : Nat) : a.fdiv (2 ^ n) = a / 2 ^ n :=
  Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt (Int.pow_pos (by decide)))

/-- Proves `Gives op f` up to an equality between words. -/
macro "gives" op:term:max n:num xs:ident : tactic => `(tactic| (
  refine ⟨_, found% (outputOf $op), fun evm child $xs => ?_⟩
  change Output.word (n := $n) _ (.ofOperands (n := $n) _) _ = _
  simp only [Output.word, Expr.value, Var.value, args₁, args₂, Env.ofOperands, Fin.val_zero,
    Fin.val_succ, Nat.zero_add, Nat.reduceAdd, namesOf_signed_word, namesOf_rem, namesOf_bitOr,
    namesOf_bitXor]
  try simp only [Binary.apply, cast_ofNat, decide_eq_true_eq, word_ite, natCast_eq_zero, fdiv_two_pow]))

theorem add_gives : Gives .add fun xs => add (xs 0) (xs 1) := by
  gives .add 2 xs
  rw [word, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  simp [add]

theorem sub_gives : Gives .sub fun xs => sub (xs 0) (xs 1) := by
  gives .sub 2 xs
  apply BitVec.eq_of_toNat_eq
  rw [toNat_sub, word, BitVec.toNat_ofInt]
  have := (xs 1).isLt
  omega

theorem mul_gives : Gives .mul fun xs => mul (xs 0) (xs 1) := by
  gives .mul 2 xs
  rw [word, BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  simp [mul]

theorem div_gives : Gives .div fun xs => div (xs 0) (xs 1) := by
  gives .div 2 xs
  rw [div_eq]
  split
  · simp_all [word]
  · rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]
    exact ofInt_natCast_eq (by rw [BitVec.toNat_udiv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (xs 0).isLt)])

theorem sdiv_gives : Gives .sdiv fun xs => sdiv (xs 0) (xs 1) := by
  refine ⟨_, found% (outputOf .sdiv), fun evm child xs => ?_⟩
  change Output.word (n := 2) _ (.ofOperands (n := 2) _) _ = _
  rw [Output.word, guarded_eq (y := xs 1) _ _ _ rfl, read_truncDiv,
    read_signed_word (x := xs 0) _ _ _ _ rfl, read_signed_word (x := xs 1) _ _ _ _ rfl]
  dsimp only
  rw [sdiv_eq]
  split
  · rename_i h; rw [h]; exact BitVec.sdiv_zero.symm
  · exact BitVec.eq_of_toInt_eq (by rw [word, BitVec.toInt_ofInt, BitVec.toInt_sdiv])

theorem mod_gives : Gives .mod fun xs => mod (xs 0) (xs 1) := by
  gives .mod 2 xs
  rw [mod_eq]
  split
  · simp_all [word]
  · rw [← Int.ofNat_tmod]
    exact ofInt_natCast_eq (by rw [BitVec.toNat_umod,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (xs 0).isLt)])

theorem smod_gives : Gives .smod fun xs => smod (xs 0) (xs 1) := by
  refine ⟨_, found% (outputOf .smod), fun evm child xs => ?_⟩
  change Output.word (n := 2) _ (.ofOperands (n := 2) _) _ = _
  rw [Output.word, guarded_eq (y := xs 1) _ _ _ rfl, read_rem,
    read_signed_word (x := xs 0) _ _ _ _ rfl, read_signed_word (x := xs 1) _ _ _ _ rfl]
  dsimp only
  rw [smod_eq]
  split
  · rfl
  · rw [← BitVec.toInt_srem, word, BitVec.ofInt_toInt]

theorem addmod_gives : Gives .addmod fun xs => addmod (xs 0) (xs 1) (xs 2) := by
  gives .addmod 3 xs
  split
  · rename_i h; simp [h, word, addmod]
  · rename_i h
    rw [← Int.natCast_add, ← Int.ofNat_tmod]
    refine ofInt_natCast_eq ?_
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
      h (BitVec.eq_of_toNat_eq h0))) (xs 2).isLt), toNat_addmod, ite_eq_right h]

theorem mulmod_gives : Gives .mulmod fun xs => mulmod (xs 0) (xs 1) (xs 2) := by
  gives .mulmod 3 xs
  split
  · rename_i h; simp [h, word, mulmod]
  · rename_i h
    rw [← Int.natCast_mul, ← Int.ofNat_tmod]
    refine ofInt_natCast_eq ?_
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
      h (BitVec.eq_of_toNat_eq h0))) (xs 2).isLt), toNat_mulmod, ite_eq_right h]

theorem exp_gives : Gives .exp fun xs => EthLib.Execution.Evm.exp (xs 0) (xs 1) := by
  gives .exp 2 xs
  rw [Int.toNat_natCast, ← Int.natCast_pow]
  exact ofInt_natCast_eq (toNat_exp _ _)

theorem lt_gives : Gives .lt fun xs => lessThan (xs 0) (xs 1) := by
  gives .lt 2 xs
  simp [lessThan]

theorem gt_gives : Gives .gt fun xs => greaterThan (xs 0) (xs 1) := by
  gives .gt 2 xs
  simp [greaterThan]

theorem slt_gives : Gives .slt fun xs => signedLessThan (xs 0) (xs 1) := by
  gives .slt 2 xs
  simp [signedLessThan, U256.toSigned_eq_toInt]

theorem sgt_gives : Gives .sgt fun xs => signedGreaterThan (xs 0) (xs 1) := by
  gives .sgt 2 xs
  simp [signedGreaterThan, U256.toSigned_eq_toInt]

theorem eq_gives : Gives .eq fun xs => equal (xs 0) (xs 1) := by
  gives .eq 2 xs
  simp [equal, ← BitVec.toNat_inj]

theorem iszero_gives : Gives .iszero fun xs => isZero (xs 0) := by
  gives .iszero 1 xs
  rfl

theorem and_gives : Gives .and fun xs => bitwiseAnd (xs 0) (xs 1) := by
  gives .and 2 xs
  exact ofInt_natCast_eq (v := (xs 0).toNat &&& (xs 1).toNat) (by
    rw [← toNat_bitwiseAnd, Nat.mod_eq_of_lt (BitVec.isLt _)])

theorem or_gives : Gives .or fun xs => bitwiseOr (xs 0) (xs 1) := by
  gives .or 2 xs
  exact ofInt_natCast_eq (v := (xs 0).toNat ||| (xs 1).toNat) (by
    rw [← toNat_bitwiseOr, Nat.mod_eq_of_lt (BitVec.isLt _)])

theorem xor_gives : Gives .xor fun xs => bitwiseXor (xs 0) (xs 1) := by
  gives .xor 2 xs
  exact ofInt_natCast_eq (v := (xs 0).toNat ^^^ (xs 1).toNat) (by
    rw [← toNat_bitwiseXor, Nat.mod_eq_of_lt (BitVec.isLt _)])

theorem not_gives : Gives .not fun xs => bitwiseNot (xs 0) := by
  gives .not 1 xs
  apply BitVec.eq_of_toNat_eq
  rw [toNat_bitwiseNot, word, BitVec.toNat_ofInt]
  have := (xs 0).isLt
  omega

theorem byte_gives : Gives .byte fun xs => getByte (xs 0) (xs 1) := by
  gives .byte 2 xs
  by_cases h : (xs 0).toNat < 32
  · have hk : (248 - 8 * ((xs 0).toNat : Int)).toNat = (31 - (xs 0).toNat) * 8 := by omega
    rw [ite_eq_left (by omega), hk]
    refine ofInt_natCast_eq (v := (xs 1).toNat / 2 ^ ((31 - (xs 0).toNat) * 8) &&& 255) ?_ |>
      Eq.trans ?_
    · push_cast; rfl
    · rw [toNat_getByte _ _ h, Nat.and_two_pow_sub_one_eq_mod _ 8]; omega
  · rw [ite_eq_right (by omega), getByte, ite_eq_left (by omega)]; rfl

theorem shl_gives : Gives .shl fun xs => bitwiseShl (xs 0) (xs 1) := by
  gives .shl 2 xs
  rw [Int.toNat_natCast]
  exact_mod_cast ofInt_natCast_eq (v := (xs 1).toNat * 2 ^ (xs 0).toNat) (toNat_bitwiseShl _ _)

theorem shr_gives : Gives .shr fun xs => bitwiseShr (xs 0) (xs 1) := by
  gives .shr 2 xs
  rw [Int.toNat_natCast]
  exact_mod_cast ofInt_natCast_eq (v := (xs 1).toNat / 2 ^ (xs 0).toNat) (by
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (xs 1).isLt)]
    exact toNat_bitwiseShr _ _)

theorem sar_gives : Gives .sar fun xs => bitwiseSar (xs 0) (xs 1) := by
  gives .sar 2 xs
  rw [Int.toNat_natCast, bitwiseSar_eq,
    ← BitVec.ofInt_toInt (x := (xs 1).sshiftRight (xs 0).toNat), BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow]
  push_cast; rfl

theorem clz_gives : Gives .clz fun xs => countLeadingZeros (xs 0) := by
  gives .clz 1 xs
  have hv : (2 * ((xs 0).toNat : Int) + 1).toNat = 2 * (xs 0).toNat + 1 := by omega
  have hle : bitLength (xs 0).toNat ≤ 256 := by
    unfold bitLength
    split
    · omega
    · have := (Nat.log2_lt ‹_›).mpr (xs 0).isLt; omega
  rw [hv, log_two_mul_add_one, countLeadingZeros, ← BitVec.ofInt_natCast, word]
  congr 1; omega

theorem signextend_gives : Gives .signextend fun xs => signextend (xs 0) (xs 1) := by
  gives .signextend 2 xs
  by_cases h : (xs 0).toNat < 31
  · have hk : (248 - 8 * ((xs 0).toNat : Int)).toNat = 248 - 8 * (xs 0).toNat := by omega
    have key := bmod_shift ((xs 1).toNat : Int) (w := 8 * ((xs 0).toNat + 1))
      (k := 248 - 8 * (xs 0).toNat) (by omega)
    rw [show 8 * ((xs 0).toNat + 1) + (248 - 8 * (xs 0).toNat) = 256 by omega] at key
    rw [ite_eq_left (by omega), hk, namesOf_signed, Matrix.cons_val_zero, key, signextend_eq _ _ (by omega)]
    apply BitVec.eq_of_toInt_eq
    rw [← BitVec.toInt_setWidth, ← BitVec.toInt_signExtend_of_le (w := 8 * ((xs 0).toNat + 1))
      (v := 256) (by omega), word, BitVec.ofInt_toInt]
  · rw [ite_eq_right (by omega), word, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    by_cases h31 : (xs 0).toNat = 31
    · rw [signextend_eq _ _ (by omega), h31]; simp
    · rw [signextend, ite_eq_left (by omega)]

/-! ## Steps that push them -/

omit [GasMeter Meter] in
private theorem operands_eq {op : Op} (h : isAddress op = fun _ => false) (evm : Evm fork Meter)
    {xs rest : List U256} (hs : evm.stack.val = xs ++ rest) (hn : n = xs.length) :
    operands (n := n) op evm = .ofOperands fun i => ((xs.getD i 0).toNat : Int) := by
  unfold operands
  congr 1
  funext i
  simp only [operand, h, hs, Bool.false_eq_true, ite_false]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hn ▸ i.isLt),
    ← List.getD_eq_getElem?_getD]

private theorem pushes_of_gives {op : Op} {f : (Nat → U256) → U256} (since : op.since ≤ fork)
    (addresses : isAddress op = fun _ => false)
    (runs : ∀ (Meter : Type) [GasMeter Meter],
      ∃ run, instruction (Meter := Meter) fork op = some run ∧ ∀ evm after, run evm = .ok after →
        ∃ xs : List U256, (names op).length = xs.length ∧
          Replaces evm after xs (f fun i => xs.getD i 0))
    (gives : Gives op f) : ∃ output, outputOf op = some output ∧ Pushes fork op output := by
  obtain ⟨output, ho, gives⟩ := gives
  refine ⟨output, ho, since, fun Meter _ evm child hpc hop result hstep => ?_⟩
  obtain ⟨run, hrun, h⟩ := runs Meter
  simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
  cases hr : run evm with
  | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
  | ok after =>
    simp only [hr, Functor.map, Except.map, id] at hstep
    cases hstep
    obtain ⟨xs, hn, rest, hs, ha, heq⟩ := h evm after hr
    refine ⟨after, rfl, by rw [hs, hn]; simp, ?_, heq⟩
    rw [ha, operands_eq addresses evm hs hn, gives evm child fun i => xs.getD i 0, hs, hn,
      List.drop_left]

private theorem unary {op : Op} {f : U256 → U256} (since : op.since ≤ fork)
    (addresses : isAddress op = fun _ => false) (arity : (names op).length = 1)
    (h : ∀ (Meter : Type) [GasMeter Meter], ∃ cost,
      instruction (Meter := Meter) fork op = some (unaryOp cost f))
    (gives : Gives op fun xs => f (xs 0)) :
    ∃ output, outputOf op = some output ∧ Pushes fork op output :=
  pushes_of_gives since addresses (fun Meter _ =>
    let ⟨_, hrun⟩ := h Meter
    ⟨_, hrun, fun _ _ hr => let ⟨x, hx⟩ := unaryOp_replaces hr; ⟨[x], arity, hx⟩⟩) gives

private theorem binary {op : Op} {f : U256 → U256 → U256} (since : op.since ≤ fork)
    (addresses : isAddress op = fun _ => false) (arity : (names op).length = 2)
    (h : ∀ (Meter : Type) [GasMeter Meter], ∃ cost,
      instruction (Meter := Meter) fork op = some (binaryOp cost f))
    (gives : Gives op fun xs => f (xs 0) (xs 1)) :
    ∃ output, outputOf op = some output ∧ Pushes fork op output :=
  pushes_of_gives since addresses (fun Meter _ =>
    let ⟨_, hrun⟩ := h Meter
    ⟨_, hrun, fun _ _ hr => let ⟨x, y, hx⟩ := binaryOp_replaces hr; ⟨[x, y], arity, hx⟩⟩) gives

private theorem ternary {op : Op} {f : U256 → U256 → U256 → U256} (since : op.since ≤ fork)
    (addresses : isAddress op = fun _ => false) (arity : (names op).length = 3)
    (h : ∀ (Meter : Type) [GasMeter Meter], ∃ cost,
      instruction (Meter := Meter) fork op = some (ternaryOp cost f))
    (gives : Gives op fun xs => f (xs 0) (xs 1) (xs 2)) :
    ∃ output, outputOf op = some output ∧ Pushes fork op output :=
  pushes_of_gives since addresses (fun Meter _ =>
    let ⟨_, hrun⟩ := h Meter
    ⟨_, hrun, fun _ _ hr =>
      let ⟨x, y, z, hx⟩ := ternaryOp_replaces hr; ⟨[x, y, z], arity, hx⟩⟩) gives

/-- Each output text parses, and EthLib's interpreter pushes its word, at every fork that has the
opcode. -/
theorem outputs_push {op : Op} (since : op.since ≤ fork) (has : (outputFormulas op).isSome) :
    ∃ output, outputOf op = some output ∧ Pushes fork op output := by
  cases op <;> first | cases has; done | skip
  case exp =>
    exact pushes_of_gives since rfl (fun Meter _ => ⟨expStep fork, rfl, fun _ _ hr =>
      let ⟨x, y, hx⟩ := expStep_replaces hr; ⟨[x, y], rfl, hx⟩⟩) exp_gives
  case add => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) add_gives
  case mul => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) mul_gives
  case sub => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) sub_gives
  case div => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) div_gives
  case sdiv => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) sdiv_gives
  case mod => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) mod_gives
  case smod => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) smod_gives
  case addmod => exact ternary since rfl rfl (fun _ _ => ⟨_, rfl⟩) addmod_gives
  case mulmod => exact ternary since rfl rfl (fun _ _ => ⟨_, rfl⟩) mulmod_gives
  case signextend => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) signextend_gives
  case lt => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) lt_gives
  case gt => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) gt_gives
  case slt => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) slt_gives
  case sgt => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) sgt_gives
  case eq => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) eq_gives
  case iszero => exact unary since rfl rfl (fun _ _ => ⟨_, rfl⟩) iszero_gives
  case and => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) and_gives
  case or => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) or_gives
  case xor => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) xor_gives
  case not => exact unary since rfl rfl (fun _ _ => ⟨_, rfl⟩) not_gives
  case byte => exact binary since rfl rfl (fun _ _ => ⟨_, rfl⟩) byte_gives
  case shl =>
    exact binary since rfl rfl (fun _ _ => ⟨_, by instruction_from since⟩) shl_gives
  case shr =>
    exact binary since rfl rfl (fun _ _ => ⟨_, by instruction_from since⟩) shr_gives
  case sar =>
    exact binary since rfl rfl (fun _ _ => ⟨_, by instruction_from since⟩) sar_gives
  case clz =>
    exact unary since rfl rfl (fun _ _ => ⟨_, by instruction_from since⟩) clz_gives

end EvmComputer.Formula
