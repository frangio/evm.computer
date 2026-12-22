module

public import EthLib.Execution.Evm.Precompiles.Table
import EthLib.Execution.Proofs.Evm.Precompiles.Table
import EthLib.Base.Proofs.Bytes
public import EvmComputer.Precompiles.Data
public import EvmComputer.Gas.Expr
public import EvmComputer.Gas.Table

/-!
# Precompiles

The addresses and forks of `EvmComputer.Precompiles.Data` are EthLib's (`addresses_eq`,
`since_eq`).

A formula reads numbers from the call data, not from the stack: its operand `i` is the `i`th
number that `read` takes from the call data, each with a name in `inputs`. The readers use
EthLib's own readers of the call data, such as `Modexp.parseLengths`, so that a name says which
part of the call data it is. `PriceIs` says that at a fork EthLib's price of every call data is
the formula's value on the numbers that `read` takes from it, and `gasCost_priceIs` proves it of
each formula at every fork that has the precompile.
-/

@[expose] public section

namespace EvmComputer.Precompiles

open EthLib.Base (Fork)
open EthLib.Execution.Evm.Precompiles
open Gas (Expr Env)

variable {fork : Fork}

/-- The addresses are EthLib's. -/
theorem addresses_eq : addresses = ADDRESSES := rfl

/-- The forks are EthLib's, at every address. -/
theorem since_eq (a : Nat) : since a = addedAt a := by
  unfold since addedAt
  split <;> first | rfl | (split <;> first | rfl | contradiction)

open Bls12381 in
/-- The fields of the call data and the output add up to EthLib's sizes: BLAKE2F's 213 bytes in
and 64 out, POINT_EVALUATION's 192 bytes, P256VERIFY's 160 bytes in and its 32-byte answer, the
digests of SHA256 and RIPEMD160, the encodings of BLS12-381 and the pairs of its precompiles, and
MODEXP's three 32-byte lengths. -/
theorem layout_bytes :
    (callData 0x09).bytes = some Blake2f.INPUT_BYTES ∧
    (output 0x09).bytes = some Blake2f.OUTPUT_BYTES ∧
    (callData 0x0a).bytes = some PointEvaluation.INPUT_BYTES ∧
    (callData 0x100).bytes = some P256Verify.INPUT_BYTES ∧
    (output 0x100).bytes = some P256Verify.VALID.size ∧
    (output 0x02).bytes = some Sha256.OUTPUT_BYTES ∧
    (output 0x03).bytes = some Ripemd160.OUTPUT_BYTES ∧
    blsFp.size = .bytes (PAD_BYTES + FP_BYTES) ∧
    blsFp2.size = .bytes (2 * (PAD_BYTES + FP_BYTES)) ∧
    blsG1.size = .bytes G1_BYTES ∧ blsG2.size = .bytes G2_BYTES ∧
    (callData 0x0c).bytes = some LENGTH_PER_PAIR_G1 ∧
    (callData 0x0e).bytes = some LENGTH_PER_PAIR_G2 ∧
    (callData 0x0f).bytes = some LENGTH_PER_PAIRING_PAIR ∧
    ((callData 0x05).fields.take 3).map (·.size) =
      List.replicate 3 (.bytes Modexp.LENGTH_HEADER_BYTES) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The number of rounds of a BLAKE2F call: EthLib's reading of the rounds field of a 213-byte
input, and 0 for call data of another size, which BLAKE2F rejects before it charges. -/
def blake2fRounds (data : ByteArray) : Nat :=
  match EthLib.Base.exactBytes? Blake2f.INPUT_BYTES data with
  | some input => (Blake2f.readRounds input).toNat
  | none => 0

/-- The numbers that the formula of the precompile at an address reads from the call data, in
the order of `inputs`: the size of the call data; for MODEXP, the three lengths of its header and
the number in the first 32 bytes of the exponent, as EthLib reads them; and for BLAKE2F, the
size and the rounds. -/
def read : Nat → ByteArray → List Nat
  | 0x05, data =>
    let l := Modexp.parseLengths data
    [l.base, l.exponent, l.modulus, Modexp.exponentHead data l]
  | 0x09, data => [data.size, blake2fRounds data]
  | _, data => [data.size]

/-- The values of a formula's terms when its operands are the numbers `xs`: operand `i` is the
`i`th number. A precompile's formula reads no other term. -/
def envOf (xs : List Nat) : Env
  | .operand i => xs.getD i 0
  | _ => 0

/-! ## What a formula means -/

/-- The fork has a precompile at `address`, and for every call data EthLib's price of the call at
the fork is the value of `e` on the numbers that `read address` takes from the call data. -/
def PriceIs (fork : Fork) (address : Nat) (e : Expr) : Prop :=
  isPrecompile fork address = true ∧
    ∀ data, (price fork address data).map (fun n : Nat => (n : Int)) =
      some (e.eval (envOf (read address data)))

private theorem eval_num {env : Env} {n : Nat} : (Expr.num n).eval env = n := rfl
private theorem eval_term {env : Env} {t : Gas.Term} : (Expr.term t).eval env = env t := rfl
private theorem eval_add {env : Env} {a b : Expr} :
    (Expr.add a b).eval env = a.eval env + b.eval env := rfl
private theorem eval_sub {env : Env} {a b : Expr} :
    (Expr.sub a b).eval env = a.eval env - b.eval env := rfl
private theorem eval_mul {env : Env} {a b : Expr} :
    (Expr.mul a b).eval env = a.eval env * b.eval env := rfl
private theorem eval_divFloor {env : Env} {a b : Expr} :
    (Expr.divFloor a b).eval env = a.eval env / b.eval env := rfl
private theorem eval_divCeil {env : Env} {a b : Expr} :
    (Expr.divCeil a b).eval env = -(-a.eval env / b.eval env) := rfl
private theorem eval_max {env : Env} {a b : Expr} :
    (Expr.max a b).eval env = max (a.eval env) (b.eval env) := rfl
private theorem eval_log2 {env : Env} {a : Expr} :
    (Expr.log2 a).eval env = ((Nat.log 2 (a.eval env).toNat : Nat) : Int) := rfl
private theorem eval_eq {env : Env} {a b : Expr} :
    (Expr.eq a b).eval env = Gas.ofBool (decide (a.eval env = b.eval env)) := rfl
private theorem eval_lt {env : Env} {a b : Expr} :
    (Expr.lt a b).eval env = Gas.ofBool (decide (a.eval env < b.eval env)) := rfl
private theorem eval_le {env : Env} {a b : Expr} :
    (Expr.le a b).eval env = Gas.ofBool (decide (a.eval env ≤ b.eval env)) := rfl
private theorem eval_and {env : Env} {a b : Expr} :
    (Expr.and a b).eval env = Gas.ofBool (decide (a.eval env ≠ 0 ∧ b.eval env ≠ 0)) := rfl
private theorem eval_ite {env : Env} {a c : Expr} :
    (Expr.ite a c).eval env = if c.eval env ≠ 0 then a.eval env else 0 := rfl

private theorem envOf_operand {xs : List Nat} {i : Nat} :
    envOf xs (.operand i) = xs.getD i 0 := rfl

/-- `⌈n / 32⌉` is EthLib's count of words. -/
theorem wordCount_eq (n : Nat) :
    ((EthLib.Execution.Evm.wordCount n : Nat) : Int) = -(-(n : Int) / ((32 : Nat) : Int)) := by
  simp only [EthLib.Execution.Evm.wordCount, Nat.ceilDiv, EthLib.Execution.Evm.WORD_BYTES]
  omega

/-- `base + perWord × ⌈size / 32⌉` is EthLib's price per word. -/
theorem wordExpr_eval (base perWord n : Nat) :
    (wordExpr base perWord).eval (envOf [n]) =
      ((EthLib.Execution.Evm.wordPrice base perWord n : Nat) : Int) := by
  simp only [wordExpr, size, eval_add, eval_mul, eval_divCeil, eval_num, eval_term, envOf_operand,
    List.getD_cons_zero, EthLib.Execution.Evm.wordPrice, Int.natCast_add, Int.natCast_mul]
  rw [wordCount_eq]

theorem pairExpr_eval (base perPair pair n : Nat) :
    (pairExpr base perPair pair).eval (envOf [n]) = ((base + perPair * (n / pair) : Nat) : Int) := by
  simp only [pairExpr, size, eval_add, eval_mul, eval_divFloor, eval_num, eval_term, envOf_operand,
    List.getD_cons_zero, Int.natCast_add, Int.natCast_mul, Int.natCast_ediv]

theorem modexpLength_eval (b e m h : Nat) :
    modexpLength.eval (envOf [b, e, m, h]) = ((max b m : Nat) : Int) := by
  simp only [modexpLength, eval_max, eval_term, envOf_operand, List.getD_cons_zero,
    List.getD_cons_succ]
  omega

/-- `⌈x / 8⌉` is EthLib's count of 8-byte words. -/
theorem modexpWords_eval (b e m h : Nat) :
    (Expr.divCeil modexpLength (.num 8)).eval (envOf [b, e, m, h]) =
      (((max b m).ceilDiv Modexp.WORD_BYTES : Nat) : Int) := by
  rw [eval_divCeil, modexpLength_eval, eval_num]
  simp only [Nat.ceilDiv, Modexp.WORD_BYTES]
  omega

theorem complexityExpr_eval (hf : .fusaka ≤ fork) (b e m h : Nat) :
    complexityExpr.eval (envOf [b, e, m, h]) = ((Modexp.complexity fork b m : Nat) : Int) := by
  simp only [complexityExpr, eval_max, eval_ite, eval_mul, eval_num, eval_lt,
    modexpWords_eval, modexpLength_eval, Gas.ofBool, Modexp.complexity, ge_iff_le, hf, ↓reduceIte]
  generalize max b m = M
  by_cases hM : 32 < M
  · simp only [show M > Modexp.SMALL_LENGTH_BYTES from hM, ↓reduceIte]
    have hlt : ((32 : Nat) : Int) < (M : Int) := by exact_mod_cast hM
    have h5 : 5 ≤ M.ceilDiv Modexp.WORD_BYTES := by
      simp only [Nat.ceilDiv, Modexp.WORD_BYTES]; omega
    simp only [hlt, decide_true, ↓reduceIte]
    generalize M.ceilDiv Modexp.WORD_BYTES = W at h5 ⊢
    -- Above 32 bytes there are at least 5 words, so twice their square is above 16.
    have h16 : 16 ≤ 2 * W * W :=
      Nat.le_trans (by decide : 16 ≤ 2 * 5 * 5) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h5) h5)
    have h16' : ((16 : Nat) : Int) ≤ ((2 : Nat) : Int) * W * W := by exact_mod_cast h16
    simp only [show ((1 : Int) ≠ 0) = True by decide, ↓reduceIte]
    rw [Int.max_eq_right h16', Nat.pow_two]
    push_cast
    rw [Int.mul_assoc]
  · simp only [show ¬ M > Modexp.SMALL_LENGTH_BYTES from hM, ↓reduceIte]
    simp only [show ¬ ((32 : Nat) : Int) < (M : Int) by omega, decide_false, Bool.false_eq_true,
      ↓reduceIte, Modexp.MIN_COMPLEXITY]
    omega

theorem firstComplexityExpr_eval (hf : ¬.berlin ≤ fork) (b e m h : Nat) :
    firstComplexityExpr.eval (envOf [b, e, m, h]) =
      ((Modexp.complexity fork b m : Nat) : Int) := by
  have hf' : ¬.fusaka ≤ fork := fun h => hf (Nat.le_trans (by decide) h)
  simp only [firstComplexityExpr, eval_add, eval_sub, eval_mul, eval_divFloor, eval_ite, eval_and,
    eval_lt, eval_le, eval_num, modexpLength_eval, Gas.ofBool, Modexp.complexity, ge_iff_le, hf,
    hf', ↓reduceIte]
  generalize max b m = M
  rw [show (M : Int) * M = ((M ^ 2 : Nat) : Int) by rw [Nat.pow_two]; push_cast; rfl]
  generalize M ^ 2 = S
  by_cases h1 : M ≤ 64
  · have : ¬(1024 : Int) < M := by omega
    have : ¬(64 : Int) < M := by omega
    have : (M : Int) ≤ 64 := by omega
    simp [*]
  · by_cases h2 : M ≤ 1024
    · have : ¬(1024 : Int) < M := by omega
      have : (64 : Int) < M := by omega
      have : ¬(M : Int) ≤ 64 := by omega
      have : (M : Int) ≤ 1024 := by omega
      simp [*]
      omega
    · have : (1024 : Int) < M := by omega
      have : ¬(M : Int) ≤ 64 := by omega
      have : ¬(M : Int) ≤ 1024 := by omega
      simp [*]
      omega

theorem iterationsExpr_eval (b e m h : Nat) :
    (iterationsExpr (if .fusaka ≤ fork then 16 else 8)).eval (envOf [b, e, m, h]) =
      ((Modexp.iterations fork e h : Nat) : Int) := by
  simp only [iterationsExpr, eval_max, eval_add, eval_mul, eval_sub, eval_log2, eval_num, eval_term,
    envOf_operand, List.getD_cons_zero, List.getD_cons_succ, Modexp.iterations, ge_iff_le,
    Int.toNat_natCast, Nat.log2_eq_log_two, Modexp.ITERATIONS_PER_EXTRA_EXPONENT_BYTE,
    Modexp.EXPONENT_HEAD_BYTES]
  generalize Nat.log 2 h = L
  by_cases hf : .fusaka ≤ fork <;> by_cases he : e ≤ 32 <;>
    simp only [hf, he, ↓reduceIte] <;> omega

/-- MODEXP's formula at a fork is EthLib's price there. -/
theorem modexpExpr_eval (b e m h : Nat) :
    (modexpExpr fork).eval (envOf [b, e, m, h]) =
      ((Modexp.gasCost fork b m e h : Nat) : Int) := by
  have hi := iterationsExpr_eval (fork := fork) b e m h
  by_cases hf : .fusaka ≤ fork
  · simp only [hf, ↓reduceIte] at hi
    simp only [modexpExpr, hf, ↓reduceIte, eval_max, eval_mul, eval_num, complexityExpr_eval hf, hi,
      Modexp.gasCost, Modexp.MIN_GAS]
    rw [← Int.natCast_mul]
    omega
  · simp only [hf, ↓reduceIte] at hi
    by_cases hb : .berlin ≤ fork
    · have hw := modexpWords_eval b e m h
      simp only [modexpExpr, hf, hb, ↓reduceIte, eval_max, eval_divFloor, eval_mul, eval_num, hw,
        hi, Modexp.gasCost, Modexp.complexity, Nat.pow_two]
      rw [← Int.natCast_mul, ← Int.natCast_mul]
      omega
    · simp only [modexpExpr, hf, hb, ↓reduceIte, eval_divFloor, eval_mul, eval_num,
        firstComplexityExpr_eval hb, hi, Modexp.gasCost]
      rw [← Int.natCast_mul]
      omega

/-- BLAKE2F's formula is EthLib's price. -/
theorem blake2fExpr_eval (data : ByteArray) :
    blake2fExpr.eval (envOf [data.size, blake2fRounds data]) = ((Blake2f.gasCost data : Nat) : Int) := by
  simp only [blake2fExpr, size, eval_ite, eval_eq, eval_num, eval_term, envOf_operand,
    List.getD_cons_zero, List.getD_cons_succ, Gas.ofBool, Blake2f.gasCost, blake2fRounds,
    Blake2f.GAS_PER_ROUND, Blake2f.INPUT_BYTES]
  by_cases h : data.size = 213
  · rw [EthLib.Base.exactBytes?_of_size_eq h]
    simp [h]
  · rw [EthLib.Base.exactBytes?_of_size_ne h]
    simp [show ¬ (data.size : Int) = 213 by omega]

/-- A fork has the precompile of a formula. -/
theorem isPrecompile_of_gasCost {address : Nat} {e : Expr} (h : gasCost fork address = some e) :
    isPrecompile fork address = true := by
  unfold gasCost at h
  split at h
  · rename_i hs
    unfold isPrecompile
    rw [← since_eq]
    cases hf : since address <;> simp_all
  · cases h

private theorem map_ite_not {b : Bool} {n : Nat} {k : Int} (hb : b = true) (h : (n : Int) = k) :
    (if !b then none else some n).map (fun m : Nat => (m : Int)) = some k := by
  simp [hb, h]

/-- Each formula is EthLib's price at its fork. -/
theorem gasCost_priceIs {address : Nat} {e : Expr} (ha : address ∈ ADDRESSES)
    (h : gasCost fork address = some e) : PriceIs fork address e := by
  have hp := isPrecompile_of_gasCost h
  refine ⟨hp, fun data => ?_⟩
  unfold gasCost at h
  split at h
  case isFalse => cases h
  simp only [ADDRESSES, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    cases h <;>
    apply map_ite_not hp
  -- ECRECOVER
  · rfl
  -- SHA256, RIPEMD160 and IDENTITY
  · exact (wordExpr_eval ..).symm
  · exact (wordExpr_eval ..).symm
  · exact (wordExpr_eval ..).symm
  -- MODEXP
  · exact (modexpExpr_eval ..).symm
  -- ECADD and ECMUL
  · rfl
  · rfl
  -- ECPAIRING
  · rw [show read 0x08 data = [data.size] from rfl]
    simp only [AltBn128.ecpairingGas, ge_iff_le]
    split <;> rw [pairExpr_eval] <;> congr 1 <;> omega
  -- BLAKE2F
  · exact (blake2fExpr_eval data).symm
  -- POINT_EVALUATION, BLS12_G1ADD and BLS12_G2ADD
  · rfl
  · rfl
  · rfl
  -- BLS12_PAIRING_CHECK
  · rw [show read 0x0f data = [data.size] from rfl, pairExpr_eval]
    simp only [Bls12381.bls12PairingGas, Bls12381.GAS_PAIRING_PER_PAIR,
      Bls12381.GAS_PAIRING_BASE, Bls12381.LENGTH_PER_PAIRING_PAIR]
    congr 1; omega
  -- BLS12_MAP_FP_TO_G1, BLS12_MAP_FP2_TO_G2 and P256VERIFY
  · rfl
  · rfl
  · rfl

end EvmComputer.Precompiles
