import EvmComputer.Gas.Steps
import EvmComputer.Operands

/-!
# Fixed costs

The opcodes that pay one price at `gasFork`, whatever the frame, and EXP, which pays a price for
each byte of its exponent. Each price is read from EthLib's tables, and the proofs show that the
interpreter charges exactly that.

TSTORE in a static frame pays its price and fails; `Means` speaks only of steps that go on, so its
cost is the price too.
-/

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

variable {fork : Fork}

/-! ## Instructions -/

theorem binaryOp_takes {cost : Nat} {f : U256 → U256 → U256} :
    TakesExactly (binaryOp (fork := fork) (Meter := Nat) cost f) cost := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e4).gas = e4.gas from rfl, pushWord_gas h4, chargeGas_nat h3,
    popWord_gas h2, popWord_gas h1]

theorem ternaryOp_takes {cost : Nat} {f : U256 → U256 → U256 → U256} :
    TakesExactly (ternaryOp (fork := fork) (Meter := Nat) cost f) cost := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e5).gas = e5.gas from rfl, pushWord_gas h5, chargeGas_nat h4,
    popWord_gas h3, popWord_gas h2, popWord_gas h1]

theorem popStep_takes : TakesExactly (popStep (fork := fork) (Meter := Nat)) OPCODE_POP := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e2).gas = e2.gas from rfl, chargeGas_nat h2, popWord_gas h1]

/-- PUSHn pays its price in EthLib's table. -/
theorem pushN_takes {n : Fin 33} :
    TakesExactly (pushN (fork := fork) (Meter := Nat) n) (Op.constantGas fork (.push n)) := by
  have : (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH) = Op.constantGas fork (.push n) := by
    show _ = if n = 0 then OPCODE_PUSH0 else OPCODE_PUSH
    by_cases h : n = 0 <;> simp [h]
  rw [← this]
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e2 (1 + n)).gas = e2.gas from rfl, pushWord_gas h2, chargeGas_nat h1]

theorem dupN_takes {n : Fin 16} :
    TakesExactly (dupN (fork := fork) (Meter := Nat) n) OPCODE_DUP := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
    cases h
    rw [show (advance e2).gas = e2.gas from rfl, pushWord_gas h2, chargeGas_nat h1]

theorem swapN_takes {n : Fin 16} :
    TakesExactly (swapN (fork := fork) (Meter := Nat) n) OPCODE_SWAP := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
    · cases h; have h1 := chargeGas_nat h1; exact h1
  · cases h

/-- STOP charges nothing. -/
theorem stopStep_takes : TakesExactly (stopStep (fork := fork) (Meter := Nat)) 0 := by
  intro evm after h
  cases h
  simp [advance]

theorem jumpStep_takes : TakesExactly (jumpStep (fork := fork) (Meter := Nat)) OPCODE_JUMP := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h; rw [chargeGas_nat h2, popWord_gas h1]
  · cases h

theorem jumpiStep_takes : TakesExactly (jumpiStep (fork := fork) (Meter := Nat)) OPCODE_JUMPI := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  have h3 := chargeGas_nat h3
  rw [popWord_gas h2, popWord_gas h1] at h3
  split at h
  · cases h; exact h3
  · split at h
    · cases h; exact h3
    · cases h

theorem jumpdestStep_takes :
    TakesExactly (jumpdestStep (fork := fork) (Meter := Nat)) OPCODE_JUMPDEST := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  cases h
  have h1 := chargeGas_nat h1
  exact h1

theorem readFrame_takes {cost : Nat} {value : Evm fork Nat → U256} :
    TakesExactly (readFrame cost value) cost := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e2).gas = e2.gas from rfl, pushWord_gas h2, chargeGas_nat h1]

theorem readNumber_takes {cost : Nat} {value : Evm fork Nat → Nat} :
    TakesExactly (readNumber cost value) cost := by
  intro evm after h
  unfold readNumber at h
  split at h
  · exact readFrame_takes evm after h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h

/-- SELFBALANCE records a read of the running account, which leaves the gas, then reads its
balance. -/
theorem selfbalance_takes {cost : Nat} {value : Evm fork Nat → U256} :
    TakesExactly (fun evm => readFrame cost value (recordAccountRead evm evm.message.currentTarget))
      cost :=
  fun evm after h => readFrame_takes (recordAccountRead evm evm.message.currentTarget) after h

theorem calldataloadStep_takes :
    TakesExactly (calldataloadStep (fork := fork) (Meter := Nat)) OPCODE_CALLDATALOAD := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3, chargeGas_nat h2, popWord_gas h1]

theorem blockhashStep_takes :
    TakesExactly (blockhashStep (fork := fork) (Meter := Nat)) OPCODE_BLOCKHASH := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3, chargeGas_nat h2, popWord_gas h1]

theorem blobhashStep_takes {h : .dencun ≤ fork} :
    TakesExactly (blobhashStep (fork := fork) (Meter := Nat) h) OPCODE_BLOBHASH := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3, chargeGas_nat h2, popWord_gas h1]

theorem tloadStep_takes : TakesExactly (tloadStep (fork := fork) (Meter := Nat)) OPCODE_TLOAD := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3, chargeGas_nat h2, popWord_gas h1]

/-- TSTORE pays its price; in a static frame it then fails, which is no step that goes on. -/
theorem tstoreStep_takes :
    TakesExactly (tstoreStep (fork := fork) (Meter := Nat)) OPCODE_TSTORE := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    rw [show (advance { e3 with state := _ }).gas = e3.gas from rfl, chargeGas_nat h3,
      popWord_gas h2, popWord_gas h1]

/-- EthLib's count of the bytes of a word is `⌈log256(x + 1)⌉`. -/
theorem exponentBytes_eq_clog (x : U256) : exponentBytes x = Nat.clog 256 (x.toNat + 1) := by
  unfold exponentBytes
  generalize x.toNat = n
  have pow (k : Nat) : (256 : Nat) ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
  apply Nat.le_antisymm
  · -- The bytes of a nonzero `n` start in bit `8 × (bytes - 1)`, at or below its top bit.
    by_cases hn : n = 0
    · simp [hn, bitLength]
    · have hb : bitLength n = n.log2 + 1 := by simp [bitLength, hn]
      rw [hb]
      apply Nat.le_of_not_lt
      intro hlt
      have below := (Nat.clog_le_iff_le_pow (by decide)).mp (Nat.le_pred_of_lt hlt)
      rw [pow, Nat.pred_eq_sub_one] at below
      have h1 : 2 ^ (8 * ((n.log2 + 1 + 7) / 8 - 1)) ≤ 2 ^ n.log2 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 := Nat.log2_self_le hn
      omega
  · -- `n` is below `2 ^ bits`, so `n + 1` is at most `256 ^ bytes`.
    rw [Nat.clog_le_iff_le_pow (by decide), pow]
    have hlt : n < 2 ^ bitLength n := by
      unfold bitLength
      split
      · simp [*]
      · exact Nat.lt_log2_self
    have : 2 ^ bitLength n ≤ 2 ^ (8 * ((bitLength n + 7) / 8)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- The cost of EXP at `fork`: the base price, and the price per byte of the exponent, the second
operand. -/
def expCost (fork : Fork) : Expr :=
  .add (.num OPCODE_EXP_BASE)
    (.mul (.num (gasSchedule fork).OPCODE_EXP_PER_BYTE) (.log256 (.add (.term (.operand 1)) (.num 1))))

/-- EXP pays its base price, and its price per byte of the exponent. -/
theorem expStep_takes :
    TakesBy (expStep (Meter := Nat) fork) fun evm => (expCost fork).eval (envOf (addressOperand .exp) evm 0) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨x, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hx : evm.stack.val.getD 1 0 = x := by rw [popWord_stack h1, popWord_stack h2]; rfl
  rw [show (advance e4).gas = e4.gas from rfl, pushWord_gas h4, chargeGas_nat h3,
    popWord_gas h2, popWord_gas h1]
  simp only [expCost, Expr.eval, envOf, Term.value, addressOperand, Bool.false_eq_true,
    ite_false, hx, exponentBytes_eq_clog]
  push_cast
  rfl

/-- An instruction that takes `n` takes any number equal to `n`. -/
theorem takes_of_eq {run : Evm fork Nat → Except EvmError (Evm fork Nat)} {n m : Nat}
    (h : TakesExactly run n) (e : n = m) : TakesExactly run m :=
  e ▸ h

/-! ## The costs -/

/-- The cost at `gasFork` of each opcode that pays one price, or EXP, and none for the others. -/
def fixedCost (op : Op) : Option Expr :=
  match op with
  | .stop | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .addmod | .mulmod | .signextend
  | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not | .byte
  | .shl | .shr | .sar | .clz | .address | .origin | .caller | .callvalue | .calldataload
  | .calldatasize | .codesize | .gasprice | .returndatasize | .blockhash | .coinbase
  | .timestamp | .number | .prevrandao | .gaslimit | .chainid | .selfbalance | .basefee
  | .blobhash | .blobbasefee | .pop | .jump | .jumpi | .pc | .msize | .gas | .jumpdest
  | .tload | .tstore | .push _ | .dup _ | .swap _ =>
    some (.num (op.constantGas gasFork))
  | .exp => some (expCost gasFork)
  | _ => none

/-- Each fixed cost names only operands of its opcode. -/
theorem fixedCost_wellFormed {op : Op} {e : Expr} (h : fixedCost op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  cases op <;> simp only [fixedCost, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Expr.WellFormed, Term.WellFormed, expCost, inputs]

/-- Each fixed cost is what EthLib's interpreter takes at `gasFork`. -/
theorem fixedCost_means {op : Op} {e : Expr} (h : fixedCost op = some e) : Means gasFork op e := by
  cases op <;> simp only [fixedCost, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    refine means_of_instruction (by first | decide | (rename_i n; revert n; decide))
      ⟨_, rfl, ?_⟩ <;>
    first
    | with_reducible exact expStep_takes
    | (simp only [Expr.eval]
       -- Each lemma is tried reducibly, so that a lemma about another instruction fails fast.
       --
       -- BLOBHASH's instruction holds a proof that the fork is from Dencun, whose type matches
       -- only up to unfolding `gasFork`, so its lemma comes last, at default transparency.
       first
       | with_reducible first
         | apply takes_of_eq unaryOp_takes
         | apply takes_of_eq binaryOp_takes
         | apply takes_of_eq ternaryOp_takes
         | apply takes_of_eq popStep_takes
         | apply takes_of_eq pushN_takes
         | apply takes_of_eq dupN_takes
         | apply takes_of_eq swapN_takes
         | apply takes_of_eq stopStep_takes
         | apply takes_of_eq jumpStep_takes
         | apply takes_of_eq jumpiStep_takes
         | apply takes_of_eq jumpdestStep_takes
         | apply takes_of_eq readFrame_takes
         | apply takes_of_eq readNumber_takes
         | apply takes_of_eq selfbalance_takes
         | apply takes_of_eq calldataloadStep_takes
         | apply takes_of_eq blockhashStep_takes
         | apply takes_of_eq tloadStep_takes
         | apply takes_of_eq tstoreStep_takes
       | apply takes_of_eq blobhashStep_takes
       rfl)

end EvmComputer.Gas
