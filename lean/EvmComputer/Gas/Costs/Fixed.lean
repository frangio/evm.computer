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
    (.mul (.num (gasSchedule fork).OPCODE_EXP_PER_BYTE)
      (.log256 (.add (.term (.operand 1)) (.num 1))))

/-- EXP pays its base price, and its price per byte of the exponent. -/
theorem expStep_takes :
    TakesBy (expStep (Meter := Nat) fork) fun evm =>
      (expCost fork).eval (envOf (addressOperand .exp) evm 0) := by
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

/-! ## Error conditions

Each opcode halts exactly when its gas left is below its cost or its own condition holds. Each
instruction is shown to fail exactly then (`FixedFailsIff`), and to keep the frame's error when it goes
on (`FixedKeepsError`), so the step halts only by failing. -/

/-- A run fails exactly when the gas left is below `need` or `cond` holds, in every frame whose
stack has the `k` words that it takes and room for the `l` words it leaves, and whose run does not
fail with an error that aborts the whole run. -/
abbrev FixedFailsIff (run : Evm fork Nat → Except EvmError (Evm fork Nat)) (k l : Nat)
    (need cond : Expr) : Prop :=
  ∀ evm : Evm fork Nat, k ≤ evm.stack.val.length → evm.stack.val.length - k + l ≤ 1024 →
    (∀ e, run evm = .error e → e.aborts = false) →
    ((∃ e, run evm = .error e) ↔ (evm.gas : Int) < need.eval (envOf (fun _ => false) evm 0) ∨
      cond.eval (envOf (fun _ => false) evm 0) ≠ 0)

/-- A word is 0 exactly when its number is. -/
theorem word_toNat_eq_zero (b : U256) : b.toNat = 0 ↔ b = 0#256 := by
  rw [BitVec.toNat_eq]; simp

/-- Proves `FixedFailsIff` of an instruction that pops at most three words, unfolding the definitions
`ds`: it splits the stack into its first words and the run into its cases. -/
macro "fails_tac " "[" ds:ident,* "]" : tactic => `(tactic| (
  intro evm hk hl hab
  rcases evm with ⟨pc, ⟨stk, hstk⟩, memory, code, vjd, gas, running, message, output, rd, state,
    substate, error⟩
  simp only at hk hl hab ⊢
  rcases stk with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp only [List.length] at hk hl <;>
    (try omega) <;>
    simp [popWord, Stack.pop, bind, Except.bind, chargeGas, GasMeter.charge, pure, Except.pure,
      pushWord, Stack.push, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, envOf,
      Term.value, Fn.value, Expr.eval, STACK_LIMIT, bit, ofBool, advance, word_toNat_eq_zero,
      EvmError.aborts, $[$ds:ident],*] at hab ⊢ <;>
    (repeat' (first | (split_ifs <;> (try simp_all)) | (split <;> (try simp_all)))) <;> omega))

theorem unaryOp_fails {cost : Nat} {f : U256 → U256} :
    FixedFailsIff (unaryOp (fork := fork) cost f) 1 1 (.num cost) (.num 0) := by fails_tac [unaryOp]
theorem binaryOp_fails {cost : Nat} {f : U256 → U256 → U256} :
    FixedFailsIff (binaryOp (fork := fork) cost f) 2 1 (.num cost) (.num 0) := by fails_tac [binaryOp]
theorem ternaryOp_fails {cost : Nat} {f : U256 → U256 → U256 → U256} :
    FixedFailsIff (ternaryOp (fork := fork) cost f) 3 1 (.num cost) (.num 0) := by fails_tac [ternaryOp]
theorem popStep_fails : FixedFailsIff (popStep (fork := fork)) 1 0 (.num OPCODE_POP) (.num 0) := by
  fails_tac [popStep]
theorem stopStep_fails : FixedFailsIff (stopStep (fork := fork)) 0 0 (.num 0) (.num 0) := by
  fails_tac [stopStep]
theorem jumpStep_fails : FixedFailsIff (jumpStep (fork := fork)) 1 0 (.num OPCODE_JUMP)
    (.not (.term (.app .jumpdest (.operand 0)))) := by fails_tac [jumpStep]
theorem jumpiStep_fails : FixedFailsIff (jumpiStep (fork := fork)) 2 0 (.num OPCODE_JUMPI)
    (.and (.ne (.term (.operand 1)) (.num 0)) (.not (.term (.app .jumpdest (.operand 0))))) := by
  fails_tac [jumpiStep]
theorem tstoreStep_fails : FixedFailsIff (tstoreStep (fork := fork)) 2 0 (.num OPCODE_TSTORE)
    (.term .static) := by fails_tac [tstoreStep]
theorem readFrame_fails {cost : Nat} {value : Evm fork Nat → U256} :
    FixedFailsIff (readFrame cost value) 0 1 (.num cost) (.num 0) := by fails_tac [readFrame]
theorem readNumber_fails {cost : Nat} {value : Evm fork Nat → Nat} :
    FixedFailsIff (readNumber cost value) 0 1 (.num cost) (.num 0) := by
  intro evm _ hl hab
  unfold readNumber at hab ⊢
  split_ifs at hab ⊢
  · exact readFrame_fails evm (Nat.zero_le _) hl hab
  · cases hcg : chargeGas evm cost with
    | error e =>
      have : evm.gas < cost := by
        simp only [chargeGas, GasMeter.charge, bind, Except.bind] at hcg
        by_contra hn; simp [hn, pure, Except.pure] at hcg
      simp [bind, Except.bind, Expr.eval, this]
    | ok e =>
      simp [hcg, bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw,
        EvmError.aborts] at hab
theorem selfbalance_fails {cost : Nat} {value : Evm fork Nat → U256} :
    FixedFailsIff (fun evm => readFrame cost value (recordAccountRead evm evm.message.currentTarget)) 0 1
      (.num cost) (.num 0) :=
  fun evm hk hl hab =>
    readFrame_fails (recordAccountRead evm evm.message.currentTarget) hk hl hab
theorem jumpdestStep_fails :
    FixedFailsIff (jumpdestStep (fork := fork)) 0 0 (.num OPCODE_JUMPDEST) (.num 0) := by
  fails_tac [jumpdestStep]
theorem calldataloadStep_fails :
    FixedFailsIff (calldataloadStep (fork := fork)) 1 1 (.num OPCODE_CALLDATALOAD) (.num 0) := by
  fails_tac [calldataloadStep]
theorem blockhashStep_fails :
    FixedFailsIff (blockhashStep (fork := fork)) 1 1 (.num OPCODE_BLOCKHASH) (.num 0) := by
  fails_tac [blockhashStep]
theorem blobhashStep_fails {h : .dencun ≤ fork} :
    FixedFailsIff (blobhashStep (fork := fork) h) 1 1 (.num OPCODE_BLOBHASH) (.num 0) := by
  fails_tac [blobhashStep]
theorem tloadStep_fails :
    FixedFailsIff (tloadStep (fork := fork)) 1 1 (.num OPCODE_TLOAD) (.num 0) := by
  fails_tac [tloadStep]
theorem expStep_fails :
    FixedFailsIff (expStep (Meter := Nat) fork) 2 1 (expCost fork) (.num 0) := by
  fails_tac [expStep, expCost, exponentBytes_eq_clog]
theorem pushN_fails {n : Fin 33} :
    FixedFailsIff (pushN (fork := fork) n) 0 1 (.num (Op.constantGas fork (.push n))) (.num 0) := by
  have : (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH) = Op.constantGas fork (.push n) := by
    show _ = if n = 0 then OPCODE_PUSH0 else OPCODE_PUSH
    by_cases h : n = 0 <;> simp [h]
  rw [← this]
  fails_tac [pushN]
theorem dupN_fails {n : Fin 16} :
    FixedFailsIff (dupN (fork := fork) n) (n.val + 1) (n.val + 2) (.num OPCODE_DUP) (.num 0) := by
  intro evm hk hl _
  rcases evm with ⟨pc, ⟨stk, hstk⟩, memory, code, vjd, gas, running, message, output, rd, state,
    substate, error⟩
  simp only at hk hl ⊢
  have hget : stk[n.val]? = some stk[n.val] := List.getElem?_eq_getElem (by omega)
  simp [dupN, chargeGas, GasMeter.charge, bind, Except.bind, pure, Except.pure, pushWord,
    Stack.push, STACK_LIMIT, Expr.eval]
  have hne : stk.length ≠ 1024 := by omega
  split_ifs <;> simp [hget, hne] <;> omega
theorem swapN_fails {n : Fin 16} :
    FixedFailsIff (swapN (fork := fork) n) (n.val + 2) (n.val + 2) (.num OPCODE_SWAP) (.num 0) := by
  intro evm hk hl _
  rcases evm with ⟨pc, ⟨_ | ⟨top, rest⟩, hstk⟩, memory, code, vjd, gas, running, message, output,
    rd, state, substate, error⟩
  · simp at hk
  simp only [List.length] at hk hl ⊢
  have hget : rest[n.val]? = some rest[n.val] := List.getElem?_eq_getElem (by omega)
  simp [swapN, chargeGas, GasMeter.charge, bind, Except.bind, pure, Except.pure, Expr.eval]
  split_ifs <;> simp [hget] <;> omega

/-- A run that goes on keeps the frame's error. -/
abbrev FixedKeepsError (run : Evm fork Nat → Except EvmError (Evm fork Nat)) : Prop :=
  ∀ evm after, run evm = .ok after → after.error = evm.error

/-- Proves `FixedKeepsError` of an instruction that pops at most three words, unfolding the
definitions `ds`, as `fails_tac` does. -/
macro "keeps_tac " "[" ds:ident,* "]" : tactic => `(tactic| (
  intro evm after h
  rcases evm with ⟨pc, ⟨stk, hstk⟩, memory, code, vjd, gas, running, message, output, rd, state,
    substate, error⟩
  rcases stk with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp [popWord, Stack.pop, bind, Except.bind, chargeGas, GasMeter.charge, pure, Except.pure,
      pushWord, Stack.push, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, advance,
      $[$ds:ident],*] at h <;>
    (repeat' (first | (split_ifs at h <;> (try simp at h)) | (split at h <;> (try simp at h)))) <;>
    (try subst h) <;> rfl))

theorem unaryOp_keeps {cost : Nat} {f : U256 → U256} :
    FixedKeepsError (unaryOp (fork := fork) cost f) := by
  keeps_tac [unaryOp]
theorem binaryOp_keeps {cost : Nat} {f : U256 → U256 → U256} :
    FixedKeepsError (binaryOp (fork := fork) cost f) := by keeps_tac [binaryOp]
theorem ternaryOp_keeps {cost : Nat} {f : U256 → U256 → U256 → U256} :
    FixedKeepsError (ternaryOp (fork := fork) cost f) := by keeps_tac [ternaryOp]
theorem popStep_keeps : FixedKeepsError (popStep (fork := fork)) := by keeps_tac [popStep]
theorem stopStep_keeps : FixedKeepsError (stopStep (fork := fork)) := by keeps_tac [stopStep]
theorem jumpStep_keeps : FixedKeepsError (jumpStep (fork := fork)) := by keeps_tac [jumpStep]
theorem jumpiStep_keeps : FixedKeepsError (jumpiStep (fork := fork)) := by keeps_tac [jumpiStep]
theorem jumpdestStep_keeps : FixedKeepsError (jumpdestStep (fork := fork)) := by keeps_tac [jumpdestStep]
theorem tstoreStep_keeps : FixedKeepsError (tstoreStep (fork := fork)) := by keeps_tac [tstoreStep]
theorem tloadStep_keeps : FixedKeepsError (tloadStep (fork := fork)) := by keeps_tac [tloadStep]
theorem readFrame_keeps {cost : Nat} {value : Evm fork Nat → U256} :
    FixedKeepsError (readFrame cost value) := by keeps_tac [readFrame]
theorem readNumber_keeps {cost : Nat} {value : Evm fork Nat → Nat} :
    FixedKeepsError (readNumber cost value) := by keeps_tac [readNumber, readFrame]
theorem selfbalance_keeps {cost : Nat} {value : Evm fork Nat → U256} :
    FixedKeepsError fun evm =>
      readFrame cost value (recordAccountRead evm evm.message.currentTarget) :=
  fun evm after h =>
    readFrame_keeps (recordAccountRead evm evm.message.currentTarget) after h
theorem calldataloadStep_keeps : FixedKeepsError (calldataloadStep (fork := fork)) := by
  keeps_tac [calldataloadStep]
theorem blockhashStep_keeps : FixedKeepsError (blockhashStep (fork := fork)) := by
  keeps_tac [blockhashStep]
theorem blobhashStep_keeps {h : .dencun ≤ fork} : FixedKeepsError (blobhashStep (fork := fork) h) := by
  keeps_tac [blobhashStep]
theorem expStep_keeps : FixedKeepsError (expStep (Meter := Nat) fork) := by keeps_tac [expStep]
theorem pushN_keeps {n : Fin 33} : FixedKeepsError (pushN (fork := fork) n) := by keeps_tac [pushN]
theorem dupN_keeps {n : Fin 16} : FixedKeepsError (dupN (fork := fork) n) := by keeps_tac [dupN]
theorem swapN_keeps {n : Fin 16} : FixedKeepsError (swapN (fork := fork) n) := by keeps_tac [swapN]

/-- A run that fails exactly by `FixedFailsIff` for `n` fails exactly so for any number equal to `n`. -/
theorem fails_of_eq {run : Evm fork Nat → Except EvmError (Evm fork Nat)} {k l n m : Nat}
    {cond : Expr} (h : FixedFailsIff run k l (.num n) cond) (e : n = m) :
    FixedFailsIff run k l (.num m) cond :=
  e ▸ h

/-- An opcode whose instruction keeps the frame's error and fails exactly by `FixedFailsIff` halts
exactly when its gas left is below `need` or `cond` holds. -/
theorem fixed_haltsIff_of_instruction {op : Op} {need cond : Expr} {k l : Nat} (since : op.since ≤ fork)
    (haddr : addressOperand op = fun _ => false)
    (h : ∃ run, instruction (Meter := Nat) fork op = some run ∧ FixedKeepsError run ∧
      FixedFailsIff run k l need cond)
    (hk : ∀ imm, op.stackWords imm = some (k, l)) :
    HaltsIff fork op need cond := by
  obtain ⟨run, hrun, hkeep, hfail⟩ := h
  refine ⟨since, ?_⟩
  intro evm hpc hop _ hnone hfits habort
  obtain ⟨t, l', hw, ht, hl⟩ := hfits
  rw [hk] at hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hw
  have hstep : step fork evm = (StepResult.next <$> run evm) := by
    simp only [step, stepWith, hpc, dite_true, hop, hrun, id]
  rw [hstep] at habort ⊢
  have hab : ∀ e, run evm = .error e → e.aborts = false :=
    fun e he => habort e (by rw [he]; rfl)
  rw [haddr, ← hfail evm ht hl hab]
  cases hr : run evm with
  | error e =>
    simp only [Functor.map, Except.map]
    exact ⟨fun _ => ⟨e, rfl⟩, fun _ => .inl ⟨e, rfl, hab e hr⟩⟩
  | ok a =>
    simp only [Functor.map, Except.map]
    constructor
    · rintro (⟨e, he, -⟩ | ⟨after, e, he, herr, -⟩)
      · cases he
      · cases he
        rw [hkeep evm _ hr, hnone] at herr
        cases herr
    · rintro ⟨e, he⟩; cases he

/-- The error condition of each opcode of `fixedCost`: JUMP to a position that is no jump
destination, JUMPI that would jump to one, TSTORE in a static frame, and none for the others. -/
def fixedCond : Op → Expr
  | .jump => .not (.term (.app .jumpdest (.operand 0)))
  | .jumpi => .and (.ne (.term (.operand 1)) (.num 0)) (.not (.term (.app .jumpdest (.operand 0))))
  | .tstore => .term .static
  | _ => .num 0

/-- The gas that each opcode of `fixedCost` needs at `gasFork`, its cost, and its own error
condition, and none for the other opcodes. -/
def fixedHalt (op : Op) : Option (Expr × Expr) :=
  (fixedCost op).map fun need => (need, fixedCond op)

/-- Both expressions of each opcode's error condition name only operands of the opcode. -/
theorem fixedHalt_wellFormed {op : Op} {need cond : Expr} (h : fixedHalt op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧
      cond.WellFormed ((inputs op).getD []).length := by
  cases op <;> simp only [fixedHalt, fixedCost, Option.map_some, Option.map_none,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp [fixedCond, Expr.WellFormed, Term.WellFormed, expCost, inputs]

/-- Each opcode of `fixedCost` halts at `gasFork` exactly when its gas left is below its cost or
its own error condition holds. -/
theorem fixedHalt_iff {op : Op} {need cond : Expr} (h : fixedHalt op = some (need, cond)) :
    HaltsIff gasFork op need cond := by
  cases op <;> simp only [fixedHalt, fixedCost, Option.map_some, Option.map_none,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq, fixedCond] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    refine fixed_haltsIff_of_instruction (by first | decide | (rename_i n; revert n; decide)) rfl
      ⟨_, rfl, ?_, ?_⟩ (fun _ => rfl) <;>
    -- Each lemma is tried reducibly, so that a lemma about another instruction fails fast.
    --
    -- BLOBHASH's instruction holds a proof that the fork is from Dencun, whose type matches
    -- only up to unfolding `gasFork`, so its lemmas come last, at default transparency.
    first
    | (with_reducible first
        | exact unaryOp_keeps
        | exact binaryOp_keeps
        | exact ternaryOp_keeps
        | exact popStep_keeps
        | exact pushN_keeps
        | exact dupN_keeps
        | exact swapN_keeps
        | exact stopStep_keeps
        | exact jumpStep_keeps
        | exact jumpiStep_keeps
        | exact jumpdestStep_keeps
        | exact readFrame_keeps
        | exact readNumber_keeps
        | exact selfbalance_keeps
        | exact calldataloadStep_keeps
        | exact blockhashStep_keeps
        | exact tloadStep_keeps
        | exact tstoreStep_keeps
        | exact expStep_keeps
        | exact expStep_fails)
    | exact blobhashStep_keeps
    | ((with_reducible first
          | apply fails_of_eq unaryOp_fails
          | apply fails_of_eq binaryOp_fails
          | apply fails_of_eq ternaryOp_fails
          | apply fails_of_eq popStep_fails
          | apply fails_of_eq pushN_fails
          | apply fails_of_eq dupN_fails
          | apply fails_of_eq swapN_fails
          | apply fails_of_eq stopStep_fails
          | apply fails_of_eq jumpStep_fails
          | apply fails_of_eq jumpiStep_fails
          | apply fails_of_eq jumpdestStep_fails
          | apply fails_of_eq readFrame_fails
          | apply fails_of_eq readNumber_fails
          | apply fails_of_eq selfbalance_fails
          | apply fails_of_eq calldataloadStep_fails
          | apply fails_of_eq blockhashStep_fails
          | apply fails_of_eq tloadStep_fails
          | apply fails_of_eq tstoreStep_fails); rfl)
    | (apply fails_of_eq blobhashStep_fails; rfl)

end EvmComputer.Gas
