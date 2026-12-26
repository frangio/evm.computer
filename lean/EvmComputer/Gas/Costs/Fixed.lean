module

public import EvmComputer.Gas.Steps
public import EvmComputer.Operands

/-!
# Fixed costs

The opcodes that pay one price at a fork, whatever the frame, and EXP, which pays a price for
each byte of its exponent. Each price is read from EthLib's tables, and the proofs show that the
interpreter charges exactly that.

TSTORE in a static frame pays its price and fails; `Means` speaks only of steps that go on, so its
cost is the price too.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [ExactGasMeter Meter]

/-! ## Instructions -/

theorem binaryOp_takes {cost : Nat} {f : U256 → U256 → U256} :
    TakesExactly (binaryOp (fork := fork) (Meter := Meter) cost f) cost := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e4).gas = e4.gas from rfl, pushWord_gas h4, chargeGas_held h3,
    popWord_gas h2, popWord_gas h1]

theorem ternaryOp_takes {cost : Nat} {f : U256 → U256 → U256 → U256} :
    TakesExactly (ternaryOp (fork := fork) (Meter := Meter) cost f) cost := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e5).gas = e5.gas from rfl, pushWord_gas h5, chargeGas_held h4,
    popWord_gas h3, popWord_gas h2, popWord_gas h1]

theorem popStep_takes : TakesExactly (popStep (fork := fork) (Meter := Meter)) OPCODE_POP := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e2).gas = e2.gas from rfl, chargeGas_held h2, popWord_gas h1]

/-- PUSHn pays its price in EthLib's table. -/
theorem pushN_takes {n : Fin 33} :
    TakesExactly (pushN (fork := fork) (Meter := Meter) n) (Op.constantGas fork (.push n)) := by
  have : (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH) = Op.constantGas fork (.push n) := by
    show _ = if n = 0 then OPCODE_PUSH0 else OPCODE_PUSH
    by_cases h : n = 0 <;> simp [h]
  rw [← this]
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e2 (1 + n)).gas = e2.gas from rfl, pushWord_gas h2, chargeGas_held h1]

theorem dupN_takes {n : Fin 16} :
    TakesExactly (dupN (fork := fork) (Meter := Meter) n) OPCODE_DUP := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
    cases h
    rw [show (advance e2).gas = e2.gas from rfl, pushWord_gas h2, chargeGas_held h1]

theorem swapN_takes {n : Fin 16} :
    TakesExactly (swapN (fork := fork) (Meter := Meter) n) OPCODE_SWAP := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
    · cases h; have h1 := chargeGas_held h1; exact h1
  · cases h

omit [ExactGasMeter Meter] in
/-- STOP charges nothing. -/
theorem stopStep_takes : TakesExactly (stopStep (fork := fork) (Meter := Meter)) 0 := by
  intro evm after h
  cases h
  simp [advance]

theorem jumpStep_takes : TakesExactly (jumpStep (fork := fork) (Meter := Meter)) OPCODE_JUMP := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h; rw [chargeGas_held h2, popWord_gas h1]
  · cases h

theorem jumpiStep_takes : TakesExactly (jumpiStep (fork := fork) (Meter := Meter)) OPCODE_JUMPI := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  have h3 := chargeGas_held h3
  rw [popWord_gas h2, popWord_gas h1] at h3
  split at h
  · cases h; exact h3
  · split at h
    · cases h; exact h3
    · cases h

theorem jumpdestStep_takes :
    TakesExactly (jumpdestStep (fork := fork) (Meter := Meter)) OPCODE_JUMPDEST := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  cases h
  have h1 := chargeGas_held h1
  exact h1

theorem readFrame_takes {cost : Nat} {value : Evm fork Meter → U256} :
    TakesExactly (readFrame cost value) cost := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e2).gas = e2.gas from rfl, pushWord_gas h2, chargeGas_held h1]

theorem readNumber_takes {cost : Nat} {value : Evm fork Meter → Nat} :
    TakesExactly (readNumber cost value) cost := by
  intro evm after h
  unfold readNumber at h
  split at h
  · exact readFrame_takes evm after h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h

/-- SELFBALANCE records a read of the running account, which leaves the gas, then reads its
balance. -/
theorem selfbalance_takes {cost : Nat} {value : Evm fork Meter → U256} :
    TakesExactly (fun evm => readFrame cost value (recordAccountRead evm evm.message.currentTarget))
      cost :=
  fun evm after h => readFrame_takes (recordAccountRead evm evm.message.currentTarget) after h

theorem calldataloadStep_takes :
    TakesExactly (calldataloadStep (fork := fork) (Meter := Meter)) OPCODE_CALLDATALOAD := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3, chargeGas_held h2, popWord_gas h1]

theorem blockhashStep_takes :
    TakesExactly (blockhashStep (fork := fork) (Meter := Meter)) OPCODE_BLOCKHASH := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3, chargeGas_held h2, popWord_gas h1]

theorem blobhashStep_takes {h : .dencun ≤ fork} :
    TakesExactly (blobhashStep (fork := fork) (Meter := Meter) h) OPCODE_BLOBHASH := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3, chargeGas_held h2, popWord_gas h1]

theorem tloadStep_takes : TakesExactly (tloadStep (fork := fork) (Meter := Meter)) OPCODE_TLOAD := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3, chargeGas_held h2, popWord_gas h1]

/-- TSTORE pays its price; in a static frame it then fails, which is no step that goes on. -/
theorem tstoreStep_takes :
    TakesExactly (tstoreStep (fork := fork) (Meter := Meter)) OPCODE_TSTORE := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    rw [show (advance { e3 with state := _ }).gas = e3.gas from rfl, chargeGas_held h3,
      popWord_gas h2, popWord_gas h1]

/-- EthLib's count of the bytes of a word is `⌈log256(x + 1)⌉`. -/
theorem exponentBytes_eq_clog (x : U256) : exponentBytes x = Nat.clog 256 (x.toNat + 1) := by
  unfold exponentBytes Nat.ceilDiv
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
      have h1 : 2 ^ (8 * ((n.log2 + 1 + 8 - 1) / 8 - 1)) ≤ 2 ^ n.log2 :=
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
    have : 2 ^ bitLength n ≤ 2 ^ (8 * ((bitLength n + 8 - 1) / 8)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- EXP pays its base price, and its price per byte of the exponent. -/
theorem expStep_takes :
    TakesBy (expStep (Meter := Meter) fork) fun evm =>
      (expCost fork).eval (envOf (addressOperand .exp) evm 0) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨x, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hx : evm.stack.val.getD 1 0 = x := by rw [popWord_stack h1, popWord_stack h2]; rfl
  rw [show (advance e4).gas = e4.gas from rfl, pushWord_gas h4, chargeGas_held h3,
    popWord_gas h2, popWord_gas h1]
  simp only [expCost, Expr.eval, envOf, Term.value, addressOperand, Bool.false_eq_true,
    ite_false, hx, exponentBytes_eq_clog]
  push_cast
  rfl

omit [ExactGasMeter Meter] in
/-- An instruction that takes `n` takes any number equal to `n`. -/
theorem takes_of_eq {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {n m : Nat}
    (h : TakesExactly run n) (e : n = m) : TakesExactly run m :=
  e ▸ h

/-! ## The costs -/

/-- Each fixed cost names only operands of its opcode. -/
theorem fixedCost_wellFormed {op : Op} {e : Expr} (h : fixedCost fork op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  cases op <;> cases h
  case exp => simp [Expr.WellFormed, Term.WellFormed, expCost, inputs]
  all_goals exact trivial

/-- Each fixed cost is what EthLib's interpreter takes at a fork that has the opcode. -/
theorem fixedCost_means {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : fixedCost fork op = some e) : Means fork op e Meter := by
  cases op <;> cases h
  case prevrandao =>
    -- It reads the difficulty before Paris, at the same price.
    by_cases paris : .paris ≤ fork
    · exact means_of_instruction since ⟨_, by instruction_from paris, readFrame_takes⟩
    · exact means_of_instruction since ⟨_, by instruction_from paris, readNumber_takes⟩
  all_goals
    refine means_of_instruction since ⟨_, by instruction_from since, ?_⟩
    first
    | with_reducible exact expStep_takes
    | (simp only [Expr.eval]
       -- Each lemma is tried reducibly, so that a lemma about another instruction fails fast.
       --
       -- BLOBHASH's instruction holds a proof that the fork is from Dencun, whose type matches
       -- only up to unfolding `Op.since`, so its lemma comes last, at default transparency.
       first
       | with_reducible first
         | apply takes_of_eq binaryOp_takes
         | apply takes_of_eq readFrame_takes
         | apply takes_of_eq readNumber_takes
         | apply takes_of_eq unaryOp_takes
         | apply takes_of_eq ternaryOp_takes
         | apply takes_of_eq popStep_takes
         | apply takes_of_eq pushN_takes
         | apply takes_of_eq dupN_takes
         | apply takes_of_eq swapN_takes
         | apply takes_of_eq stopStep_takes
         | apply takes_of_eq jumpStep_takes
         | apply takes_of_eq jumpiStep_takes
         | apply takes_of_eq jumpdestStep_takes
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
abbrev FixedFailsIff (run : Evm fork Meter → Except EvmError (Evm fork Meter)) (k l : Nat)
    (need cond : Expr) : Prop :=
  ∀ evm : Evm fork Meter, k ≤ evm.stack.val.length → evm.stack.val.length - k + l ≤ 1024 →
    (∀ e, run evm = .error e → e.aborts = false) →
    ((∃ e, run evm = .error e) ↔ (GasMeter.gasLeft evm.gas : Int) < need.eval (envOf (fun _ => false) evm 0) ∨
      cond.eval (envOf (fun _ => false) evm 0) ≠ 0)

/-- A word is 0 exactly when its number is. -/
theorem word_toNat_eq_zero (b : U256) : b.toNat = 0 ↔ b = 0#256 := by
  rw [BitVec.toNat_eq]; simp

private theorem ok_bind {ε α β : Type} {a : α} {f : α → Except ε β} :
    ((.ok a : Except ε α) >>= f) = f a := rfl

private theorem iff_of_lt {P : Prop} {a b : Nat} (h : P ↔ a < b) :
    P ↔ (a : Int) < (b : Int) ∨ ((0 : Nat) : Int) ≠ 0 := by
  simp only [Int.natCast_zero, ne_eq, not_true_eq_false, or_false, Int.ofNat_lt]
  exact h

omit [GasMeter Meter] [ExactGasMeter Meter] in
private theorem popWord_eq_ok {evm : Evm fork Meter} (h : 0 < evm.stack.val.length) :
    ∃ x rest, ∃ hr : rest.length ≤ STACK_LIMIT,
      evm.stack.val = x :: rest ∧
      popWord evm = .ok (x, { evm with stack := ⟨rest, hr⟩ }) := by
  rcases evm with ⟨pc, ⟨_ | ⟨x, rest⟩, hstk⟩, memory, code, vjd, gas, running, message, output,
    rd, state, substate, error⟩
  · cases h
  · exact ⟨x, rest, Nat.le_of_succ_le hstk, rfl, rfl⟩

private theorem chargeGas_bind_error_iff {evm : Evm fork Meter} {cost : Nat}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} :
    (∃ e, (chargeGas evm cost >>= f) = .error e) ↔
      GasMeter.gasLeft evm.gas < cost ∨ ∃ e, f { evm with gas := paid evm.gas cost } = .error e := by
  simp only [chargeGas, ExactGasMeter.charge_eq, bind, Except.bind, pure, Except.pure]
  split_ifs with h
  · exact ⟨fun _ => .inl h, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun he => .inr he, fun | .inl h' => absurd h' h | .inr he => he⟩

omit [GasMeter Meter] [ExactGasMeter Meter] in
private theorem pushWord_eq_ok {evm : Evm fork Meter} {x : U256}
    (h : evm.stack.val.length < 1024) :
    ∃ after, pushWord evm x = .ok after := by
  have hne : evm.stack.val.length ≠ STACK_LIMIT := Nat.ne_of_lt h
  simp only [pushWord, Stack.push, bind, Except.bind, pure, Except.pure, hne]
  exact ⟨_, rfl⟩

private theorem chargeGas_push_fails {evm : Evm fork Meter} {cost : Nat}
    {val : Evm fork Meter → U256} {step : Nat} (h : evm.stack.val.length < 1024) :
    (∃ e, (chargeGas evm cost >>= fun e1 =>
        pushWord e1 (val e1) >>= fun e2 => pure (advance e2 step)) = .error e) ↔
      GasMeter.gasLeft evm.gas < cost := by
  rw [chargeGas_bind_error_iff]
  constructor
  · rintro (hlt | ⟨e, he⟩)
    · exact hlt
    · obtain ⟨e2, hp⟩ := pushWord_eq_ok (evm := { evm with gas := paid evm.gas cost }) (x := val _) h
      rw [hp, ok_bind] at he
      cases he
  · exact .inl

private theorem chargeGas_pure_fails {evm : Evm fork Meter} {cost : Nat}
    {f : Evm fork Meter → Evm fork Meter} :
    (∃ e, (chargeGas evm cost >>= fun e1 => pure (f e1)) = .error e) ↔ GasMeter.gasLeft evm.gas < cost := by
  rw [chargeGas_bind_error_iff]
  constructor
  · rintro (hlt | ⟨_, he⟩)
    · exact hlt
    · cases he
  · exact .inl

theorem unaryOp_fails {cost : Nat} {f : U256 → U256} :
    FixedFailsIff (unaryOp (fork := fork) (Meter := Meter) cost f) 1 1 (.num cost) (.num 0) := by
  intro evm hk hl _
  obtain ⟨x, rest, hr, hs, hp⟩ := popWord_eq_ok (evm := evm) (by omega)
  unfold unaryOp
  rw [hp, ok_bind]; dsimp only
  exact iff_of_lt (chargeGas_push_fails (val := fun _ => f x) (step := 1)
    (by show rest.length < 1024; rw [hs] at hl; simp at hl; omega))

theorem binaryOp_fails {cost : Nat} {f : U256 → U256 → U256} :
    FixedFailsIff (binaryOp (fork := fork) (Meter := Meter) cost f) 2 1 (.num cost) (.num 0) := by
  intro evm hk hl _
  obtain ⟨x, r1, hr1, hs1, hp1⟩ := popWord_eq_ok (evm := evm) (by omega)
  obtain ⟨y, r2, hr2, hs2, hp2⟩ := popWord_eq_ok (evm := { evm with stack := ⟨r1, hr1⟩ })
    (by show 0 < r1.length; rw [hs1] at hk; simp at hk; omega)
  unfold binaryOp
  rw [hp1, ok_bind]; dsimp only; rw [hp2, ok_bind]; dsimp only
  exact iff_of_lt (chargeGas_push_fails (val := fun _ => f x y) (step := 1)
    (by show r2.length < 1024; rw [hs1] at hl; simp only at hs2; rw [hs2] at hl; simp at hl; omega))

theorem ternaryOp_fails {cost : Nat} {f : U256 → U256 → U256 → U256} :
    FixedFailsIff (ternaryOp (fork := fork) (Meter := Meter) cost f) 3 1 (.num cost) (.num 0) := by
  intro evm hk hl _
  obtain ⟨x, r1, hr1, hs1, hp1⟩ := popWord_eq_ok (evm := evm) (by omega)
  obtain ⟨y, r2, hr2, hs2, hp2⟩ := popWord_eq_ok (evm := { evm with stack := ⟨r1, hr1⟩ })
    (by show 0 < r1.length; rw [hs1] at hk; simp at hk; omega)
  obtain ⟨z, r3, hr3, hs3, hp3⟩ := popWord_eq_ok (evm := { evm with stack := ⟨r2, hr2⟩ })
    (by show 0 < r2.length; rw [hs1] at hk; simp only at hs2; rw [hs2] at hk; simp at hk; omega)
  unfold ternaryOp
  rw [hp1, ok_bind]; dsimp only; rw [hp2, ok_bind]; dsimp only; rw [hp3, ok_bind]; dsimp only
  exact iff_of_lt (chargeGas_push_fails (val := fun _ => f x y z) (step := 1)
    (by show r3.length < 1024; rw [hs1] at hl; simp only at hs2 hs3; rw [hs2, hs3] at hl; simp at hl; omega))

theorem popStep_fails : FixedFailsIff (popStep (fork := fork) (Meter := Meter)) 1 0 (.num OPCODE_POP) (.num 0) := by
  intro evm hk _ _
  obtain ⟨_, _, _, _, hp⟩ := popWord_eq_ok (evm := evm) (by omega)
  unfold popStep
  rw [hp, ok_bind]; dsimp only
  exact iff_of_lt chargeGas_pure_fails

omit [ExactGasMeter Meter] in
theorem stopStep_fails : FixedFailsIff (stopStep (fork := fork) (Meter := Meter)) 0 0 (.num 0) (.num 0) := by
  intro evm _ _ _
  simp only [stopStep, Expr.eval, Int.natCast_zero, ne_eq, not_true_eq_false, or_false]
  constructor
  · rintro ⟨_, h⟩; cases h
  · intro h; omega

theorem jumpStep_fails : FixedFailsIff (jumpStep (fork := fork) (Meter := Meter)) 1 0 (.num OPCODE_JUMP)
    (.not (.term (.app .jumpdest (.operand 0)))) := by
  intro evm hk _ _
  obtain ⟨x, _, _, hs, hp⟩ := popWord_eq_ok (evm := evm) (by omega)
  unfold jumpStep
  rw [hp, ok_bind]; dsimp only
  rw [chargeGas_bind_error_iff]
  simp only [Expr.eval, envOf, Term.value, Fn.value, bit, ofBool, hs, List.getD_cons_zero]
  by_cases h : isValidJumpDest evm.validJumpDestinations x.toNat = true
  · simp [h, pure, Except.pure]
  · simp [h, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]

theorem jumpiStep_fails : FixedFailsIff (jumpiStep (fork := fork) (Meter := Meter)) 2 0 (.num OPCODE_JUMPI)
    (.and (.ne (.term (.operand 1)) (.num 0)) (.not (.term (.app .jumpdest (.operand 0))))) := by
  intro evm hk _ _
  obtain ⟨x, r1, hr1, hs1, hp1⟩ := popWord_eq_ok (evm := evm) (by omega)
  obtain ⟨y, _, _, hs2, hp2⟩ := popWord_eq_ok (evm := { evm with stack := ⟨r1, hr1⟩ })
    (by show 0 < r1.length; rw [hs1] at hk; simp at hk; omega)
  unfold jumpiStep
  rw [hp1, ok_bind]; dsimp only; rw [hp2, ok_bind]; dsimp only
  rw [chargeGas_bind_error_iff]
  simp only at hs2
  simp only [Expr.eval, envOf, Term.value, Fn.value, bit, ofBool, hs1, hs2,
    List.getD_cons_zero, List.getD_cons_succ, Int.ofNat_eq_zero]
  by_cases hy : y = 0#256
  · simp [hy, pure, Except.pure]
  · by_cases hj : isValidJumpDest evm.validJumpDestinations x.toNat = true
    · simp [hy, hj, pure, Except.pure]
    · simp [hy, hj, word_toNat_eq_zero, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]

theorem tstoreStep_fails : FixedFailsIff (tstoreStep (fork := fork) (Meter := Meter)) 2 0 (.num OPCODE_TSTORE)
    (.term .static) := by
  intro evm hk _ _
  obtain ⟨_, r1, hr1, hs1, hp1⟩ := popWord_eq_ok (evm := evm) (by omega)
  obtain ⟨_, _, _, _, hp2⟩ := popWord_eq_ok (evm := { evm with stack := ⟨r1, hr1⟩ })
    (by show 0 < r1.length; rw [hs1] at hk; simp at hk; omega)
  unfold tstoreStep
  rw [hp1, ok_bind]; dsimp only; rw [hp2, ok_bind]; dsimp only
  rw [chargeGas_bind_error_iff]
  simp only [Expr.eval, envOf, Term.value, bit]
  by_cases hs : evm.message.isStatic = true
  · simp [hs, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]
  · simp [hs, pure, Except.pure]

theorem readFrame_fails {cost : Nat} {value : Evm fork Meter → U256} :
    FixedFailsIff (readFrame cost value) 0 1 (.num cost) (.num 0) := by
  intro evm _ hl _
  exact iff_of_lt (chargeGas_push_fails (val := value) (step := 1) (by omega))

theorem readNumber_fails {cost : Nat} {value : Evm fork Meter → Nat} :
    FixedFailsIff (readNumber cost value) 0 1 (.num cost) (.num 0) := by
  intro evm _ hl hab
  unfold readNumber at hab ⊢
  split_ifs at hab ⊢
  · exact readFrame_fails evm (Nat.zero_le _) hl hab
  · cases hcg : chargeGas evm cost with
    | error e =>
      have : GasMeter.gasLeft evm.gas < cost := by
        simp only [chargeGas, ExactGasMeter.charge_eq, bind, Except.bind] at hcg
        by_contra hn; simp [hn, pure, Except.pure] at hcg
      simp [bind, Except.bind, Expr.eval, this]
    | ok e =>
      simp [hcg, bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw,
        EvmError.aborts] at hab

theorem selfbalance_fails {cost : Nat} {value : Evm fork Meter → U256} :
    FixedFailsIff (fun evm => readFrame cost value (recordAccountRead evm evm.message.currentTarget)) 0 1
      (.num cost) (.num 0) :=
  fun evm hk hl hab =>
    readFrame_fails (recordAccountRead evm evm.message.currentTarget) hk hl hab

theorem jumpdestStep_fails :
    FixedFailsIff (jumpdestStep (fork := fork) (Meter := Meter)) 0 0 (.num OPCODE_JUMPDEST) (.num 0) := by
  intro evm _ _ _
  exact iff_of_lt chargeGas_pure_fails

theorem calldataloadStep_fails :
    FixedFailsIff (calldataloadStep (fork := fork) (Meter := Meter)) 1 1 (.num OPCODE_CALLDATALOAD) (.num 0) := by
  intro evm hk hl _
  obtain ⟨x, rest, hr, hs, hp⟩ := popWord_eq_ok (evm := evm) (by omega)
  unfold calldataloadStep
  rw [hp, ok_bind]; dsimp only
  exact iff_of_lt (chargeGas_push_fails (step := 1)
    (by show rest.length < 1024; rw [hs] at hl; simp at hl; omega))

theorem blockhashStep_fails :
    FixedFailsIff (blockhashStep (fork := fork) (Meter := Meter)) 1 1 (.num OPCODE_BLOCKHASH) (.num 0) := by
  intro evm hk hl _
  obtain ⟨x, rest, hr, hs, hp⟩ := popWord_eq_ok (evm := evm) (by omega)
  unfold blockhashStep
  rw [hp, ok_bind]; dsimp only
  exact iff_of_lt (chargeGas_push_fails (step := 1)
    (by show rest.length < 1024; rw [hs] at hl; simp at hl; omega))

theorem blobhashStep_fails {h : .dencun ≤ fork} :
    FixedFailsIff (blobhashStep (fork := fork) (Meter := Meter) h) 1 1 (.num OPCODE_BLOBHASH) (.num 0) := by
  intro evm hk hl _
  obtain ⟨x, rest, hr, hs, hp⟩ := popWord_eq_ok (evm := evm) (by omega)
  unfold blobhashStep
  rw [hp, ok_bind]; dsimp only
  exact iff_of_lt (chargeGas_push_fails (step := 1)
    (by show rest.length < 1024; rw [hs] at hl; simp at hl; omega))

theorem tloadStep_fails :
    FixedFailsIff (tloadStep (fork := fork) (Meter := Meter)) 1 1 (.num OPCODE_TLOAD) (.num 0) := by
  intro evm hk hl _
  obtain ⟨x, rest, hr, hs, hp⟩ := popWord_eq_ok (evm := evm) (by omega)
  unfold tloadStep
  rw [hp, ok_bind]; dsimp only
  exact iff_of_lt (chargeGas_push_fails (step := 1)
    (by show rest.length < 1024; rw [hs] at hl; simp at hl; omega))

theorem expStep_fails :
    FixedFailsIff (expStep (Meter := Meter) fork) 2 1 (expCost fork) (.num 0) := by
  intro evm hk hl _
  obtain ⟨x, r1, hr1, hs1, hp1⟩ := popWord_eq_ok (evm := evm) (by omega)
  obtain ⟨y, r2, hr2, hs2, hp2⟩ := popWord_eq_ok (evm := { evm with stack := ⟨r1, hr1⟩ })
    (by show 0 < r1.length; rw [hs1] at hk; simp at hk; omega)
  unfold expStep
  rw [hp1, ok_bind]; dsimp only; rw [hp2, ok_bind]; dsimp only
  rw [chargeGas_push_fails (step := 1)
    (by show r2.length < 1024; rw [hs1] at hl; simp only at hs2; rw [hs2] at hl; simp at hl; omega)]
  simp only at hs2
  simp only [expCost, Expr.eval, envOf, Term.value, hs1, hs2, List.getD_cons_succ,
    List.getD_cons_zero, exponentBytes_eq_clog, Int.natCast_zero, ne_eq, not_true_eq_false,
    or_false]
  push_cast
  exact Int.ofNat_lt.symm

theorem pushN_fails {n : Fin 33} :
    FixedFailsIff (pushN (fork := fork) (Meter := Meter) n) 0 1 (.num (Op.constantGas fork (.push n))) (.num 0) := by
  have : (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH) = Op.constantGas fork (.push n) := by
    show _ = if n = 0 then OPCODE_PUSH0 else OPCODE_PUSH
    by_cases h : n = 0 <;> simp [h]
  rw [← this]
  intro evm _ hl _
  exact iff_of_lt (chargeGas_push_fails (step := 1 + n.val) (by omega))

theorem dupN_fails {n : Fin 16} :
    FixedFailsIff (dupN (fork := fork) (Meter := Meter) n) (n.val + 1) (n.val + 2) (.num OPCODE_DUP) (.num 0) := by
  intro evm hk hl _
  rcases evm with ⟨pc, ⟨stk, hstk⟩, memory, code, vjd, gas, running, message, output, rd, state,
    substate, error⟩
  simp only at hk hl ⊢
  have hget : stk[n.val]? = some stk[n.val] := List.getElem?_eq_getElem (by omega)
  simp [dupN, chargeGas, ExactGasMeter.charge_eq, bind, Except.bind, pure, Except.pure, pushWord,
    Stack.push, STACK_LIMIT, Expr.eval]
  have hne : stk.length ≠ 1024 := by omega
  split_ifs <;> simp [hget, hne] <;> omega

theorem swapN_fails {n : Fin 16} :
    FixedFailsIff (swapN (fork := fork) (Meter := Meter) n) (n.val + 2) (n.val + 2) (.num OPCODE_SWAP) (.num 0) := by
  intro evm hk hl _
  rcases evm with ⟨pc, ⟨_ | ⟨top, rest⟩, hstk⟩, memory, code, vjd, gas, running, message, output,
    rd, state, substate, error⟩
  · simp at hk
  simp only [List.length] at hk hl ⊢
  have hget : rest[n.val]? = some rest[n.val] := List.getElem?_eq_getElem (by omega)
  simp [swapN, chargeGas, ExactGasMeter.charge_eq, bind, Except.bind, pure, Except.pure, Expr.eval]
  split_ifs <;> simp [hget] <;> omega

/-- A run that goes on keeps the frame's error. -/
abbrev FixedKeepsError (run : Evm fork Meter → Except EvmError (Evm fork Meter)) : Prop :=
  ∀ evm after, run evm = .ok after → after.error = evm.error

omit [GasMeter Meter] [ExactGasMeter Meter] in
private theorem popWord_error {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : after.error = evm.error := by
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_iff.mp h; cases h; rfl

omit [GasMeter Meter] [ExactGasMeter Meter] in
private theorem pushWord_error {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) : after.error = evm.error := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h; cases h; rfl

omit [ExactGasMeter Meter] in
private theorem chargeGas_error {evm after : Evm fork Meter} {n : Nat}
    (h : chargeGas evm n = .ok after) : after.error = evm.error := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h; cases h; rfl

omit [ExactGasMeter Meter] in
theorem unaryOp_keeps {cost : Nat} {f : U256 → U256} :
    FixedKeepsError (unaryOp (fork := fork) (Meter := Meter) cost f) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h3).trans ((chargeGas_error h2).trans (popWord_error h1))

omit [ExactGasMeter Meter] in
theorem binaryOp_keeps {cost : Nat} {f : U256 → U256 → U256} :
    FixedKeepsError (binaryOp (fork := fork) (Meter := Meter) cost f) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h4).trans
    ((chargeGas_error h3).trans ((popWord_error h2).trans (popWord_error h1)))

omit [ExactGasMeter Meter] in
theorem ternaryOp_keeps {cost : Nat} {f : U256 → U256 → U256 → U256} :
    FixedKeepsError (ternaryOp (fork := fork) (Meter := Meter) cost f) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h5).trans
    ((chargeGas_error h4).trans
      ((popWord_error h3).trans ((popWord_error h2).trans (popWord_error h1))))

omit [ExactGasMeter Meter] in
theorem popStep_keeps : FixedKeepsError (popStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  exact (chargeGas_error h2).trans (popWord_error h1)

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem stopStep_keeps : FixedKeepsError (stopStep (fork := fork) (Meter := Meter)) := by
  intro evm after h; cases h; rfl

omit [ExactGasMeter Meter] in
theorem jumpStep_keeps : FixedKeepsError (jumpStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h; exact (chargeGas_error h2).trans (popWord_error h1)
  · cases h

omit [ExactGasMeter Meter] in
theorem jumpiStep_keeps : FixedKeepsError (jumpiStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  have he := (chargeGas_error h3).trans ((popWord_error h2).trans (popWord_error h1))
  split at h
  · cases h; exact he
  · split at h
    · cases h; exact he
    · cases h

omit [ExactGasMeter Meter] in
theorem jumpdestStep_keeps : FixedKeepsError (jumpdestStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  cases h; have h1 := chargeGas_error h1; exact h1

omit [ExactGasMeter Meter] in
theorem tstoreStep_keeps : FixedKeepsError (tstoreStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · cases h; exact (chargeGas_error h3).trans ((popWord_error h2).trans (popWord_error h1))

omit [ExactGasMeter Meter] in
theorem tloadStep_keeps : FixedKeepsError (tloadStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h3).trans ((chargeGas_error h2).trans (popWord_error h1))

omit [ExactGasMeter Meter] in
theorem readFrame_keeps {cost : Nat} {value : Evm fork Meter → U256} :
    FixedKeepsError (readFrame cost value) := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h2).trans (chargeGas_error h1)

omit [ExactGasMeter Meter] in
theorem readNumber_keeps {cost : Nat} {value : Evm fork Meter → Nat} :
    FixedKeepsError (readNumber cost value) := by
  intro evm after h
  unfold readNumber at h
  split at h
  · exact readFrame_keeps evm after h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h; cases h

omit [ExactGasMeter Meter] in
theorem selfbalance_keeps {cost : Nat} {value : Evm fork Meter → U256} :
    FixedKeepsError fun evm =>
      readFrame cost value (recordAccountRead evm evm.message.currentTarget) :=
  fun evm after h =>
    readFrame_keeps (recordAccountRead evm evm.message.currentTarget) after h

omit [ExactGasMeter Meter] in
theorem calldataloadStep_keeps : FixedKeepsError (calldataloadStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h3).trans ((chargeGas_error h2).trans (popWord_error h1))

omit [ExactGasMeter Meter] in
theorem blockhashStep_keeps : FixedKeepsError (blockhashStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h3).trans ((chargeGas_error h2).trans (popWord_error h1))

omit [ExactGasMeter Meter] in
theorem blobhashStep_keeps {h : .dencun ≤ fork} : FixedKeepsError (blobhashStep (fork := fork) (Meter := Meter) h) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h3).trans ((chargeGas_error h2).trans (popWord_error h1))

omit [ExactGasMeter Meter] in
theorem expStep_keeps : FixedKeepsError (expStep (Meter := Meter) fork) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h4).trans
    ((chargeGas_error h3).trans ((popWord_error h2).trans (popWord_error h1)))

omit [ExactGasMeter Meter] in
theorem pushN_keeps {n : Fin 33} : FixedKeepsError (pushN (fork := fork) (Meter := Meter) n) := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_error h2).trans (chargeGas_error h1)

omit [ExactGasMeter Meter] in
theorem dupN_keeps {n : Fin 16} : FixedKeepsError (dupN (fork := fork) (Meter := Meter) n) := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
    cases h
    exact (pushWord_error h2).trans (chargeGas_error h1)

omit [ExactGasMeter Meter] in
theorem swapN_keeps {n : Fin 16} : FixedKeepsError (swapN (fork := fork) (Meter := Meter) n) := by
  intro evm after h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
    · cases h; have h1 := chargeGas_error h1; exact h1
  · cases h

omit [ExactGasMeter Meter] in
/-- A run that fails exactly by `FixedFailsIff` for `n` fails exactly so for any number equal to `n`. -/
theorem fails_of_eq {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {k l n m : Nat}
    {cond : Expr} (h : FixedFailsIff run k l (.num n) cond) (e : n = m) :
    FixedFailsIff run k l (.num m) cond :=
  e ▸ h

omit [ExactGasMeter Meter] in
/-- An opcode whose instruction keeps the frame's error and fails exactly by `FixedFailsIff` halts
exactly when its gas left is below `need` or `cond` holds. -/
theorem fixed_haltsIff_of_instruction {op : Op} {need cond : Expr} {k l : Nat} (since : op.since ≤ fork)
    (haddr : addressOperand op = fun _ => false)
    (h : ∃ run, instruction (Meter := Meter) fork op = some run ∧ FixedKeepsError run ∧
      FixedFailsIff run k l need cond)
    (hk : ∀ imm, op.stackWords imm = some (k, l)) :
    HaltsIff fork op need cond Meter := by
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

/-- Both expressions of each opcode's error condition name only operands of the opcode. -/
theorem fixedHalt_wellFormed {op : Op} {need cond : Expr} (h : fixedHalt fork op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧
      cond.WellFormed ((inputs op).getD []).length := by
  have hneed : fixedCost fork op = some need := by
    unfold fixedHalt at h
    cases hc : fixedCost fork op with
    | none => rw [hc] at h; cases h
    | some x => rw [hc] at h; cases h; rfl
  have hcond : cond = fixedCond op := by
    unfold fixedHalt at h
    rw [hneed] at h
    cases h; rfl
  refine ⟨fixedCost_wellFormed hneed, hcond ▸ ?_⟩
  cases op with
  | jump => simp [fixedCond, Expr.WellFormed, Term.WellFormed, inputs]
  | jumpi => simp [fixedCond, Expr.WellFormed, Term.WellFormed, inputs]
  | tstore => simp [fixedCond, Expr.WellFormed, Term.WellFormed, inputs]
  | _ => exact trivial

/-- Each opcode of `fixedCost` halts, at a fork that has it, exactly when its gas left is below its
cost or its own error condition holds. -/
theorem fixedHalt_iff {op : Op} {need cond : Expr} (since : op.since ≤ fork)
    (h : fixedHalt fork op = some (need, cond)) : HaltsIff fork op need cond Meter := by
  cases op <;> cases h
  case prevrandao =>
    by_cases paris : .paris ≤ fork
    · exact fixed_haltsIff_of_instruction since rfl
        ⟨_, by instruction_from paris, readFrame_keeps, readFrame_fails⟩ (fun _ => rfl)
    · exact fixed_haltsIff_of_instruction since rfl
        ⟨_, by instruction_from paris, readNumber_keeps, readNumber_fails⟩ (fun _ => rfl)
  all_goals
    refine fixed_haltsIff_of_instruction since rfl
      ⟨_, by instruction_from since, ?_, ?_⟩ (fun _ => rfl)
  all_goals
    first
    | (with_reducible first
        | exact binaryOp_keeps
        | exact readFrame_keeps
        | exact readNumber_keeps
        | exact unaryOp_keeps
        | exact ternaryOp_keeps
        | exact popStep_keeps
        | exact pushN_keeps
        | exact dupN_keeps
        | exact swapN_keeps
        | exact stopStep_keeps
        | exact jumpStep_keeps
        | exact jumpiStep_keeps
        | exact jumpdestStep_keeps
        | exact selfbalance_keeps
        | exact calldataloadStep_keeps
        | exact blockhashStep_keeps
        | exact tloadStep_keeps
        | exact tstoreStep_keeps
        | exact expStep_keeps)
    | (dsimp only [fixedCond]
       first
       | with_reducible exact expStep_fails
       | ((with_reducible first
            | apply fails_of_eq binaryOp_fails
            | apply fails_of_eq readFrame_fails
            | apply fails_of_eq readNumber_fails
            | apply fails_of_eq unaryOp_fails
            | apply fails_of_eq ternaryOp_fails
            | apply fails_of_eq popStep_fails
            | apply fails_of_eq pushN_fails
            | apply fails_of_eq dupN_fails
            | apply fails_of_eq swapN_fails
            | apply fails_of_eq stopStep_fails
            | apply fails_of_eq jumpStep_fails
            | apply fails_of_eq jumpiStep_fails
            | apply fails_of_eq jumpdestStep_fails
            | apply fails_of_eq selfbalance_fails
            | apply fails_of_eq calldataloadStep_fails
            | apply fails_of_eq blockhashStep_fails
            | apply fails_of_eq tloadStep_fails
            | apply fails_of_eq tstoreStep_fails); rfl)
       | (apply fails_of_eq blobhashStep_fails; rfl))
    | exact blobhashStep_keeps

end EvmComputer.Gas
