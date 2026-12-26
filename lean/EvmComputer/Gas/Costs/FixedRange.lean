module

public import EvmComputer.Gas.Costs.Fixed
public import EvmComputer.Gas.Range

/-!
# Least and greatest gas of the fixed costs

Each opcode of `fixedCost` that pays one price takes exactly that price, at least and at most.
EXP takes its base price for an exponent of 0, and its base price and 32 times its price per byte
for the greatest exponent, `2^256 − 1`.
-/

public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

variable {fork : Fork}

/-! ## Instructions that do not abort -/

private theorem bind_error_cases {α β : Type} {x : Except EvmError α} {f : α → Except EvmError β}
    {e : EvmError} (h : (x >>= f) = .error e) :
    x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => cases h; exact .inl rfl
  | ok a => exact .inr ⟨a, rfl, h⟩

private theorem bind_noAbort {α β : Type} {x : Except EvmError α} {f : α → Except EvmError β}
    (hx : ∀ e, x = .error e → e.aborts = false)
    (hf : ∀ a e, f a = .error e → e.aborts = false)
    {e : EvmError} (h : (x >>= f) = .error e) : e.aborts = false := by
  rcases bind_error_cases h with h1 | ⟨a, -, h2⟩
  · exact hx e h1
  · exact hf a e h2

private theorem pure_noAbort {α : Type} {a : α} {e : EvmError}
    (h : (pure a : Except EvmError α) = .error e) : e.aborts = false := by
  cases h

private theorem popWord_noAbort {evm : Evm fork Nat} {e : EvmError}
    (h : popWord evm = .error e) : e.aborts = false := by
  rcases bind_error_cases h with h1 | ⟨⟨_, _⟩, -, h2⟩
  · cases hs : evm.stack with
    | mk stk _ => cases stk <;> simp only [Stack.pop, hs] at h1 <;> cases h1; rfl
  · cases h2

private theorem pushWord_noAbort {evm : Evm fork Nat} {x : U256} {e : EvmError}
    (h : pushWord evm x = .error e) : e.aborts = false := by
  rcases bind_error_cases h with h1 | ⟨_, -, h2⟩
  · simp only [Stack.push] at h1
    split at h1
    · cases h1; rfl
    · cases h1
  · cases h2

private theorem chargeGas_noAbort {evm : Evm fork Nat} {n : Nat} {e : EvmError}
    (h : chargeGas evm n = .error e) : e.aborts = false := by
  rcases bind_error_cases h with h1 | ⟨_, -, h2⟩
  · simp only [GasMeter.charge] at h1
    split at h1
    · cases h1; rfl
    · cases h1
  · cases h2

theorem unaryOp_noAbort {cost : Nat} {f : U256 → U256} :
    NeverAborts (unaryOp (fork := fork) cost f) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
      bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem binaryOp_noAbort {cost : Nat} {f : U256 → U256 → U256} :
    NeverAborts (binaryOp (fork := fork) cost f) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
      bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
        bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem ternaryOp_noAbort {cost : Nat} {f : U256 → U256 → U256 → U256} :
    NeverAborts (ternaryOp (fork := fork) cost f) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
      bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
        bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
          bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem popStep_noAbort : NeverAborts (popStep (fork := fork)) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ => pure_noAbort

theorem stopStep_noAbort : NeverAborts (stopStep (fork := fork)) := fun _ _ => pure_noAbort

theorem jumpStep_noAbort : NeverAborts (jumpStep (fork := fork)) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ h => by
      split at h
      · cases h
      · cases h; rfl

theorem jumpiStep_noAbort : NeverAborts (jumpiStep (fork := fork)) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
      bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ h => by
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; rfl

theorem jumpdestStep_noAbort : NeverAborts (jumpdestStep (fork := fork)) := fun _ _ =>
  bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ => pure_noAbort

theorem tstoreStep_noAbort : NeverAborts (tstoreStep (fork := fork)) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
      bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ h => by
        split at h
        · cases h; rfl
        · cases h

theorem tloadStep_noAbort : NeverAborts (tloadStep (fork := fork)) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
      bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem readFrame_noAbort {cost : Nat} {value : Evm fork Nat → U256} :
    NeverAborts (readFrame cost value) := fun _ _ =>
  bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
    bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem calldataloadStep_noAbort : NeverAborts (calldataloadStep (fork := fork)) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
      bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem blockhashStep_noAbort : NeverAborts (blockhashStep (fork := fork)) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
      bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem blobhashStep_noAbort {h : .dencun ≤ fork} :
    NeverAborts (blobhashStep (fork := fork) h) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
      bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem expStep_noAbort : NeverAborts (expStep (Meter := Nat) fork) := fun _ _ =>
  bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
    bind_noAbort (fun _ => popWord_noAbort) fun _ _ =>
      bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
        bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem pushN_noAbort {n : Fin 33} : NeverAborts (pushN (fork := fork) n) := fun _ _ =>
  bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ =>
    bind_noAbort (fun _ => pushWord_noAbort) fun _ _ => pure_noAbort

theorem dupN_noAbort {n : Fin 16} : NeverAborts (dupN (fork := fork) n) := fun _ _ =>
  bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ h => by
    split at h
    · cases h; rfl
    · exact bind_noAbort (fun _ => pushWord_noAbort) (fun _ _ => pure_noAbort) h

theorem swapN_noAbort {n : Fin 16} : NeverAborts (swapN (fork := fork) n) := fun _ _ =>
  bind_noAbort (fun _ => chargeGas_noAbort) fun _ _ h => by
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl

/-- An instruction that pushes a number of the environment aborts only when the number does not
fit a word. -/
theorem readNumber_noAbort {cost : Nat} {value : Evm fork Nat → Nat} {evm : Evm fork Nat}
    (hv : value evm < 2 ^ 256) (e : EvmError) (h : readNumber cost value evm = .error e) :
    e.aborts = false := by
  unfold readNumber at h
  simp only [hv, ↓reduceIte] at h
  exact readFrame_noAbort evm e h

/-! ## The ranges -/

/-- An opcode of `fixedCost` that pays the price `n` takes exactly `n`, given a frame of its byte
whose words are 0, with gas `n`, where its error condition does not hold and it does not abort. -/
theorem gasRange_fixed {op : Op} {n : Nat} {cond : Expr}
    {run : Evm gasFork Nat → Except EvmError (Evm gasFork Nat)} {k l : Nat}
    (hcost : fixedCost gasFork op = some (.num n)) (hhalt : fixedHalt gasFork op = some (.num n, cond))
    (hrun : instruction (Meter := Nat) gasFork op = some run)
    (hb : Op.ofByte gasFork op.toByte = some op) (hw : ∀ imm, op.stackWords imm = some (k, l))
    (hk : k ≤ 1024) (hl : l ≤ 1024)
    (habort : ∀ e, run (frame (fork := gasFork) op.toByte (List.replicate k 0) n) = .error e →
      e.aborts = false)
    (hcond : cond.eval
      (envOf (addressOperand op) (frame (fork := gasFork) op.toByte (List.replicate k 0) n) 0) =
        0) :
    GasRange gasFork op n (some n) := by
  have hlen : (List.replicate k (0 : U256)).length ≤ 1024 := by simpa using hk
  have wit : ∃ c, Charges gasFork op (frame op.toByte (List.replicate k 0) n) c :=
    charges_of_haltsIff_instruction hrun (fixedHalt_iff (since_of_ofByte hb) hhalt) frame_pc (frame_ofByte hb rfl _)
      frame_memory frame_error (frame_stackFits hw hlen (by simp) (by simp; omega)) habort
      (by simp [Expr.eval, frame_gas]) hcond
  refine gasRange_of_sound (f := fun _ => (n : Int))
    (fun _ _ hc => by
      simpa [Expr.eval] using charges_eq_of_instruction hrun (fixedCost_means (since_of_ofByte hb) hcost) hc)
    (fun _ _ _ => Int.le_refl _) ⟨_, wit, rfl⟩ ⟨fun _ _ _ => Int.le_refl _, _, wit, rfl⟩

/-- The cost of EXP in a frame: its base price and its price for each byte of the exponent. -/
theorem expCost_eval {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) :
    (expCost fork).eval (envOf (addressOperand .exp) evm 0) =
      ((OPCODE_EXP_BASE + expPerByteCost fork *
        Nat.clog 256 ((evm.stack.val.getD 1 0).toNat + 1) : Nat) : Int) := by
  simp [expCost, Expr.eval, envOf, Term.value, addressOperand]

/-- A word has at most 32 bytes. -/
theorem clog_word_le (x : U256) : Nat.clog 256 (x.toNat + 1) ≤ 32 :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (by have := x.isLt; simp only [BitVec.toNat] at *; omega)

/-- EXP takes its base price for an exponent of 0, and 32 times its price per byte more for the
greatest exponent. -/
theorem exp_gasRange :
    GasRange gasFork .exp OPCODE_EXP_BASE
      (some (OPCODE_EXP_BASE + expPerByteCost gasFork * 32)) := by
  have hhalt : fixedHalt gasFork .exp = some (expCost gasFork, .num 0) := rfl
  have hrun : instruction (Meter := Nat) gasFork .exp = some (expStep gasFork) := rfl
  have hb : Op.ofByte gasFork Op.exp.toByte = some .exp := by decide
  have wit : ∀ x : U256, ∃ c, Charges gasFork .exp (frame Op.exp.toByte [0, x]
      (OPCODE_EXP_BASE +
        expPerByteCost gasFork * Nat.clog 256 (x.toNat + 1))) c :=
    fun x => charges_of_haltsIff_instruction hrun (fixedHalt_iff (since_of_ofByte hb) hhalt) frame_pc
      (frame_ofByte hb rfl _) frame_memory frame_error
      (frame_stackFits (k := 2) (l := 1) (fun _ => rfl) (by simp) (by simp) (by simp))
      (expStep_noAbort _) (by rw [expCost_eval]; simp [frame_gas, frame_stack]) rfl
  refine gasRange_of_sound
    (f := fun evm => (expCost gasFork).eval (envOf (addressOperand .exp) evm 0))
    (fun _ _ hc => charges_eq_of_instruction hrun (fixedCost_means (since_of_ofByte hb) rfl) hc) ?_ ?_ ⟨?_, ?_⟩
  · intro evm _ _; rw [expCost_eval]; omega
  · refine ⟨_, wit 0, ?_⟩
    rw [expCost_eval, frame_stack (by simp)]; simp
  · intro evm _ _
    rw [expCost_eval]
    have := clog_word_le (evm.stack.val.getD 1 0)
    have : expPerByteCost gasFork *
        Nat.clog 256 ((evm.stack.val.getD 1 0).toNat + 1) ≤
          expPerByteCost gasFork * 32 := Nat.mul_le_mul_left _ this
    omega
  · refine ⟨_, wit (BitVec.allOnes 256), ?_⟩
    rw [expCost_eval, frame_stack (by simp)]
    simp [Nat.clog_pow 256 32 (by decide)]

/-- Each range of `fixedRange` is the least and greatest gas that EthLib's interpreter takes at
`gasFork`. -/
theorem fixedRange_gasRange {op : Op} {lo : Nat} {hi : Option Nat}
    (h : fixedRange op = some (lo, hi)) : GasRange gasFork op lo hi := by
  cases op <;> cases h
  case exp => exact exp_gasRange
  all_goals
    refine gasRange_fixed rfl rfl rfl (by first | decide | (rename_i n; revert n; decide))
      (fun _ => rfl) (by first | decide | omega) (by first | decide | omega) ?_ ?_
    · first
      | with_reducible first
        | exact binaryOp_noAbort _
        | exact readFrame_noAbort _
        | exact readNumber_noAbort (by decide)
        | exact unaryOp_noAbort _
        | exact ternaryOp_noAbort _
        | exact popStep_noAbort _
        | exact pushN_noAbort _
        | exact dupN_noAbort _
        | exact swapN_noAbort _
        | exact stopStep_noAbort _
        | exact jumpStep_noAbort _
        | exact jumpiStep_noAbort _
        | exact jumpdestStep_noAbort _
        | exact calldataloadStep_noAbort _
        | exact blockhashStep_noAbort _
        | exact tloadStep_noAbort _
        | exact tstoreStep_noAbort _
      | exact blobhashStep_noAbort _
    · rfl

end EvmComputer.Gas
