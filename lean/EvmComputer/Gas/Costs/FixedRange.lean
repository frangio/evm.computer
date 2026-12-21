import EvmComputer.Gas.Costs.Fixed
import EvmComputer.Gas.Range

/-!
# Least and greatest gas of the fixed costs

Each opcode of `fixedCost` that pays one price takes exactly that price, at least and at most.
EXP takes its base price for an exponent of 0, and its base price and 32 times its price per byte
for the greatest exponent, `2^256 − 1`.
-/

namespace EvmComputer.Gas

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

variable {fork : Fork}

/-! ## Instructions that do not abort -/

/-- Proves `NeverAborts` of an instruction that pops at most three words, unfolding the
definitions `ds`: every error it can give halts one frame. -/
macro "never_aborts_tac " "[" ds:ident,* "]" : tactic => `(tactic| (
  intro evm e h
  rcases evm with ⟨pc, ⟨stk, hstk⟩, memory, code, vjd, gas, running, message, output, rd, state,
    substate, error⟩
  rcases stk with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp [popWord, Stack.pop, bind, Except.bind, chargeGas, GasMeter.charge, pure, Except.pure,
      pushWord, Stack.push, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, advance,
      $[$ds:ident],*] at h <;>
    (repeat' (first | (split_ifs at h <;> (try simp at h)) | (split at h <;> (try simp at h)))) <;>
    first | (subst h; rfl) | (cases h; rfl)))

theorem unaryOp_noAbort {cost : Nat} {f : U256 → U256} :
    NeverAborts (unaryOp (fork := fork) cost f) := by never_aborts_tac [unaryOp]
theorem binaryOp_noAbort {cost : Nat} {f : U256 → U256 → U256} :
    NeverAborts (binaryOp (fork := fork) cost f) := by never_aborts_tac [binaryOp]
theorem ternaryOp_noAbort {cost : Nat} {f : U256 → U256 → U256 → U256} :
    NeverAborts (ternaryOp (fork := fork) cost f) := by never_aborts_tac [ternaryOp]
theorem popStep_noAbort : NeverAborts (popStep (fork := fork)) := by never_aborts_tac [popStep]
theorem stopStep_noAbort : NeverAborts (stopStep (fork := fork)) := by never_aborts_tac [stopStep]
theorem jumpStep_noAbort : NeverAborts (jumpStep (fork := fork)) := by never_aborts_tac [jumpStep]
theorem jumpiStep_noAbort : NeverAborts (jumpiStep (fork := fork)) := by
  never_aborts_tac [jumpiStep]
theorem jumpdestStep_noAbort : NeverAborts (jumpdestStep (fork := fork)) := by
  never_aborts_tac [jumpdestStep]
theorem tstoreStep_noAbort : NeverAborts (tstoreStep (fork := fork)) := by
  never_aborts_tac [tstoreStep]
theorem tloadStep_noAbort : NeverAborts (tloadStep (fork := fork)) := by
  never_aborts_tac [tloadStep]
theorem readFrame_noAbort {cost : Nat} {value : Evm fork Nat → U256} :
    NeverAborts (readFrame cost value) := by never_aborts_tac [readFrame]
theorem calldataloadStep_noAbort : NeverAborts (calldataloadStep (fork := fork)) := by
  never_aborts_tac [calldataloadStep]
theorem blockhashStep_noAbort : NeverAborts (blockhashStep (fork := fork)) := by
  never_aborts_tac [blockhashStep]
theorem blobhashStep_noAbort {h : .dencun ≤ fork} :
    NeverAborts (blobhashStep (fork := fork) h) := by
  never_aborts_tac [blobhashStep]
theorem expStep_noAbort : NeverAborts (expStep (Meter := Nat) fork) := by
  never_aborts_tac [expStep]
theorem pushN_noAbort {n : Fin 33} : NeverAborts (pushN (fork := fork) n) := by
  never_aborts_tac [pushN]
theorem dupN_noAbort {n : Fin 16} : NeverAborts (dupN (fork := fork) n) := by
  never_aborts_tac [dupN]
theorem swapN_noAbort {n : Fin 16} : NeverAborts (swapN (fork := fork) n) := by
  never_aborts_tac [swapN]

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
    (hcost : fixedCost op = some (.num n)) (hhalt : fixedHalt op = some (.num n, cond))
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
    charges_of_haltsIff_instruction hrun (fixedHalt_iff hhalt) frame_pc (frame_ofByte hb rfl _)
      frame_memory frame_error (frame_stackFits hw hlen (by simp) (by simp; omega)) habort
      (by simp [Expr.eval, frame_gas]) hcond
  refine gasRange_of_sound (f := fun _ => (n : Int))
    (fun _ _ hc => by
      simpa [Expr.eval] using charges_eq_of_instruction hrun (fixedCost_means hcost) hc)
    (fun _ _ _ => Int.le_refl _) ⟨_, wit, rfl⟩ ⟨fun _ _ _ => Int.le_refl _, _, wit, rfl⟩

/-- The cost of EXP in a frame: its base price and its price for each byte of the exponent. -/
theorem expCost_eval (evm : Evm fork Nat) :
    (expCost fork).eval (envOf (addressOperand .exp) evm 0) =
      ((OPCODE_EXP_BASE + (gasSchedule fork).OPCODE_EXP_PER_BYTE *
        Nat.clog 256 ((evm.stack.val.getD 1 0).toNat + 1) : Nat) : Int) := by
  simp [expCost, Expr.eval, envOf, Term.value, addressOperand]

/-- A word has at most 32 bytes. -/
theorem clog_word_le (x : U256) : Nat.clog 256 (x.toNat + 1) ≤ 32 :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (by have := x.isLt; simp only [BitVec.toNat] at *; omega)

/-- EXP takes its base price for an exponent of 0, and 32 times its price per byte more for the
greatest exponent. -/
theorem exp_gasRange :
    GasRange gasFork .exp OPCODE_EXP_BASE
      (some (OPCODE_EXP_BASE + (gasSchedule gasFork).OPCODE_EXP_PER_BYTE * 32)) := by
  have hhalt : fixedHalt .exp = some (expCost gasFork, .num 0) := rfl
  have hrun : instruction (Meter := Nat) gasFork .exp = some (expStep gasFork) := rfl
  have hb : Op.ofByte gasFork Op.exp.toByte = some .exp := by decide
  have wit : ∀ x : U256, ∃ c, Charges gasFork .exp (frame Op.exp.toByte [0, x]
      (OPCODE_EXP_BASE +
        (gasSchedule gasFork).OPCODE_EXP_PER_BYTE * Nat.clog 256 (x.toNat + 1))) c :=
    fun x => charges_of_haltsIff_instruction hrun (fixedHalt_iff hhalt) frame_pc
      (frame_ofByte hb rfl _) frame_memory frame_error
      (frame_stackFits (k := 2) (l := 1) (fun _ => rfl) (by simp) (by simp) (by simp))
      (expStep_noAbort _) (by rw [expCost_eval]; simp [frame_gas, frame_stack]) rfl
  refine gasRange_of_sound
    (f := fun evm => (expCost gasFork).eval (envOf (addressOperand .exp) evm 0))
    (fun _ _ hc => charges_eq_of_instruction hrun (fixedCost_means rfl) hc) ?_ ?_ ⟨?_, ?_⟩
  · intro evm _ _; rw [expCost_eval]; omega
  · refine ⟨_, wit 0, ?_⟩
    rw [expCost_eval, frame_stack (by simp)]; simp
  · intro evm _ _
    rw [expCost_eval]
    have := clog_word_le (evm.stack.val.getD 1 0)
    have : (gasSchedule gasFork).OPCODE_EXP_PER_BYTE *
        Nat.clog 256 ((evm.stack.val.getD 1 0).toNat + 1) ≤
          (gasSchedule gasFork).OPCODE_EXP_PER_BYTE * 32 := Nat.mul_le_mul_left _ this
    omega
  · refine ⟨_, wit (BitVec.allOnes 256), ?_⟩
    rw [expCost_eval, frame_stack (by simp)]
    simp [Nat.clog_pow 256 32 (by decide)]

/-- The least and greatest gas at `gasFork` of each opcode of `fixedCost`, and none for the other
opcodes: its price for the opcodes that pay one, and for EXP its base price, and that plus 32
times its price per byte. -/
def fixedRange (op : Op) : Option (Nat × Option Nat) :=
  match op with
  | .exp =>
    some (OPCODE_EXP_BASE, some (OPCODE_EXP_BASE + (gasSchedule gasFork).OPCODE_EXP_PER_BYTE * 32))
  | _ => (fixedCost op).map fun _ => (op.constantGas gasFork, some (op.constantGas gasFork))

/-- Each range of `fixedRange` is the least and greatest gas that EthLib's interpreter takes at
`gasFork`. -/
theorem fixedRange_gasRange {op : Op} {lo : Nat} {hi : Option Nat}
    (h : fixedRange op = some (lo, hi)) : GasRange gasFork op lo hi := by
  cases op <;> simp only [fixedRange, fixedCost, Option.map_some, Option.map_none,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  case exp => exact exp_gasRange
  all_goals
    refine gasRange_fixed rfl rfl rfl (by first | decide | (rename_i n; revert n; decide))
      (fun _ => rfl) (by first | decide | omega) (by first | decide | omega) ?_ ?_
    · first
      | with_reducible first
        | exact unaryOp_noAbort _
        | exact binaryOp_noAbort _
        | exact ternaryOp_noAbort _
        | exact popStep_noAbort _
        | exact pushN_noAbort _
        | exact dupN_noAbort _
        | exact swapN_noAbort _
        | exact stopStep_noAbort _
        | exact jumpStep_noAbort _
        | exact jumpiStep_noAbort _
        | exact jumpdestStep_noAbort _
        | exact readFrame_noAbort _
        | exact calldataloadStep_noAbort _
        | exact blockhashStep_noAbort _
        | exact tloadStep_noAbort _
        | exact tstoreStep_noAbort _
        | exact readNumber_noAbort (by decide)
      | exact blobhashStep_noAbort _
    · rfl

end EvmComputer.Gas
