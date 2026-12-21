import EvmComputer.Gas.Costs.Memory
import EvmComputer.Gas.Range

/-!
# Least and greatest gas of the opcodes that grow memory

Each opcode of `memoryCost` takes at least its constant price, `Op.constantGas`: the growth of
memory and the price per word or byte are never negative. It takes exactly that when its size is 0
and memory already holds its range, for MLOAD, MSTORE and MSTORE8 32 bytes of memory at offset 0.
It has no useful greatest gas: a range at offset `2^70` grows memory to `2^65` words, which costs
more than `2^64`.
-/

namespace EvmComputer.Gas

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

/-! ## The growth of memory is never negative -/

theorem le_memWords (env : Env) (ranges : List (Expr × Expr)) :
    ∀ words, words ≤ Expr.memWords env words ranges := by
  induction ranges with
  | nil => intro words; rw [Expr.memWords]
  | cons r rest ih =>
    intro words
    obtain ⟨o, s⟩ := r
    rw [Expr.memWords]
    exact le_trans (le_max_left _ _) (ih _)

theorem memPrice_mono {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : memPrice a ≤ memPrice b := by
  unfold memPrice
  have := Int.ediv_le_ediv (c := 512) (by decide) (Int.mul_le_mul h h ha (le_trans ha h))
  omega

theorem mem_nonneg (env : Env) (ranges : List (Expr × Expr)) : 0 ≤ (Expr.mem ranges).eval env := by
  rw [Expr.eval]
  have h0 : (0 : Int) ≤ (env .msize : Int) / 32 := by omega
  have := memPrice_mono h0 (le_memWords env ranges _)
  omega

theorem add_mem_ge {env : Env} {lo : Int} {base : Expr} {ranges : List (Expr × Expr)}
    (h : lo ≤ base.eval env) : lo ≤ (Expr.add base (.mem ranges)).eval env := by
  have := mem_nonneg env ranges
  rw [Expr.eval]; omega

/-! ## Witness frames -/

/-- `frame` with the memory and return data given. -/
def mframe (byte : UInt8) (stack : List U256) (memory returnData : ByteArray) (gas : Nat) :
    Evm gasFork Nat :=
  { frame byte stack gas with memory, returnData }

/-- 32 bytes of zeros. -/
def word0 : ByteArray := ⟨Array.replicate 32 0⟩

/-- Evaluates a cost in an `mframe`. -/
macro "eval_mframe" : tactic => `(tactic| (
  simp [Expr.eval, Expr.memWords, envOf, Term.value, mframe, frame, word0, memPrice, STACK_LIMIT,
    ofBool, bit, baseMessage, OPCODE_KECCAK256_BASE, OPCODE_KECCAK256_PER_WORD, OPCODE_MLOAD_BASE,
    OPCODE_MSTORE_BASE, OPCODE_MSTORE8_BASE, OPCODE_CALLDATACOPY_BASE, OPCODE_CODECOPY_BASE,
    OPCODE_RETURNDATACOPY_BASE, OPCODE_RETURNDATACOPY_PER_WORD, OPCODE_MCOPY_BASE,
    OPCODE_COPY_PER_WORD, OPCODE_LOG_BASE, OPCODE_LOG_TOPIC, OPCODE_LOG_DATA_PER_BYTE, VERY_LOW,
    Op.constantGas] <;> try decide))

/-- An `mframe` of an opcode of `memoryHalt` that has gas for its cost, where its condition does
not hold, charges something. Its instruction fails only by `FailsIff`, so it never aborts. -/
theorem charges_mframe {op : Op} {e cond : Expr}
    {run : Evm gasFork Nat → Except EvmError (Evm gasFork Nat)} {k l : Nat}
    (hhalt : memoryHalt op = some (e, cond))
    (hrun : instruction (Meter := Nat) gasFork op = some run) (hf : FailsIff run k e cond)
    (haddr : addressOperand op = fun _ => false) (hb : Op.ofByte gasFork op.toByte = some op)
    (hw : ∀ imm, op.stackWords imm = some (k, l)) (hl : l ≤ 1)
    {stack : List U256} {memory rd : ByteArray} {gas : Nat} (hs : stack.length = k)
    (hk : k ≤ 1000) (hmod : memory.size % 32 = 0)
    (hneed : e.eval (envOf (fun _ => false) (mframe op.toByte stack memory rd gas) 0) ≤ gas)
    (hcond : cond.eval (envOf (fun _ => false) (mframe op.toByte stack memory rd gas) 0) = 0) :
    ∃ c, Charges gasFork op (mframe op.toByte stack memory rd gas) c := by
  have hst : (mframe op.toByte stack memory rd gas).stack.val = stack :=
    List.take_of_length_le (by simp [STACK_LIMIT]; omega)
  have hlen : k ≤ (mframe op.toByte stack memory rd gas).stack.val.length := by rw [hst]; omega
  refine charges_of_haltsIff_instruction hrun (memoryHalt_iff hhalt) Nat.zero_lt_one hb hmod rfl
    ⟨k, l, hw _, hlen, by rw [hst]; omega⟩ ?_ (by rw [haddr]; exact hneed) (by rw [haddr]; exact hcond)
  intro err herr
  rcases (hf _ hmod hlen).mp ⟨err, herr⟩ with h | h
  · exact absurd hneed (not_le.mpr h)
  · exact absurd hcond h

/-- The range of an opcode of `memoryCost`: at least `lo` for every value of its terms, exactly
`lo` with the words `0` and one word of memory, and at least `2^64` at offset `2^70`. -/
theorem gasRange_memory {op : Op} {e cond : Expr}
    {run : Evm gasFork Nat → Except EvmError (Evm gasFork Nat)} {k l lo : Nat}
    (hcost : memoryCost op = some e) (hhalt : memoryHalt op = some (e, cond))
    (hrun : instruction (Meter := Nat) gasFork op = some run) (hf : FailsIff run k e cond)
    (haddr : addressOperand op = fun _ => false) (hb : Op.ofByte gasFork op.toByte = some op)
    (hw : ∀ imm, op.stackWords imm = some (k, l)) (hl : l ≤ 1) (hk : k ≤ 6)
    (lower : ∀ env, (lo : Int) ≤ e.eval env)
    (vlo : e.eval (envOf (fun _ => false)
      (mframe op.toByte (List.replicate k 0) word0 .empty lo) 0) = lo)
    (clo : cond.eval (envOf (fun _ => false)
      (mframe op.toByte (List.replicate k 0) word0 .empty lo) 0) = 0)
    (vhi : 2 ^ 64 ≤ e.eval (envOf (fun _ => false)
      (mframe op.toByte ([2 ^ 70, 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0))
    (nhi : e.eval (envOf (fun _ => false)
      (mframe op.toByte ([2 ^ 70, 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0) ≤ 2 ^ 200)
    (chi : cond.eval (envOf (fun _ => false)
      (mframe op.toByte ([2 ^ 70, 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0) = 0) :
    GasRange gasFork op lo none := by
  refine gasRange_of_sound (f := fun evm => e.eval (envOf (fun _ => false) evm 0))
    (fun _ _ hc => by
      have := charges_eq_of_instruction hrun (memoryCost_means hcost) hc
      rwa [haddr] at this)
    (fun _ _ _ => lower _) ⟨_, ?_, vlo⟩ ⟨_, ?_, vhi⟩
  · exact charges_mframe hhalt hrun hf haddr hb hw hl (by simp) (by omega) rfl
      (by rw [vlo]) clo
  · exact charges_mframe hhalt hrun hf haddr hb hw hl (by simp; omega) (by omega) rfl nhi chi

/-! ## The ranges -/

/-- The least and greatest gas at `gasFork` of each opcode of `memoryCost`, and none for the other
opcodes: its constant price, and no useful greatest gas. -/
def memoryRange (op : Op) : Option (Nat × Option Nat) :=
  (memoryCost op).map fun _ => (op.constantGas gasFork, none)

/-- `gasRange_memory` for an opcode, with the instruction's `FailsIff` lemma. -/
macro "memory_range " f:term:max : tactic => `(tactic|
  exact gasRange_memory rfl rfl rfl $f rfl (by decide) (fun _ => rfl) (by decide) (by decide)
    (fun env => by
      first
      | exact mem_nonneg env _
      | (apply add_mem_ge; simp [Expr.eval, Op.constantGas, OPCODE_LOG_TOPIC, OPCODE_LOG_DATA_PER_BYTE,
        OPCODE_KECCAK256_PER_WORD, OPCODE_COPY_PER_WORD, OPCODE_RETURNDATACOPY_PER_WORD]; try omega))
    (by eval_mframe) (by eval_mframe) (by eval_mframe) (by eval_mframe) (by eval_mframe))

/-- Each range of `memoryRange` is the least and greatest gas that EthLib's interpreter takes at
`gasFork`. -/
theorem memoryRange_gasRange {op : Op} {lo : Nat} {hi : Option Nat}
    (h : memoryRange op = some (lo, hi)) : GasRange gasFork op lo hi := by
  cases op <;> simp only [memoryRange, memoryCost, Option.map_some, Option.map_none,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  case keccak256 => memory_range keccak256_fails
  case mload => memory_range mload_fails
  case mstore => memory_range mstore_fails
  case mstore8 => memory_range mstore8_fails
  case calldatacopy =>
    memory_range (copyToMemory_fails (source := fun evm => evm.message.calldata))
  case codecopy => memory_range (copyToMemory_fails (source := fun evm => evm.code))
  case returndatacopy => memory_range returndatacopy_fails
  case mcopy => memory_range mcopy_fails
  case «return» => memory_range haltWithOutput_fails
  case revert => memory_range revert_fails
  case log n =>
    match n with
    | 0 => memory_range log_fails
    | 1 => memory_range log_fails
    | 2 => memory_range log_fails
    | 3 => memory_range log_fails
    | 4 => memory_range log_fails

end EvmComputer.Gas
