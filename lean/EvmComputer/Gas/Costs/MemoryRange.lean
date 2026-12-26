module

public import EvmComputer.Gas.Costs.Memory
public import EvmComputer.Gas.Range

/-!
# Least and greatest gas of the opcodes that grow memory

Each opcode of `memoryCost` takes at least its constant price, `Op.constantGas`: the growth of
memory and the price per word or byte are never negative. It takes exactly that when its size is 0
and memory already holds its range, for MLOAD, MSTORE and MSTORE8 32 bytes of memory at offset 0.
It has no useful greatest gas: a range at offset `2^70` grows memory to `2^65` words, which costs
more than `2^64`.
-/

public section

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
  refine charges_of_haltsIff_instruction hrun (memoryHalt_iff (since_of_ofByte hb) hhalt) Nat.zero_lt_one hb hmod rfl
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
      (mframe op.toByte ([BitVec.ofNat 256 (2 ^ 70), 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0))
    (nhi : e.eval (envOf (fun _ => false)
      (mframe op.toByte ([BitVec.ofNat 256 (2 ^ 70), 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0) ≤ 2 ^ 200)
    (chi : cond.eval (envOf (fun _ => false)
      (mframe op.toByte ([BitVec.ofNat 256 (2 ^ 70), 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0) = 0) :
    GasRange gasFork op lo none := by
  refine gasRange_of_sound (f := fun evm => e.eval (envOf (fun _ => false) evm 0))
    (fun _ _ hc => by
      have := charges_eq_of_instruction hrun (memoryCost_means (since_of_ofByte hb) hcost) hc
      rwa [haddr] at this)
    (fun _ _ _ => lower _) ⟨_, ?_, vlo⟩ ⟨_, ?_, vhi⟩
  · exact charges_mframe hhalt hrun hf haddr hb hw hl (by simp) (by omega) rfl
      (by rw [vlo]) clo
  · exact charges_mframe hhalt hrun hf haddr hb hw hl (by simp; omega) (by omega) rfl nhi chi

/-! ## The ranges -/

private theorem eval_add_rfl {env : Env} {a b : Expr} :
    (Expr.add a b).eval env = a.eval env + b.eval env := rfl
private theorem eval_mul_rfl {env : Env} {a b : Expr} :
    (Expr.mul a b).eval env = a.eval env * b.eval env := rfl
private theorem eval_divCeil_rfl {env : Env} {a b : Expr} :
    (Expr.divCeil a b).eval env = -(-a.eval env / b.eval env) := rfl
private theorem eval_num_rfl {env : Env} {n : Nat} : (Expr.num n).eval env = n := rfl

theorem lower_perWord {env : Env} {b p : Nat} {s : Expr} {rs : List (Expr × Expr)}
    (hs : 0 ≤ s.eval env) :
    (b : Int) ≤ (Expr.add (.add (.num b) (.mul (.num p) (.divCeil s (.num 32)))) (.mem rs)).eval env := by
  apply add_mem_ge
  rw [eval_add_rfl, eval_num_rfl, eval_mul_rfl, eval_num_rfl, eval_divCeil_rfl, eval_num_rfl]
  have h1 : (0 : Int) ≤ -(-s.eval env / (32 : Nat)) := by omega
  have h2 : (0 : Int) ≤ (p : Int) * -(-s.eval env / (32 : Nat)) :=
    Int.mul_nonneg (Int.natCast_nonneg p) h1
  omega

theorem lower_const {env : Env} {b : Nat} {rs : List (Expr × Expr)} :
    (b : Int) ≤ (Expr.add (.num b) (.mem rs)).eval env :=
  add_mem_ge (le_refl _)

private theorem gasRange_memory_decide {op : Op} {e cond : Expr}
    {run : Evm gasFork Nat → Except EvmError (Evm gasFork Nat)} {k l lo : Nat}
    (hf : FailsIff run k e cond)
    (lower : ∀ env, (lo : Int) ≤ e.eval env)
    (hcost : memoryCost op = some e := by rfl)
    (hhalt : memoryHalt op = some (e, cond) := by rfl)
    (hrun : instruction (Meter := Nat) gasFork op = some run := by rfl)
    (haddr : addressOperand op = fun _ => false := by rfl)
    (hb : Op.ofByte gasFork op.toByte = some op := by decide)
    (hw : ∀ imm, op.stackWords imm = some (k, l) := by intro _; rfl)
    (hl : l ≤ 1 := by decide) (hk : k ≤ 6 := by decide)
    (vlo : e.eval (envOf (fun _ => false)
      (mframe op.toByte (List.replicate k 0) word0 .empty lo) 0) = lo := by decide)
    (clo : cond.eval (envOf (fun _ => false)
      (mframe op.toByte (List.replicate k 0) word0 .empty lo) 0) = 0 := by decide)
    (vhi : 2 ^ 64 ≤ e.eval (envOf (fun _ => false)
      (mframe op.toByte ([BitVec.ofNat 256 (2 ^ 70), 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0) := by decide +kernel)
    (nhi : e.eval (envOf (fun _ => false)
      (mframe op.toByte ([BitVec.ofNat 256 (2 ^ 70), 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0) ≤ 2 ^ 200 := by decide +kernel)
    (chi : cond.eval (envOf (fun _ => false)
      (mframe op.toByte ([BitVec.ofNat 256 (2 ^ 70), 1, 1, 0, 0, 0].take k) .empty word0 (2 ^ 200)) 0) = 0 := by decide) :
    GasRange gasFork op lo none :=
  gasRange_memory hcost hhalt hrun hf haddr hb hw hl hk lower vlo clo vhi nhi chi

theorem lower_log {env : Env} (n : Fin 5) :
    ((Op.log n).constantGas gasFork : Int) ≤ (Expr.add (.add (.add (.num OPCODE_LOG_BASE)
      (.mul (.num OPCODE_LOG_TOPIC) (.num n.val))) (.mul (.num OPCODE_LOG_DATA_PER_BYTE) (memOpd 1)))
      (.mem [(memOpd 0, memOpd 1)])).eval env := by
  apply add_mem_ge
  rw [eval_add_rfl, eval_add_rfl, eval_num_rfl, eval_mul_rfl, eval_num_rfl, eval_num_rfl,
    eval_mul_rfl, eval_num_rfl]
  have hnn : (0 : Int) ≤ (OPCODE_LOG_DATA_PER_BYTE : Int) * env (.operand 1) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  change (OPCODE_LOG_BASE + OPCODE_LOG_TOPIC * n.val : Nat) ≤
    (OPCODE_LOG_BASE : Int) + OPCODE_LOG_TOPIC * n.val + OPCODE_LOG_DATA_PER_BYTE * env (.operand 1)
  omega

private theorem gasRange_log (n : Fin 5) :
    GasRange gasFork (.log n) ((Op.log n).constantGas gasFork) none := by
  refine gasRange_memory rfl rfl rfl log_fails rfl
    (by decide +revert) (fun _ => rfl) (by decide) (by omega) ?_ ?_ rfl ?_ ?_ rfl
  · exact fun _ => lower_log n
  · revert n; decide
  · revert n; decide +kernel
  · revert n; decide +kernel

/-- Each range of `memoryRange` is the least and greatest gas that EthLib's interpreter takes at
`gasFork`. -/
theorem memoryRange_gasRange {op : Op} {lo : Nat} {hi : Option Nat}
    (h : memoryRange op = some (lo, hi)) : GasRange gasFork op lo hi := by
  cases op <;> simp only [memoryRange, memoryCost, Option.map_some, Option.map_none,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  case keccak256 => exact gasRange_memory_decide keccak256_fails (fun _ => lower_perWord (Int.natCast_nonneg _))
  case mload => exact gasRange_memory_decide mload_fails (fun _ => lower_const)
  case mstore => exact gasRange_memory_decide mstore_fails (fun _ => lower_const)
  case mstore8 => exact gasRange_memory_decide mstore8_fails (fun _ => lower_const)
  case calldatacopy =>
    exact gasRange_memory_decide (copyToMemory_fails (source := fun evm => evm.message.calldata))
      (fun _ => lower_perWord (Int.natCast_nonneg _))
  case codecopy =>
    exact gasRange_memory_decide (copyToMemory_fails (source := fun evm => evm.code))
      (fun _ => lower_perWord (Int.natCast_nonneg _))
  case returndatacopy =>
    exact gasRange_memory_decide returndatacopy_fails (fun _ => lower_perWord (Int.natCast_nonneg _))
  case mcopy => exact gasRange_memory_decide mcopy_fails (fun _ => lower_perWord (Int.natCast_nonneg _))
  case «return» => exact gasRange_memory_decide haltWithOutput_fails (fun env => mem_nonneg env _)
  case revert => exact gasRange_memory_decide revert_fails (fun env => mem_nonneg env _)
  case log n => exact gasRange_log n

end EvmComputer.Gas
