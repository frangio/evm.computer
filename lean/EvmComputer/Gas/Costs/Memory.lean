module

public import EvmComputer.Gas.Steps
public import EvmComputer.Operands
public import Batteries.Data.List.Basic

/-!
# Costs of the opcodes that grow memory

KECCAK256, CALLDATACOPY, CODECOPY, RETURNDATACOPY, MLOAD, MSTORE, MSTORE8, MCOPY, LOG0 to LOG4,
RETURN and REVERT pay a price of their operands plus `mem(…)`, the growth of memory over the ranges
that EthLib's instruction passes to `extendMemory`, in the same order.

`mem_eval` is the heart: `mem` over the operand words is EthLib's `extendMemory` cost, the sum of
`C(new) − C(old)` over the ranges that grow memory, which telescopes to `C(last) − C(first)`.
Offsets and sizes are read with `toNat` on both sides, so `offset + size` does not wrap: EthLib
adds the two as natural numbers, as the formula adds them as integers.

`mem` divides the memory size by 32 rounding down, and EthLib's `extendMemory` rounds it up with
`ceil32`. The two agree when the memory size is a multiple of 32, which holds in every frame that
EthLib runs (`runFrame` keeps it), and which `Means` assumes. `mem_eval_ceil` shows that `mem` with
`⌈msize / 32⌉` in place of `⌊msize / 32⌋` is EthLib's growth for every memory size.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [ExactGasMeter Meter]

/-! ## The costs -/

private theorem eval_num {env : Env} {n : Nat} : (Expr.num n).eval env = n := rfl
private theorem eval_add {env : Env} {a b : Expr} :
    (Expr.add a b).eval env = a.eval env + b.eval env := rfl
private theorem eval_mul {env : Env} {a b : Expr} :
    (Expr.mul a b).eval env = a.eval env * b.eval env := rfl
private theorem eval_divCeil {env : Env} {a b : Expr} :
    (Expr.divCeil a b).eval env = -(-a.eval env / b.eval env) := rfl
private theorem eval_mem {env : Env} {rs : List (Expr × Expr)} :
    (Expr.mem rs).eval env =
      memPrice (Expr.memWords env ((env .msize : Int) / 32) rs) -
        memPrice ((env .msize : Int) / 32) := rfl
private theorem eval_term {env : Env} {t : Term} : (Expr.term t).eval env = env t := rfl
private theorem eval_lt {env : Env} {a b : Expr} :
    (Expr.lt a b).eval env = ofBool (decide (a.eval env < b.eval env)) := rfl

theorem memoryCost_wellFormed {op : Op} {e : Expr} (h : memoryCost op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  cases op <;> cases h <;>
    repeat' first | exact trivial | exact List.cons_ne_nil _ _ | apply And.intro |
      exact Nat.zero_lt_succ _ | exact Nat.succ_lt_succ (Nat.zero_lt_succ _) |
      exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))

/-! ## The growth of memory -/

theorem ceil32_eq (x : Nat) : ceil32 x = 32 * ((x + 31) / 32) := by
  unfold ceil32 wordCount Nat.ceilDiv WORD_BYTES; omega

/-- EthLib's price of a memory of `x` bytes is `C` of its words, rounded up. -/
theorem memoryGasCost_int (x : Nat) :
    (memoryGasCost x : Int) = memPrice (((x + 31) / 32 : Nat) : Int) := by
  have : wordCount x = (x + 31) / 32 := by
    unfold wordCount Nat.ceilDiv WORD_BYTES; omega
  simp only [memoryGasCost, this, MEMORY_PER_WORD, memPrice, Nat.pow_two,
    Int.natCast_add, Int.natCast_mul, Int.natCast_ediv]
  rw [Int.mul_comm 3]
  rfl

theorem memoryGasCost_mono' {a b : Nat} (h : a ≤ b) : memoryGasCost a ≤ memoryGasCost b := by
  have hw : wordCount a ≤ wordCount b := by
    unfold wordCount Nat.ceilDiv WORD_BYTES; omega
  have := Nat.div_le_div_right (c := 512) (Nat.mul_le_mul hw hw)
  simp only [memoryGasCost, MEMORY_PER_WORD, Nat.pow_two]
  omega

/-- `mem` from `⌈m / 32⌉` words over ranges whose values are the words `ranges'` is EthLib's
growth of a memory of `m` bytes over `ranges'`. -/
theorem memWords_cost (env : Env) {ranges : List (Expr × Expr)} {ranges' : List (U256 × U256)}
    (h : List.Forall₂ (fun r r' => r.1.eval env = r'.1.toNat ∧ r.2.eval env = r'.2.toNat)
      ranges ranges') (m : Nat) :
    memPrice (Expr.memWords env (((m + 31) / 32 : Nat) : Int) ranges) -
      memPrice (((m + 31) / 32 : Nat) : Int) = (extendMemory m ranges').cost := by
  induction h generalizing m with
  | nil => simp [Expr.memWords, extendMemory]
  | @cons r r' rest rest' hr _ ih =>
    obtain ⟨o, s⟩ := r
    obtain ⟨st, sz⟩ := r'
    obtain ⟨ho, hs⟩ := hr
    simp only at ho hs
    rw [Expr.memWords]
    simp only [extendMemory, hs, ho]
    by_cases hz : sz = 0
    · subst hz
      simp only [ite_true]
      have : (BitVec.toNat (0 : U256) : Int) = 0 := rfl
      simp only [this, ne_eq, not_true_eq_false, ite_false]
      rw [show Max.max (((m + 31) / 32 : Nat) : Int) 0 = (((m + 31) / 32 : Nat) : Int) by omega]
      exact ih m
    · have hnz : sz.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa using h0))
      simp only [hz, ite_false, ne_eq, Int.natCast_eq_zero, hnz, not_false_eq_true, ite_true]
      rw [ceil32_eq, ceil32_eq]
      split
      · rename_i hle
        rw [show Max.max (((m + 31) / 32 : Nat) : Int) (-(-((st.toNat : Int) + sz.toNat) / 32)) =
          (((m + 31) / 32 : Nat) : Int) by omega]
        exact ih m
      · rename_i hlt
        have hend : Max.max (((m + 31) / 32 : Nat) : Int) (-(-((st.toNat : Int) + sz.toNat) / 32)) =
            ((((32 * ((st.toNat + sz.toNat + 31) / 32)) + 31) / 32 : Nat) : Int) := by omega
        rw [hend, Int.natCast_add, Int.ofNat_sub (memoryGasCost_mono' (by omega)),
          ← ih, memoryGasCost_int, memoryGasCost_int]
        rw [show (32 * ((m + 31) / 32) + 31) / 32 = (m + 31) / 32 by omega]
        omega

/-- `mem` over ranges whose values are the words `ranges'` is EthLib's growth of memory over
`ranges'`, when the memory size is a multiple of 32. -/
theorem mem_eval (env : Env) {ranges : List (Expr × Expr)} {ranges' : List (U256 × U256)}
    (h : List.Forall₂ (fun r r' => r.1.eval env = r'.1.toNat ∧ r.2.eval env = r'.2.toNat)
      ranges ranges') (aligned : env .msize % 32 = 0) :
    (Expr.mem ranges).eval env = (extendMemory (env .msize) ranges').cost := by
  rw [← memWords_cost env h, eval_mem]
  rw [show ((env .msize : Int) / 32) = (((env .msize + 31) / 32 : Nat) : Int) by omega]

/-- With the memory size rounded up, `⌈msize / 32⌉`, as EthLib rounds it, the growth over the
ranges is EthLib's for every memory size. -/
theorem mem_eval_ceil (env : Env) {ranges : List (Expr × Expr)} {ranges' : List (U256 × U256)}
    (h : List.Forall₂ (fun r r' => r.1.eval env = r'.1.toNat ∧ r.2.eval env = r'.2.toNat)
      ranges ranges') :
    let before : Int := -(-(env .msize : Int) / 32)
    memPrice (Expr.memWords env before ranges) - memPrice before =
      (extendMemory (env .msize) ranges').cost := by
  rw [← memWords_cost env h]
  simp only
  rw [show -(-(env .msize : Int) / 32) = (((env .msize + 31) / 32 : Nat) : Int) by omega]

/-! ## Parts of the instructions -/

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem popWord_memory {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : after.memory = evm.memory := by
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem popTopics_frame {evm after : Evm fork Meter} {n : Nat} {topics}
    (h : popTopics evm n = .ok (topics, after)) :
    after.gas = evm.gas ∧ after.memory = evm.memory := by
  induction n generalizing evm topics with
  | zero => cases h; exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨g, m⟩ := ih h2
    exact ⟨g.trans (popWord_gas h1), m.trans (popWord_memory h1)⟩

/-- A charge of a price and of the growth of memory takes both from the gas left. -/
theorem chargeGasAndMemory_held {evm after : Evm fork Meter} {cost : Nat} {ranges}
    (h : chargeGasAndMemory evm cost ranges = .ok after) :
    (GasMeter.gasHeld after.gas : Int) = GasMeter.gasHeld evm.gas - (cost + (extendMemory evm.memory.size ranges).cost : Nat) := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  have h2 := chargeGas_held h1
  exact h2

/-- An instruction takes exactly `cost` of each frame whose memory size is a multiple of 32. -/
abbrev TakesByAligned (run : Evm fork Meter → Except EvmError (Evm fork Meter))
    (cost : Evm fork Meter → Int) : Prop :=
  ∀ evm after, evm.memory.size % 32 = 0 → run evm = .ok after →
    (GasMeter.gasHeld after.gas : Int) = GasMeter.gasHeld evm.gas - cost evm

omit [ExactGasMeter Meter] in
/-- `means_of_instruction` for an instruction that takes its cost only from the frames whose
memory size is a multiple of 32, which are the frames that `Means` speaks of. -/
theorem means_of_aligned {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : ∃ run, instruction (Meter := Meter) fork op = some run ∧
      TakesByAligned run fun evm => e.eval (envOf (addressOperand op) evm 0)) :
    Means fork op e Meter := by
  obtain ⟨run, hrun, hc⟩ := h
  refine ⟨since, ?_, ?_⟩
  · intro evm after hpc hop hmod hstep _
    have hb : burned (stepWithCharges fork evm).2 = 0 := by
      simp only [stepWithCharges, stepWith, hpc, dite_true, hop, hrun]; rfl
    rw [hb]
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a =>
      simp only [hr, Functor.map, Except.map] at hstep
      cases hstep
      exact hc evm _ hmod hr
  · intro evm caller message resume hpc hop _ hstep
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a => simp only [hr, Functor.map, Except.map] at hstep; cases hstep

/-- The ranges of a `mem` have the values of EthLib's ranges. -/
abbrev RangesAre (env : Env) (ranges : List (Expr × Expr)) (ranges' : List (U256 × U256)) : Prop :=
  List.Forall₂ (fun r r' => r.1.eval env = r'.1.toNat ∧ r.2.eval env = r'.2.toNat) ranges ranges'

omit [ExactGasMeter Meter] in
/-- A charge of a price and of the growth of memory, as `base + mem(…)`. -/
theorem gas_add_mem {evm : Evm fork Meter} {gas : Nat} {c : Nat} {ranges' : List (U256 × U256)}
    {base : Expr} {ranges : List (Expr × Expr)} (hmod : evm.memory.size % 32 = 0)
    (hc : (gas : Int) = GasMeter.gasHeld evm.gas - (c + (extendMemory evm.memory.size ranges').cost : Nat))
    (hbase : base.eval (envOf (fun _ => false) evm 0) = c) (hr : RangesAre (envOf (fun _ => false) evm 0) ranges ranges') :
    (gas : Int) = GasMeter.gasHeld evm.gas - (Expr.add base (.mem ranges)).eval (envOf (fun _ => false) evm 0) := by
  rw [eval_add, hbase, mem_eval _ hr hmod, hc, Int.natCast_add]; rfl

omit [ExactGasMeter Meter] in
/-- A charge of only the growth of memory, as `mem(…)`. -/
theorem gas_mem {evm : Evm fork Meter} {gas : Nat} {ranges' : List (U256 × U256)}
    {ranges : List (Expr × Expr)} (hmod : evm.memory.size % 32 = 0)
    (hc : (gas : Int) = GasMeter.gasHeld evm.gas - (0 + (extendMemory evm.memory.size ranges').cost : Nat))
    (hr : RangesAre (envOf (fun _ => false) evm 0) ranges ranges') :
    (gas : Int) = GasMeter.gasHeld evm.gas - (Expr.mem ranges).eval (envOf (fun _ => false) evm 0) := by
  rw [mem_eval _ hr hmod, hc, Nat.zero_add]
  rfl

omit [ExactGasMeter Meter] in
theorem operand_eval {evm : Evm fork Meter} {i : Nat} {x : U256} (h : evm.stack.val.getD i 0 = x) :
    (memOpd i).eval (envOf (fun _ => false) evm 0) = x.toNat := by
  rw [← h]; rfl

theorem divCeil_eval (env : Env) {a : Expr} {n : Nat} (h : a.eval env = n) :
    (Expr.divCeil a (.num 32)).eval env = (wordCount n : Nat) := by
  have : wordCount n = (n + 31) / 32 := by
    unfold wordCount Nat.ceilDiv WORD_BYTES; omega
  rw [eval_divCeil, h, this, eval_num]
  omega

/-! ## The instructions -/

theorem mstore_takes : TakesByAligned (mstoreStep (fork := fork) (Meter := Meter))
    fun evm => (Expr.add (.num OPCODE_MSTORE_BASE) (.mem [(memOpd 0, .num 32)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨value, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_held h3
  rw [popWord_memory h2, popWord_memory h1, popWord_gas h2, popWord_gas h1] at hc
  have hs := popWord_stack h1
  exact gas_add_mem hmod hc rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil)

theorem mstore8_takes : TakesByAligned (mstore8Step (fork := fork) (Meter := Meter))
    fun evm => (Expr.add (.num OPCODE_MSTORE8_BASE) (.mem [(memOpd 0, .num 1)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨value, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_held h3
  rw [popWord_memory h2, popWord_memory h1, popWord_gas h2, popWord_gas h1] at hc
  have hs := popWord_stack h1
  exact gas_add_mem hmod hc rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil)

theorem mload_takes : TakesByAligned (mloadStep (fork := fork) (Meter := Meter))
    fun evm => (Expr.add (.num OPCODE_MLOAD_BASE) (.mem [(memOpd 0, .num 32)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_held h3
  rw [popWord_memory h1, popWord_gas h1] at hc
  have hs := popWord_stack h1
  rw [show (advance e4).gas = e4.gas from rfl, pushWord_gas h4]
  exact gas_add_mem hmod hc rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil)

theorem keccak256_takes : TakesByAligned (keccak256Step (fork := fork) (Meter := Meter))
    fun evm => (Expr.add (perWord OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD (memOpd 1))
      (.mem [(memOpd 0, memOpd 1)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_held h3
  rw [popWord_memory h2, popWord_memory h1, popWord_gas h2, popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hsize : (memOpd 1).eval (envOf (fun _ => false) evm 0) = size.toNat := operand_eval (by simp [hs1, hs2])
  rw [show (advance e4).gas = e4.gas from rfl, pushWord_gas h4]
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1]), hsize⟩ .nil)
  rw [eval_add, eval_num, eval_mul, eval_num, divCeil_eval _ hsize]
  simp only [keccak256Cost, Int.natCast_add, Int.natCast_mul]

theorem copyToMemory_takes {base : Nat} {source : Evm fork Meter → ByteArray} :
    TakesByAligned (fun evm => copyToMemory (fork := fork) (Meter := Meter) base (source evm) evm)
    fun evm => (Expr.add (perWord base OPCODE_COPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 0, memOpd 2)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨offset, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_held h4
  rw [popWord_memory h3, popWord_memory h2, popWord_memory h1, popWord_gas h3, popWord_gas h2,
    popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hs3 := popWord_stack h3
  have hsize : (memOpd 2).eval (envOf (fun _ => false) evm 0) = size.toNat := operand_eval (by simp [hs1, hs2, hs3])
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1]), hsize⟩ .nil)
  rw [eval_add, eval_num, eval_mul, eval_num, divCeil_eval _ hsize]
  simp only [Int.natCast_add, Int.natCast_mul]

theorem mcopy_takes : TakesByAligned (mcopyStep (fork := fork) (Meter := Meter))
    fun evm => (Expr.add (perWord OPCODE_MCOPY_BASE OPCODE_COPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 1, memOpd 2), (memOpd 0, memOpd 2)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨dest, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨src, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨len, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_held h4
  rw [popWord_memory h3, popWord_memory h2, popWord_memory h1, popWord_gas h3, popWord_gas h2,
    popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hs3 := popWord_stack h3
  have hlen : (memOpd 2).eval (envOf (fun _ => false) evm 0) = len.toNat := operand_eval (by simp [hs1, hs2, hs3])
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1, hs2]), hlen⟩
      (.cons ⟨operand_eval (by simp [hs1]), hlen⟩ .nil))
  rw [eval_add, eval_num, eval_mul, eval_num, divCeil_eval _ hlen]
  simp only [Int.natCast_add, Int.natCast_mul]

theorem returndatacopy_takes : TakesByAligned (returndatacopyStep (fork := fork) (Meter := Meter))
    fun evm => (Expr.add (perWord OPCODE_RETURNDATACOPY_BASE OPCODE_RETURNDATACOPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 0, memOpd 2)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨offset, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  have hc := chargeGas_held h4
  have hg : after.gas = e4.gas := by
    split at h
    · cases h
    · cases h; rfl
  rw [hg]
  rw [popWord_memory h3, popWord_memory h2, popWord_memory h1, popWord_gas h3, popWord_gas h2,
    popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hs3 := popWord_stack h3
  have hsize : (memOpd 2).eval (envOf (fun _ => false) evm 0) = size.toNat := operand_eval (by simp [hs1, hs2, hs3])
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1]), hsize⟩ .nil)
  rw [eval_add, eval_num, eval_mul, eval_num, divCeil_eval _ hsize]
  simp only [Int.natCast_add, Int.natCast_mul]

theorem log_takes {n : Nat} : TakesByAligned (logStep (fork := fork) (Meter := Meter) n)
    fun evm => (Expr.add (.add (.add (.num OPCODE_LOG_BASE) (.mul (.num OPCODE_LOG_TOPIC) (.num n)))
      (.mul (.num OPCODE_LOG_DATA_PER_BYTE) (memOpd 1))) (.mem [(memOpd 0, memOpd 1)])).eval
        (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨topics, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  have hc := chargeGasAndMemory_held h4
  have hg : after.gas = e4.gas := by
    split at h
    · cases h
    · cases h; rfl
  rw [hg]
  obtain ⟨hg3, hm3⟩ := popTopics_frame h3
  rw [hm3, popWord_memory h2, popWord_memory h1, hg3, popWord_gas h2, popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hsize : (memOpd 1).eval (envOf (fun _ => false) evm 0) = size.toNat := operand_eval (by simp [hs1, hs2])
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1]), hsize⟩ .nil)
  have hsize' : ((envOf (fun _ => false) evm 0 (.operand 1) : Nat) : Int) = size.toNat := hsize
  simp only [eval_add, eval_mul, eval_num, logCost, Int.natCast_add, Int.natCast_mul]
  change (OPCODE_LOG_BASE : Int) + (OPCODE_LOG_TOPIC : Int) * n +
      (OPCODE_LOG_DATA_PER_BYTE : Int) * (envOf (fun _ => false) evm 0 (.operand 1)) = _
  rw [hsize']
  omega

theorem haltWithOutput_takes : TakesByAligned (haltWithOutput (fork := fork) (Meter := Meter))
    fun evm => (Expr.mem [(memOpd 0, memOpd 1)]).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_held h3
  rw [popWord_memory h2, popWord_memory h1, popWord_gas h2, popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  exact gas_mem hmod hc
    (.cons ⟨operand_eval (by simp [hs1]), operand_eval (by simp [hs1, hs2])⟩ .nil)

theorem revert_takes : TakesByAligned (revertStep (fork := fork) (Meter := Meter))
    fun evm => (Expr.mem [(memOpd 0, memOpd 1)]).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact haltWithOutput_takes evm e1 hmod h1

/-! ## The costs are what EthLib charges -/

omit [ExactGasMeter Meter] in
private theorem instruction_revert (since : Op.revert.since ≤ fork) :
    instruction (Meter := Meter) fork .revert = some revertStep := by
  have h : Fork.byzantium ≤ fork := since
  exact show Option.orElse (if Fork.byzantium ≤ fork then some revertStep else none) _ =
    some revertStep by simp [h]

/-- Each cost is what EthLib's interpreter charges at a fork that has the opcode. -/
theorem memoryCost_means {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : memoryCost op = some e) : Means fork op e Meter := by
  cases op <;> cases h
  case keccak256 => exact means_of_aligned since ⟨_, rfl, keccak256_takes⟩
  case mload => exact means_of_aligned since ⟨_, rfl, mload_takes⟩
  case mstore => exact means_of_aligned since ⟨_, rfl, mstore_takes⟩
  case mstore8 => exact means_of_aligned since ⟨_, rfl, mstore8_takes⟩
  case calldatacopy =>
    exact means_of_aligned since ⟨_, rfl, copyToMemory_takes (source := fun evm => evm.message.calldata)⟩
  case codecopy =>
    exact means_of_aligned since ⟨_, rfl, copyToMemory_takes (source := fun evm => evm.code)⟩
  case returndatacopy => exact means_of_aligned since ⟨_, rfl, returndatacopy_takes⟩
  case mcopy => exact means_of_aligned since ⟨_, rfl, mcopy_takes⟩
  case log => exact means_of_aligned since ⟨_, rfl, log_takes⟩
  case «return» => exact means_of_aligned since ⟨_, rfl, haltWithOutput_takes⟩
  case revert => exact means_of_aligned since ⟨_, instruction_revert since, revert_takes⟩

/-! ## Error conditions -/

theorem memoryHalt_wellFormed {op : Op} {need cond : Expr} (h : memoryHalt op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧ cond.WellFormed ((inputs op).getD []).length := by
  unfold memoryHalt at h
  cases hm : memoryCost op with
  | none => simp only [hm, Option.map_none, reduceCtorEq] at h
  | some e =>
    simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨memoryCost_wellFormed hm, ?_⟩
    cases op <;> first
      | exact trivial
      | exact ⟨trivial, ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _),
          Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩⟩

/-- `base + mem(…)` is the price and the growth of memory that EthLib charges. -/
theorem eval_add_mem {env : Env} {c : Nat} {ranges' : List (U256 × U256)} {base : Expr}
    {ranges : List (Expr × Expr)} (hmod : env .msize % 32 = 0) (hbase : base.eval env = c)
    (hr : RangesAre env ranges ranges') :
    (Expr.add base (.mem ranges)).eval env = (c + (extendMemory (env .msize) ranges').cost : Nat) := by
  rw [eval_add, hbase, mem_eval _ hr hmod, Int.natCast_add]

theorem perWord_eval (env : Env) {b p n : Nat} {s : Expr} (hs : s.eval env = n) :
    (perWord b p s).eval env = (b + p * wordCount n : Nat) := by
  rw [eval_add, eval_num, eval_mul, eval_num, divCeil_eval _ hs, Int.natCast_add, Int.natCast_mul]

/-- An instruction fails exactly when the gas left is below `need` or `cond` holds, in every frame
with whole words of memory and at least `k` words on the stack. -/
abbrev FailsIff (run : Evm fork Meter → Except EvmError (Evm fork Meter)) (k : Nat)
    (need cond : Expr) : Prop :=
  ∀ evm, evm.memory.size % 32 = 0 → k ≤ evm.stack.val.length →
    ((∃ e, run evm = .error e) ↔ (GasMeter.gasLeft evm.gas : Int) < need.eval (envOf (fun _ => false) evm 0) ∨
      cond.eval (envOf (fun _ => false) evm 0) ≠ 0)

omit [GasMeter Meter] [ExactGasMeter Meter] in
/-- The words of a stack of at least two. -/
theorem stack_two {evm : Evm fork Meter} (h : 2 ≤ evm.stack.val.length) :
    ∃ a b rest, evm.stack.val = a :: b :: rest := by
  rcases hs : evm.stack.val with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [hs] at h
  exact ⟨a, b, rest, rfl⟩

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem stack_three {evm : Evm fork Meter} (h : 3 ≤ evm.stack.val.length) :
    ∃ a b c rest, evm.stack.val = a :: b :: c :: rest := by
  rcases hs : evm.stack.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [hs] at h
  exact ⟨a, b, c, rest, rfl⟩

private theorem chargeGas_eq {evm : Evm fork Meter} {n : Nat} :
    chargeGas evm n = if GasMeter.gasLeft evm.gas < n then .error .outOfGas else .ok { evm with gas := paid evm.gas n } := by
  by_cases h : GasMeter.gasLeft evm.gas < n <;>
    simp only [chargeGas, ExactGasMeter.charge_eq, h, ↓reduceIte, bind, Except.bind, pure, Except.pure]

private theorem chargeGasAndMemory_eq {evm : Evm fork Meter} {c : Nat} {rs : List (U256 × U256)} :
    chargeGasAndMemory evm c rs =
      let ext := extendMemory evm.memory.size rs
      if GasMeter.gasLeft evm.gas < c + ext.cost then .error .outOfGas
      else .ok { evm with
        gas := paid evm.gas (c + ext.cost),
        memory := memoryExtend evm.memory ext.expandBy } := by
  by_cases h : GasMeter.gasLeft evm.gas < c + (extendMemory evm.memory.size rs).cost <;>
    simp only [chargeGasAndMemory, chargeGas_eq, h, ↓reduceIte, bind, Except.bind, pure, Except.pure]

private theorem chargeGasAndMemory_bind_pure_fails {evm : Evm fork Meter} {c : Nat}
    {rs : List (U256 × U256)} {f : Evm fork Meter → Evm fork Meter} :
    (∃ e, (chargeGasAndMemory evm c rs >>= fun a => pure (f a)) = .error e) ↔
      (GasMeter.gasLeft evm.gas : Int) < ((c + (extendMemory evm.memory.size rs).cost : Nat) : Int) ∨ (0 : Int) ≠ 0 := by
  rw [chargeGasAndMemory_eq]
  by_cases hgas : GasMeter.gasLeft evm.gas < c + (extendMemory evm.memory.size rs).cost
  · simp only [hgas, ↓reduceIte, bind, Except.bind, ne_eq, not_true_eq_false, or_false]
    exact ⟨fun _ => by exact_mod_cast hgas, fun _ => ⟨_, rfl⟩⟩
  · simp only [hgas, ↓reduceIte, bind, Except.bind, pure, Except.pure, ne_eq, not_true_eq_false,
      or_false]
    exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd (by exact_mod_cast h) hgas⟩

omit [GasMeter Meter] [ExactGasMeter Meter] in
private theorem pushWord_eq_ok {evm : Evm fork Meter} {x : U256}
    (h : evm.stack.val.length < STACK_LIMIT) :
    ∃ after, pushWord evm x = .ok after := by
  have hne : evm.stack.val.length ≠ STACK_LIMIT := Nat.ne_of_lt h
  simp only [pushWord, Stack.push, hne, ↓reduceDIte, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

private theorem chargeGasAndMemory_bind_push_fails {evm : Evm fork Meter} {c : Nat}
    {rs : List (U256 × U256)} {v : Evm fork Meter → U256} {f : Evm fork Meter → Evm fork Meter}
    (hlt : evm.stack.val.length < STACK_LIMIT) :
    (∃ e, (chargeGasAndMemory evm c rs >>= fun a => pushWord a (v a) >>= fun b => pure (f b)) =
        .error e) ↔
      (GasMeter.gasLeft evm.gas : Int) < ((c + (extendMemory evm.memory.size rs).cost : Nat) : Int) ∨ (0 : Int) ≠ 0 := by
  rw [chargeGasAndMemory_eq]
  by_cases hgas : GasMeter.gasLeft evm.gas < c + (extendMemory evm.memory.size rs).cost
  · simp only [hgas, ↓reduceIte, bind, Except.bind, ne_eq, not_true_eq_false, or_false]
    exact ⟨fun _ => by exact_mod_cast hgas, fun _ => ⟨_, rfl⟩⟩
  · simp only [hgas, ↓reduceIte, bind, Except.bind, ne_eq, not_true_eq_false, or_false]
    obtain ⟨b, hpush⟩ := pushWord_eq_ok (evm := { evm with
      memory := memoryExtend evm.memory (extendMemory evm.memory.size rs).expandBy,
      gas := paid evm.gas (c + (extendMemory evm.memory.size rs).cost) }) (x := v _) hlt
    rw [hpush]
    exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd (by exact_mod_cast h) hgas⟩

omit [GasMeter Meter] [ExactGasMeter Meter] in
private theorem popWord_step {evm : Evm fork Meter} {x : U256} {rest : List U256}
    (h : evm.stack.val = x :: rest) :
    ∃ hr, popWord evm = .ok (x, { evm with stack := ⟨rest, hr⟩ }) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, vjd, gas, running, message, output, rd, state,
    substate, error⟩
  simp only at h; subst h
  exact ⟨_, rfl⟩

theorem mstore_fails : FailsIff (mstoreStep (fork := fork) (Meter := Meter)) 2
    (.add (.num OPCODE_MSTORE_BASE) (.mem [(memOpd 0, .num 32)])) (.num 0) := by
  intro evm hmod hlen
  obtain ⟨a, b, rest, hs⟩ := stack_two hlen
  rw [eval_add_mem (ranges' := [(a, 32)]) hmod rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil),
    eval_num]
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  obtain ⟨hr2, hp2⟩ := popWord_step (evm := { evm with stack := ⟨b :: rest, hr1⟩ }) rfl
  simp only [mstoreStep, bind, Except.bind, hp1, hp2]
  exact chargeGasAndMemory_bind_pure_fails

theorem mstore8_fails : FailsIff (mstore8Step (fork := fork) (Meter := Meter)) 2
    (.add (.num OPCODE_MSTORE8_BASE) (.mem [(memOpd 0, .num 1)])) (.num 0) := by
  intro evm hmod hlen
  obtain ⟨a, b, rest, hs⟩ := stack_two hlen
  rw [eval_add_mem (ranges' := [(a, 1)]) hmod rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil),
    eval_num]
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  obtain ⟨hr2, hp2⟩ := popWord_step (evm := { evm with stack := ⟨b :: rest, hr1⟩ }) rfl
  simp only [mstore8Step, bind, Except.bind, hp1, hp2]
  exact chargeGasAndMemory_bind_pure_fails

theorem mload_fails : FailsIff (mloadStep (fork := fork) (Meter := Meter)) 1
    (.add (.num OPCODE_MLOAD_BASE) (.mem [(memOpd 0, .num 32)])) (.num 0) := by
  intro evm hmod hlen
  obtain ⟨a, rest, hs⟩ : ∃ a rest, evm.stack.val = a :: rest := by
    rcases hs : evm.stack.val with _ | ⟨a, rest⟩ <;> simp [hs] at hlen
    exact ⟨a, rest, rfl⟩
  rw [eval_add_mem (ranges' := [(a, 32)]) hmod rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil),
    eval_num]
  have hlt : rest.length < STACK_LIMIT := by
    have := evm.stack.property; rw [hs] at this; exact Nat.lt_of_succ_le this
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  simp only [mloadStep, bind, Except.bind, hp1]
  exact chargeGasAndMemory_bind_push_fails hlt

theorem keccak256_fails : FailsIff (keccak256Step (fork := fork) (Meter := Meter)) 2
    (.add (perWord OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD (memOpd 1)) (.mem [(memOpd 0, memOpd 1)]))
    (.num 0) := by
  intro evm hmod hlen
  obtain ⟨a, b, rest, hs⟩ := stack_two hlen
  have hb : (memOpd 1).eval (envOf (fun _ => false) evm 0) = b.toNat := operand_eval (by simp [hs])
  rw [eval_add_mem (ranges' := [(a, b)]) hmod (perWord_eval _ hb)
    (.cons ⟨operand_eval (by simp [hs]), hb⟩ .nil), eval_num]
  have hlt : rest.length < STACK_LIMIT := by
    have := evm.stack.property; rw [hs] at this; exact Nat.lt_of_succ_le (Nat.le_of_succ_le this)
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  obtain ⟨hr2, hp2⟩ := popWord_step (evm := { evm with stack := ⟨b :: rest, hr1⟩ }) rfl
  simp only [keccak256Step, keccak256Cost, bind, Except.bind, hp1, hp2]
  exact chargeGasAndMemory_bind_push_fails hlt

theorem copyToMemory_fails {base : Nat} {source : Evm fork Meter → ByteArray} :
    FailsIff (fun evm => copyToMemory (fork := fork) (Meter := Meter) base (source evm) evm) 3
    (.add (perWord base OPCODE_COPY_PER_WORD (memOpd 2)) (.mem [(memOpd 0, memOpd 2)])) (.num 0) := by
  intro evm hmod hlen
  obtain ⟨a, b, c, rest, hs⟩ := stack_three hlen
  have hc : (memOpd 2).eval (envOf (fun _ => false) evm 0) = c.toNat := operand_eval (by simp [hs])
  rw [eval_add_mem (ranges' := [(a, c)]) hmod (perWord_eval _ hc)
    (.cons ⟨operand_eval (by simp [hs]), hc⟩ .nil), eval_num]
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  obtain ⟨hr2, hp2⟩ := popWord_step (evm := { evm with stack := ⟨b :: c :: rest, hr1⟩ }) rfl
  obtain ⟨hr3, hp3⟩ := popWord_step (evm := { evm with stack := ⟨c :: rest, hr2⟩ }) rfl
  simp only [copyToMemory, bind, Except.bind, hp1, hp2, hp3]
  exact chargeGasAndMemory_bind_pure_fails

theorem mcopy_fails : FailsIff (mcopyStep (fork := fork) (Meter := Meter)) 3
    (.add (perWord OPCODE_MCOPY_BASE OPCODE_COPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 1, memOpd 2), (memOpd 0, memOpd 2)])) (.num 0) := by
  intro evm hmod hlen
  obtain ⟨a, b, c, rest, hs⟩ := stack_three hlen
  have hc : (memOpd 2).eval (envOf (fun _ => false) evm 0) = c.toNat := operand_eval (by simp [hs])
  rw [eval_add_mem (ranges' := [(b, c), (a, c)]) hmod (perWord_eval _ hc)
    (.cons ⟨operand_eval (by simp [hs]), hc⟩ (.cons ⟨operand_eval (by simp [hs]), hc⟩ .nil)),
    eval_num]
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  obtain ⟨hr2, hp2⟩ := popWord_step (evm := { evm with stack := ⟨b :: c :: rest, hr1⟩ }) rfl
  obtain ⟨hr3, hp3⟩ := popWord_step (evm := { evm with stack := ⟨c :: rest, hr2⟩ }) rfl
  simp only [mcopyStep, bind, Except.bind, hp1, hp2, hp3]
  exact chargeGasAndMemory_bind_pure_fails

theorem returndatacopy_fails : FailsIff (returndatacopyStep (fork := fork) (Meter := Meter)) 3
    (.add (perWord OPCODE_RETURNDATACOPY_BASE OPCODE_RETURNDATACOPY_PER_WORD (memOpd 2))
      (.mem [(memOpd 0, memOpd 2)])) (.lt (.term .returndatasize) (.add (memOpd 1) (memOpd 2))) := by
  intro evm hmod hlen
  obtain ⟨a, b, c, rest, hs⟩ := stack_three hlen
  have hc : (memOpd 2).eval (envOf (fun _ => false) evm 0) = c.toNat := operand_eval (by simp [hs])
  have hb : (memOpd 1).eval (envOf (fun _ => false) evm 0) = b.toNat := operand_eval (by simp [hs])
  rw [eval_add_mem (ranges' := [(a, c)]) hmod (perWord_eval _ hc)
    (.cons ⟨operand_eval (by simp [hs]), hc⟩ .nil)]
  have hcond : (Expr.lt (.term .returndatasize) (.add (memOpd 1) (memOpd 2))).eval
      (envOf (fun _ => false) evm 0) = ofBool (decide ((evm.returnData.size : Int) < b.toNat + c.toNat)) := by
    rw [eval_lt, eval_add, hb, hc]; rfl
  rw [hcond]
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  obtain ⟨hr2, hp2⟩ := popWord_step (evm := { evm with stack := ⟨b :: c :: rest, hr1⟩ }) rfl
  obtain ⟨hr3, hp3⟩ := popWord_step (evm := { evm with stack := ⟨c :: rest, hr2⟩ }) rfl
  simp only [returndatacopyStep, bind, Except.bind, hp1, hp2, hp3, chargeGas_eq, pure, Except.pure,
    throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, ofBool]
  by_cases hgas : GasMeter.gasLeft evm.gas <
      OPCODE_RETURNDATACOPY_BASE + OPCODE_RETURNDATACOPY_PER_WORD * wordCount c.toNat +
        (extendMemory evm.memory.size [(a, c)]).cost
  · simp only [hgas, ↓reduceIte]
    exact ⟨fun _ => .inl (by exact_mod_cast hgas), fun _ => ⟨_, rfl⟩⟩
  · simp only [hgas, ↓reduceIte]
    by_cases hr : evm.returnData.size < b.toNat + c.toNat
    · have hr' : (evm.returnData.size : Int) < b.toNat + c.toNat := by exact_mod_cast hr
      simp only [show b.toNat + c.toNat > evm.returnData.size from hr, hr', decide_true,
        ↓reduceIte]
      exact ⟨fun _ => .inr (by decide), fun _ => ⟨_, rfl⟩⟩
    · have hr' : ¬ (evm.returnData.size : Int) < b.toNat + c.toNat := by omega
      simp only [show ¬ b.toNat + c.toNat > evm.returnData.size from hr, hr', decide_false,
        Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, or_false]
      exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd (by exact_mod_cast h) hgas⟩

theorem haltWithOutput_fails : FailsIff (haltWithOutput (fork := fork) (Meter := Meter)) 2
    (.mem [(memOpd 0, memOpd 1)]) (.num 0) := by
  intro evm hmod hlen
  obtain ⟨a, b, rest, hs⟩ := stack_two hlen
  rw [mem_eval (ranges' := [(a, b)]) _
    (.cons ⟨operand_eval (by simp [hs]), operand_eval (by simp [hs])⟩ .nil) hmod, eval_num]
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  obtain ⟨hr2, hp2⟩ := popWord_step (evm := { evm with stack := ⟨b :: rest, hr1⟩ }) rfl
  simp only [haltWithOutput, bind, Except.bind, hp1, hp2]
  have h := chargeGasAndMemory_bind_pure_fails (evm := { evm with stack := ⟨rest, hr2⟩ })
    (c := 0) (rs := [(a, b)])
    (f := fun e => { e with running := false, output := memoryReadBytes e.memory a.toNat b.toNat })
  rw [Nat.zero_add] at h
  exact h

theorem revert_fails : FailsIff (revertStep (fork := fork) (Meter := Meter)) 2
    (.mem [(memOpd 0, memOpd 1)]) (.num 0) := by
  intro evm hmod hlen
  rw [← haltWithOutput_fails evm hmod hlen]
  simp only [revertStep, bind, Except.bind]
  cases haltWithOutput evm <;> simp [pure, Except.pure]

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem popWord_ok {evm : Evm fork Meter} {x : U256} {rest : List U256}
    (h : evm.stack.val = x :: rest) :
    ∃ hr, popWord evm = .ok (x, { evm with stack := ⟨rest, hr⟩ }) :=
  popWord_step h

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem popTopics_ok (n : Nat) : ∀ (evm : Evm fork Meter), n ≤ evm.stack.val.length →
    ∃ topics hr, popTopics evm n = .ok (topics, { evm with stack := ⟨evm.stack.val.drop n, hr⟩ }) := by
  induction n with
  | zero => intro evm _; exact ⟨[], by simpa using evm.stack.property, rfl⟩
  | succ k ih =>
    intro evm hlen
    rcases hs : evm.stack.val with _ | ⟨x, rest⟩
    · simp [hs] at hlen
    · obtain ⟨hr, hp⟩ := popWord_ok hs
      obtain ⟨topics, hr', ht⟩ := ih { evm with stack := ⟨rest, hr⟩ } (by simp [hs] at hlen ⊢; omega)
      refine ⟨U256.toBeBytes x :: topics, by simpa [hs] using hr', ?_⟩
      simp only [popTopics, bind, Except.bind, hp, ht]
      rfl

theorem log_fails {n : Nat} : FailsIff (logStep (fork := fork) (Meter := Meter) n) (n + 2)
    (.add (.add (.add (.num OPCODE_LOG_BASE) (.mul (.num OPCODE_LOG_TOPIC) (.num n)))
      (.mul (.num OPCODE_LOG_DATA_PER_BYTE) (memOpd 1))) (.mem [(memOpd 0, memOpd 1)])) (.term .static) := by
  intro evm hmod hlen
  obtain ⟨a, b, rest, hs⟩ := stack_two (by omega : 2 ≤ evm.stack.val.length)
  have hb : (memOpd 1).eval (envOf (fun _ => false) evm 0) = b.toNat := operand_eval (by simp [hs])
  have hbase : (Expr.add (.add (.num OPCODE_LOG_BASE) (.mul (.num OPCODE_LOG_TOPIC) (.num n)))
      (.mul (.num OPCODE_LOG_DATA_PER_BYTE) (memOpd 1))).eval (envOf (fun _ => false) evm 0) =
      (logCost n b : Nat) := by
    have hb' : ((envOf (fun _ => false) evm 0 (.operand 1) : Nat) : Int) = b.toNat := hb
    simp only [eval_add, eval_mul, eval_num, logCost, Int.natCast_add, Int.natCast_mul]
    change (OPCODE_LOG_BASE : Int) + (OPCODE_LOG_TOPIC : Int) * n +
        (OPCODE_LOG_DATA_PER_BYTE : Int) * (envOf (fun _ => false) evm 0 (.operand 1)) = _
    rw [hb']
    omega
  rw [eval_add_mem (ranges' := [(a, b)]) hmod hbase (.cons ⟨operand_eval (by simp [hs]), hb⟩ .nil)]
  have hst_eval : (Expr.term .static).eval (envOf (fun _ => false) evm 0) = bit evm.message.isStatic := rfl
  rw [hst_eval]
  obtain ⟨hr1, hp1⟩ := popWord_step hs
  obtain ⟨hr2, hp2⟩ := popWord_step (evm := { evm with stack := ⟨b :: rest, hr1⟩ }) rfl
  obtain ⟨topics, hr3, ht⟩ := popTopics_ok n { evm with stack := ⟨rest, hr2⟩ }
    (by simp [hs] at hlen ⊢; omega)
  simp only [logStep, bind, Except.bind, hp1, hp2, ht, chargeGasAndMemory_eq, pure, Except.pure,
    throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bit]
  by_cases hgas : GasMeter.gasLeft evm.gas < logCost n b + (extendMemory evm.memory.size [(a, b)]).cost
  · simp only [hgas, ↓reduceIte]
    exact ⟨fun _ => .inl (by exact_mod_cast hgas), fun _ => ⟨_, rfl⟩⟩
  · simp only [hgas, ↓reduceIte]
    by_cases hst : evm.message.isStatic
    · simp only [hst, ↓reduceIte]
      exact ⟨fun _ => .inr (by decide), fun _ => ⟨_, rfl⟩⟩
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨_, h⟩ => (by cases h),
        fun h => h.elim (fun h => absurd (by exact_mod_cast h) hgas) (fun h => absurd rfl h)⟩

/-! ### The frame's error -/

/-- An instruction leaves the frame's error as it was, or sets it to REVERT. -/
abbrev KeepsError (run : Evm fork Meter → Except EvmError (Evm fork Meter)) : Prop :=
  ∀ evm after, run evm = .ok after → after.error = evm.error ∨ after.error = some .revert

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem popWord_error {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : after.error = evm.error := by
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

omit [ExactGasMeter Meter] in
theorem chargeGas_error {evm after : Evm fork Meter} {n : Nat}
    (h : chargeGas evm n = .ok after) : after.error = evm.error := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

omit [ExactGasMeter Meter] in
theorem chargeGasAndMemory_error {evm after : Evm fork Meter} {c : Nat} {r : List (U256 × U256)}
    (h : chargeGasAndMemory evm c r = .ok after) : after.error = evm.error := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  have h2 := chargeGas_error h1
  exact h2

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem pushWord_error {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) : after.error = evm.error := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

omit [GasMeter Meter] [ExactGasMeter Meter] in
theorem popTopics_error {evm after : Evm fork Meter} {n : Nat} {topics}
    (h : popTopics evm n = .ok (topics, after)) : after.error = evm.error := by
  induction n generalizing evm topics with
  | zero => cases h; rfl
  | succ k ih =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
    cases h
    exact (ih h2).trans (popWord_error h1)

omit [ExactGasMeter Meter] in
theorem mstore_keeps : KeepsError (mstoreStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact .inl ((chargeGasAndMemory_error h3).trans ((popWord_error h2).trans (popWord_error h1)))

omit [ExactGasMeter Meter] in
theorem mstore8_keeps : KeepsError (mstore8Step (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact .inl ((chargeGasAndMemory_error h3).trans ((popWord_error h2).trans (popWord_error h1)))

omit [ExactGasMeter Meter] in
theorem mload_keeps : KeepsError (mloadStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  exact .inl ((pushWord_error h4).trans ((chargeGasAndMemory_error h3).trans (popWord_error h1)))

omit [ExactGasMeter Meter] in
theorem keccak256_keeps : KeepsError (keccak256Step (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  exact .inl ((pushWord_error h4).trans ((chargeGasAndMemory_error h3).trans
    ((popWord_error h2).trans (popWord_error h1))))

omit [ExactGasMeter Meter] in
theorem copyToMemory_keeps {base : Nat} {source : Evm fork Meter → ByteArray} :
    KeepsError (fun evm => copyToMemory (fork := fork) (Meter := Meter) base (source evm) evm) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  exact .inl ((chargeGasAndMemory_error h4).trans ((popWord_error h3).trans
    ((popWord_error h2).trans (popWord_error h1))))

omit [ExactGasMeter Meter] in
theorem mcopy_keeps : KeepsError (mcopyStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  exact .inl ((chargeGasAndMemory_error h4).trans ((popWord_error h3).trans
    ((popWord_error h2).trans (popWord_error h1))))

omit [ExactGasMeter Meter] in
theorem returndatacopy_keeps : KeepsError (returndatacopyStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  have he : after.error = e4.error := by
    split at h
    · cases h
    · cases h; rfl
  exact .inl (he.trans ((chargeGas_error h4).trans ((popWord_error h3).trans
    ((popWord_error h2).trans (popWord_error h1)))))

omit [ExactGasMeter Meter] in
theorem log_keeps {n : Nat} : KeepsError (logStep (fork := fork) (Meter := Meter) n) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  have he : after.error = e4.error := by
    split at h
    · cases h
    · cases h; rfl
  exact .inl (he.trans ((chargeGasAndMemory_error h4).trans ((popTopics_error h3).trans
    ((popWord_error h2).trans (popWord_error h1)))))

omit [ExactGasMeter Meter] in
theorem haltWithOutput_keeps : KeepsError (haltWithOutput (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact .inl ((chargeGasAndMemory_error h3).trans ((popWord_error h2).trans (popWord_error h1)))

omit [ExactGasMeter Meter] in
theorem revert_keeps : KeepsError (revertStep (fork := fork) (Meter := Meter)) := by
  intro evm after h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h; exact .inr rfl

/-! ### The halts -/

omit [ExactGasMeter Meter] in
/-- An opcode whose instruction keeps the frame's error and fails exactly by `FailsIff` halts
exactly when the gas left is below `need` or `cond` holds. -/
theorem haltsIff_of_instruction {op : Op} {need cond : Expr} {k : Nat} (since : op.since ≤ fork)
    (haddr : addressOperand op = fun _ => false)
    (hk : ∀ evm : Evm fork Meter, StackFits op evm → k ≤ evm.stack.val.length)
    (h : ∃ run, instruction (Meter := Meter) fork op = some run ∧ KeepsError run ∧
      FailsIff run k need cond) :
    HaltsIff fork op need cond Meter := by
  obtain ⟨run, hrun, hkeep, hfail⟩ := h
  refine ⟨since, ?_⟩
  intro evm hpc hop hmod hnone hfits habort
  rw [haddr, ← hfail evm hmod (hk evm hfits)]
  simp only [step, stepWith, hpc, dite_true, hop, hrun, id] at habort ⊢
  cases hr : run evm with
  | error e =>
    simp only [hr, Functor.map, Except.map] at habort ⊢
    exact ⟨fun _ => ⟨e, rfl⟩, fun _ => .inl ⟨e, rfl, habort e rfl⟩⟩
  | ok a =>
    simp only [Functor.map, Except.map]
    constructor
    · rintro (⟨e, he, -⟩ | ⟨after, e, he, herr, hne⟩)
      · cases he
      · cases he
        rcases hkeep evm _ hr with h | h <;> rw [h] at herr
        · rw [hnone] at herr; cases herr
        · cases herr; exact absurd rfl hne
    · rintro ⟨e, he⟩; cases he

omit [ExactGasMeter Meter] in
private theorem halts_of {op : Op} {need cond : Expr} {k : Nat}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (since : op.since ≤ fork) (hrun : instruction (Meter := Meter) fork op = some run)
    (hkeep : KeepsError run) (hfail : FailsIff run k need cond)
    (haddr : addressOperand op = fun _ => false)
    (hk : ∀ evm : Evm fork Meter, StackFits op evm → k ≤ evm.stack.val.length) :
    HaltsIff fork op need cond Meter :=
  haltsIff_of_instruction since haddr hk ⟨run, hrun, hkeep, hfail⟩

/-- Each opcode that grows memory halts, at a fork that has it, exactly when its gas left is
below its cost or its own condition holds. -/
theorem memoryHalt_iff {op : Op} {need cond : Expr} (since : op.since ≤ fork)
    (h : memoryHalt op = some (need, cond)) :
    HaltsIff fork op need cond Meter := by
  unfold memoryHalt at h
  cases hm : memoryCost op with
  | none => simp only [hm, Option.map_none, reduceCtorEq] at h
  | some e =>
    simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases op <;> cases hm
    case some.keccak256.refl =>
      exact halts_of since rfl keccak256_keeps keccak256_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.mload.refl =>
      exact halts_of since rfl mload_keeps mload_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.mstore.refl =>
      exact halts_of since rfl mstore_keeps mstore_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.mstore8.refl =>
      exact halts_of since rfl mstore8_keeps mstore8_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.calldatacopy.refl =>
      exact halts_of since rfl (copyToMemory_keeps (source := fun evm => evm.message.calldata))
        (copyToMemory_fails (source := fun evm => evm.message.calldata)) rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.codecopy.refl =>
      exact halts_of since rfl (copyToMemory_keeps (source := fun evm => evm.code))
        (copyToMemory_fails (source := fun evm => evm.code)) rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.returndatacopy.refl =>
      exact halts_of since rfl returndatacopy_keeps returndatacopy_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.mcopy.refl =>
      exact halts_of since rfl mcopy_keeps mcopy_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.log.refl =>
      exact halts_of since rfl log_keeps log_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact Nat.add_comm 2 _ ▸ ht)
    case some.return.refl =>
      exact halts_of since rfl haltWithOutput_keeps haltWithOutput_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
    case some.revert.refl =>
      exact halts_of since (instruction_revert since) revert_keeps revert_fails rfl
        (fun _ ⟨_, _, hw, ht, _⟩ => by cases hw; exact ht)
