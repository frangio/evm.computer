import EvmComputer.Gas.Steps
import EvmComputer.Operands
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Forall2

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

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

variable {fork : Fork}

/-! ## The costs -/

/-- The `i`th operand. -/
private abbrev opd (i : Nat) : Expr := .term (.operand i)

/-- `base + perWord × ⌈size / 32⌉`. -/
private abbrev perWord (base per : Nat) (size : Expr) : Expr :=
  .add (.num base) (.mul (.num per) (.divCeil size (.num 32)))

/-- The cost of an opcode that grows memory, or none for another opcode. -/
def memoryCost : Op → Option Expr
  | .keccak256 =>
    some (.add (perWord OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD (opd 1)) (.mem [(opd 0, opd 1)]))
  | .mload => some (.add (.num OPCODE_MLOAD_BASE) (.mem [(opd 0, .num 32)]))
  | .mstore => some (.add (.num OPCODE_MSTORE_BASE) (.mem [(opd 0, .num 32)]))
  | .mstore8 => some (.add (.num OPCODE_MSTORE8_BASE) (.mem [(opd 0, .num 1)]))
  | .calldatacopy =>
    some (.add (perWord OPCODE_CALLDATACOPY_BASE OPCODE_COPY_PER_WORD (opd 2)) (.mem [(opd 0, opd 2)]))
  | .codecopy =>
    some (.add (perWord OPCODE_CODECOPY_BASE OPCODE_COPY_PER_WORD (opd 2)) (.mem [(opd 0, opd 2)]))
  | .returndatacopy =>
    some (.add (perWord OPCODE_RETURNDATACOPY_BASE OPCODE_RETURNDATACOPY_PER_WORD (opd 2))
      (.mem [(opd 0, opd 2)]))
  | .mcopy =>
    -- EthLib grows memory for the source, then the destination.
    some (.add (perWord OPCODE_MCOPY_BASE OPCODE_COPY_PER_WORD (opd 2))
      (.mem [(opd 1, opd 2), (opd 0, opd 2)]))
  | .log n =>
    some (.add (.add (.add (.num OPCODE_LOG_BASE) (.mul (.num OPCODE_LOG_TOPIC) (.num n.val)))
      (.mul (.num OPCODE_LOG_DATA_PER_BYTE) (opd 1))) (.mem [(opd 0, opd 1)]))
  | .«return» | .revert => some (.mem [(opd 0, opd 1)])
  | _ => none

theorem memoryCost_wellFormed {op : Op} {e : Expr} (h : memoryCost op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  cases op <;> simp only [memoryCost, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Expr.WellFormed, Expr.RangesWellFormed, Term.WellFormed, inputs]

/-! ## The growth of memory -/

theorem ceil32_eq (x : Nat) : ceil32 x = 32 * ((x + 31) / 32) := by
  unfold ceil32 WORD_BYTES; split <;> omega

/-- EthLib's price of a memory of `x` bytes is `C` of its words, rounded up. -/
theorem memoryGasCost_int (x : Nat) :
    (memoryGasCost x : Int) = memPrice (((x + 31) / 32 : Nat) : Int) := by
  have : wordCount x = (x + 31) / 32 := by
    unfold wordCount WORD_BYTES; rw [ceil32_eq]; omega
  simp only [memoryGasCost, this, MEMORY_PER_WORD, memPrice, Nat.pow_two]
  push_cast; ring

theorem memoryGasCost_mono' {a b : Nat} (h : a ≤ b) : memoryGasCost a ≤ memoryGasCost b := by
  have hw : wordCount a ≤ wordCount b := by
    unfold wordCount WORD_BYTES; rw [ceil32_eq, ceil32_eq]; omega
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
        rw [hend, Int.natCast_add, Nat.cast_sub (memoryGasCost_mono' (by omega)),
          ← ih, memoryGasCost_int, memoryGasCost_int]
        rw [show (32 * ((m + 31) / 32) + 31) / 32 = (m + 31) / 32 by omega]
        ring

/-- `mem` over ranges whose values are the words `ranges'` is EthLib's growth of memory over
`ranges'`, when the memory size is a multiple of 32. -/
theorem mem_eval (env : Env) {ranges : List (Expr × Expr)} {ranges' : List (U256 × U256)}
    (h : List.Forall₂ (fun r r' => r.1.eval env = r'.1.toNat ∧ r.2.eval env = r'.2.toNat)
      ranges ranges') (aligned : env .msize % 32 = 0) :
    (Expr.mem ranges).eval env = (extendMemory (env .msize) ranges').cost := by
  rw [← memWords_cost env h, Expr.eval]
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

theorem popWord_memory {evm after : Evm fork Nat} {x : U256}
    (h : popWord evm = .ok (x, after)) : after.memory = evm.memory := by
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

theorem popTopics_frame {evm after : Evm fork Nat} {n : Nat} {topics}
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
theorem chargeGasAndMemory_nat {evm after : Evm fork Nat} {cost : Nat} {ranges}
    (h : chargeGasAndMemory evm cost ranges = .ok after) :
    (after.gas : Int) = evm.gas - (cost + (extendMemory evm.memory.size ranges).cost : Nat) := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  have h2 := chargeGas_nat h1
  exact h2

/-- An instruction takes exactly `cost` of each frame whose memory size is a multiple of 32. -/
abbrev TakesByAligned (run : Evm fork Nat → Except EvmError (Evm fork Nat))
    (cost : Evm fork Nat → Int) : Prop :=
  ∀ evm after, evm.memory.size % 32 = 0 → run evm = .ok after →
    (after.gas : Int) = evm.gas - cost evm

/-- `means_of_instruction` for an instruction that takes its cost only from the frames whose
memory size is a multiple of 32, which are the frames that `Means` speaks of. -/
theorem means_of_aligned {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : ∃ run, instruction (Meter := Nat) fork op = some run ∧
      TakesByAligned run fun evm => e.eval (envOf (addressOperand op) evm 0)) :
    Means fork op e := by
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

/-- A charge of a price and of the growth of memory, as `base + mem(…)`. -/
theorem gas_add_mem {evm : Evm fork Nat} {gas : Nat} {c : Nat} {ranges' : List (U256 × U256)}
    {base : Expr} {ranges : List (Expr × Expr)} (hmod : evm.memory.size % 32 = 0)
    (hc : (gas : Int) = evm.gas - (c + (extendMemory evm.memory.size ranges').cost : Nat))
    (hbase : base.eval (envOf (fun _ => false) evm 0) = c) (hr : RangesAre (envOf (fun _ => false) evm 0) ranges ranges') :
    (gas : Int) = evm.gas - (Expr.add base (.mem ranges)).eval (envOf (fun _ => false) evm 0) := by
  rw [Expr.eval, hbase, mem_eval _ hr hmod, hc]
  push_cast; rfl

/-- A charge of only the growth of memory, as `mem(…)`. -/
theorem gas_mem {evm : Evm fork Nat} {gas : Nat} {ranges' : List (U256 × U256)}
    {ranges : List (Expr × Expr)} (hmod : evm.memory.size % 32 = 0)
    (hc : (gas : Int) = evm.gas - (0 + (extendMemory evm.memory.size ranges').cost : Nat))
    (hr : RangesAre (envOf (fun _ => false) evm 0) ranges ranges') :
    (gas : Int) = evm.gas - (Expr.mem ranges).eval (envOf (fun _ => false) evm 0) := by
  rw [mem_eval _ hr hmod, hc, Nat.zero_add]
  rfl

theorem operand_eval {evm : Evm fork Nat} {i : Nat} {x : U256} (h : evm.stack.val.getD i 0 = x) :
    (opd i).eval (envOf (fun _ => false) evm 0) = x.toNat := by
  rw [← h]; rfl

theorem divCeil_eval (env : Env) {a : Expr} {n : Nat} (h : a.eval env = n) :
    (Expr.divCeil a (.num 32)).eval env = (wordCount n : Nat) := by
  have : wordCount n = (n + 31) / 32 := by
    unfold wordCount WORD_BYTES; rw [ceil32_eq]; omega
  rw [Expr.eval, h, this, Expr.eval]
  omega

/-! ## The instructions -/

theorem mstore_takes : TakesByAligned (mstoreStep (fork := fork) (Meter := Nat))
    fun evm => (Expr.add (.num OPCODE_MSTORE_BASE) (.mem [(opd 0, .num 32)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨value, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_nat h3
  rw [popWord_memory h2, popWord_memory h1, popWord_gas h2, popWord_gas h1] at hc
  have hs := popWord_stack h1
  exact gas_add_mem hmod hc rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil)

theorem mstore8_takes : TakesByAligned (mstore8Step (fork := fork) (Meter := Nat))
    fun evm => (Expr.add (.num OPCODE_MSTORE8_BASE) (.mem [(opd 0, .num 1)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨value, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_nat h3
  rw [popWord_memory h2, popWord_memory h1, popWord_gas h2, popWord_gas h1] at hc
  have hs := popWord_stack h1
  exact gas_add_mem hmod hc rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil)

theorem mload_takes : TakesByAligned (mloadStep (fork := fork) (Meter := Nat))
    fun evm => (Expr.add (.num OPCODE_MLOAD_BASE) (.mem [(opd 0, .num 32)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_nat h3
  rw [popWord_memory h1, popWord_gas h1] at hc
  have hs := popWord_stack h1
  rw [show (advance e4).gas = e4.gas from rfl, pushWord_gas h4]
  exact gas_add_mem hmod hc rfl (.cons ⟨operand_eval (by simp [hs]), rfl⟩ .nil)

theorem keccak256_takes : TakesByAligned (keccak256Step (fork := fork) (Meter := Nat))
    fun evm => (Expr.add (perWord OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD (opd 1))
      (.mem [(opd 0, opd 1)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_nat h3
  rw [popWord_memory h2, popWord_memory h1, popWord_gas h2, popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hsize : (opd 1).eval (envOf (fun _ => false) evm 0) = size.toNat := operand_eval (by simp [hs1, hs2])
  rw [show (advance e4).gas = e4.gas from rfl, pushWord_gas h4]
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1]), hsize⟩ .nil)
  rw [Expr.eval, Expr.eval, Expr.eval, divCeil_eval _ hsize]
  simp [Expr.eval, keccak256Cost]

theorem copyToMemory_takes {base : Nat} {source : Evm fork Nat → ByteArray} :
    TakesByAligned (fun evm => copyToMemory (fork := fork) (Meter := Nat) base (source evm) evm)
    fun evm => (Expr.add (perWord base OPCODE_COPY_PER_WORD (opd 2))
      (.mem [(opd 0, opd 2)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨offset, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_nat h4
  rw [popWord_memory h3, popWord_memory h2, popWord_memory h1, popWord_gas h3, popWord_gas h2,
    popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hs3 := popWord_stack h3
  have hsize : (opd 2).eval (envOf (fun _ => false) evm 0) = size.toNat := operand_eval (by simp [hs1, hs2, hs3])
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1]), hsize⟩ .nil)
  rw [Expr.eval, Expr.eval, Expr.eval, divCeil_eval _ hsize]
  simp [Expr.eval]

theorem mcopy_takes : TakesByAligned (mcopyStep (fork := fork) (Meter := Nat))
    fun evm => (Expr.add (perWord OPCODE_MCOPY_BASE OPCODE_COPY_PER_WORD (opd 2))
      (.mem [(opd 1, opd 2), (opd 0, opd 2)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨dest, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨src, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨len, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_nat h4
  rw [popWord_memory h3, popWord_memory h2, popWord_memory h1, popWord_gas h3, popWord_gas h2,
    popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hs3 := popWord_stack h3
  have hlen : (opd 2).eval (envOf (fun _ => false) evm 0) = len.toNat := operand_eval (by simp [hs1, hs2, hs3])
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1, hs2]), hlen⟩
      (.cons ⟨operand_eval (by simp [hs1]), hlen⟩ .nil))
  rw [Expr.eval, Expr.eval, Expr.eval, divCeil_eval _ hlen]
  simp [Expr.eval]

theorem returndatacopy_takes : TakesByAligned (returndatacopyStep (fork := fork) (Meter := Nat))
    fun evm => (Expr.add (perWord OPCODE_RETURNDATACOPY_BASE OPCODE_RETURNDATACOPY_PER_WORD (opd 2))
      (.mem [(opd 0, opd 2)])).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨offset, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  have hc := chargeGas_nat h4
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
  have hsize : (opd 2).eval (envOf (fun _ => false) evm 0) = size.toNat := operand_eval (by simp [hs1, hs2, hs3])
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1]), hsize⟩ .nil)
  rw [Expr.eval, Expr.eval, Expr.eval, divCeil_eval _ hsize]
  simp [Expr.eval]

theorem log_takes {n : Nat} : TakesByAligned (logStep (fork := fork) (Meter := Nat) n)
    fun evm => (Expr.add (.add (.add (.num OPCODE_LOG_BASE) (.mul (.num OPCODE_LOG_TOPIC) (.num n)))
      (.mul (.num OPCODE_LOG_DATA_PER_BYTE) (opd 1))) (.mem [(opd 0, opd 1)])).eval
        (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨topics, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  have hc := chargeGasAndMemory_nat h4
  have hg : after.gas = e4.gas := by
    split at h
    · cases h
    · cases h; rfl
  rw [hg]
  obtain ⟨hg3, hm3⟩ := popTopics_frame h3
  rw [hm3, popWord_memory h2, popWord_memory h1, hg3, popWord_gas h2, popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  have hsize : (opd 1).eval (envOf (fun _ => false) evm 0) = size.toNat := operand_eval (by simp [hs1, hs2])
  refine gas_add_mem hmod hc ?_
    (.cons ⟨operand_eval (by simp [hs1]), hsize⟩ .nil)
  have hsize' : ((envOf (fun _ => false) evm 0 (.operand 1) : Nat) : Int) = size.toNat := hsize
  simp only [Expr.eval, hsize', logCost]
  push_cast; ring

theorem haltWithOutput_takes : TakesByAligned (haltWithOutput (fork := fork) (Meter := Nat))
    fun evm => (Expr.mem [(opd 0, opd 1)]).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨⟨start, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  have hc := chargeGasAndMemory_nat h3
  rw [popWord_memory h2, popWord_memory h1, popWord_gas h2, popWord_gas h1] at hc
  have hs1 := popWord_stack h1
  have hs2 := popWord_stack h2
  exact gas_mem hmod hc
    (.cons ⟨operand_eval (by simp [hs1]), operand_eval (by simp [hs1, hs2])⟩ .nil)

theorem revert_takes : TakesByAligned (revertStep (fork := fork) (Meter := Nat))
    fun evm => (Expr.mem [(opd 0, opd 1)]).eval (envOf (fun _ => false) evm 0) := by
  intro evm after hmod h
  obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact haltWithOutput_takes evm e1 hmod h1

/-! ## The costs are what EthLib charges -/

/-- Each cost is what EthLib's interpreter charges at Fusaka. -/
theorem memoryCost_means {op : Op} {e : Expr} (h : memoryCost op = some e) :
    Means gasFork op e := by
  cases op <;> simp only [memoryCost, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    refine means_of_aligned (by simp only [Op.since]; decide) ⟨_, rfl, ?_⟩
  case keccak256 => exact keccak256_takes
  case mload => exact mload_takes
  case mstore => exact mstore_takes
  case mstore8 => exact mstore8_takes
  case calldatacopy => exact copyToMemory_takes (source := fun evm => evm.message.calldata)
  case codecopy => exact copyToMemory_takes (source := fun evm => evm.code)
  case returndatacopy => exact returndatacopy_takes
  case mcopy => exact mcopy_takes
  case log => exact log_takes
  case «return» => exact haltWithOutput_takes
  case revert => exact revert_takes
