module

public import EvmComputer.Gas.Costs.AmsterdamCallHalts
public import EvmComputer.Gas.Costs.FixedRange
public import EvmComputer.Gas.Costs.MemoryRange
public import EvmComputer.Gas.Costs.StateRange
public import EvmComputer.Gas.Costs.CallsRange

/-!
# Least and greatest gas at Glamsterdam

The least and greatest execution gas of each opcode at Glamsterdam (`gasRange_spec`). Bounds on the formulas give both ends, and frames whose steps the kernel runs
(`charged`) take them. State gas is not execution gas, so no range counts it.

The calls and the creations run at the greatest depth, where the step runs no message.
-/

public section

namespace EvmComputer.Gas.Amsterdam

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open StateCosts (ok_bind)
open Calls (opd callRanges callAddr noAddr callKind createKind kindOf)
open CallsRange (ite_num_nonneg ite_num_le callMem_nonneg createMem_nonneg eval_noUsed)

/-! ## Witnesses -/

/-- What the step of a frame takes, when it gives the next frame without an error other than REVERT. -/
def charged (evm : Frame) : Option Int :=
  match step .glamsterdam evm with
  | .ok (.next after) =>
    if after.error = none ∨ after.error = some .revert then
      some ((heldOf evm : Int) - heldOf after - burned (stepWithCharges .glamsterdam evm).2)
    else none
  | _ => none

/-- 32 bytes of zeros. -/
def zeros : ByteArray := ⟨Array.replicate 32 0⟩

theorem zeros_aligned : zeros.size % 32 = 0 := by decide

/-- A frame that runs the byte of `op` with `stack` and 2^200 gas, at `depth`, with one word of zeros as
its memory and one as its return data. -/
def witness (op : Op) (stack : List U256) (state : TransactionState := baseState)
    (substate : Substate := baseSubstate) (depth : Nat := 0) : Frame where
  pc := 0
  stack := ⟨stack.take STACK_LIMIT, List.length_take_le _ _⟩
  memory := zeros
  code := ⟨#[op.toByte]⟩
  validJumpDestinations := #[true]
  gas := .start (2 ^ 200) 0
  running := true
  message := { baseMessage .glamsterdam with depth }
  output := .empty
  returnData := zeros
  state := state
  substate := substate
  error := none

theorem charges_of_charged {op : Op} {stack : List U256} {state : TransactionState}
    {substate : Substate} {depth : Nat} {c : Int}
    (hb : Op.ofByte .glamsterdam op.toByte = some op)
    (h : charged (witness op stack state substate depth) = some c) :
    Charges .glamsterdam op (witness op stack state substate depth) c := by
  refine ⟨Nat.zero_lt_one, hb, zeros_aligned, rfl, .inl ?_⟩
  unfold charged at h
  split at h
  · rename_i after hs
    split at h
    · cases h
      exact ⟨after, hs, ‹_›, rfl⟩
    · cases h
  · cases h

/-- A range from bounds on the formula and what two steps take. -/
theorem range_of_bounds {op : Op} {e : Expr} {lo hi : Nat} {a b : Frame}
    (sound : ∀ (evm : Frame) c, Charges .glamsterdam op evm c →
      c = e.eval (envOf (addressOperand op) evm 0))
    (bounds : ∀ env : Env, lo ≤ e.eval env ∧ e.eval env ≤ hi)
    (least : Charges .glamsterdam op a lo) (greatest : Charges .glamsterdam op b hi) :
    GasRange .glamsterdam op lo (some hi) StateGasMeter :=
  ⟨fun evm c h => sound evm c h ▸ (bounds _).1, ⟨a, least⟩,
    fun evm c h => sound evm c h ▸ (bounds _).2, ⟨b, greatest⟩⟩

/-- A step of an opcode that starts no child takes its formula. -/
theorem charges_eq {op : Op} {e : Expr} {run : Frame → Except EvmError Frame}
    (hrun : instruction .glamsterdam op = some run) (he : executionCost op = some e)
    (evm : Frame) (c : Int) (h : Charges .glamsterdam op evm c) :
    c = e.eval (envOf (addressOperand op) evm 0) :=
  charges_eq_of_instruction hrun (executionCost_means he).1 h

/-- A memory range far enough costs more than 2^64. -/
abbrev far : U256 := BitVec.ofNat 256 (2 ^ 42)

/-! ## Bounds on the formulas -/

theorem accountAccess_bounds (env : Env) :
    100 ≤ accountAccess.eval env ∧ accountAccess.eval env ≤ 3000 := by
  simp only [accountAccess, Expr.eval]; split_ifs <;> omega

theorem codeAccess_bounds (env : Env) :
    200 ≤ codeAccess.eval env ∧ codeAccess.eval env ≤ 3100 := by
  simp only [codeAccess, Expr.eval]; split_ifs <;> omega

theorem sstore_bounds (env : Env) :
    100 ≤ sstoreExecution.eval env ∧ sstoreExecution.eval env ≤ 12100 := by
  simp only [sstoreExecution, Expr.eval]; split_ifs <;> omega

theorem selfdestruct_bounds (env : Env) :
    5000 ≤ selfdestructExecution.eval env ∧ selfdestructExecution.eval env ≤ 17000 := by
  simp only [selfdestructExecution, Expr.eval]; split_ifs <;> omega

theorem extcodecopy_lower {evm : Frame} (aligned : evm.memory.size % 32 = 0) :
    200 ≤ extcodecopyExecution.eval (envOf (addressOperand .extcodecopy) evm 0) := by
  have hmem := StateCosts.mem_one (envOf (addressOperand .extcodecopy) evm 0) (.operand 1)
    (.operand 3) (evm.stack.val.getD 1 0) (evm.stack.val.getD 3 0)
    (by simp [envOf, Term.value, addressOperand])
    (by simp [envOf, Term.value, addressOperand]) aligned
  have hacc := (codeAccess_bounds (envOf (addressOperand .extcodecopy) evm 0)).1
  have hw : 0 ≤ (Expr.mul (.num 3) (.divCeil (.term (.operand 3)) (.num 32))).eval
      (envOf (addressOperand .extcodecopy) evm 0) := by
    simp only [Expr.eval]; omega
  show (200 : Int) ≤ _ + _ + (Expr.mem _).eval _
  rw [hmem]; omega

theorem callExecution_ge (kind : CallKind) {evm : Frame} (aligned : evm.memory.size % 32 = 0) :
    100 ≤ (callExecution kind).eval (envOf callAddr evm 0) := by
  have hm := callMem_nonneg kind aligned 0
  have hu : (envOf callAddr evm 0) .used = 0 := rfl
  have h1 := ite_num_le (env := envOf callAddr evm 0) (c := .ne (opd 2) (.num 0))
    (show 2300 ≤ 11300 by decide)
  have h2 := fun n c => ite_num_nonneg (env := envOf callAddr evm 0) (n := n) (c := c)
  have h3 := h2 2900 (.term (.app .cold Calls.addressT))
  have h4 := h2 100 (.term (.app .delegated Calls.addressT))
  have h5 := h2 2900 (.and (.and (.term (.app .delegated Calls.addressT))
    (.term (.app .cold (.app .delegate Calls.addressT))))
      (.ne (.term (.app .delegate Calls.addressT)) (.term Calls.addressT)))
  cases kind <;>
    simp only [callExecution, callPrice, CallKind.sendsValue, ite_true, ite_false,
      Bool.false_eq_true, Calls.eval_add, Calls.eval_sub, Calls.eval_num, Calls.eval_used, hu] <;>
    push_cast <;> omega

theorem createExecution_ge (create2 : Bool) {evm : Frame} (aligned : evm.memory.size % 32 = 0) :
    12000 ≤ (createExecution create2).eval (envOf noAddr evm 0) := by
  have hm := createMem_nonneg aligned 0
  have hu : (envOf noAddr evm 0) .used = 0 := rfl
  have hw : 0 ≤ (Expr.divCeil (opd 2) (.num 32)).eval (envOf noAddr evm 0) := by
    simp only [Expr.eval]; omega
  have hmul (k : Nat) (e : Expr) : (Expr.mul (.num k) e).eval (envOf noAddr evm 0) =
      k * e.eval (envOf noAddr evm 0) := by simp [Expr.eval]
  cases create2 <;>
    simp only [createExecution, createPrice, ite_true, ite_false, Bool.false_eq_true,
      Calls.eval_add, Calls.eval_num, Calls.eval_used, hu, hmul] <;> omega

/-! ## Calls and creations add the gas of their child -/

theorem callExecution_linear (kind : CallKind) (evm : Frame) (u : Nat) :
    (callExecution kind).eval (envOf callAddr evm u) =
      (callExecution kind).eval (envOf callAddr evm 0) + u := by
  have hn := eval_noUsed callAddr evm u (callPrice kind) (by cases kind <;> rfl)
  have hs := eval_noUsed callAddr evm u (.ite (.num 2300) (.ne (opd 2) (.num 0))) rfl
  have hu : (envOf callAddr evm u) .used = u := rfl
  have hu0 : (envOf callAddr evm 0) .used = 0 := rfl
  cases kind <;>
    simp only [callExecution, CallKind.sendsValue, ite_true, ite_false, Bool.false_eq_true,
      Calls.eval_sub, Calls.eval_add, Calls.eval_used, hn, hs, hu, hu0] <;> omega

theorem createExecution_linear (create2 : Bool) (evm : Frame) (u : Nat) :
    (createExecution create2).eval (envOf noAddr evm u) =
      (createExecution create2).eval (envOf noAddr evm 0) + u := by
  have hn := eval_noUsed noAddr evm u (createPrice create2) (by cases create2 <;> rfl)
  have hu : (envOf noAddr evm u) .used = u := rfl
  have hu0 : (envOf noAddr evm 0) .used = 0 := rfl
  simp only [createExecution, Calls.eval_add, Calls.eval_used, hn, hu, hu0]; omega

/-- A range with no useful greatest gas, from a lower bound and what two steps take. -/
theorem range_of_lower {op : Op} {f : Frame → Int} {lo : Nat} {a b : Frame} {c : Int}
    (sound : ∀ (evm : Frame) c, Charges .glamsterdam op evm c → c = f evm)
    (lower : ∀ evm : Frame, evm.memory.size % 32 = 0 → lo ≤ f evm)
    (least : Charges .glamsterdam op a lo) (large : Charges .glamsterdam op b c)
    (hc : 2 ^ 64 ≤ c) : GasRange .glamsterdam op lo none StateGasMeter :=
  ⟨fun evm c h => sound evm c h ▸ lower evm h.choose_spec.2.1, ⟨a, least⟩, ⟨b, c, large, hc⟩⟩

theorem call_range {op : Op} {kind : CallKind} (hk : callKind op = some kind) {a b : Frame} {c : Int}
    (least : Charges .glamsterdam op a 100) (large : Charges .glamsterdam op b c)
    (hc : 2 ^ 64 ≤ c) : GasRange .glamsterdam op 100 none StateGasMeter := by
  have ha := Calls.addressOperand_call hk
  refine range_of_lower (f := fun evm => (callExecution kind).eval (envOf callAddr evm 0))
    (fun evm c h => ?_) (fun evm hm => callExecution_ge kind hm) least large hc
  have := charges_eq_of_linear (call_means hk).1
    (fun evm u => by rw [ha]; exact callExecution_linear kind evm u) h
  rwa [ha] at this

theorem create_range {op : Op} {create2 : Bool} (hk : createKind op = some create2) {a b : Frame}
    {c : Int} (least : Charges .glamsterdam op a 12000) (large : Charges .glamsterdam op b c)
    (hc : 2 ^ 64 ≤ c) : GasRange .glamsterdam op 12000 none StateGasMeter := by
  have ha := Calls.addressOperand_create hk
  refine range_of_lower (f := fun evm => (createExecution create2).eval (envOf noAddr evm 0))
    (fun evm c h => ?_) (fun evm hm => createExecution_ge create2 hm) least large hc
  have := charges_eq_of_linear (create_means hk).1
    (fun evm u => by rw [ha]; exact createExecution_linear create2 evm u) h
  rwa [ha] at this

/-! ## The ranges -/

open StateRanges (richState warmSubstate)

/-- A frame whose step takes 2^64 gas or more. -/
theorem large_charge {op : Op} {stack : List U256} {state : TransactionState} {substate : Substate}
    {depth : Nat} (hb : Op.ofByte .glamsterdam op.toByte = some op)
    (h : (charged (witness op stack state substate depth)).any (2 ^ 64 ≤ ·) = true) :
    ∃ c, Charges .glamsterdam op (witness op stack state substate depth) c ∧ 2 ^ 64 ≤ c := by
  obtain ⟨c, hc, hle⟩ := Option.any_eq_true _ _ |>.mp h
  exact ⟨c, charges_of_charged hb hc, of_decide_eq_true hle⟩

/-- A creation at the greatest depth runs no init code, so with gas for its price it goes on, whatever
the memory that it reads: the kernel cannot run it, as the memory is too large. -/
theorem createStep_deep {create2 : Bool} {evm : Frame} {value start size : U256} {s : Stack}
    (hstack : evm.stack.val = value :: start :: size :: s.val)
    (hlen : (if create2 then 4 else 3) ≤ evm.stack.val.length) (room : evm.stack.val.length ≤ 1024)
    (aligned : evm.memory.size % 32 = 0) (herr : evm.error = none)
    (static : evm.message.isStatic = false) (deep : evm.message.depth = 1024)
    (hsize : size.toNat ≤ 131072)
    (hgas : createCost create2 evm.memory.size start size ≤ evm.gas.gasLeft) :
    ∃ after, createStep (kindOf create2) evm = .ok (.next after) ∧ after.error = none := by
  have hg : Fork.glamsterdam ≥ .glamsterdam := Nat.le_refl _
  obtain ⟨v, s1, hs1, h1⟩ := StateCosts.popWord_of_pos (evm := evm) (by rw [hstack]; simp)
  rw [hstack] at hs1
  obtain ⟨rfl, t1⟩ := List.cons.inj hs1
  obtain ⟨v, s2, hs2, h2⟩ := StateCosts.popWord_of_pos (evm := { evm with stack := s1 })
    (by dsimp only; rw [← t1]; simp)
  dsimp only at hs2 h2
  rw [← t1] at hs2
  obtain ⟨rfl, t2⟩ := List.cons.inj hs2
  obtain ⟨v, s3, hs3, h3⟩ := StateCosts.popWord_of_pos (evm := { evm with stack := s2 })
    (by dsimp only; rw [← t2]; simp)
  dsimp only at hs3 h3
  rw [← t2] at hs3
  obtain ⟨rfl, t3⟩ := List.cons.inj hs3
  obtain ⟨s4, h4, l4⟩ := popScheme_of_pos (s3 := s3) (by rw [hstack, t3]) hlen
  have fits : s4.val.length < 1024 := by split at l4 <;> omega
  have cost : createBaseCost .glamsterdam + (kindOf create2).hashCost size.toNat +
      (if Fork.glamsterdam ≥ .shapella then initCodeCost size.toNat else 0) +
      (extendMemory evm.memory.size [(start, size)]).cost =
        createCost create2 evm.memory.size start size := by
    have hb : Fork.glamsterdam ≥ .shapella := by decide
    rw [ite_eq_left hb, Calls.hashCost_eq]; rfl
  unfold createStep createStepUsing
  simp only [static, Bool.false_eq_true, and_false, ↓reduceIte, h1, h2, h3, h4, ok_bind]
  rw [chargeGasAndMemory_fits (by dsimp only; rw [cost]; exact hgas)]
  simp only [ok_bind, genericCreateUsing, Calls.initCode_size aligned, maxInitCodeSize, hg,
    ↓reduceIte, Option.any_some, decide_eq_true_eq, static, Bool.false_eq_true]
  rw [ite_eq_right (Nat.not_lt.mpr hsize)]
  unfold launchCreateUsing
  dsimp only
  rw [ite_eq_left (.inr (.inr (show evm.message.depth + 1 > 1024 by omega)))]
  obtain ⟨a, ha, he⟩ := Calls.skipCall_ok (g := 0) (r := 0) (evm := recordAccountRead { evm with
    stack := s4
    gas := { evm.gas with gasLeft := evm.gas.gasLeft - (createBaseCost .glamsterdam +
      (kindOf create2).hashCost size.toNat +
      (if Fork.glamsterdam ≥ Fork.shapella then initCodeCost size.toNat else 0) +
      (extendMemory evm.memory.size [(start, size)]).cost) }
    memory := memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy
    returnData := .empty } evm.message.currentTarget) (by exact fits)
  erw [ha]
  exact ⟨a, rfl, he.trans herr⟩

/-- A creation whose init code lies far out in memory takes more than 2^64. -/
theorem create_large {op : Op} {create2 : Bool} (hk : createKind op = some create2)
    (hb : Op.ofByte .glamsterdam op.toByte = some op) :
    ∃ (evm : Frame) (c : Int), Charges .glamsterdam op evm c ∧ 2 ^ 64 ≤ c := by
  let evm := witness op (if create2 then [0, far, 1, 0] else [0, far, 1]) (depth := 1024)
  have hstack : evm.stack.val =
      0 :: far :: 1 :: (⟨if create2 then [0] else [], by split <;> decide⟩ : Stack).val := by
    cases create2 <;> rfl
  obtain ⟨after, hs, he⟩ := createStep_deep (create2 := create2) hstack
    (by rw [hstack]; cases create2 <;> decide) (by rw [hstack]; cases create2 <;> decide)
    zeros_aligned rfl rfl rfl (by decide)
    (show createCost create2 32 far 1 ≤ 2 ^ 200 by cases create2 <;> decide +kernel)
  have h : Charges .glamsterdam op evm _ :=
    ⟨Nat.zero_lt_one, hb, zeros_aligned, rfl, .inl ⟨after,
      (Calls.step_create (since_le op) (evm := evm) Nat.zero_lt_one hb hk).1.trans hs, .inl he, rfl⟩⟩
  refine ⟨evm, _, h, ?_⟩
  have ha := Calls.addressOperand_create hk
  rw [charges_eq_of_linear (create_means hk).1
    (fun evm u => by rw [ha]; exact createExecution_linear create2 evm u) h, ha,
    createExecution_eval hstack zeros_aligned]
  show (2 ^ 64 : Int) ≤ (createCost create2 32 far 1 : Int) + (0 : Nat)
  cases create2 <;> decide +kernel

/-- An opcode that pays one price takes it, on a stack of zeros. -/
theorem fixed_range {op : Op} {n : Nat} {run : Frame → Except EvmError Frame}
    (hrun : instruction .glamsterdam op = some run) (he : executionCost op = some (.num n))
    (hb : Op.ofByte .glamsterdam op.toByte = some op)
    (h : charged (witness op (List.replicate 20 0)) = some (n : Int)) :
    GasRange .glamsterdam op n (some n) StateGasMeter :=
  range_of_bounds (charges_eq hrun he) (fun _ => ⟨Int.le_refl _, Int.le_refl _⟩)
    (charges_of_charged hb h) (charges_of_charged hb h)

/-- An opcode that grows memory takes its least gas on a stack of zeros, as it needs no more than the
word that its memory has, and more than 2^64 far out. -/
theorem memory_range {op : Op} {e : Expr} {lo : Nat} {stack : List U256}
    {run : Frame → Except EvmError Frame}
    (hrun : instruction .glamsterdam op = some run) (he : executionCost op = some e)
    (hb : Op.ofByte .glamsterdam op.toByte = some op) (lower : ∀ env, (lo : Int) ≤ e.eval env)
    (least : charged (witness op (List.replicate 20 0)) = some (lo : Int))
    (large : (charged (witness op stack)).any (2 ^ 64 ≤ ·) = true) :
    GasRange .glamsterdam op lo none StateGasMeter := by
  obtain ⟨c, w, hc⟩ := large_charge hb large
  exact range_of_lower (charges_eq hrun he) (fun _ _ => lower _) (charges_of_charged hb least) w hc

theorem exp_range : GasRange .glamsterdam .exp 10 (some 1610) StateGasMeter := by
  have price (evm : Frame) : (expCost .glamsterdam).eval (envOf (addressOperand .exp) evm 0) =
      ((10 + 50 * Nat.clog 256 ((evm.stack.val.getD 1 0).toNat + 1) : Nat) : Int) := expCost_eval evm
  refine ⟨fun evm c h => ?_, ⟨_, charges_of_charged (stack := [0, 0]) (state := baseState)
      (substate := baseSubstate) (depth := 0) (by decide) (by decide +kernel)⟩,
    fun evm c h => ?_, ⟨_, charges_of_charged (stack := [0, BitVec.allOnes 256]) (state := baseState)
      (substate := baseSubstate) (depth := 0) (by decide) (by decide +kernel)⟩⟩
  all_goals
    rw [charges_eq (e := expCost .glamsterdam) rfl rfl evm c h, price]
    have := clog_word_le (evm.stack.val.getD 1 0)
    omega

/-- Each range at Glamsterdam is the least and greatest execution gas that EthLib's interpreter takes. -/
theorem gasRange_spec {op : Op} {lo : Nat} {hi : Option Nat} (h : gasRange op = some (lo, hi)) :
    GasRange .glamsterdam op lo hi StateGasMeter := by
  cases op <;> cases h
  case exp => exact exp_range
  case sload =>
    exact range_of_bounds (charges_eq rfl rfl) StateRanges.slotAccess_bounds
      (charges_of_charged (stack := [0]) (state := baseState) (substate := warmSubstate) (depth := 0)
        (by decide) (by decide +kernel))
      (charges_of_charged (stack := [0]) (state := baseState) (substate := baseSubstate) (depth := 0)
        (by decide) (by decide +kernel))
  case mload =>
    exact memory_range (stack := [far]) rfl rfl (by decide) (fun _ => lower_const)
      (by decide +kernel) (by decide +kernel)
  case mstore | mstore8 =>
    exact memory_range (stack := [far, 0]) rfl rfl (by decide)
      (fun _ => lower_const) (by decide +kernel) (by decide +kernel)
  case keccak256 =>
    exact memory_range (stack := [far, 1]) rfl rfl (by decide)
      (fun _ => lower_perWord (Int.natCast_nonneg _)) (by decide +kernel) (by decide +kernel)
  case calldatacopy | codecopy | returndatacopy | mcopy =>
    exact memory_range (stack := [far, 0, 1]) rfl rfl (by decide)
      (fun _ => lower_perWord (Int.natCast_nonneg _)) (by decide +kernel) (by decide +kernel)
  case «return» | revert =>
    exact memory_range (stack := [far, 1]) rfl rfl (by decide)
      (fun env => mem_nonneg env _) (by decide +kernel) (by decide +kernel)
  case log n =>
    exact memory_range (stack := [far, 1, 0, 0, 0, 0]) rfl rfl (by decide +revert)
      (fun _ => lower_log n) (by revert n; decide +kernel) (by revert n; decide +kernel)
  case push n | dup n | swap n =>
    exact fixed_range rfl rfl (by decide +revert) (by revert n; decide +kernel)
  case slotnum =>
    have w := charges_of_charged (op := .slotnum) (stack := []) (state := baseState)
      (substate := baseSubstate) (depth := 0) (c := 2) (by decide) (by decide +kernel)
    exact range_of_bounds (charges_eq rfl rfl) (fun _ => ⟨Int.le_refl _, Int.le_refl _⟩) w w
  case dupn =>
    have w := charges_of_charged (op := .dupn) (stack := List.replicate 300 0) (state := baseState)
      (substate := baseSubstate) (depth := 0) (c := 3) (by decide) (by decide +kernel)
    exact range_of_bounds (charges_eq rfl rfl) (fun _ => ⟨Int.le_refl _, Int.le_refl _⟩) w w
  case swapn =>
    have w := charges_of_charged (op := .swapn) (stack := List.replicate 300 0) (state := baseState)
      (substate := baseSubstate) (depth := 0) (c := 3) (by decide) (by decide +kernel)
    exact range_of_bounds (charges_eq rfl rfl) (fun _ => ⟨Int.le_refl _, Int.le_refl _⟩) w w
  case exchange =>
    have w := charges_of_charged (op := .exchange) (stack := List.replicate 300 0)
      (state := baseState) (substate := baseSubstate) (depth := 0) (c := 3) (by decide)
      (by decide +kernel)
    exact range_of_bounds (charges_eq rfl rfl) (fun _ => ⟨Int.le_refl _, Int.le_refl _⟩) w w
  case balance =>
    exact range_of_bounds (charges_eq rfl rfl) accountAccess_bounds
      (charges_of_charged (stack := [0]) (state := baseState) (substate := warmSubstate) (depth := 0)
        (by decide) (by decide +kernel))
      (charges_of_charged (stack := [0]) (state := baseState) (substate := baseSubstate) (depth := 0)
        (by decide) (by decide +kernel))
  case extcodehash =>
    exact range_of_bounds (charges_eq rfl rfl) accountAccess_bounds
      (charges_of_charged (stack := [0]) (state := baseState) (substate := warmSubstate) (depth := 0)
        (by decide) (by decide +kernel))
      (charges_of_charged (stack := [0]) (state := baseState) (substate := baseSubstate) (depth := 0)
        (by decide) (by decide +kernel))
  case extcodesize =>
    exact range_of_bounds (charges_eq rfl rfl) codeAccess_bounds
      (charges_of_charged (stack := [0]) (state := baseState) (substate := warmSubstate) (depth := 0)
        (by decide) (by decide +kernel))
      (charges_of_charged (stack := [0]) (state := baseState) (substate := baseSubstate) (depth := 0)
        (by decide) (by decide +kernel))
  case sstore =>
    exact range_of_bounds (charges_eq rfl rfl) sstore_bounds
      (charges_of_charged (stack := [0, 0]) (state := richState) (substate := warmSubstate)
        (depth := 0) (by decide) (by decide +kernel))
      (charges_of_charged (stack := [0, 1]) (state := richState) (substate := baseSubstate)
        (depth := 0) (by decide) (by decide +kernel))
  case selfdestruct =>
    exact range_of_bounds (charges_eq rfl rfl) selfdestruct_bounds
      (charges_of_charged (stack := [0]) (state := richState) (substate := warmSubstate)
        (depth := 0) (by decide) (by decide +kernel))
      (charges_of_charged (stack := [1]) (state := richState) (substate := baseSubstate)
        (depth := 0) (by decide) (by decide +kernel))
  case extcodecopy =>
    obtain ⟨c, w, hc⟩ := large_charge (op := .extcodecopy) (stack := [0, far, 0, 1])
      (state := baseState) (substate := warmSubstate) (depth := 0) (by decide) (by decide +kernel)
    exact range_of_lower (charges_eq rfl rfl) (fun _ => extcodecopy_lower)
      (charges_of_charged (stack := [0, 0, 0, 0]) (state := baseState) (substate := warmSubstate)
        (depth := 0) (by decide) (by decide +kernel)) w hc
  case call =>
    obtain ⟨c, w, hc⟩ := large_charge (op := .call) (stack := [0, 0, 0, far, 1, 0, 0])
      (state := baseState) (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)
    exact call_range rfl (charges_of_charged (stack := [0, 0, 0, 0, 0, 0, 0]) (state := baseState)
      (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)) w hc
  case callcode =>
    obtain ⟨c, w, hc⟩ := large_charge (op := .callcode) (stack := [0, 0, 0, far, 1, 0, 0])
      (state := baseState) (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)
    exact call_range rfl (charges_of_charged (stack := [0, 0, 0, 0, 0, 0, 0]) (state := baseState)
      (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)) w hc
  case delegatecall =>
    obtain ⟨c, w, hc⟩ := large_charge (op := .delegatecall) (stack := [0, 0, far, 1, 0, 0])
      (state := baseState) (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)
    exact call_range rfl (charges_of_charged (stack := [0, 0, 0, 0, 0, 0]) (state := baseState)
      (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)) w hc
  case staticcall =>
    obtain ⟨c, w, hc⟩ := large_charge (op := .staticcall) (stack := [0, 0, far, 1, 0, 0])
      (state := baseState) (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)
    exact call_range rfl (charges_of_charged (stack := [0, 0, 0, 0, 0, 0]) (state := baseState)
      (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)) w hc
  case create =>
    obtain ⟨_, _, w, hc⟩ := create_large (op := .create) rfl (by decide)
    exact create_range rfl (charges_of_charged (stack := [0, 0, 0]) (state := baseState)
      (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)) w hc
  case create2 =>
    obtain ⟨_, _, w, hc⟩ := create_large (op := .create2) rfl (by decide)
    exact create_range rfl (charges_of_charged (stack := [0, 0, 0, 0]) (state := baseState)
      (substate := warmSubstate) (depth := 1024) (by decide) (by decide +kernel)) w hc
  all_goals exact fixed_range rfl rfl (by decide) (by decide +kernel)

end EvmComputer.Gas.Amsterdam
