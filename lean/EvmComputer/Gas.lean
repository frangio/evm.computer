module

public import EvmComputer.Gas.Costs.Fixed
public import EvmComputer.Gas.Costs.Memory
public import EvmComputer.Gas.Costs.State
public import EvmComputer.Gas.Costs.Calls
public import EvmComputer.Gas.Costs.Refund
public import EvmComputer.Gas.Costs.FixedRange
public import EvmComputer.Gas.Costs.MemoryRange
public import EvmComputer.Gas.Costs.StateRange
public import EvmComputer.Gas.Costs.CallsRange
public import EvmComputer.Gas.Amsterdam

/-!
# Gas

The gas of each opcode at each fork before Glamsterdam: a formula of its execution gas, from the four
groups of opcodes, and its refund. With proofs that EthLib's interpreter takes the one and adds the
other (`gasCost_means`), and that both name only the opcode's operands (`gasCost_wellFormed`).

`costAt` and `haltAt` add Glamsterdam, with its state gas (`costAt_pays`, `haltAt_iff`): every opcode has
its gas and its error condition at every fork that has it (`costAt_isSome`).
-/

public section

namespace EvmComputer.Gas

open EthLib.Base (Fork)
open EthLib.Execution.Evm (Op)

variable {fork : Fork}

/-- A formula is one of a group's, at a fork that has the opcode and is before Glamsterdam. -/
theorem executionCost_cases {op : Op} {e : Expr} (h : executionCost fork op = some e) :
    Priced fork op ∧ (fixedCost fork op = some e ∨ memoryCost op = some e ∨
      stateCost fork op = some e ∨ callCost fork op = some e) := by
  unfold executionCost at h
  split at h
  · refine ⟨‹_›, ?_⟩
    cases h1 : fixedCost fork op <;> cases h2 : memoryCost op <;> cases h3 : stateCost fork op <;>
      simp_all [Option.orElse]
  · cases h

/-- Each formula of execution gas is what EthLib's interpreter takes at its fork. -/
theorem executionCost_means {op : Op} {e : Expr} (h : executionCost fork op = some e) :
    Means fork op e := by
  obtain ⟨⟨since, lt⟩, h⟩ := executionCost_cases h
  have : Early fork := ⟨lt⟩
  rcases h with h | h | h | h
  · exact fixedCost_means since h
  · exact memoryCost_means since h
  · exact stateCost_means since h
  · exact callCost_means since h

/-- EthLib's interpreter takes the execution gas of each cost at its fork, and adds its refund. -/
theorem gasCost_means {op : Op} {c : Cost} (h : gasCost fork op = some c) :
    Means fork op c.execution ∧ RefundsExactly fork op c.refund := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have since := (executionCost_cases he).1
  have : Early fork := ⟨since.2⟩
  exact ⟨executionCost_means he, refundCost_refunds since.1⟩

/-- Each formula of execution gas names only operands that its opcode has. -/
theorem executionCost_wellFormed {op : Op} {e : Expr} (h : executionCost fork op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  rcases (executionCost_cases h).2 with h | h | h | h
  · exact fixedCost_wellFormed h
  · exact memoryCost_wellFormed h
  · exact stateCost_wellFormed h
  · exact callCost_wellFormed h

/-- Each cost names only operands that its opcode has. -/
theorem gasCost_wellFormed {op : Op} {c : Cost} (h : gasCost fork op = some c) :
    c.WellFormed ((inputs op).getD []).length := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨executionCost_wellFormed he, refundCost_wellFormed fork op, trivial⟩

theorem gasHalt_cases {op : Op} {p : Expr × Expr} (h : gasHalt fork op = some p) :
    Priced fork op ∧ (fixedHalt fork op = some p ∨ memoryHalt op = some p ∨
      stateHalt fork op = some p ∨ callHalt fork op = some p) := by
  unfold gasHalt at h
  split at h
  · refine ⟨‹_›, ?_⟩
    cases h1 : fixedHalt fork op <;> cases h2 : memoryHalt op <;> cases h3 : stateHalt fork op <;>
      simp_all [Option.orElse]
  · cases h

/-- Each opcode halts with an error exactly when it lacks the gas it needs or its condition
holds. -/
theorem gasHalt_iff {op : Op} {need cond : Expr} (h : gasHalt fork op = some (need, cond)) :
    HaltsIff fork op need cond := by
  obtain ⟨⟨since, lt⟩, h⟩ := gasHalt_cases h
  have : Early fork := ⟨lt⟩
  rcases h with h | h | h | h
  · exact fixedHalt_iff since h
  · exact memoryHalt_iff since h
  · exact stateHalt_iff since h
  · exact callHalt_iff since h

theorem gasHalt_wellFormed {op : Op} {need cond : Expr}
    (h : gasHalt fork op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧ cond.WellFormed ((inputs op).getD []).length := by
  rcases (gasHalt_cases h).2 with h | h | h | h
  · exact fixedHalt_wellFormed h
  · exact memoryHalt_wellFormed h
  · exact stateHalt_wellFormed h
  · exact callHalt_wellFormed h

/-! ## Every fork -/

/-- Each cost at Glamsterdam names only operands that its opcode has. -/
theorem Amsterdam.gasCost_wellFormed {op : Op} {c : Cost} (h : Amsterdam.gasCost op = some c) :
    c.WellFormed ((inputs op).getD []).length := by
  have table (h : (Amsterdam.executionCost op).map
        (fun execution =>
          ({ execution, refund := .own (.num 0), state := .own (.num 0) } : Cost)) = some c)
      (ht : Amsterdam.executionCost op = (fixedCost .glamsterdam op).orElse fun _ => memoryCost op) :
      c.WellFormed ((inputs op).getD []).length := by
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨?_, trivial, trivial⟩
    rw [ht] at he
    cases hf : fixedCost .glamsterdam op with
    | some f => rw [hf] at he; cases he; exact fixedCost_wellFormed hf
    | none => rw [hf] at he; exact memoryCost_wellFormed he
  cases op <;> first
    | exact table h rfl
    | (cases h; exact ⟨trivial, trivial, trivial⟩)
    | (cases h
       simp [Cost.WellFormed, StateGas.ownExpr, Refund.ownExpr, inputs,
         Expr.WellFormed, Expr.RangesWellFormed, Term.WellFormed, Amsterdam.accountAccess,
         Amsterdam.codeAccess, Amsterdam.extcodecopyExecution, Amsterdam.sloadExecution,
         StateCosts.slotAccess, Amsterdam.sstoreExecution, Amsterdam.sstoreRefund,
         Amsterdam.sstoreState, Amsterdam.sstoreFill, Amsterdam.selfdestructExecution,
         Amsterdam.selfdestructState, Amsterdam.refund, Amsterdam.stateGas,
         Amsterdam.callExecution, Amsterdam.callPrice, Amsterdam.callState, Amsterdam.callAccount,
         Calls.callRanges, EthLib.Execution.Evm.CallKind.sendsValue, Amsterdam.createExecution, Amsterdam.createPrice,
         Amsterdam.createState])

/-- Each error condition at Glamsterdam names only operands that its opcode has. -/
theorem Amsterdam.gasHalt_wellFormed {op : Op} {need cond : Expr}
    (h : Amsterdam.gasHalt op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧ cond.WellFormed ((inputs op).getD []).length := by
  have table (h : ((fixedHalt .glamsterdam op).orElse fun _ => memoryHalt op) = some (need, cond)) :
      need.WellFormed ((inputs op).getD []).length ∧
        cond.WellFormed ((inputs op).getD []).length := by
    cases hf : fixedHalt .glamsterdam op with
    | some p => rw [hf] at h; cases h; exact fixedHalt_wellFormed hf
    | none => rw [hf] at h; exact memoryHalt_wellFormed h
  cases op <;> first
    | exact table h
    | (cases h; exact ⟨trivial, trivial⟩)
    | (cases h
       simp [inputs, Expr.WellFormed, Expr.RangesWellFormed, Term.WellFormed, Amsterdam.withState,
         Amsterdam.accountAccess, Amsterdam.codeAccess, Amsterdam.extcodecopyExecution,
         Amsterdam.sloadExecution, StateCosts.slotAccess, Amsterdam.sstoreNeed,
         Amsterdam.sstoreExecution, Amsterdam.sstoreFill, StateCosts.sstoreCond,
         show Fork.istanbul ≤ Fork.glamsterdam by decide,
         Amsterdam.selfdestructNeed, Amsterdam.selfdestructExecution, Amsterdam.selfdestructState,
         StateCosts.selfdestructCond, Amsterdam.callNeed, Amsterdam.callPrice, Amsterdam.callAccount,
         Calls.callRanges, Calls.callCond, EthLib.Execution.Evm.CallKind.sendsValue, Amsterdam.createNeed,
         Amsterdam.createPrice, Amsterdam.createAccount, Amsterdam.createCond])

private theorem glamsterdam_of_not_lt (h : ¬fork < .glamsterdam) : fork = .glamsterdam := by
  revert h; cases fork <;> decide

/-- EthLib's interpreter takes the gas of each opcode at each fork. -/
theorem costAt_pays {op : Op} {c : Cost} (h : costAt fork op = some c) : Pays fork op c := by
  unfold costAt at h
  unfold Pays
  split at h
  · rw [ite_eq_left ‹_›]
    obtain ⟨m, r⟩ := gasCost_means h
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨m, r, rfl⟩
  · cases glamsterdam_of_not_lt ‹_›
    exact Amsterdam.gasCost_means h

/-- EthLib's interpreter halts on each opcode at each fork exactly when `haltAt` says. -/
theorem haltAt_iff {op : Op} {need cond : Expr} (h : haltAt fork op = some (need, cond)) :
    HaltsAt fork op need cond := by
  unfold haltAt at h
  unfold HaltsAt
  split at h
  · rw [ite_eq_left ‹_›]; exact gasHalt_iff h
  · cases glamsterdam_of_not_lt ‹_›
    exact Amsterdam.gasHalt_iff h

theorem costAt_wellFormed {op : Op} {c : Cost} (h : costAt fork op = some c) :
    c.WellFormed ((inputs op).getD []).length := by
  unfold costAt at h
  split at h
  · exact gasCost_wellFormed h
  · exact Amsterdam.gasCost_wellFormed h

theorem haltAt_wellFormed {op : Op} {need cond : Expr} (h : haltAt fork op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧ cond.WellFormed ((inputs op).getD []).length := by
  unfold haltAt at h
  split at h
  · exact gasHalt_wellFormed h
  · exact Amsterdam.gasHalt_wellFormed h

/-- Each opcode has its gas and its error condition at every fork that has it. -/
theorem costAt_isSome {op : Op} (since : op.since ≤ fork) :
    (costAt fork op).isSome ∧ (haltAt fork op).isSome := by
  unfold costAt haltAt
  split
  · have priced : Priced fork op := ⟨since, ‹_›⟩
    simp only [gasCost, executionCost, gasHalt, priced, ite_true]
    cases op <;> first
      | exact ⟨rfl, rfl⟩
      | exact absurd (Nat.lt_of_le_of_lt since ‹_›) (by decide)
  · cases op <;> exact ⟨rfl, rfl⟩

/-! ## Ranges -/

/-- Each opcode's least and greatest gas hold of EthLib's interpreter at `gasFork`. -/
theorem gasRange_spec {op : Op} {lo : Nat} {hi : Option Nat} (h : gasRange op = some (lo, hi)) :
    GasRange gasFork op lo hi := by
  simp only [gasRange] at h
  cases h1 : fixedRange op <;> cases h2 : memoryRange op <;> cases h3 : stateRange op <;>
    simp_all [Option.orElse]
  all_goals first
    | exact fixedRange_gasRange h1 | exact memoryRange_gasRange h2
    | exact stateRange_gasRange h3 | exact callRange_gasRange h

/-- The least and greatest gas of `rangeAt` hold of EthLib's interpreter at each fork. -/
theorem rangeAt_spec {op : Op} {lo : Nat} {hi : Option Nat} (h : rangeAt fork op = some (lo, hi)) :
    RangeAt fork op lo hi := by
  unfold rangeAt at h
  split at h
  · subst fork; exact gasRange_spec h
  · split at h
    · subst fork; exact Amsterdam.gasRange_spec h
    · cases h

/-- Each opcode of `gasFork` and of Glamsterdam has its least and greatest gas there. -/
theorem rangeAt_isSome {op : Op} (hf : fork = gasFork ∨ fork = .glamsterdam)
    (since : op.since ≤ fork) : (rangeAt fork op).isSome := by
  rcases hf with rfl | rfl <;> cases op <;> first
    | rfl
    | exact absurd since (by decide)

end EvmComputer.Gas
