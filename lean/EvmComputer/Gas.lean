module

public import EvmComputer.Gas.Costs.Fixed
public import EvmComputer.Gas.Costs.Memory
public import EvmComputer.Gas.Costs.State
public import EvmComputer.Gas.Costs.Calls
public import EvmComputer.Gas.Costs.FixedRange
public import EvmComputer.Gas.Costs.MemoryRange
public import EvmComputer.Gas.Costs.StateRange
public import EvmComputer.Gas.Costs.CallsRange

/-!
# Gas

The gas formula of each opcode at each fork before Glamsterdam, from the four groups of opcodes, with
proofs that EthLib's interpreter pays it (`gasCost_means`) and that it names only the opcode's operands
(`gasCost_wellFormed`). An opcode with no formula yet has none.
-/

public section

namespace EvmComputer.Gas

open EthLib.Base (Fork)
open EthLib.Execution.Evm (Op)

variable {fork : Fork}

/-- A formula is one of a group's, at a fork that has the opcode and is before Glamsterdam. -/
theorem gasCost_cases {op : Op} {e : Expr} (h : gasCost fork op = some e) :
    Priced fork op ∧ (fixedCost fork op = some e ∨ memoryCost op = some e ∨
      stateCost fork op = some e ∨ callCost fork op = some e) := by
  unfold gasCost at h
  split at h
  · refine ⟨‹_›, ?_⟩
    cases h1 : fixedCost fork op <;> cases h2 : memoryCost op <;> cases h3 : stateCost fork op <;>
      simp_all [Option.orElse]
  · cases h

/-- Each formula is what EthLib's interpreter pays at its fork. -/
theorem gasCost_means {op : Op} {e : Expr} (h : gasCost fork op = some e) : Means fork op e := by
  obtain ⟨⟨since, lt⟩, h⟩ := gasCost_cases h
  have : Early fork := ⟨lt⟩
  rcases h with h | h | h | h
  · exact fixedCost_means since h
  · exact memoryCost_means since h
  · exact stateCost_means since h
  · exact callCost_means since h

/-- Each formula names only operands that its opcode has. -/
theorem gasCost_wellFormed {op : Op} {e : Expr} (h : gasCost fork op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  rcases (gasCost_cases h).2 with h | h | h | h
  · exact fixedCost_wellFormed h
  · exact memoryCost_wellFormed h
  · exact stateCost_wellFormed h
  · exact callCost_wellFormed h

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

/-- Each opcode's least and greatest gas hold of EthLib's interpreter at `gasFork`. -/
theorem gasRange_spec {op : Op} {lo : Nat} {hi : Option Nat} (h : gasRange op = some (lo, hi)) :
    GasRange gasFork op lo hi := by
  simp only [gasRange] at h
  cases h1 : fixedRange op <;> cases h2 : memoryRange op <;> cases h3 : stateRange op <;>
    simp_all [Option.orElse]
  all_goals first
    | exact fixedRange_gasRange h1 | exact memoryRange_gasRange h2
    | exact stateRange_gasRange h3 | exact callRange_gasRange h

end EvmComputer.Gas
