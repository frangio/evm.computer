import EvmComputer.Gas.Costs.Fixed
import EvmComputer.Gas.Costs.Memory
import EvmComputer.Gas.Costs.State
import EvmComputer.Gas.Costs.Calls
import EvmComputer.Gas.Costs.FixedRange
import EvmComputer.Gas.Costs.MemoryRange
import EvmComputer.Gas.Costs.StateRange
import EvmComputer.Gas.Costs.CallsRange

/-!
# Gas

The gas formula of each opcode at `gasFork`, from the four groups of opcodes, with proofs that
EthLib's interpreter pays it (`gasCost_means`) and that it names only the opcode's operands
(`gasCost_wellFormed`). An opcode with no formula yet has none.
-/

namespace EvmComputer.Gas

open EthLib.Execution.Evm (Op)

/-- The gas formula of an opcode, from the first group that has one. -/
def gasCost (op : Op) : Option Expr :=
  (fixedCost op).orElse fun _ => (memoryCost op).orElse fun _ =>
    (stateCost op).orElse fun _ => callCost op

/-- An opcode's formula comes from one of the groups. -/
theorem gasCost_cases {op : Op} {e : Expr} (h : gasCost op = some e) :
    fixedCost op = some e ∨ memoryCost op = some e ∨ stateCost op = some e ∨
      callCost op = some e := by
  simp only [gasCost] at h
  cases h1 : fixedCost op <;> cases h2 : memoryCost op <;> cases h3 : stateCost op <;>
    simp_all [Option.orElse]

/-- Each formula is what EthLib's interpreter pays at `gasFork`. -/
theorem gasCost_means {op : Op} {e : Expr} (h : gasCost op = some e) : Means gasFork op e := by
  rcases gasCost_cases h with h | h | h | h
  · exact fixedCost_means h
  · exact memoryCost_means h
  · exact stateCost_means h
  · exact callCost_means h

/-- Each formula names only operands that its opcode has. -/
theorem gasCost_wellFormed {op : Op} {e : Expr} (h : gasCost op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  rcases gasCost_cases h with h | h | h | h
  · exact fixedCost_wellFormed h
  · exact memoryCost_wellFormed h
  · exact stateCost_wellFormed h
  · exact callCost_wellFormed h

/-- The gas an opcode needs to go on, and its own error condition, from the first group that has
them. -/
def gasHalt (op : Op) : Option (Expr × Expr) :=
  (fixedHalt op).orElse fun _ => (memoryHalt op).orElse fun _ =>
    (stateHalt op).orElse fun _ => callHalt op

theorem gasHalt_cases {op : Op} {p : Expr × Expr} (h : gasHalt op = some p) :
    fixedHalt op = some p ∨ memoryHalt op = some p ∨ stateHalt op = some p ∨
      callHalt op = some p := by
  simp only [gasHalt] at h
  cases h1 : fixedHalt op <;> cases h2 : memoryHalt op <;> cases h3 : stateHalt op <;>
    simp_all [Option.orElse]

/-- Each opcode halts with an error exactly when it lacks the gas it needs or its condition
holds. -/
theorem gasHalt_iff {op : Op} {need cond : Expr} (h : gasHalt op = some (need, cond)) :
    HaltsIff gasFork op need cond := by
  rcases gasHalt_cases h with h | h | h | h
  · exact fixedHalt_iff h
  · exact memoryHalt_iff h
  · exact stateHalt_iff h
  · exact callHalt_iff h

theorem gasHalt_wellFormed {op : Op} {need cond : Expr} (h : gasHalt op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧ cond.WellFormed ((inputs op).getD []).length := by
  rcases gasHalt_cases h with h | h | h | h
  · exact fixedHalt_wellFormed h
  · exact memoryHalt_wellFormed h
  · exact stateHalt_wellFormed h
  · exact callHalt_wellFormed h

/-- The least and greatest gas of an opcode, from the first group that has them. -/
def gasRange (op : Op) : Option (Nat × Option Nat) :=
  (fixedRange op).orElse fun _ => (memoryRange op).orElse fun _ =>
    (stateRange op).orElse fun _ => callRange op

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
