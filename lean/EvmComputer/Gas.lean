import EvmComputer.Gas.Costs.Fixed
import EvmComputer.Gas.Costs.Memory
import EvmComputer.Gas.Costs.State
import EvmComputer.Gas.Costs.Calls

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

end EvmComputer.Gas
