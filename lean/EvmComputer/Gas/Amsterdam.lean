module

public import EvmComputer.Gas.Costs.AmsterdamCallHalts
public import EvmComputer.Gas.Costs.AmsterdamRange

/-!
# Gas at Glamsterdam

The gas of each opcode at Glamsterdam, the execution layer's Amsterdam: a vector of execution gas,
refund and state gas. EthLib's interpreter takes all three (`gasCost_means`), and each opcode halts
exactly when `gasHalt` says (`gasHalt_iff`). `Costs/AmsterdamRange.lean` proves the least and
greatest execution gas (`gasRange_spec`). The formulas are in `Gas/AmsterdamTable.lean`.
-/

@[expose] public section

namespace EvmComputer.Gas.Amsterdam

open EthLib.Base (Fork)
open EthLib.Execution.Evm

/-- EthLib's interpreter takes the three gases of each cost at Glamsterdam. -/
theorem gasCost_means {op : Op} {c : Cost} (h : gasCost op = some c) :
    Means .glamsterdam op c.execution StateGasMeter ∧
      RefundsExactly .glamsterdam op c.refund StateGasMeter ∧
      StateExactly .glamsterdam op c.state := by
  unfold gasCost at h
  split at h
  · cases h
    exact call_means ‹_›
  · cases h
    exact create_means ‹_›
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact executionCost_means he

/-- EthLib's interpreter halts at Glamsterdam exactly when `gasHalt` says. -/
theorem gasHalt_iff {op : Op} {need cond : Expr} (h : gasHalt op = some (need, cond)) :
    HaltsIff .glamsterdam op need cond StateGasMeter := by
  have since := since_le op
  have table (h : ((fixedHalt .glamsterdam op).orElse fun _ => memoryHalt op) = some (need, cond)) :
      HaltsIff .glamsterdam op need cond StateGasMeter := by
    cases hf : fixedHalt .glamsterdam op with
    | some p => rw [hf] at h; cases h; exact fixedHalt_iff since hf
    | none => rw [hf] at h; exact memoryHalt_iff since h
  cases op
  case slotnum =>
    cases h
    exact fixed_haltsIff_of_instruction since rfl
      ⟨_, rfl, readFrame_keeps, readFrame_fails⟩ (fun _ => rfl)
  case dupn => cases h; exact dupn_halts
  case swapn => cases h; exact swapn_halts
  case exchange => cases h; exact exchange_halts
  case balance => cases h; exact balance_halts
  case extcodehash => cases h; exact extcodehash_halts
  case extcodesize => cases h; exact extcodesize_halts
  case extcodecopy => cases h; exact extcodecopy_halts
  case sload => cases h; exact sload_halts
  case sstore => cases h; exact sstore_halts
  case selfdestruct => cases h; exact selfdestruct_halts
  case call | callcode | delegatecall | staticcall => cases h; exact call_halts rfl
  case create | create2 => cases h; exact create_halts rfl
  all_goals exact table h

/-- Every opcode of Glamsterdam that takes a step has an error condition. -/
theorem gasHalt_isSome (op : Op) : (gasHalt op).isSome = (gasCost op).isSome := by
  cases op <;> rfl

end EvmComputer.Gas.Amsterdam
