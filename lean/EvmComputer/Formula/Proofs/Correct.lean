import EvmComputer.Formula.Proofs.Rows.Fixed
import EvmComputer.Formula.Proofs.Rows.State
import EvmComputer.Formula.Proofs.Rows.Calls
import EvmComputer.Gas
import Mathlib.Tactic.FinCases

namespace EvmComputer.Formula

open EthLib.Base (Fork)
open EthLib.Execution.Evm

set_option maxHeartbeats 0 in
theorem row (since : op.since ≤ fork) : Row fork op := by
  revert since
  cases op
  case push n | dup n | swap n | log n =>
    fin_cases n <;> cases fork <;> intro since <;>
      first | exact absurd since (by decide) | find_row
  all_goals cases fork <;> intro since <;> first | exact absurd since (by decide) | find_row

theorem starts_of_child {op : Op} {evm caller : Evm .glamsterdam StateGasMeter}
    {message : Message .glamsterdam} {resume} (hpc : evm.pc < evm.code.size)
    (hop : Op.ofByte .glamsterdam evm.code[evm.pc] = some op)
    (hstep : step .glamsterdam evm = .ok (.child caller message resume)) : starts op evm := by
  have key {b : Bool} (hk : Gas.Calls.createKind op = some b) (h : isAddress op 0 = false) :
      let sender := evm.state.getAccount evm.message.currentTarget
      operand op evm 0 ≤ sender.balance.toNat ∧ sender.nonce.toNat < 18446744073709551615 ∧
        evm.message.depth < 1024 := by
    have := Gas.Amsterdam.create_starts hk hpc hop hstep
    simp only [Gas.Amsterdam.Skips, not_or, BitVec.lt_def, STACK_DEPTH_LIMIT] at this
    obtain ⟨h1, h2, h3⟩ := this
    simp only [operand, h]
    refine ⟨by simpa using h1, ?_, by omega⟩
    have h4 := (evm.state.getAccount evm.message.currentTarget).nonce.toNat_lt
    have h5 : (evm.state.getAccount evm.message.currentTarget).nonce.toNat ≠
        18446744073709551615 := fun h => h2 (UInt64.toNat_inj.mp h)
    omega
  cases op <;> first | trivial | exact key rfl rfl

private theorem glamsterdam_of_not_lt {fork : Fork} (h : ¬fork < .glamsterdam) :
    fork = .glamsterdam := by revert h; cases fork <;> decide

theorem formulas_describe (since : op.since ≤ fork) : ∃ cost halt,
    costAt fork op = some cost ∧ haltAt fork op = some halt ∧ Describes fork op cost halt := by
  obtain ⟨cost, halt, old, need, cond, hc, hh, oc, oh, agrees⟩ := row since
  refine ⟨cost, halt, hc, hh, ?_⟩
  have runs (Meter : Type) [GasMeter Meter] (hm : Gas.Means fork op old.execution Meter)
      (hr : Gas.RefundsExactly fork op old.refund Meter)
      (hi : Gas.HaltsIff fork op need cond Meter) : Runs Meter fork op cost halt :=
    { gas := fun child => by simp only [agrees.gas]; exact hm.2
      refund := fun child => by simp only [agrees.refund]; exact hr
      halts := fun child => by simp only [agrees.need, agrees.halts]; exact hi }
  have pays := Gas.costAt_pays oc
  have halts := Gas.haltAt_iff oh
  unfold Gas.Pays at pays
  unfold Gas.HaltsAt at halts
  unfold Describes
  split at pays
  · rename_i lt
    rw [ite_eq_left lt] at halts ⊢
    refine ⟨runs Nat pays.1 pays.2.1 halts, fun evm child => ?_⟩
    have := agrees.state evm child child.state child.succeeds fun _ ⟨_, h⟩ => by
      rw [pays.2.2] at h; cases h
    rw [pays.2.2] at this
    exact this
  · rename_i lt
    rw [ite_eq_right lt] at halts ⊢
    cases glamsterdam_of_not_lt lt
    refine ⟨runs StateGasMeter pays.1 pays.2.1 halts, fun child => ⟨?_, ?_⟩⟩
    · intro evm after hpc hop hstep hne
      dsimp only
      rw [agrees.state evm child 0 false (fun h => nomatch h)]
      exact pays.2.2.1 evm after hpc hop hstep hne
    · intro evm caller message resume hpc hop hstep next after hg h0 hres
      dsimp only
      rw [agrees.state evm child _ _ fun _ _ => starts_of_child hpc hop hstep]
      exact pays.2.2.2 evm caller message resume hpc hop hstep next after hg h0 hres

end EvmComputer.Formula
