module

public import EvmComputer.Gas.Costs.AmsterdamCalls

/-!
# Gas of the creations at Glamsterdam

Proofs that EthLib's interpreter takes the execution gas, refund and state gas at Glamsterdam of CREATE
and CREATE2 (`create_means`).

A creation pays the state gas of the account that it adds before the init code runs, and gets it back
when that fails. So the step uses it only when the creation succeeds. The state gas of the code that
it deploys is part of what the child uses.
-/

@[expose] public section

namespace EvmComputer.Gas.Amsterdam

open EthLib.Base (Fork U256 Address bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open StateCosts (bind_error mapError_state)
open Calls (opd noAddr createKind kindOf collided map_ok_iff step_create createStep_eq_fst hashCost_eq)

/-! ## The step -/

/-- What the step of a creation takes from the frame `evm`: `F` of execution gas and what the child
used or a collision burned, and the state gas that the child used, with `S` when it succeeds. -/
def CreateTakes (evm : Frame) (F S : Int) :
    StepResult .glamsterdam StateGasMeter × Option (Address × Nat) → Prop
  | (.next after, c) => (after.error = none ∨ after.error = some .revert) →
      (heldOf after : Int) = heldOf evm - (F + collided c) ∧ stateGasOf after = stateGasOf evm
  | (.child _ message resume, _) => ∀ child after, resume child = .ok after →
      (heldOf child ≤ message.gas →
        (heldOf after : Int) = heldOf evm - (F + (message.gas - heldOf child : Nat))) ∧
      (child.gas.grant = message.reservoir → child.gas.committed = 0 →
        stateGasOf after = stateGasOf evm +
          ((if child.error.isNone then S else 0) + stateGasOf child))

theorem resumeCreate_takes {caller child after : Frame} {m : StateGasMeter} {newAccount : Nat}
    {address : Address} (hm : caller.gas = m.drain)
    (h : resumeCreate .glamsterdam caller newAccount address child = .ok after) :
    heldOf after = m.gasHeld + heldOf child ∧
      (child.gas.committed = 0 → stateGasOf after = m.stateGasUsed + stateGasOf child +
        m.reservoir - child.gas.grant - if child.error.isNone then 0 else newAccount) := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := bind_ok_iff.mp h1
  cases h1
  have held := absorb_held m child.gas child.error.isNone
  have used := absorb_used m child.gas child.error.isNone
  rw [← hm] at held used
  cases hc : child.error.isNone
  · rw [hc] at held used
    refine ⟨?_, fun h0 => ?_⟩
    · simp only [advance, hc, incorporateChild_eq, refillStateGas, Bool.false_eq_true, ↓reduceIte]
      exact (refill_held _ _).trans held
    · simp only [advance, hc, incorporateChild_eq, refillStateGas, Bool.false_eq_true, ↓reduceIte]
      exact (refill_used _ _).trans (congrArg (· - (newAccount : Int)) (used h0))
  · rw [hc] at held used
    refine ⟨?_, fun h0 => ?_⟩
    · simp only [advance, hc, incorporateChild_eq, ↓reduceIte]
      exact held
    · simp only [advance, hc, incorporateChild_eq, ↓reduceIte]
      exact (used h0).trans (Int.sub_zero _).symm

/-- The execution gas of a creation in EthLib's terms, for init code at `start` of `size` bytes. -/
def createCost (create2 : Bool) (memory : Nat) (start size : U256) : Nat :=
  CREATE_ACCESS + (if create2 then OPCODE_KECCAK256_PER_WORD * wordCount size.toNat else 0) +
    initCodeCost size.toNat + (extendMemory memory [(start, size)]).cost

/-- The state gas that the step of a creation at `evm` pays for the account at the new address. -/
def CreatedGas (create2 : Bool) (evm : Frame) (start size : U256) (S : Int) : Prop :=
  ∃ (scheme : CreateScheme) (address : Address),
    scheme = (if create2 then .create2 (evm.stack.val.getD 3 0) else .create) ∧
    scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) =
      .ok address ∧
    S = createNewAccountStateGas .glamsterdam evm.state address

/-- A creation at `evm` that sends `value` starts no child: the balance is short, the nonce is at its
greatest, or the calls are at their greatest depth. -/
def Skips (evm : Frame) (value : U256) : Prop :=
  let sender := evm.state.getAccount evm.message.currentTarget
  sender.balance < value ∨ sender.nonce = EthLib.Execution.State.MAX_NONCE ∨ evm.message.depth + 1 > STACK_DEPTH_LIMIT

theorem createStep_takes {create2 : Bool} {evm : Frame}
    {x : StepResult .glamsterdam StateGasMeter × Option (Address × Nat)}
    (h : createStepWithCharges (kindOf create2) evm = .ok x) :
    ∃ (value start size : U256) (s : List U256), evm.stack.val = value :: start :: size :: s ∧
      ∃ S, CreateTakes evm (createCost create2 evm.memory.size start size) S x ∧
        ∀ caller message resume, x.1 = .child caller message resume →
          CreatedGas create2 evm start size S ∧ ¬Skips evm value := by
  unfold createStepWithCharges createStepUsing at h
  dsimp only at h
  by_cases hs : Fork.glamsterdam ≥ .glamsterdam ∧ evm.message.isStatic = true
  · rw [ite_eq_left hs] at h; cases h
  rw [ite_eq_right hs] at h
  obtain ⟨⟨value, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨start, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨scheme, e4⟩, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  obtain ⟨s1, rfl, hs1⟩ := popped h1
  obtain ⟨s2, rfl, hs2⟩ := popped h2
  obtain ⟨s3, rfl, hs3⟩ := popped h3
  dsimp only at hs2 hs3
  have hstack : evm.stack.val = value :: start :: size :: s3.val := by rw [hs1, hs2, hs3]
  have he4 : ∃ s4, e4 = { evm with stack := s4 } ∧
      scheme = if create2 then .create2 (evm.stack.val.getD 3 0) else .create := by
    cases create2
    · cases h4; exact ⟨_, rfl, rfl⟩
    · obtain ⟨⟨salt, e⟩, h4, h⟩ := bind_ok_iff.mp h4
      cases h
      obtain ⟨s4, rfl, hs4⟩ := popped h4
      refine ⟨s4, rfl, ?_⟩
      dsimp only at hs4
      simp [hstack, hs4]
  obtain ⟨s4, rfl, hscheme⟩ := he4
  dsimp only at h5 h
  obtain ⟨e, charge, h'⟩ := bind_ok_iff.mp h5
  clear h1 h2 h3 h5
  cases h'
  obtain ⟨g5, rfl, held5, used5⟩ := chargeGas_ok charge
  have cost : createBaseCost .glamsterdam + (kindOf create2).hashCost size.toNat +
      (if Fork.glamsterdam ≥ .shapella then initCodeCost size.toNat else 0) +
      (extendMemory evm.memory.size [(start, size)]).cost =
        createCost create2 evm.memory.size start size := by
    have hb : Fork.glamsterdam ≥ .shapella := by decide
    rw [ite_eq_left hb, hashCost_eq]; rfl
  dsimp only at held5 used5
  rw [cost] at held5
  refine ⟨value, start, size, s3.val, hstack, ?_⟩
  generalize createCost create2 evm.memory.size start size = F at held5 ⊢
  unfold genericCreateUsing at h
  split at h
  · cases h
  split at h
  · cases h
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, h6, rfl⟩ := map_ok_iff.mp h
    refine ⟨0, fun _ => ?_, fun _ _ _ h => by simp only [reduceCtorEq] at h⟩
    obtain ⟨held, used⟩ := skipCall_takes h6
    refine ⟨?_, ?_⟩
    · rw [held]
      show ((g5.gasHeld + 0 : Nat) : Int) = evm.gas.gasHeld - (F + (0 : Nat))
      omega
    · rw [used]
      show g5.stateGasUsed - (0 : Nat) = evm.gas.stateGasUsed
      omega
  rename_i starts
  obtain ⟨address, haddress, h⟩ := bind_ok_iff.mp h
  refine ⟨createNewAccountStateGas .glamsterdam evm.state address, ?_, fun _ _ _ _ =>
    ⟨⟨scheme, address, hscheme, haddress, rfl⟩, starts⟩⟩
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
  · obtain ⟨e6, h6, h⟩ := bind_ok_iff.mp h
    obtain ⟨g6, rfl, held6, used6⟩ := chargeStateGas_ok h6
    obtain ⟨e7, h7, h⟩ := bind_ok_iff.mp h
    obtain ⟨g7, rfl, held7, used7⟩ := chargeGas_ok h7
    obtain ⟨st, -, h⟩ := bind_ok_iff.mp h
    simp only [Calls.recordAccountRead_gas, Calls.accessAddress_gas] at held6 used6 held7 used7
    change g6.stateGasUsed =
      g5.stateGasUsed + (createNewAccountStateGas .glamsterdam evm.state address : Int) at used6
    split at h
    · cases h
      intro child after hres
      obtain ⟨held, used⟩ := resumeCreate_takes (m := g7) rfl hres
      refine ⟨fun hle => ?_, fun hgr h0 => ?_⟩
      · dsimp only at hle ⊢
        rw [held]
        simp only [heldOf] at hle ⊢
        change child.gas.gasHeld ≤ _ at hle
        change ((g7.gasHeld + child.gas.gasHeld : Nat) : Int) = evm.gas.gasHeld -
          (F + ((_ - child.gas.gasHeld : Nat) : Int))
        omega
      · change child.gas.grant = g7.reservoir at hgr
        have used : stateGasOf after = g7.stateGasUsed + child.gas.stateGasUsed + g7.reservoir -
            child.gas.grant - ((if child.error.isNone then 0 else
              createNewAccountStateGas .glamsterdam evm.state address : Nat) : Int) := by
          rw [used h0]
          split <;> rfl
        rw [used, hgr]
        change _ = evm.gas.stateGasUsed + (_ + child.gas.stateGasUsed)
        split <;> omega
    · obtain ⟨e8, h8, h⟩ := bind_ok_iff.mp h
      cases h
      intro _
      obtain ⟨t, rfl⟩ := pushed h8
      refine ⟨?_, ?_⟩
      · show ((StateGasMeter.refill g7 _).gasHeld : Int) = evm.gas.gasHeld - (F + (_ : Nat))
        rw [refill_held]
        simp only [collided]
        omega
      · show (StateGasMeter.refill g7 _).stateGasUsed = evm.gas.stateGasUsed
        rw [refill_used]
        change g7.stateGasUsed -
          (createNewAccountStateGas .glamsterdam evm.state address : Int) = _
        omega
  · intro hne
    exfalso
    simp only [exceptionalHalt] at hne
    have : e = .revert := by
      rcases hne with hne | hne
      · cases hne
      · exact Option.some.inj hne
    subst this
    rcases bind_error he with he | ⟨_, -, he⟩
    · cases chargeStateGas_error he
    rcases bind_error he with he | ⟨_, -, he⟩
    · cases chargeGas_error he
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact mapError_state he rfl
    split at he
    · cases he
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact pushWord_ne he
    · cases he

/-! ## The formulas are what the step takes -/

theorem createExecution_eval {create2 : Bool} {evm : Frame} {value start size : U256}
    {s : List U256} (hstack : evm.stack.val = value :: start :: size :: s)
    (aligned : evm.memory.size % 32 = 0) (used : Nat) :
    (createExecution create2).eval (envOf noAddr evm used) =
      (createCost create2 evm.memory.size start size : Int) + used := by
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf noAddr evm used) = r'.1.toNat ∧
      r.2.eval (envOf noAddr evm used) = r'.2.toNat) [(opd 1, opd 2)] [(start, size)] := by
    simp [Expr.eval, envOf, Term.value, noAddr, hstack]
  have hmem : (Expr.mem [(opd 1, opd 2)]).eval (envOf noAddr evm used) =
      (extendMemory evm.memory.size [(start, size)]).cost := mem_eval (envOf noAddr evm used) hF aligned
  have hwords : (Expr.divCeil (opd 2) (.num 32)).eval (envOf noAddr evm used) =
      (((size.toNat + 31) / 32 : Nat) : Int) := by
    have : (opd 2).eval (envOf noAddr evm used) = size.toNat := by
      simp [Expr.eval, envOf, Term.value, noAddr, hstack]
    show -(-(opd 2).eval _ / 32) = _
    rw [this]; omega
  have sum : ∀ a b : Expr, (Expr.add a b).eval (envOf noAddr evm used) =
      a.eval (envOf noAddr evm used) + b.eval (envOf noAddr evm used) := fun _ _ => rfl
  have mul : ∀ (k : Nat) (e : Expr), (Expr.mul (.num k) e).eval (envOf noAddr evm used) =
      k * e.eval (envOf noAddr evm used) := fun _ _ => rfl
  have num : ∀ k : Nat, (Expr.num k).eval (envOf noAddr evm used) = k := fun _ => rfl
  have hused : (Expr.term .used).eval (envOf noAddr evm used) = used := rfl
  have base : CREATE_ACCESS = 12000 := rfl
  cases create2 <;>
    simp only [createExecution, createPrice, createCost, Bool.false_eq_true, ↓reduceIte, sum, hmem,
      mul, hwords, num, hused, base, initCodeCost, wordCount_eq, CODE_INIT_PER_WORD,
      OPCODE_KECCAK256_PER_WORD] <;>
    omega

theorem createState_eval {create2 : Bool} {evm : Frame} {value start size : U256} {s : List U256}
    (hop : nextOp evm = some (if create2 then .create2 else .create))
    (hstack : evm.stack.val = value :: start :: size :: s) {S : Int}
    (hS : CreatedGas create2 evm start size S) (child : Int) (ok : Bool) :
    createState.eval (envOf noAddr evm 0) child ok = (if ok then S else 0) + child := by
  obtain ⟨scheme, address, hscheme, haddress, rfl⟩ := hS
  have created : createdAddress evm = address := by
    unfold createdAddress
    have scheme' : (if nextOp evm = some .create2 then CreateScheme.create2 (evm.stack.val.getD 3 0)
        else .create) = scheme := by
      rw [hop, hscheme]; cases create2 <;> simp
    simp only [scheme']
    rw [show evm.stack.val.getD 1 0 = start by rw [hstack]; rfl,
      show evm.stack.val.getD 2 0 = size by rw [hstack]; rfl, haddress]
  have dead : envOf noAddr evm 0 (.app .dead .created) = bit (!evm.state.isAccountAlive address) := by
    simp only [envOf, Term.value, Fn.value, created, StateCosts.addressOf_this]
  have price : NEW_ACCOUNT_STATE_GAS = 183600 := rfl
  have hg : Fork.glamsterdam ≥ .glamsterdam := Nat.le_refl _
  unfold createState StateGas.eval createNewAccountStateGas
  cases ok
  · rfl
  · simp only [Expr.eval, dead, hg, true_and, price]
    cases evm.state.isAccountAlive address <;> simp [bit]

/-- EthLib's interpreter takes the three gases of each creation at Glamsterdam. -/
theorem create_means {op : Op} {create2 : Bool} (hk : createKind op = some create2) :
    Means .glamsterdam op (createExecution create2) StateGasMeter ∧
      RefundsExactly .glamsterdam op .child StateGasMeter ∧
      StateExactly .glamsterdam op createState := by
  have since := since_le op
  have hop' : op = if create2 then .create2 else .create := by
    cases op <;> simp only [createKind, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;> rfl
  have next : ∀ (evm : Frame) (hpc : evm.pc < evm.code.size),
      Op.ofByte .glamsterdam evm.code[evm.pc] = some op →
      nextOp evm = some (if create2 then .create2 else .create) := by
    intro evm hpc hop
    unfold nextOp
    rw [dite_eq_left hpc, hop, hop']
  unfold Means StateExactly
  rw [Calls.addressOperand_create hk]
  refine ⟨⟨since, ?_, ?_⟩, Refunds.refunds_child fun evm hpc hop => ?_, ?_, ?_⟩
  · intro evm after hpc hop aligned hstep hne
    dsimp only
    obtain ⟨hs, hb⟩ := step_create since hpc hop hk
    rw [hs, createStep_eq_fst] at hstep
    obtain ⟨⟨r, c⟩, hc, rfl⟩ := map_ok_iff.mp hstep
    obtain ⟨value, start, size, s, hstack, S, ht, -⟩ := createStep_takes hc
    rw [hb _ _ hc, createExecution_eval hstack aligned]
    exact (ht hne).1
  · intro evm caller message resume hpc hop aligned hstep child after hle hres
    dsimp only
    obtain ⟨hs, -⟩ := step_create since hpc hop hk
    rw [hs, createStep_eq_fst] at hstep
    obtain ⟨⟨r, c⟩, hc, rfl⟩ := map_ok_iff.mp hstep
    obtain ⟨value, start, size, s, hstack, S, ht, -⟩ := createStep_takes hc
    rw [createExecution_eval hstack aligned]
    exact (ht child after hres).1 hle
  · rw [(step_create since hpc hop hk).1]
    exact Refunds.createStep_refund _ rfl
  · intro evm after hpc hop hstep hne
    obtain ⟨hs, -⟩ := step_create since hpc hop hk
    rw [hs, createStep_eq_fst] at hstep
    obtain ⟨⟨r, c⟩, hc, rfl⟩ := map_ok_iff.mp hstep
    obtain ⟨value, start, size, s, hstack, S, ht, -⟩ := createStep_takes hc
    rw [(ht hne).2]
    simp [createState, StateGas.eval]
  · intro evm caller message resume hpc hop hstep child after hgr h0 hres
    obtain ⟨hs, -⟩ := step_create since hpc hop hk
    rw [hs, createStep_eq_fst] at hstep
    obtain ⟨⟨r, c⟩, hc, rfl⟩ := map_ok_iff.mp hstep
    obtain ⟨value, start, size, s, hstack, S, ht, hS⟩ := createStep_takes hc
    dsimp only
    rw [createState_eval (next evm hpc hop) hstack (hS _ _ _ rfl).1]
    exact (ht child after hres).2 hgr h0

/-- A creation that starts a child does not skip it. -/
theorem create_starts {op : Op} {create2 : Bool} (hk : createKind op = some create2)
    {evm caller : Frame} {message : Message .glamsterdam} {resume}
    (hpc : evm.pc < evm.code.size) (hop : Op.ofByte .glamsterdam evm.code[evm.pc] = some op)
    (hstep : step .glamsterdam evm = .ok (.child caller message resume)) :
    ¬Skips evm (evm.stack.val.getD 0 0) := by
  rw [(step_create (since_le op) hpc hop hk).1, createStep_eq_fst] at hstep
  obtain ⟨⟨r, c⟩, hc, rfl⟩ := map_ok_iff.mp hstep
  obtain ⟨value, start, size, s, hstack, S, -, hS⟩ := createStep_takes hc
  rw [hstack]
  exact (hS _ _ _ rfl).2

end EvmComputer.Gas.Amsterdam
