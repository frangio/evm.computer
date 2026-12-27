import EvmComputer.Formula.Quote
import EvmComputer.Formula.Meaning
import EvmComputer.Formula.Lemmas
import EvmComputer.Gas.Amsterdam

/-! A text agrees with a formula of the proof language when both have the same values in every frame. -/

namespace EvmComputer.Formula

open EthLib.Base (Fork)
open EthLib.Execution.Evm
open Lean Meta Elab Tactic Command

section Values

variable [GasMeter Meter] (evm : Evm fork Meter) (child : Child)

theorem args₀ (reads : Reads Formula.Name) (env : Env Γ) (f : Fin 0 → Formula.Expr Formula.Name Ref Γ .num) :
    (fun i => (f i).value reads env) = ![] := funext fun i => i.elim0

theorem args₁ (reads : Reads Formula.Name) (env : Env Γ) (a : Formula.Expr Formula.Name Ref Γ .num) :
    (fun i => (![a] i).value reads env) = ![a.value reads env] := by
  funext i; match i with | 0 => rfl

theorem args₂ (reads : Reads Formula.Name) (env : Env Γ) (a b : Formula.Expr Formula.Name Ref Γ .num) :
    (fun i => (![a, b] i).value reads env) = ![a.value reads env, b.value reads env] := by
  funext i; match i with | 0 => rfl | 1 => rfl

theorem args₄ (reads : Reads Formula.Name) (env : Env Γ) (a b c d : Formula.Expr Formula.Name Ref Γ .num) :
    (fun i => (![a, b, c, d] i).value reads env) =
      ![a.value reads env, b.value reads env, c.value reads env, d.value reads env] := by
  funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

theorem namesOf_read (r : Read n t) (a : Fin n → Int) :
    namesOf evm child (.read r) a = r.value evm child a := rfl

theorem namesOf_max (a b : Int) : namesOf evm child (.short .max) ![a, b] = Max.max a b :=
  Expr.value_max ..

theorem namesOf_ceilDiv (a b : Int) :
    namesOf evm child (.short .ceilDiv) ![a, b] = -Int.fdiv (-a) b := Expr.value_ceilDiv ..

theorem namesOf_ceilLog256 (a : Fin 1 → Int) :
    namesOf evm child (.short .ceilLog256) a = (Nat.clog 256 (a 0).toNat : Int) :=
  Expr.value_ceilLog256 ..

private theorem price (n : Int) : Expr.memoryPrice n = Gas.memPrice n := rfl

private theorem ending (o s : Int) : (if s = 0 then 0 else (o + s + 31) / 32) =
    if s ≠ 0 then -(-(o + s) / 32) else 0 := by split_ifs <;> omega

theorem namesOf_mem (o s : Int) : namesOf evm child (.short .mem) ![o, s] =
    Gas.memPrice (Max.max ((evm.memory.size : Int) / 32) (if s ≠ 0 then -(-(o + s) / 32) else 0)) -
      Gas.memPrice ((evm.memory.size : Int) / 32) := by
  refine (Expr.value_memoryCost _ _ _ _).trans ?_
  simp only [List.foldl, Expr.value_endWord, price, ← ending]
  rfl

theorem namesOf_mem₂ (o s o' s' : Int) : namesOf evm child (.short .mem₂) ![o, s, o', s'] =
    Gas.memPrice (Max.max (Max.max ((evm.memory.size : Int) / 32)
      (if s ≠ 0 then -(-(o + s) / 32) else 0)) (if s' ≠ 0 then -(-(o' + s') / 32) else 0)) -
      Gas.memPrice ((evm.memory.size : Int) / 32) := by
  refine (Expr.value_memoryCost _ _ _ _).trans ?_
  simp only [List.foldl, Expr.value_endWord, price, ← ending]
  rfl

theorem address_nat (n : Nat) : address (n : Int) = Gas.addressOf n := by
  simp [address, word, Gas.addressOf]

theorem slot_nat (n : Nat) : slot (n : Int) = Gas.keyOf n := by
  simp [slot, word, Gas.keyOf]

theorem codeAt_eq (a : EthLib.Base.Address) : codeAt evm a = Gas.codeAt evm a := by
  unfold codeAt Gas.codeAt
  cases evm.state.getAccountCode a <;> rfl

theorem createdAddress_eq : createdAddress evm = Gas.createdAddress evm := by
  unfold createdAddress Gas.createdAddress
  dsimp only
  generalize CreateScheme.address _ _ _ _ = x
  cases x <;> rfl

theorem operand_eq (op : Op) (used i : Nat) :
    Gas.envOf (Gas.addressOperand op) evm used (.operand i) = operand op evm i := by
  have : Gas.addressOperand op i = isAddress op i := by
    cases op <;> simp [Gas.addressOperand, isAddress, beq_eq_decide]
  simp only [Gas.envOf, Gas.Term.value, operand, this]

theorem operand_eq' (op : Op) (used i : Nat) :
    Gas.Term.value (Gas.addressOperand op) evm used (.operand i) = operand op evm i :=
  operand_eq evm op used i

section Terms

variable (addr : Nat → Bool) (used : Nat)

theorem this_eq : Gas.Term.value addr evm used .this = evm.message.currentTarget.toNat := rfl
theorem msize_eq : Gas.Term.value addr evm used .msize = evm.memory.size := rfl
theorem used_eq : Gas.Term.value addr evm used .used = used := rfl
theorem static_eq : Gas.Term.value addr evm used .static = Gas.bit evm.message.isStatic := rfl
theorem gasleft_eq : Gas.Term.value addr evm used .gasleft = GasMeter.gasLeft evm.gas := rfl
theorem reservoir_eq : Gas.Term.value addr evm used .reservoir = GasMeter.reservoir evm.gas := rfl
theorem depth_eq : Gas.Term.value addr evm used .depth = evm.message.depth := rfl
theorem returndatasize_eq : Gas.Term.value addr evm used .returndatasize = evm.returnData.size := rfl
theorem created_eq :
    Gas.Term.value addr evm used .created = (Gas.createdAddress evm).toNat := rfl
theorem app_eq (f : Gas.Fn) (a : Gas.Term) : Gas.Term.value addr evm used (.app f a) =
    f.value evm (a.value addr evm used) 0 := rfl
theorem app2_eq (f : Gas.Fn) (a b : Gas.Term) : Gas.Term.value addr evm used (.app2 f a b) =
    f.value evm (a.value addr evm used) (b.value addr evm used) := rfl

end Terms

theorem fact_ne (p : Prop) [Decidable p] : (if p then (1 : Int) else 0) ≠ 0 ↔ p := by
  split_ifs <;> simp_all

theorem fact_eq (p : Prop) [Decidable p] : (if p then (1 : Int) else 0) = 0 ↔ ¬p := by
  split_ifs <;> simp_all

theorem not_iff (p : Prop) [Decidable p] : (if p then false else true) = true ↔ ¬p := by
  split_ifs <;> simp_all

theorem and_iff (p : Prop) [Decidable p] (b : Bool) :
    (if p then b else false) = true ↔ p ∧ b = true := by
  split_ifs <;> simp_all

theorem or_iff (p : Prop) [Decidable p] (b : Bool) :
    (if p then true else b) = true ↔ p ∨ b = true := by
  split_ifs <;> simp_all

theorem belowGreatestNonce (reads : Reads Formula.Name) (env : Env Γ) (a : Formula.Expr Formula.Name Ref Γ .num) :
    (Formula.Expr.binary .lt a (.binary .sub (.binary .pow (.num 2) (.num 64)) (.num 1))).value reads env =
      decide ((a.value reads env : Int) < 18446744073709551615) := by
  have : (Formula.Expr.binary (Read := Formula.Name) (Ref := Ref) .sub (.binary .pow (.num 2) (.num 64))
      (.num 1)).value reads env = (18446744073709551615 : Int) := by
    change (2 : Int) ^ 64 - 1 = _
    norm_num
  rw [Expr.value, this]; rfl

theorem nothingInGreatestNonce (reads : Reads Formula.Name) (env : Env Γ) (a : Formula.Expr Formula.Name CostRef Γ .num)
    (ref : CostRef) :
    (Formula.Expr.binary .lt a (.binary .sub (.binary .pow (.num 2) (.num 64)) (.num 1))).added
      reads ref env = a.added reads ref env := by
  simp only [Expr.added, Int.add_zero]

theorem fdiv_ofNat (a : Int) (n : Nat) [n.AtLeastTwo] :
    Int.fdiv a (no_index (OfNat.ofNat n)) = a / OfNat.ofNat n :=
  Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg n)

theorem cast_ofNat (n : Nat) : ((no_index (OfNat.ofNat n) : Nat) : Int) = OfNat.ofNat n := rfl

end Values

def starts [GasMeter Meter] (op : Op) (evm : Evm fork Meter) : Prop :=
  let sender := evm.state.getAccount evm.message.currentTarget
  match op with
  | .create | .create2 => operand op evm 0 ≤ sender.balance.toNat ∧
      sender.nonce.toNat < 18446744073709551615 ∧ evm.message.depth < 1024
  | _ => True

structure Agrees (op : Op) (cost : Cost n) (halt : Halt n) (old : Gas.Cost) (need cond : Gas.Expr) :
    Prop where
  gas : ∀ {Meter} [GasMeter Meter] {fork} (evm : Evm fork Meter) (child : Child) (used : Nat),
    cost.gasPaid (namesOf evm { child with gas := used }) (operands op evm) =
      old.execution.eval (Gas.envOf (Gas.addressOperand op) evm used)
  refund : ∀ {Meter} [GasMeter Meter] {fork} (evm : Evm fork Meter) (child : Child) (added : Int),
    cost.refund (namesOf evm { child with refund := added }) (operands op evm) =
      old.refund.eval (Gas.envOf (Gas.addressOperand op) evm 0) added
  state : ∀ {Meter} [GasMeter Meter] {fork} (evm : Evm fork Meter) (child : Child) (used : Int)
    (succeeds : Bool), (succeeds = true → (∃ e, old.state = .child e) → starts op evm) →
    cost.statePaid (namesOf evm { child with state := used, succeeds }) (operands op evm) =
      old.state.eval (Gas.envOf (Gas.addressOperand op) evm 0) used succeeds
  need : ∀ {Meter} [GasMeter Meter] {fork} (evm : Evm fork Meter) (child : Child),
    cost.gasNeeded (namesOf evm child) (operands op evm) (GasMeter.reservoir evm.gas) =
      need.eval (Gas.envOf (Gas.addressOperand op) evm 0)
  halts : ∀ {Meter} [GasMeter Meter] {fork} (evm : Evm fork Meter) (child : Child),
    halt.value (namesOf evm child) (operands op evm) = true ↔
      cond.eval (Gas.envOf (Gas.addressOperand op) evm 0) ≠ 0

/-- Turns both sides of an agreement into arithmetic over the same reads of the frame. -/
macro "evaluate" : tactic => `(tactic| (
  simp -implicitDefEqProofs only [↓belowGreatestNonce,
    ↓nothingInGreatestNonce, Cost.gasPaid, Cost.refund, Cost.statePaid, Cost.gasNeeded, Expr.added, Expr.value,
    Var.value, args₀, args₁, args₂, args₄, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    Binary.apply, operands, Env.ofOperands, reduceCtorEq, ite_false, ite_true, Int.zero_add,
    Int.add_zero, ite_self, namesOf_read, namesOf_max, namesOf_ceilDiv, namesOf_ceilLog256,
    namesOf_mem, namesOf_mem₂, Read.value, address_nat, slot_nat, codeAt_eq, createdAddress_eq,
    fdiv_ofNat, Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.reduceAdd, cast_ofNat,
    Gas.Expr.eval, Gas.Expr.memWords, Gas.Refund.eval, Gas.StateGas.eval, operand_eq]
  try simp -implicitDefEqProofs only [Gas.envOf, operand_eq', this_eq, msize_eq, used_eq,
    static_eq, gasleft_eq, reservoir_eq, depth_eq, returndatasize_eq, created_eq, app_eq, app2_eq,
    Gas.Fn.value, fact_ne, fact_eq, not_iff, and_iff,
    or_iff, Gas.StateCosts.addressOf_this,
    Gas.ofBool, Gas.bit, decide_eq_true_eq, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]))

macro "compare" : tactic => `(tactic| (
  evaluate
  try (
    generalize Gas.memPrice (Max.max _ _) = new
    generalize Gas.memPrice (_ / 32) = old)
  try first | omega | grind))

def Row (fork : Fork) (op : Op) : Prop := ∃ cost halt old need cond,
  costAt fork op = some cost ∧ haltAt fork op = some halt ∧
    Gas.costAt fork op = some old ∧ Gas.haltAt fork op = some (need, cond) ∧
      Agrees op cost halt old need cond

/-- Changes `Agrees` to the number of operands that the opcode has. -/
elab "fix_arity" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some arity ← (evalNat (← reduce (goal.getArg! 0))).run | throwError "no arity"
  let args := goal.getAppArgs.set! 0 (mkNatLit arity)
  replaceMainGoal [← (← getMainGoal).change (mkAppN goal.getAppFn args)]

macro "row" fork:term:max op:term:max : tactic => `(tactic| (
  refine ⟨_, _, _, _, _, found% (costAt $fork $op), found% (haltAt $fork $op), reduced% (Gas.costAt $fork $op),
    reduced% (Gas.haltAt $fork $op), ?_⟩
  fix_arity
  constructor
  · intro _ _ _ evm child used; compare
  · intro _ _ _ evm child added; compare
  · intro _ _ _ evm child used succeeds started; 
    try simp only [starts, Gas.StateGas.child.injEq, exists_eq', forall_const] at started
    compare
  · intro _ _ _ evm child; compare
  · intro _ _ _ evm child; compare))

theorem Row.move (h : Row since op) (hc : (costs op).latest fork = (costs op).latest since)
    (hh : (halts op).latest fork = (halts op).latest since)
    (oc : Gas.costAt fork op = Gas.costAt since op) (oh : Gas.haltAt fork op = Gas.haltAt since op) :
    Row fork op := by
  unfold Row costAt haltAt at *
  rw [hc, hh, oc, oh]; exact h

def rowName (fork op : Lean.Expr) : MetaM Lean.Name := do
  let op ← whnf op
  let .const opName _ := op.getAppFn | throwError "not an opcode: {op}"
  let some forkName := (← whnf fork).constName? | throwError "not a fork: {fork}"
  let family ← op.getAppArgs.mapM fun n => do
    let some n ← (evalNat (← whnf (← mkAppM ``Fin.val #[n]))).run | throwError "not a number: {n}"
    return toString n
  return (`EvmComputer.Formula.Rows).str
    (opName.getString! ++ String.join family.toList ++ "_" ++ forkName.getString!)

/-- Proves that the texts of each opcode agree with its formulas at a fork that changes them. -/
elab "rows" fork:term:max "[" ops:term,* "]" : command => do
  for op in ops.getElems do
    let name ← liftTermElabM do
      let fork ← Term.elabTermEnsuringType fork (mkConst ``Fork)
      let op ← Term.elabTermEnsuringType op (mkConst ``Op)
      Term.synthesizeSyntheticMVarsNoPostponing
      rowName (← instantiateMVars fork) (← instantiateMVars op)
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $(mkIdent (`_root_ ++ name)) : Row $fork $op := by row $fork $op))

/-- Proves `Row fork op` from the row of the last fork that changes the opcode. -/
elab "find_row" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let (fork, op) := (goal.getArg! 0, goal.getArg! 1)
  let some index ← (evalNat (← whnf (← mkAppM ``Fork.ctorIdx #[fork]))).run | throwError "no fork"
  let env ← getEnv
  for i in (List.range (index + 1)).reverse do
    let since ← whnf (← mkAppM ``Fork.ofNat #[mkNatLit i])
    let name ← rowName since op
    if env.contains name then
      let rfl ← `(Eq.refl _)
      let proof ← `(Row.move $(mkIdent name) $rfl $rfl $rfl $rfl)
      evalTactic (← `(tactic| exact $proof))
      return
  throwError "no row"

end EvmComputer.Formula
