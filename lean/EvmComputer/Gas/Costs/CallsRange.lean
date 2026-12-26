module

public import EvmComputer.Gas.Costs.Calls
public import EvmComputer.Gas.Range

/-!
# Least and greatest gas of the calls and the creations

Not counting the gas of the child, a call takes at least a warm access, 100, which a call with no
value, to a warm address with no delegation, and no memory, takes. A creation takes at least
32000, which one with empty init code and no memory takes. Each grows memory for ranges that its
operands name, so some step takes 2^64 gas or more, and the greatest is `none`.

The witnesses run at the greatest depth, where the step runs no message: the call or the creation
is skipped, so its step gives the next frame and cannot abort on the state.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address toAddressMasked bind_ok_iff)
open EthLib.Execution.Evm
open EvmComputer.Gas.Calls

namespace CallsRange

/-! ## The formulas at Fusaka -/

theorem from_shapella : (.shapella ≤ Fork.fusaka) = True := by decide

/-- What a call pays at Fusaka, with each choice of the fork made. -/
theorem callPrice_fusaka (kind : CallKind) : callPrice .fusaka kind =
    let nz : Expr := .ne (opd 2) (.num 0)
    let base : Expr := .add (.num 100) (.ite (.num 2500) (.term (.app .cold addressT)))
    let base : Expr := if kind.sendsValue then .add base (.ite (.num 9000) nz) else base
    let base : Expr := if kind = .call then
      .add base (.ite (.num 25000) (.and nz (.term (.app .dead addressT)))) else base
    let delegated : Expr := .term (.app .delegated addressT)
    .add (.add (.add base (.ite (.num 100) delegated))
      (.ite (.num 2500) (.and (.and delegated (.term (.app .cold (.app .delegate addressT))))
        (.ne (.term (.app .delegate addressT)) (.term addressT))))) (.mem (callRanges kind)) := rfl

theorem callNeed_fusaka (kind : CallKind) : callNeed .fusaka kind = callPrice .fusaka kind := rfl

/-! ## Soundness -/

theorem ite_num_nonneg {env : Env} {n : Nat} {c : Expr} : 0 ≤ (Expr.ite (.num n) c).eval env := by
  simp only [Expr.eval]; split <;> omega

theorem ite_num_le {env : Env} {a b : Nat} {c : Expr} (h : b ≤ a) :
    (Expr.ite (.num b) c).eval env ≤ (Expr.ite (.num a) c).eval env := by
  simp only [Expr.eval]; split <;> omega

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A term does not read `childgas`. -/
def termNoUsed : Term → Bool
  | .used => false
  | .app _ a => termNoUsed a
  | .app2 _ a b => termNoUsed a && termNoUsed b
  | _ => true

mutual

/-- An expression does not read `childgas`. -/
def exprNoUsed : Expr → Bool
  | .num _ => true
  | .term t => termNoUsed t
  | .add a b | .sub a b | .mul a b | .divFloor a b | .divCeil a b | .max a b | .ite a b
  | .eq a b | .ne a b | .lt a b | .le a b | .and a b | .or a b => exprNoUsed a && exprNoUsed b
  | .log256 a | .log2 a | .not a => exprNoUsed a
  | .mem rs => rangesNoUsed rs

/-- Ranges of memory do not read `childgas`. -/
def rangesNoUsed : List (Expr × Expr) → Bool
  | [] => true
  | (o, s) :: rest => exprNoUsed o && exprNoUsed s && rangesNoUsed rest

end

theorem term_value_noUsed (addr : Nat → Bool) (evm : Evm fork Meter) (u : Nat) :
    ∀ t, termNoUsed t = true → Term.value addr evm u t = Term.value addr evm 0 t
  | .used, h => by cases h
  | .operand _, _ | .this, _ | .msize, _ | .static, _ | .gasleft, _ | .reservoir, _
  | .depth, _ | .returndatasize, _ | .created, _ => rfl
  | .app f a, h => by
    simp only [Term.value, term_value_noUsed addr evm u a h]
  | .app2 f a b, h => by
    simp only [termNoUsed, Bool.and_eq_true] at h
    simp only [Term.value, term_value_noUsed addr evm u a h.1, term_value_noUsed addr evm u b h.2]

mutual

theorem eval_noUsed (addr : Nat → Bool) (evm : Evm fork Meter) (u : Nat) :
    ∀ e, exprNoUsed e = true → e.eval (envOf addr evm u) = e.eval (envOf addr evm 0)
  | .num _, _ => rfl
  | .term t, h => congrArg Int.ofNat (term_value_noUsed addr evm u t h)
  | .add a b, h | .sub a b, h | .mul a b, h | .divFloor a b, h | .divCeil a b, h
  | .max a b, h | .ite a b, h | .eq a b, h | .ne a b, h | .lt a b, h | .le a b, h
  | .and a b, h | .or a b, h => by
    simp only [exprNoUsed, Bool.and_eq_true] at h
    simp only [Expr.eval, eval_noUsed addr evm u a h.1, eval_noUsed addr evm u b h.2]
  | .log256 a, h | .log2 a, h | .not a, h => by
    simp only [Expr.eval, eval_noUsed addr evm u a h]
  | .mem rs, h => by
    have hmw := memWords_noUsed addr evm u rs h ((envOf addr evm u .msize : Int) / 32)
    change memPrice (Expr.memWords (envOf addr evm u) _ rs) - _ =
      memPrice (Expr.memWords (envOf addr evm 0) _ rs) - _
    rw [hmw]
    rfl

theorem memWords_noUsed (addr : Nat → Bool) (evm : Evm fork Meter) (u : Nat) :
    ∀ rs, rangesNoUsed rs = true → ∀ w,
      Expr.memWords (envOf addr evm u) w rs = Expr.memWords (envOf addr evm 0) w rs
  | [], _, _ => rfl
  | (o, s) :: rest, h, w => by
    simp only [rangesNoUsed, Bool.and_eq_true] at h
    simp only [Expr.memWords, eval_noUsed addr evm u o h.1.1, eval_noUsed addr evm u s h.1.2]
    exact memWords_noUsed addr evm u rest h.2 _

end

theorem callExpr_linear (kind : CallKind) (evm : Evm .fusaka Nat) (u : Nat) :
    (callExpr .fusaka kind).eval (envOf callAddr evm u) = (callExpr .fusaka kind).eval (envOf callAddr evm 0) + u := by
  have hn := eval_noUsed callAddr evm u (callPrice .fusaka kind) (by cases kind <;> rfl)
  have hu : (envOf callAddr evm u) .used = u := rfl
  have hu0 : (envOf callAddr evm 0) .used = 0 := rfl
  cases kind <;>
    simp only [callExpr, CallKind.sendsValue, ite_true, ite_false, Bool.false_eq_true,
      eval_sub, eval_add, eval_used, hn, hu, hu0]
  · have hs := eval_noUsed callAddr evm u (.ite (.num 2300) (.ne (opd 2) (.num 0))) rfl
    rw [hs]; omega
  · have hs := eval_noUsed callAddr evm u (.ite (.num 2300) (.ne (opd 2) (.num 0))) rfl
    rw [hs]; omega
  · omega
  · omega

theorem createExpr_linear (create2 : Bool) (evm : Evm .fusaka Nat) (u : Nat) :
    (createExpr .fusaka create2).eval (envOf noAddr evm u) =
      (createExpr .fusaka create2).eval (envOf noAddr evm 0) + u := by
  have hn := eval_noUsed noAddr evm u (createNeed .fusaka create2) (by cases create2 <;> rfl)
  rw [createExpr, eval_add, eval_add, eval_used, eval_used, hn]
  simp only [envOf, Term.value]
  omega

theorem callMem_nonneg (kind : CallKind) {evm : Evm fork Meter} (aligned : evm.memory.size % 32 = 0)
    (u : Nat) : 0 ≤ (Expr.mem (callRanges kind)).eval (envOf callAddr evm u) := by
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf callAddr evm u) = r'.1.toNat ∧
      r.2.eval (envOf callAddr evm u) = r'.2.toNat) (callRanges kind)
      (if kind.sendsValue then
        [(evm.stack.val.getD 3 0, evm.stack.val.getD 4 0), (evm.stack.val.getD 5 0,
          evm.stack.val.getD 6 0)]
      else [(evm.stack.val.getD 2 0, evm.stack.val.getD 3 0), (evm.stack.val.getD 4 0,
          evm.stack.val.getD 5 0)]) := by
    cases kind <;> simp [callRanges, CallKind.sendsValue, Expr.eval, envOf, Term.value, callAddr]
  rw [mem_eval _ hF aligned]
  omega

theorem createMem_nonneg {evm : Evm fork Meter} (aligned : evm.memory.size % 32 = 0) (u : Nat) :
    0 ≤ (Expr.mem [(opd 1, opd 2)]).eval (envOf noAddr evm u) := by
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf noAddr evm u) = r'.1.toNat ∧
      r.2.eval (envOf noAddr evm u) = r'.2.toNat) [(opd 1, opd 2)]
      [(evm.stack.val.getD 1 0, evm.stack.val.getD 2 0)] := by
    simp [Expr.eval, envOf, Term.value, noAddr]
  rw [mem_eval _ hF aligned]
  omega

/-- A call takes at least a warm access: the price of its value exceeds its stipend. -/
theorem callExpr_ge (kind : CallKind) {evm : Evm .fusaka Nat} (aligned : evm.memory.size % 32 = 0) :
    100 ≤ (callExpr .fusaka kind).eval (envOf callAddr evm 0) := by
  have hm := callMem_nonneg kind aligned 0
  have hu : (envOf callAddr evm 0) .used = 0 := rfl
  cases kind <;>
    simp only [callExpr, callPrice_fusaka, CallKind.sendsValue, ite_true, ite_false, Bool.false_eq_true,
      reduceCtorEq, eval_add, eval_sub, eval_num, eval_used, hu] <;>
    first
    | (have := ite_num_le (env := envOf callAddr evm 0) (c := .ne (opd 2) (.num 0))
          (show 2300 ≤ 9000 by decide)
       have := ite_num_nonneg (env := envOf callAddr evm 0) (n := 2500) (c := .term (.app .cold addressT))
       have := ite_num_nonneg (env := envOf callAddr evm 0) (n := 25000)
         (c := .and (.ne (opd 2) (.num 0)) (.term (.app .dead addressT)))
       have := ite_num_nonneg (env := envOf callAddr evm 0) (n := 100)
         (c := .term (.app .delegated addressT))
       have := ite_num_nonneg (env := envOf callAddr evm 0) (n := 2500)
         (c := .and (.and (.term (.app .delegated addressT))
           (.term (.app .cold (.app .delegate addressT))))
           (.ne (.term (.app .delegate addressT)) (.term addressT)))
       push_cast; omega)

/-- A creation takes at least its base price. -/
theorem createExpr_ge (create2 : Bool) {evm : Evm .fusaka Nat}
    (aligned : evm.memory.size % 32 = 0) :
    32000 ≤ (createExpr .fusaka create2).eval (envOf noAddr evm 0) := by
  have hm := createMem_nonneg aligned 0
  have hu : (envOf noAddr evm 0) .used = 0 := rfl
  have hw : 0 ≤ (Expr.divCeil (opd 2) (.num 32)).eval (envOf noAddr evm 0) := by
    simp only [Expr.eval]; omega
  have hmul (k : Nat) (e : Expr) : (Expr.mul (.num k) e).eval (envOf noAddr evm 0) =
      k * e.eval (envOf noAddr evm 0) := by simp [Expr.eval]
  cases create2 <;>
    simp only [createExpr, createNeed, from_shapella, ite_true, ite_false, Bool.false_eq_true, eval_add,
      eval_num, eval_used, hu, hmul] <;> omega

/-! ## Steps at the greatest depth -/

theorem delegatedAddress_empty : delegatedAddress ByteArray.empty = none := by
  unfold delegatedAddress
  split
  · rename_i h; exfalso; exact absurd h (by decide)
  · rfl

/-- With empty code at the address, the access to a delegate reads no delegate. -/
theorem accessDelegation_empty {evm : Evm .fusaka Nat} {a : Address} {known : Nat}
    (h : evm.state.getAccountCode a = .ok .empty) :
    accessDelegation evm a known = .ok (⟨a, .empty, false, 0⟩, evm) := by
  simp [accessDelegation, bindDelegation, h, Except.mapError, bind, Except.bind, show Fork.pectra ≤ .fusaka by decide,
    delegatedAddress_empty, pure, Except.pure]

theorem finishCall_deep {kind : CallKind} {call : CallOperands} {callee : Callee}
    {sub expandBy : Nat} {paid : Evm .fusaka Nat}
    (deep : paid.message.depth + 1 > STACK_DEPTH_LIMIT) :
    (∀ e, finishCall kind call callee sub 0 expandBy paid = .error e → e.aborts = false) ∧
      ∀ c m r, finishCall kind call callee sub 0 expandBy paid ≠ .ok (.child c m r) := by
  unfold finishCall finishCallUsing
  split
  · exact ⟨fun e h => by cases h; rfl, fun _ _ _ h => by cases h⟩
  dsimp only
  have hd : (callerFrame paid expandBy).message.depth + 1 > STACK_DEPTH_LIMIT := deep
  have skip : ∀ (x : Evm .fusaka Nat) g r,
      (∀ e, StepResult.next <$> skipCall x g r = .error e → e.aborts = false) ∧
        ∀ c m res, StepResult.next <$> skipCall x g r ≠ .ok (.child c m res) := by
    intro x g r
    refine ⟨fun e h => ?_, fun c m res h => ?_⟩
    · rw [map_error_iff] at h; rw [skipCall_error h]; rfl
    · obtain ⟨_, -, h⟩ := map_ok_iff.mp h; cases h
  split
  · exact skip _ _ _
  · unfold genericCall
    simp only [hd, ite_true]
    exact skip _ _ _

theorem callStep_deep {kind : CallKind} {evm : Evm .fusaka Nat}
    (hlen : (if kind.sendsValue then 7 else 6) ≤ evm.stack.val.length)
    (deep : evm.message.depth + 1 > STACK_DEPTH_LIMIT)
    (codes : ∀ a, evm.state.getAccountCode a = .ok .empty) :
    (∀ e, callStep kind evm = .error e → e.aborts = false) ∧
      ∀ c m r, callStep kind evm ≠ .ok (.child c m r) := by
  obtain ⟨call, popped, hpop⟩ := popCallOperands_ok hlen
  obtain ⟨s, w, rfl, -, -, -⟩ := popCallOperands_frame hpop
  rw [callStep_eq, hpop]
  simp only [bind, Except.bind, not_glamsterdam, false_and, ite_false, checkGas_eq,
    callNewAccountStateGas_eq]
  rw [accessDelegation_empty
    (evm := recordAccountRead (accessAddress { evm with stack := s } call.address).2 call.address)
    (by rw [accessAddress_eq]; exact codes call.address)]
  simp only
  generalize hp : payCall (Meter := Nat) kind call _ _ 0 _ = P
  cases P with
  | error e =>
    have he := payCall_error hp
    subst he
    simp only [keepReads, show EvmError.outOfGas.aborts = false from rfl, Bool.false_eq_true,
      ite_false]
    exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | ok q =>
    obtain ⟨sub, e4⟩ := q
    obtain ⟨-, -, -, he4⟩ := payCall_grants hp
    simp only
    have hd : e4.message.depth + 1 > STACK_DEPTH_LIMIT := by rw [he4]; exact deep
    obtain ⟨hab, hch⟩ := finishCall_deep (kind := kind) (call := call)
      (callee := ⟨call.address, .empty, false, 0⟩) (sub := sub)
      (expandBy := (extendMemory evm.memory.size
        [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]).expandBy) hd
    generalize hf : finishCall (Meter := Nat) kind call _ sub 0 _ e4 = F at hab hch
    cases F with
    | error e =>
      have := hab e rfl
      simp only [keepReads, this, Bool.false_eq_true, ite_false]
      exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    | ok r =>
      simp only [keepReads]
      exact ⟨fun _ h => (by cases h), fun c m res h => hch c m res (by cases h; rfl)⟩

theorem three_le_if (b : Bool) : 3 ≤ (if b then 4 else 3) := by cases b <;> decide

theorem createStep_deep {create2 : Bool} {evm : Evm .fusaka Nat}
    (hlen : (if create2 then 4 else 3) ≤ evm.stack.val.length)
    (deep : evm.message.depth + 1 > STACK_DEPTH_LIMIT) :
    (∀ e, createStep (kindOf create2) evm = .error e → e.aborts = false) ∧
      ∀ c m r, createStep (kindOf create2) evm ≠ .ok (.child c m r) := by
  have h3le : 3 ≤ evm.stack.val.length := le_trans (three_le_if create2) hlen
  obtain ⟨value, e1, h1⟩ := Calls.popWord_ok (evm := evm) (by omega)
  have l1 := Calls.popWord_len h1
  obtain ⟨start, e2, h2⟩ := Calls.popWord_ok (evm := e1) (by omega)
  have l2 := Calls.popWord_len h2
  obtain ⟨size, e3, h3⟩ := Calls.popWord_ok (evm := e2) (by omega)
  have l3 := Calls.popWord_len h3
  obtain ⟨salt, e4, h4, -, -, s4, -, -⟩ := popScheme_ok (create2 := create2) (evm := e3)
    (by cases create2 with
      | false => exact Nat.zero_le _
      | true => simp only [ite_true] at hlen ⊢; omega)
  obtain ⟨_, rfl, -⟩ := popWord_frame h1
  obtain ⟨_, rfl, -⟩ := popWord_frame h2
  obtain ⟨_, rfl, -⟩ := popWord_frame h3
  simp only at s4
  unfold createStep createStepUsing
  simp only [not_glamsterdam, false_and, ite_false, h1, h2, h3, h4, bind, Except.bind]
  generalize hc : chargeGasAndMemory (fork := .fusaka) (Meter := Nat) e4 _ _ = C
  cases C with
  | error e =>
    obtain ⟨rfl, -⟩ := Calls.chargeGasAndMemory_error hc
    exact ⟨fun _ h => (by cases h; rfl), fun _ _ _ h => (by cases h)⟩
  | ok e5 =>
    obtain ⟨-, -, hmsg5, -⟩ := Calls.chargeGasAndMemory_frame hc
    simp only
    unfold genericCreateUsing
    split
    · exact ⟨fun _ h => (by cases h; rfl), fun _ _ _ h => (by cases h)⟩
    split
    · exact ⟨fun _ h => (by cases h; rfl), fun _ _ _ h => (by cases h)⟩
    unfold launchCreateUsing
    dsimp only
    have hdeep : (recordAccountRead { e5 with returnData := ByteArray.empty }
        e5.message.currentTarget).message.depth + 1 > STACK_DEPTH_LIMIT := by
      change e5.message.depth + 1 > STACK_DEPTH_LIMIT
      rw [hmsg5, s4]; exact deep
    simp only [hdeep, or_true, ite_true]
    refine ⟨fun e h => ?_, fun c m r h => ?_⟩
    · rw [map_error_iff] at h; rw [skipCall_error h]; rfl
    · obtain ⟨_, -, h⟩ := map_ok_iff.mp h; cases h

/-! ## Witness frames -/

/-- Every code of the empty state is empty. -/
theorem baseState_code (a : Address) : baseState.getAccountCode a = .ok .empty := by
  have : baseState.getAccountOptional a = none := by
    simp [baseState, EthLib.Execution.State.TransactionState.ofBlock,
      EthLib.Execution.State.TransactionState.getAccountOptional,
      EthLib.Execution.State.State.getAccountOptional]
  simp [EthLib.Execution.State.TransactionState.getAccountCode,
    EthLib.Execution.State.TransactionState.getCode,
    EthLib.Execution.State.TransactionState.getAccount, this, EthLib.Execution.State.EMPTY_ACCOUNT]

/-- The stack of a call that asks for no gas from address 0, with no value, and input and output
ranges `(o, s)` and `(0, 0)`. -/
def callStack (sends : Bool) (o s : U256) : List U256 :=
  if sends then [0, 0, 0, o, s, 0, 0] else [0, 0, o, s, 0, 0]

/-- A frame of `frame` at the greatest depth, where address 0 is warm. -/
def deepFrame (byte : UInt8) (stack : List U256) (gas : Nat) : Evm .fusaka Nat :=
  { frame (fork := .fusaka) byte stack gas with
    message := { baseMessage .fusaka with depth := 1024 }
    substate := { baseSubstate with accessedAddresses := (∅ : Std.ExtTreeSet Address).insert (addressOf 0) } }

theorem deepFrame_stack {byte : UInt8} {stack : List U256} {gas : Nat} (h : stack.length ≤ 1024) :
    (deepFrame byte stack gas).stack.val = stack := List.take_of_length_le h

theorem deepFrame_stack_val {byte : UInt8} {stack : List U256} {gas : Nat} :
    (deepFrame byte stack gas).stack.val = stack.take STACK_LIMIT := rfl

theorem callNeed_deep (kind : CallKind) (byte : UInt8) (o s : U256) (gas : Nat) :
    (callNeed .fusaka kind).eval (envOf callAddr (deepFrame byte (callStack kind.sendsValue o s) gas) 0) =
      100 + (extendMemory 0 [(o, s), (0, 0)]).cost := by
  have hF : List.Forall₂ (fun r r' =>
      r.1.eval (envOf callAddr (deepFrame byte (callStack kind.sendsValue o s) gas) 0) =
        r'.1.toNat ∧
      r.2.eval (envOf callAddr (deepFrame byte (callStack kind.sendsValue o s) gas) 0) =
        r'.2.toNat) (callRanges kind) [(o, s), (0, 0)] := by
    cases kind <;>
      simp [callRanges, CallKind.sendsValue, Expr.eval, envOf, Term.value, callAddr,
        deepFrame_stack_val, STACK_LIMIT, callStack]
  have hmem := mem_eval _ hF rfl
  have hms : (envOf callAddr (deepFrame byte (callStack kind.sendsValue o s) gas) 0) .msize = 0 :=
    rfl
  rw [hms] at hmem
  cases kind <;> simp only [CallKind.sendsValue] at hmem ⊢ <;>
    simp only [callNeed_fusaka, callPrice_fusaka, CallKind.sendsValue, ite_true, ite_false, Bool.false_eq_true,
      reduceCtorEq, eval_add, eval_num, hmem] <;>
    simp [Expr.eval, envOf, Term.value, Fn.value, callAddr, STACK_LIMIT,
      callStack, codeAt, deepFrame, frame, baseState_code, bit, ofBool, isValidDelegation,
      delegatedAddress_empty, DELEGATION_SIZE]

theorem callExpr_deep (kind : CallKind) (byte : UInt8) (o s : U256) (gas : Nat) :
    (callExpr .fusaka kind).eval (envOf callAddr (deepFrame byte (callStack kind.sendsValue o s) gas) 0) =
      100 + (extendMemory 0 [(o, s), (0, 0)]).cost := by
  have hnd := callNeed_deep kind byte o s gas
  rw [callNeed_fusaka] at hnd
  cases kind <;> simp only [CallKind.sendsValue] at hnd ⊢ <;>
    simp only [callExpr, CallKind.sendsValue, ite_true, ite_false, Bool.false_eq_true,
      eval_sub, eval_add, eval_used, hnd] <;>
    simp [Expr.eval, envOf, Term.value, callAddr, callStack, deepFrame, frame, STACK_LIMIT, ofBool]

theorem callHalt_kind {op : Op} {kind : CallKind} (hk : callKind op = some kind) :
    callHalt gasFork op = some (callNeed .fusaka kind, callCond kind) := by
  cases op <;> simp only [callKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> rfl

theorem callCost_kind {op : Op} {kind : CallKind} (hk : callKind op = some kind) :
    callCost gasFork op = some (callExpr .fusaka kind) := by
  cases op <;> simp only [callKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> rfl

theorem callStack_length (sends : Bool) (o s : U256) :
    (callStack sends o s).length = if sends then 7 else 6 := by
  cases sends <;> rfl

/-- A call with no value, from a warm address 0 with empty code, at the greatest depth, with
gas for its price, charges something: it is skipped. -/
theorem call_charges {op : Op} {kind : CallKind} (hk : callKind op = some kind)
    (hb : Op.ofByte gasFork op.toByte = some op) (o s : U256) (g : Nat)
    (hg : 100 + (extendMemory 0 [(o, s), (0, 0)]).cost ≤ g) :
    ∃ c, Charges gasFork op (deepFrame op.toByte (callStack kind.sendsValue o s) g) c := by
  have hl : (callStack kind.sendsValue o s).length ≤ 1024 := by
    rw [callStack_length]; split <;> omega
  have hpc : (deepFrame op.toByte (callStack kind.sendsValue o s) g).pc <
      (deepFrame op.toByte (callStack kind.sendsValue o s) g).code.size := Nat.zero_lt_one
  have hop : Op.ofByte gasFork
      (deepFrame op.toByte (callStack kind.sendsValue o s) g).code[
        (deepFrame op.toByte (callStack kind.sendsValue o s) g).pc] = some op := hb
  have hlen : (if kind.sendsValue then 7 else 6) ≤
      (deepFrame op.toByte (callStack kind.sendsValue o s) g).stack.val.length := by
    rw [deepFrame_stack hl, callStack_length]
  obtain ⟨hab, hch⟩ := callStep_deep hlen (show (1024 : Nat) + 1 > STACK_DEPTH_LIMIT by decide)
    (fun a => baseState_code a)
  have hstep : step gasFork (deepFrame op.toByte (callStack kind.sendsValue o s) g) =
      callStep kind (deepFrame op.toByte (callStack kind.sendsValue o s) g) := (step_call (since_of_ofByte hb) hpc hop hk).1
  refine charges_of_haltsIff (callHalt_iff (since_of_ofByte hb) (callHalt_kind hk)) hpc hop rfl rfl ?_ ?_ ?_ ?_ ?_
  · refine ⟨if kind.sendsValue then 7 else 6, 1, ?_, hlen, ?_⟩
    · cases op <;> simp only [callKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> rfl
    · rw [deepFrame_stack hl, callStack_length]; split <;> omega
  · intro e he; rw [hstep] at he; exact hab e he
  · rw [addressOperand_call hk]
    exact (callNeed_deep kind op.toByte o s g).trans_le (by exact_mod_cast hg)
  · rw [addressOperand_call hk]
    unfold callCond
    split
    · simp [Expr.eval, envOf, Term.value, deepFrame, frame, baseMessage, bit, ofBool]
    · rfl
  · intro c m r h; rw [hstep] at h; exact absurd h (hch c m r)

/-- The stack of a creation with no value and init code at `(o, s)`, and salt 0 for CREATE2. -/
def createStack (create2 : Bool) (o s : U256) : List U256 :=
  if create2 then [0, o, s, 0] else [0, o, s]

theorem createStack_length (create2 : Bool) (o s : U256) :
    (createStack create2 o s).length = if create2 then 4 else 3 := by
  cases create2 <;> rfl

/-- The price of a creation of `s` bytes of init code at `o`, from empty memory. -/
def createPrice (create2 : Bool) (o s : U256) : Int :=
  32000 + 2 * ((s.toNat + 31) / 32 : Nat) + (if create2 then 6 * ((s.toNat + 31) / 32 : Nat) else 0) +
    (extendMemory 0 [(o, s)]).cost

theorem createNeed_deep (create2 : Bool) (byte : UInt8) (o s : U256) (gas : Nat) :
    (createNeed .fusaka create2).eval (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) =
      createPrice create2 o s := by
  have hF : List.Forall₂ (fun r r' =>
      r.1.eval (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) = r'.1.toNat ∧
      r.2.eval (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) = r'.2.toNat)
      [(opd 1, opd 2)] [(o, s)] := by
    cases create2 <;> simp [Expr.eval, envOf, Term.value, noAddr, deepFrame_stack_val, STACK_LIMIT,
      createStack]
  have hmem := mem_eval _ hF rfl
  have hms : (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) .msize = 0 := rfl
  rw [hms] at hmem
  have hsz : (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) (.operand 2) =
      s.toNat := by
    cases create2 <;> simp [envOf, Term.value, noAddr, deepFrame_stack_val, STACK_LIMIT, createStack]
  have hw : (Expr.divCeil (opd 2) (.num 32)).eval
      (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) =
        (((s.toNat + 31) / 32 : Nat) : Int) := by
    simp only [Expr.eval, hsz]; omega
  have hmul (k : Nat) (e : Expr) :
      (Expr.mul (.num k) e).eval (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) =
        k * e.eval (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) := by
    simp [Expr.eval]
  cases create2 <;>
    simp only [createNeed, from_shapella, createPrice, ite_true, ite_false, Bool.false_eq_true, eval_add,
      eval_num, hmul, hw, hmem] <;> omega

theorem createExpr_deep (create2 : Bool) (byte : UInt8) (o s : U256) (gas : Nat) :
    (createExpr .fusaka create2).eval (envOf noAddr (deepFrame byte (createStack create2 o s) gas) 0) =
      createPrice create2 o s := by
  rw [createExpr, eval_add, createNeed_deep, eval_used]
  simp [envOf, Term.value]

theorem callHalt_create {op : Op} {create2 : Bool} (hk : createKind op = some create2) :
    callHalt gasFork op = some (createNeed .fusaka create2, createCond .fusaka) := by
  cases op <;> simp only [createKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> rfl

theorem callCost_create {op : Op} {create2 : Bool} (hk : createKind op = some create2) :
    callCost gasFork op = some (createExpr .fusaka create2) := by
  cases op <;> simp only [createKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> rfl

/-- A creation with no value, at the greatest depth, with init code within the limit and gas for
its price, charges something: it is skipped. -/
theorem create_charges {op : Op} {create2 : Bool} (hk : createKind op = some create2)
    (hb : Op.ofByte gasFork op.toByte = some op) (o s : U256) (g : Nat)
    (hs : s.toNat ≤ 49152) (hg : createPrice create2 o s ≤ g) :
    ∃ c, Charges gasFork op (deepFrame op.toByte (createStack create2 o s) g) c := by
  have hl : (createStack create2 o s).length ≤ 1024 := by
    rw [createStack_length]; split <;> omega
  have hpc : (deepFrame op.toByte (createStack create2 o s) g).pc <
      (deepFrame op.toByte (createStack create2 o s) g).code.size := Nat.zero_lt_one
  have hop : Op.ofByte gasFork
      (deepFrame op.toByte (createStack create2 o s) g).code[
        (deepFrame op.toByte (createStack create2 o s) g).pc] = some op := hb
  have hlen : (if create2 then 4 else 3) ≤
      (deepFrame op.toByte (createStack create2 o s) g).stack.val.length := by
    rw [deepFrame_stack hl, createStack_length]
  obtain ⟨hab, hch⟩ := createStep_deep hlen (show (1024 : Nat) + 1 > STACK_DEPTH_LIMIT by decide)
  have hstep : step gasFork (deepFrame op.toByte (createStack create2 o s) g) =
      createStep (kindOf create2) (deepFrame op.toByte (createStack create2 o s) g) :=
    (step_create (since_of_ofByte hb) hpc hop hk).1
  refine charges_of_haltsIff (callHalt_iff (since_of_ofByte hb) (callHalt_create hk)) hpc hop rfl rfl ?_ ?_ ?_ ?_ ?_
  · refine ⟨if create2 then 4 else 3, 1, ?_, hlen, ?_⟩
    · cases op <;> simp only [createKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> rfl
    · rw [deepFrame_stack hl, createStack_length]; split <;> omega
  · intro e he; rw [hstep] at he; exact hab e he
  · rw [addressOperand_create hk]
    exact (createNeed_deep create2 op.toByte o s g).trans_le hg
  · rw [addressOperand_create hk]
    cases create2 <;> simp [createCond, from_shapella, Expr.eval, envOf, Term.value, noAddr,
      STACK_LIMIT, createStack, deepFrame, frame, baseMessage, bit, ofBool] <;> omega
  · intro c m r h; rw [hstep] at h; exact absurd h (hch c m r)

/-! ## The ranges -/

/-- Input at `2^42` of one byte grows memory to `2^37 + 1` words, which costs more than `2^64`. -/
def farOffset : U256 := BitVec.ofNat 256 (2 ^ 42)

theorem far_cost : 2 ^ 64 ≤ (extendMemory 0 [(farOffset, 1), (0, 0)]).cost := by decide

theorem far_cost' : 2 ^ 64 ≤ (extendMemory 0 [(farOffset, 1)]).cost := by decide

theorem zero_cost : (extendMemory 0 [((0 : U256), (0 : U256)), (0, 0)]).cost = 0 := by decide

theorem zero_cost' : (extendMemory 0 [((0 : U256), (0 : U256))]).cost = 0 := by decide

theorem call_gasRange {op : Op} {kind : CallKind} (hk : callKind op = some kind)
    (hb : Op.ofByte gasFork op.toByte = some op) : GasRange gasFork op 100 none := by
  have ha := addressOperand_call hk
  refine gasRange_of_sound (f := fun evm => (callExpr .fusaka kind).eval (envOf callAddr evm 0))
    (fun evm c hc => ?_) (fun evm c hc => ?_) ?_ ?_
  · have := charges_eq_of_linear (callCost_means (since_of_ofByte hb) (callCost_kind hk))
      (fun evm u => by rw [ha]; exact callExpr_linear kind evm u) hc
    rw [ha] at this; exact this
  · obtain ⟨_, _, hmod, _⟩ := hc
    exact_mod_cast callExpr_ge kind hmod
  · refine ⟨_, call_charges hk hb 0 0 100 (by rw [zero_cost]), ?_⟩
    show (callExpr .fusaka kind).eval (envOf callAddr (deepFrame op.toByte (callStack kind.sendsValue 0 0) 100) 0) = _
    rw [callExpr_deep, zero_cost]; rfl
  · refine ⟨_, call_charges hk hb farOffset 1 _ le_rfl, ?_⟩
    show _ ≤ (callExpr .fusaka kind).eval
      (envOf callAddr (deepFrame op.toByte (callStack kind.sendsValue farOffset 1) _) 0)
    rw [callExpr_deep]
    have := far_cost
    omega

theorem create_gasRange {op : Op} {create2 : Bool} (hk : createKind op = some create2)
    (hb : Op.ofByte gasFork op.toByte = some op) : GasRange gasFork op 32000 none := by
  have ha := addressOperand_create hk
  refine gasRange_of_sound (f := fun evm => (createExpr .fusaka create2).eval (envOf noAddr evm 0))
    (fun evm c hc => ?_) (fun evm c hc => ?_) ?_ ?_
  · have := charges_eq_of_linear (createExpr_means (since_of_ofByte hb) hk) (fun evm u => by
      rw [ha]; exact createExpr_linear create2 evm u) hc
    rw [ha] at this; exact this
  · obtain ⟨_, _, hmod, _⟩ := hc
    exact createExpr_ge create2 hmod
  · have hp : createPrice create2 0 0 = 32000 := by
      cases create2 <;> simp only [createPrice, zero_cost'] <;> decide
    refine ⟨_, create_charges hk hb 0 0 32000 (by decide) (by rw [hp]; decide), ?_⟩
    show (createExpr .fusaka create2).eval (envOf noAddr (deepFrame op.toByte (createStack create2 0 0) 32000) 0) = _
    rw [createExpr_deep, hp]; rfl
  · have hp : 2 ^ 64 ≤ createPrice create2 farOffset 1 := by
      have := far_cost'
      unfold createPrice
      split <;> omega
    refine ⟨_, create_charges hk hb farOffset 1 (createPrice create2 farOffset 1).toNat
      (by decide) (by omega), ?_⟩
    show _ ≤ (createExpr .fusaka create2).eval (envOf noAddr (deepFrame op.toByte (createStack create2 farOffset 1) _) 0)
    rw [createExpr_deep]; exact_mod_cast hp

end CallsRange

/-- Each range of `callRange` is the least and greatest gas that EthLib's interpreter takes at
`gasFork`. -/
theorem callRange_gasRange {op : Op} {lo : Nat} {hi : Option Nat}
    (h : callRange op = some (lo, hi)) : GasRange gasFork op lo hi := by
  cases op <;> simp only [callRange, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  all_goals first
    | exact CallsRange.call_gasRange rfl (by decide)
    | exact CallsRange.create_gasRange rfl (by decide)
