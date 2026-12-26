module

public import EvmComputer.Gas.Costs.AmsterdamHalts

/-!
# Error conditions of calls and creations at Glamsterdam

A call or a creation that can pay always goes on, and one that runs no child only pushes 0. CALL pays
the state gas of a new account even when it then runs no callee, and gets it back. A creation checks
its balance, nonce and depth first, and pays state gas only when they let it run.
-/

@[expose] public section

namespace EvmComputer.Gas.Amsterdam

open EthLib.Base (Fork U256 Address toAddressMasked bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open StateCosts (ok_bind bind_error)
open Calls (opd addressT callAddr noAddr callRanges callKind createKind kindOf stipendOf delegateCost
  popCallOperands_ok popCallOperands_frame accessDelegation_ok callCond callCond_eval)

/-! ## Results that keep the reads of the frame -/

theorem halts_next {evm : Frame} {e : EvmError} (h : e.aborts = false) (hr : e ≠ .revert) :
    Halts (keepReads evm .next (.error e)) := by
  refine .inr ⟨exceptionalHalt evm e, e, ?_, rfl, hr⟩
  simp only [keepReads, h, Bool.false_eq_true, ↓reduceIte]

theorem goes_next {evm : Frame} {r : Result} (h : Goes r) : Goes (keepReads evm .next r) := by
  cases r with
  | ok a => exact h
  | error e =>
    rcases h with ⟨e', h, ha⟩ | ⟨_, h, -⟩
    · cases h; exact .inl ⟨e, by simp only [keepReads, ha, ↓reduceIte], ha⟩
    · cases h

theorem halts_next_next {evm evm' : Frame} {e : EvmError} (h : e.aborts = false) (hr : e ≠ .revert) :
    Halts (keepReads evm .next (keepReads evm' .next (.error e))) := by
  refine .inr ⟨exceptionalHalt evm' e, e, ?_, rfl, hr⟩
  simp only [keepReads, h, Bool.false_eq_true, ↓reduceIte]

theorem goes_charge {evm : Frame} {n : Nat} {k : Frame → Result}
    (h : n ≤ evm.gas.reservoir + evm.gas.gasLeft) (hk : ∀ gas, Goes (k { evm with gas })) :
    Goes (chargeStateGas evm n >>= k) := by
  obtain ⟨gas, hg⟩ := chargeStateGas_fits h
  rw [hg]; exact hk gas

theorem goes_write {α : Type} {x : Except EthLib.Execution.State.StateError α} {k : α → Result}
    (h : ∀ a, Goes (k a)) : Goes (x.mapError EvmError.state >>= k) := by
  cases x with
  | error e => exact .inl ⟨_, rfl, rfl⟩
  | ok a => exact h a

/-! ## Calls -/

/-- What an access to a delegate gives, in a frame that can pay `known`. -/
theorem accessDelegation_cases {evm : Frame} {a : Address} {known : Nat} :
    (∃ e, accessDelegation evm a known = .error e ∧ e.aborts = true) ∨
    (evm.gas.gasLeft < known + delegateCost evm (codeAt evm a) ∧
      accessDelegation evm a known = .error .outOfGas) ∨
    ∃ callee after, accessDelegation evm a known = .ok (callee, after) := by
  unfold accessDelegation bindDelegation
  cases hc : evm.state.getAccountCode a with
  | error e => exact .inl ⟨_, rfl, rfl⟩
  | ok code =>
    have hcode : codeAt evm a = code := by simp [codeAt, hc]
    have hp : Fork.pectra ≤ .glamsterdam := by decide
    simp only [Except.mapError, ok_bind, ge_iff_le, hp, ↓reduceIte, hcode, delegateCost]
    cases hd : delegatedAddress code with
    | none => exact .inr (.inr ⟨_, _, rfl⟩)
    | some d =>
      simp only [accessAddress_eq]
      by_cases hk : evm.gas.gasLeft < known + accountAccessCost .glamsterdam (coldAccount evm d)
      · rw [checkGas_short (by exact hk)]
        exact .inr (.inl ⟨hk, rfl⟩)
      · rw [checkGas_fits (by exact Nat.not_lt.mp hk)]
        simp only [ok_bind]
        cases (recordAccountRead { evm with substate := accessedAccount evm d } d).state.getAccountCode d with
        | error e => exact .inl ⟨_, rfl, rfl⟩
        | ok c => exact .inr (.inr ⟨_, _, rfl⟩)

/-- A call fails to pay exactly when the gas left is short of its extra price and memory, or what is
left after that and the reservoir are short of the state gas. The grant never fails, since EIP-150
caps it. -/
theorem payCall_cases {kind : CallKind} {call : CallOperands} {mem extra new : Nat} {evm : Frame}
    (hn : kind ≠ .call → new = 0) :
    let short := evm.gas.gasLeft < extra + mem ∨
      evm.gas.reservoir + (evm.gas.gasLeft - (extra + mem)) < new
    (short → payCall kind call mem extra new evm = .error .outOfGas) ∧
      (¬short → ∃ sub gas, payCall kind call mem extra new evm = .ok (sub, { evm with gas })) := by
  have ht : Fork.tangerineWhistle ≤ .glamsterdam := by decide
  have hg : Fork.glamsterdam ≤ .glamsterdam := by decide
  dsimp only
  rw [payCall_eq]
  by_cases hk : kind = .call
  · simp only [ge_iff_le, hg, hk, and_self, ↓reduceIte]
    refine ⟨fun h => pay_short h, fun h => ?_⟩
    obtain ⟨gas, hpay⟩ := pay_fits h
    rw [hpay]
    rw [chargeGas_fits (by
      simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas, ge_iff_le, ht, true_and,
        GasMeter.gasLeft, Nat.add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      omega)]
    exact ⟨_, _, rfl⟩
  · simp only [hk, and_false, ↓reduceIte, hn hk, Nat.not_lt_zero, or_false]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [chargeGas_short (by simp only [messageCallGas, messageCallGasUsing]; omega)]; rfl
    · rw [chargeGas_fits (by
        have h' : extra + mem ≤ evm.gas.gasLeft := Nat.not_lt.mp h
        simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas, ge_iff_le, ht, true_and,
          GasMeter.gasLeft, h', ↓reduceIte]
        omega)]
      exact ⟨_, _, rfl⟩

/-- The price of a call in EthLib's terms, whether or not the state can give the code. -/
theorem callPrice_eval {kind : CallKind} {evm : Frame} {call : CallOperands} {s : Stack} {w : U256}
    {growth : Int}
    (hstack : evm.stack.val = call.gas :: w :: ((if kind.sendsValue then [call.value] else []) ++
        call.inputStart :: call.inputSize :: call.outputStart :: call.outputSize :: s.val))
    (haddr : call.address = toAddressMasked w) (hval : kind.sendsValue = false → call.value = 0)
    (hmem : (Expr.mem (callRanges kind)).eval (envOf callAddr evm 0) = growth) {callee : Callee}
    (hcallee : callee.accessCost = delegateCost
      { evm with substate := accessedAccount evm call.address } (codeAt evm call.address))
    (st : EthLib.Execution.State.TransactionState) :
    (callPrice kind).eval (envOf callAddr evm 0) =
      callExtraGas .glamsterdam kind st call
        (decide (call.address ∉ evm.substate.accessedAddresses)) callee + growth := by
  have h := callExecution_eval (reads (used := 0) hstack haddr) hval hmem rfl hcallee st
  have used : (Expr.term .used).eval (envOf callAddr evm 0) = 0 := rfl
  unfold callExecution at h
  cases hk : kind.sendsValue
  · have stip : stipendOf call.value = 0 := by simp [stipendOf, hval hk]
    simp only [hk, Bool.false_eq_true, ↓reduceIte, Calls.eval_add, used] at h
    rw [stip] at h; push_cast at h; omega
  · simp only [hk, ↓reduceIte, Calls.eval_sub, Calls.eval_add, used] at h
    rw [Calls.stip_eval (v := call.value) (by rw [hstack, hk]; rfl)] at h
    push_cast at h; omega

theorem callStep_halts {kind : CallKind} {evm : Frame} (aligned : evm.memory.size % 32 = 0)
    (herr : evm.error = none) (hlen : (if kind.sendsValue then 7 else 6) ≤ evm.stack.val.length)
    (hroom : evm.stack.val.length - (if kind.sendsValue then 7 else 6) + 1 ≤ 1024)
    (hab : ∀ e, callStep kind evm = .error e → e.aborts = false) :
    let short := (evm.gas.gasLeft : Int) < (callNeed kind).eval (envOf callAddr evm 0) ∨
      (callCond kind).eval (envOf callAddr evm 0) ≠ 0
    (short → Halts (callStep kind evm)) ∧ (¬short → Goes (callStep kind evm)) := by
  have hg : Fork.glamsterdam ≥ .glamsterdam := Nat.le_refl _
  obtain ⟨call, popped, hpop⟩ := popCallOperands_ok hlen
  obtain ⟨s, w, rfl, haddr, hval, hstack⟩ := popCallOperands_frame hpop
  have hslen : s.val.length < 1024 := by
    have := congrArg List.length hstack
    cases hk : kind.sendsValue <;> simp [hk] at this hroom <;> omega
  have hv2 : kind = .call → evm.stack.val.getD 2 0 = call.value := by
    intro hk; subst hk; rw [hstack]; rfl
  have hF : List.Forall₂ (fun r r' => r.1.eval (envOf callAddr evm 0) = r'.1.toNat ∧
      r.2.eval (envOf callAddr evm 0) = r'.2.toNat) (callRanges kind)
      [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)] := by
    cases kind <;>
      simp [callRanges, CallKind.sendsValue, Expr.eval, envOf, Term.value, callAddr, hstack]
  have hmem := mem_eval (envOf callAddr evm 0) hF aligned
  generalize hgrow : extendMemory evm.memory.size
    [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)] = growth
  have hgrow' : extendMemory (envOf callAddr evm 0 .msize)
    [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)] = growth := hgrow
  rw [hgrow'] at hmem
  -- The gas that the call needs, in EthLib's terms.
  let cold := decide (call.address ∉ evm.substate.accessedAddresses)
  let access := delegateCost { evm with substate := accessedAccount evm call.address }
    (codeAt evm call.address)
  let known := callBaseCost .glamsterdam cold + callValueCost .glamsterdam call.value + growth.cost
  let F := known + access
  let S := callNewAccountStateGas .glamsterdam kind evm.state call
  have extra : ∀ (callee : Callee) st, callee.accessCost = access →
      callExtraGas .glamsterdam kind st call cold callee + growth.cost = F := by
    intro callee st h
    have none : callNewAccountExecutionGas .glamsterdam kind st call = 0 := by
      unfold callNewAccountExecutionGas callNewAccountCost
      split <;> rfl
    simp only [callExtraGas, none, h, F, known]; omega
  have hneed : (evm.gas.gasLeft : Int) < (callNeed kind).eval (envOf callAddr evm 0) ↔
      evm.gas.gasLeft < F ∨ evm.gas.reservoir + (evm.gas.gasLeft - F) < S := by
    have price : (callPrice kind).eval (envOf callAddr evm 0) = F := by
      have h := callPrice_eval (callee := ⟨call.address, .empty, false, access⟩) hstack haddr hval hmem
        rfl evm.state
      rw [h]; exact_mod_cast extra _ _ rfl
    unfold callNeed
    by_cases hk : kind = .call
    · have account : (callAccount kind).eval (envOf callAddr evm 0) = S := by
        have h := callState_eval (reads (used := 0) hstack haddr) (st := evm.state) rfl 0 true
        simpa [callState, StateGas.eval] using h
      rw [ite_eq_left hk]
      exact withState_short rfl price account
    · have zero : S = 0 := ite_eq_right fun h => hk h.2.1
      rw [ite_eq_right hk, price, zero]; omega
  rw [hneed, callCond_eval hv2]
  rw [callStep_eq, hpop] at hab ⊢
  simp only [ok_bind, ge_iff_le] at hab ⊢
  by_cases hst : kind = .call ∧ evm.message.isStatic = true ∧ call.value ≠ 0
  · rw [ite_eq_left (by exact ⟨hg, hst⟩)]
    exact ⟨fun _ => .inl ⟨_, rfl, rfl⟩, fun h => absurd (.inr hst) h⟩
  rw [ite_eq_right (fun h => hst h.2)] at hab ⊢
  simp only [hst, or_false, coldAccount_eq, hgrow] at hab ⊢
  by_cases hk : evm.gas.gasLeft < known
  · rw [checkGas_short (by exact hk)]
    exact ⟨fun _ => .inl ⟨_, rfl, rfl⟩, fun h => absurd (.inl (by omega)) h⟩
  rw [checkGas_fits (by exact Nat.not_lt.mp hk)] at hab ⊢
  simp only [ok_bind] at hab ⊢
  generalize hfr : recordAccountRead _ call.address = fr at hab ⊢
  have fgas : fr.gas = evm.gas := by rw [← hfr]; rfl
  have fstack : fr.stack = s := by rw [← hfr]; rfl
  have fmessage : fr.message = evm.message := by rw [← hfr]; rfl
  have ferror : fr.error = evm.error := by rw [← hfr]; rfl
  have falive : fr.state.isAccountAlive = evm.state.isAccountAlive := by rw [← hfr]; rfl
  have faccess : delegateCost fr (codeAt fr call.address) = access := by rw [← hfr]; rfl
  rcases accessDelegation_cases (evm := fr) (a := call.address) (known := known) with
    ⟨e, he, ha⟩ | ⟨hlt, he⟩ | ⟨callee, after, he⟩
  · exfalso
    have := hab e (by
      show (keepReads fr StepResult.next (accessDelegation fr call.address known >>= _) : Result) = _
      rw [he]
      simp only [bind, Except.bind, keepReads, ha, ↓reduceIte])
    rw [ha] at this; cases this
  · rw [fgas, faccess] at hlt
    rw [show accessDelegation fr call.address _ = _ from he]
    exact ⟨fun _ => halts_next rfl (by decide), fun h => absurd (.inl hlt) h⟩
  rw [show accessDelegation fr call.address _ = _ from he]
  simp only [ok_bind]
  obtain ⟨again, ⟨aalive, -⟩, code, hcode, hcallee⟩ := accessDelegation_ok he
  have hcallee : callee.accessCost = access := by
    rw [hcallee, ← faccess]; simp [codeAt, hcode]
  have same : after.stack = fr.stack ∧ after.message = fr.message ∧ after.error = fr.error := by
    rcases accessDelegation_steps he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rw [accessAddress_eq]; exact ⟨rfl, rfl, rfl⟩
  have hnew : callNewAccountStateGas .glamsterdam kind after.state call = S := by
    simp only [callNewAccountStateGas, aalive, falive, S]
  have hn : kind ≠ .call → callNewAccountStateGas .glamsterdam kind after.state call = 0 :=
    fun hk => ite_eq_right fun h => hk h.2.1
  have pay := payCall_cases (call := call) (mem := growth.cost)
    (extra := callExtraGas .glamsterdam kind after.state call cold callee) (evm := after) hn
  dsimp only at pay
  rw [extra callee after.state hcallee, again, fgas, hnew] at pay
  rw [hnew]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · erw [pay.1 h]
    exact halts_next_next rfl (by decide)
  · obtain ⟨sub, gas, hp⟩ := pay.2 h
    refine goes_next (goes_next ?_)
    erw [hp]
    simp only [ok_bind]
    cases hfin : finishCall kind call callee sub S growth.expandBy { after with gas } with
    | error e =>
      have := Calls.finishCall_static (by dsimp only; rw [same.1, fstack]; exact hslen) hfin
      dsimp only at this
      rw [same.2.1, fmessage] at this
      exact absurd this hst
    | ok r =>
      refine .inr ⟨r, rfl, fun next h => ?_⟩
      rw [(Calls.finishCall_goes hfin).2 next h]
      exact same.2.2.trans (ferror.trans herr)

/-! ## Creations -/

/-- The creation runs no child, for its balance, nonce or depth. It then pays no state gas. -/
def Blocked (evm : Frame) (value : U256) : Prop :=
  (evm.state.getAccount evm.message.currentTarget).balance < value ∨
    (evm.state.getAccount evm.message.currentTarget).nonce = EthLib.Execution.State.MAX_NONCE ∨
    evm.message.depth + 1 > STACK_DEPTH_LIMIT

theorem createAccount_eval {create2 : Bool} {evm : Frame} {value start size : U256} {s : List U256}
    (hop : nextOp evm = some (if create2 then .create2 else .create))
    (hstack : evm.stack.val = value :: start :: size :: s) :
    ∃ S : Nat, createAccount.eval (envOf noAddr evm 0) = S ∧ (Blocked evm value → S = 0) ∧
      (¬Blocked evm value → ∀ S', CreatedGas create2 evm start size S' → (S : Int) = S') := by
  let runs : Expr := .and (.and (.le (opd 0) (.term (.app .balance .this)))
    (.lt (.term (.app .nonce .this)) (.num 18446744073709551615))) (.lt (.term .depth) (.num 1024))
  have hruns : runs.eval (envOf noAddr evm 0) ≠ 0 ↔ ¬Blocked evm value := by
    have h0 : envOf noAddr evm 0 (.operand 0) = value.toNat := by
      simp [envOf, Term.value, noAddr, hstack]
    have hb : envOf noAddr evm 0 (.app .balance .this) =
        (evm.state.getAccount evm.message.currentTarget).balance.toNat := by
      simp only [envOf, Term.value, Fn.value, StateCosts.addressOf_this]
    have hn : envOf noAddr evm 0 (.app .nonce .this) =
        (evm.state.getAccount evm.message.currentTarget).nonce.toNat := by
      simp only [envOf, Term.value, Fn.value, StateCosts.addressOf_this]
    have hd : envOf noAddr evm 0 .depth = evm.message.depth := rfl
    have lt := (evm.state.getAccount evm.message.currentTarget).nonce.toNat_lt
    have max : (evm.state.getAccount evm.message.currentTarget).nonce =
        EthLib.Execution.State.MAX_NONCE ↔
        (evm.state.getAccount evm.message.currentTarget).nonce.toNat = 18446744073709551615 := by
      rw [← UInt64.toNat_inj]; rfl
    have ofBool_ne : ∀ (p : Prop) [Decidable p], ofBool (decide p) ≠ 0 ↔ p := by
      intro p _; by_cases h : p <;> simp [h, ofBool]
    unfold Blocked
    rw [max, BitVec.lt_def]
    simp only [runs, Expr.eval, h0, hb, hn, hd, ofBool_ne, STACK_DEPTH_LIMIT]
    omega
  have account : ∀ c : Expr, (Expr.ite (.num 183600) (.and runs c)).eval (envOf noAddr evm 0) =
      if runs.eval (envOf noAddr evm 0) ≠ 0 then
        (Expr.ite (.num 183600) c).eval (envOf noAddr evm 0) else 0 := by
    intro c
    have h : ∀ e : Expr, (Expr.ite (.num 183600) e).eval (envOf noAddr evm 0) =
      if e.eval (envOf noAddr evm 0) ≠ 0 then ((183600 : Nat) : Int) else 0 := fun _ => rfl
    have ha : (Expr.and runs c).eval (envOf noAddr evm 0) = ofBool (decide
      (runs.eval (envOf noAddr evm 0) ≠ 0 ∧ c.eval (envOf noAddr evm 0) ≠ 0)) := rfl
    rw [h, h, ha]
    by_cases h1 : runs.eval (envOf noAddr evm 0) = 0 <;>
      by_cases h2 : c.eval (envOf noAddr evm 0) = 0 <;> simp [h1, h2, ofBool]
  have eq : createAccount.eval (envOf noAddr evm 0) = _ := account (.term (.app .dead .created))
  by_cases hb : Blocked evm value
  · refine ⟨0, ?_, fun _ => rfl, fun h => absurd hb h⟩
    rw [eq, ite_eq_right (fun h => hruns.mp h hb)]; rfl
  · rw [ite_eq_left (hruns.mpr hb)] at eq
    have nat : ∃ S : Nat, (Expr.ite (.num 183600) (.term (.app .dead .created))).eval
        (envOf noAddr evm 0) = S := by
      by_cases h : (Expr.term (.app .dead .created)).eval (envOf noAddr evm 0) = 0
      · exact ⟨0, by simp only [Expr.eval.eq_def _ (.ite _ _), h]; rfl⟩
      · exact ⟨183600, by simp only [Expr.eval.eq_def _ (.ite _ _), ne_eq, h]; rfl⟩
    obtain ⟨S, hS⟩ := nat
    refine ⟨S, eq.trans hS, fun h => absurd h hb, fun _ S' h => ?_⟩
    have := createState_eval hop hstack h 0 true
    simp only [createState, StateGas.eval, ↓reduceIte, Int.add_zero] at this
    rw [← hS, this]

theorem chargeGasAndMemory_short {evm : Frame} {c : Nat} {r : List (U256 × U256)}
    (h : evm.gas.gasLeft < c + (extendMemory evm.memory.size r).cost) :
    chargeGasAndMemory evm c r = .error .outOfGas := by
  unfold chargeGasAndMemory
  dsimp only
  rw [chargeGas_short h]; rfl

theorem chargeGasAndMemory_fits {evm : Frame} {c : Nat} {r : List (U256 × U256)}
    (h : c + (extendMemory evm.memory.size r).cost ≤ evm.gas.gasLeft) :
    chargeGasAndMemory evm c r = .ok { evm with
      gas := { evm.gas with
        gasLeft := evm.gas.gasLeft - (c + (extendMemory evm.memory.size r).cost) }
      memory := memoryExtend evm.memory (extendMemory evm.memory.size r).expandBy } := by
  unfold chargeGasAndMemory
  dsimp only
  rw [chargeGas_fits h]; rfl

theorem popScheme_of_pos {create2 : Bool} {evm : Frame} {value start size : U256} {s3 : Stack}
    (hstack : evm.stack.val = value :: start :: size :: s3.val)
    (hlen : (if create2 then 4 else 3) ≤ evm.stack.val.length) :
    ∃ s4 : Stack, (kindOf create2).popScheme { evm with stack := s3 } =
        .ok (if create2 then .create2 (evm.stack.val.getD 3 0) else .create,
          { evm with stack := s4 }) ∧
      s4.val.length + (if create2 then 4 else 3) = evm.stack.val.length := by
  have := congrArg List.length hstack
  cases create2
  · exact ⟨s3, rfl, by simp at this ⊢; omega⟩
  · obtain ⟨x, s4, hs, h⟩ := StateCosts.popWord_of_pos (evm := { evm with stack := s3 })
      (by simp at this hlen ⊢; omega)
    dsimp only at hs h
    refine ⟨s4, ?_, by rw [hs] at this; simp at this ⊢; omega⟩
    simp only [CreateKind.popScheme, h, ok_bind, ↓reduceIte, hstack, hs]
    rfl

theorem createStep_halts {create2 : Bool} {evm : Frame}
    (hop : nextOp evm = some (if create2 then .create2 else .create))
    (aligned : evm.memory.size % 32 = 0) (herr : evm.error = none)
    (hlen : (if create2 then 4 else 3) ≤ evm.stack.val.length)
    (hroom : evm.stack.val.length - (if create2 then 4 else 3) + 1 ≤ 1024)
    (hab : ∀ e, createStep (kindOf create2) evm = .error e → e.aborts = false) :
    let short := (evm.gas.gasLeft : Int) < (createNeed create2).eval (envOf noAddr evm 0) ∨
      createCond.eval (envOf noAddr evm 0) ≠ 0
    (short → Halts (createStep (kindOf create2) evm)) ∧
      (¬short → Goes (createStep (kindOf create2) evm)) := by
  have hg : Fork.glamsterdam ≥ .glamsterdam := Nat.le_refl _
  have hlen3 : 3 ≤ evm.stack.val.length := by split at hlen <;> omega
  obtain ⟨value, s1, hs1, h1⟩ := StateCosts.popWord_of_pos (evm := evm) (by omega)
  obtain ⟨start, s2, hs2, h2⟩ := StateCosts.popWord_of_pos (evm := { evm with stack := s1 })
    (by simp only [hs1, List.length_cons] at hlen3 ⊢; omega)
  dsimp only at hs2 h2
  obtain ⟨size, s3, hs3, h3⟩ := StateCosts.popWord_of_pos (evm := { evm with stack := s2 })
    (by simp only [hs1, hs2, List.length_cons] at hlen3 ⊢; omega)
  dsimp only at hs3 h3
  have hstack : evm.stack.val = value :: start :: size :: s3.val := by rw [hs1, hs2, hs3]
  obtain ⟨s4, h4, l4⟩ := popScheme_of_pos hstack hlen
  have room : s4.val.length < 1024 := by omega
  obtain ⟨S, hS, hblocked, hcreated⟩ := createAccount_eval hop hstack
  have price : (createPrice create2).eval (envOf noAddr evm 0) =
      createCost create2 evm.memory.size start size := by
    have h := createExecution_eval (create2 := create2) hstack aligned 0
    have used : (Expr.term .used).eval (envOf noAddr evm 0) = 0 := rfl
    simpa [createExecution, Calls.eval_add, used] using h
  have hcond : createCond.eval (envOf noAddr evm 0) ≠ 0 ↔
      131072 < size.toNat ∨ evm.message.isStatic = true := by
    have h2 : envOf noAddr evm 0 (.operand 2) = size.toNat := by
      simp [envOf, Term.value, noAddr, hstack]
    have hst : envOf noAddr evm 0 .static = bit evm.message.isStatic := rfl
    by_cases h : 131072 < size.toNat <;> cases h' : evm.message.isStatic <;>
      simp [createCond, Expr.eval, h2, hst, bit, ofBool, h, h'] <;> omega
  dsimp only
  rw [hcond, createNeed, withState_short rfl price hS]
  have cost : createBaseCost .glamsterdam + (kindOf create2).hashCost size.toNat +
      (if Fork.glamsterdam ≥ .shapella then initCodeCost size.toNat else 0) +
      (extendMemory evm.memory.size [(start, size)]).cost =
        createCost create2 evm.memory.size start size := by
    have hb : Fork.glamsterdam ≥ .shapella := by decide
    rw [ite_eq_left hb, Calls.hashCost_eq]; rfl
  generalize createCost create2 evm.memory.size start size = F at cost ⊢
  unfold createStep createStepUsing at hab ⊢
  cases hst : evm.message.isStatic
  case true =>
    simp only [hg, true_and, ↓reduceIte]
    exact ⟨fun _ => .inl ⟨_, rfl, rfl⟩, fun h => absurd (.inr (.inr trivial)) h⟩
  simp only [hst, Bool.false_eq_true, and_false, ↓reduceIte, h1, h2, h3, h4, ok_bind, or_false]
    at hab ⊢
  by_cases hF : evm.gas.gasLeft < F
  · rw [chargeGasAndMemory_short (by dsimp only; rw [cost]; exact hF)]
    exact ⟨fun _ => .inl ⟨_, rfl, rfl⟩, fun h => absurd (.inl (.inl hF)) h⟩
  rw [chargeGasAndMemory_fits (by dsimp only; rw [cost]; exact Nat.not_lt.mp hF)] at hab ⊢
  simp only [ok_bind, cost, genericCreateUsing, Calls.initCode_size aligned, maxInitCodeSize, hg,
    ↓reduceIte, Option.any_some, decide_eq_true_eq, hst, Bool.false_eq_true] at hab ⊢
  by_cases hsize : 131072 < size.toNat
  · rw [ite_eq_left hsize]
    exact ⟨fun _ => .inl ⟨_, rfl, rfl⟩, fun h => absurd (.inr hsize) h⟩
  rw [ite_eq_right hsize] at hab ⊢
  simp only [hsize, or_false, hF, false_or]
  unfold launchCreateUsing at hab ⊢
  dsimp only at hab ⊢
  by_cases hb : Blocked evm value
  · rw [ite_eq_left (by exact hb)]
    have : S = 0 := hblocked hb
    refine ⟨fun h => by omega, fun _ => ?_⟩
    obtain ⟨a, ha, he⟩ := Calls.skipCall_ok (g := 0) (r := 0) (evm := recordAccountRead { evm with
      stack := s4
      gas := { evm.gas with gasLeft := evm.gas.gasLeft - F }
      memory := memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy
      returnData := .empty } evm.message.currentTarget) (by exact room)
    erw [ha]
    exact .inr ⟨_, rfl, fun after h => by cases h; exact he.trans herr⟩
  rw [ite_eq_right (by exact hb)] at hab ⊢
  generalize hadr : CreateScheme.address _ _ _ _ = adr at hab ⊢
  cases adr with
  | error e =>
    exfalso
    have := hab e rfl
    cases create2 with
    | true => cases hadr
    | false =>
      revert hadr
      simp only [Bool.false_eq_true, ↓reduceIte, CreateScheme.address]
      cases createAddress _ _ with
      | error _ => simp only [Except.mapError, Except.error.injEq]; intro h; subst h; cases this
      | ok _ => simp only [Except.mapError, reduceCtorEq]; intro h; cases h
  | ok address =>
    have hnew : createNewAccountStateGas .glamsterdam evm.state address = S := by
      have := hcreated hb _ ⟨_, address, rfl, hadr, rfl⟩
      exact_mod_cast this.symm
    simp only [ok_bind]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [chargeStateGas_short (by
        show _ < createNewAccountStateGas .glamsterdam evm.state address
        rw [hnew]; exact h)]
      exact halts_next rfl (by decide)
    · refine goes_next (goes_charge (by
        show createNewAccountStateGas .glamsterdam evm.state address ≤ _
        rw [hnew]; exact Nat.not_lt.mp h) fun gas => ?_)
      rw [chargeGas_fits (by
        simp only [createMessageGas, maxMessageCallGas, GasMeter.gasLeft]; split <;> omega)]
      simp only [ok_bind]
      refine goes_write fun st => ?_
      split
      · exact .inr ⟨_, rfl, fun _ h => by cases h⟩
      · rw [StateCosts.pushWord_ok (by exact room)]
        exact .inr ⟨_, rfl, fun _ h => by cases h; exact herr⟩

/-! ## The opcodes -/

theorem call_halts {op : Op} {kind : CallKind} (hk : callKind op = some kind) :
    HaltsIff .glamsterdam op (callNeed kind) (callCond kind) StateGasMeter := by
  refine haltsIff_of_step fun evm hpc hop aligned herr hfits hab => ?_
  rw [(Calls.step_call (since_le op) hpc hop hk).1] at hab ⊢
  rw [Calls.addressOperand_call hk]
  obtain ⟨takes, leaves, hsw, ht, hl⟩ := hfits
  have : takes = (if kind.sendsValue then 7 else 6) ∧ leaves = 1 := by
    cases op <;> simp only [callKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
      simp [Op.stackWords] at hsw <;> simp [CallKind.sendsValue, hsw]
  obtain ⟨rfl, rfl⟩ := this
  exact callStep_halts aligned herr ht hl hab

theorem create_halts {op : Op} {create2 : Bool} (hk : createKind op = some create2) :
    HaltsIff .glamsterdam op (createNeed create2) createCond StateGasMeter := by
  refine haltsIff_of_step fun evm hpc hop aligned herr hfits hab => ?_
  have next : nextOp evm = some (if create2 then .create2 else .create) := by
    unfold nextOp
    rw [dite_eq_left hpc, hop]
    cases op <;> simp only [createKind, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;> rfl
  rw [(Calls.step_create (since_le op) hpc hop hk).1] at hab ⊢
  rw [Calls.addressOperand_create hk]
  obtain ⟨takes, leaves, hsw, ht, hl⟩ := hfits
  have : takes = (if create2 then 4 else 3) ∧ leaves = 1 := by
    cases op <;> simp only [createKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
      simp [Op.stackWords] at hsw <;> simp [hsw]
  obtain ⟨rfl, rfl⟩ := this
  exact createStep_halts next aligned herr ht hl hab

end EvmComputer.Gas.Amsterdam
