module

public import EvmComputer.Immediates.Meaning
public import EvmComputer.Gas.Costs.Refund
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Execution.Proofs.Evm.Instructions.StackN
public import EthLib.Execution.Proofs.Evm.Machine.Memory

/-!
# Immediates

The proof that `immediates` names what each opcode reads from the code after its byte, in the sense of
`DescribesImmediates`, that `immediateLimits` limits them, in the sense of `LimitsImmediates`, and that
`immediateStack` draws what they do to the stack, in the sense of `DescribesStack`.
-/

public section

namespace EvmComputer

open EthLib.Base (Fork Address Bytes32 U256 bind_ok_iff)
open EthLib.Base.ByteOrder (ofBE toBE)
open EthLib.Execution.Evm
open Gas.Refunds (Gives)

/-! ## Decoding -/

/-- EthLib decodes the byte of DUPN and SWAPN as the formula of EIP-8024 does. -/
private theorem decodeSingle_formula (x : UInt8) :
    (if 90 < x.toNat ∧ x.toNat < 128 then none else some [(x.toNat + 145) % 256]) =
      (decodeSingle x).map fun n => [n] := by
  unfold decodeSingle; split <;> rfl

private theorem decode_dupn (x : UInt8) :
    decodeImmediates .dupn [x] = (decodeSingle x).map fun n => [n] := decodeSingle_formula x

private theorem decode_swapn (x : UInt8) :
    decodeImmediates .swapn [x] = (decodeSingle x).map fun n => [n] := decodeSingle_formula x

/-- EthLib decodes the byte of EXCHANGE as the formula of EIP-8024 does. -/
private theorem decode_exchange (x : UInt8) :
    decodeImmediates .exchange [x] = (decodePair x).map fun (n, m) => [n, m] := by
  simp only [decodeImmediates, decodePair]
  split
  · rfl
  · split <;> rfl

theorem immediates_length {op : Op} {bytes : List UInt8} {values : List Nat}
    (hlen : bytes.length = immediateSize op) (h : decodeImmediates op bytes = some values) :
    values.length = (immediates op).length := by
  cases op
  case push n =>
    simp only [decodeImmediates] at h
    simp only [immediates]
    split at h <;> cases h <;> simp [*]
  case dupn | swapn =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp ((decodeSingle_formula x).symm.trans h)
    rfl
  case exchange =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp ((decode_exchange x).symm.trans h)
    rfl
  all_goals cases h; rfl

private theorem limits_push (n : Fin 33) :
    LimitsImmediates (immediates (.push n)) (.push n) none := by
  by_cases h0 : n = 0
  · subst h0
    refine ⟨fun _ _ h => (nomatch h), fun values => ⟨?_, ?_⟩⟩
    · rintro ⟨_, -, h⟩; cases h; exact ⟨rfl, fun _ h => (nomatch h)⟩
    · rintro ⟨h, -⟩; cases List.length_eq_zero_iff.mp h; exact ⟨[], rfl, rfl⟩
  · simp only [LimitsImmediates, decodeImmediates, immediates, immediateSize, h0, ↓reduceIte,
      Option.some.injEq]
    refine ⟨fun _ _ h => (nomatch h), fun values => ⟨?_, ?_⟩⟩
    · rintro ⟨bytes, hlen, rfl⟩
      refine ⟨rfl, fun _ h => ?_⟩
      cases List.mem_singleton.mp h
      exact hlen ▸ EthLib.Base.ByteOrder.ofBE_lt bytes
    · rintro ⟨h, lt⟩
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h
      exact ⟨(toBE n.val v).toList, by simp,
        by rw [EthLib.Base.ByteOrder.ofBE_toBE_of_lt (lt v (List.mem_singleton_self v))]⟩

private theorem limits_single {op : Op} (size : immediateSize op = 1) (names : immediates op = ["n"])
    (decode : ∀ x, decodeImmediates op [x] = (decodeSingle x).map fun n => [n]) :
    LimitsImmediates (immediates op) op (immediateLimits .dupn) := by
  rw [names]
  refine ⟨size, by simp [Gas.Expr.WellFormed, Gas.Term.WellFormed], fun x => ?_, fun values => ?_⟩
  · rw [decode, Option.map_eq_none_iff, decodeSingle_eq_none_iff]
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
    omega
  · simp only [decode, Gas.Expr.eval, Gas.ofBool, immediateEnv]
    constructor
    · rintro ⟨x, h⟩
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, h1, h2⟩ := encodeSingle_of_decodeSingle hn
      refine ⟨rfl, ?_⟩
      simp
      omega
    · rintro ⟨h, limit⟩
      obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp h
      simp at limit
      exact ⟨encodeSingle n, by rw [decodeSingle_encodeSingle (by omega) (by omega)]; rfl⟩

private theorem limits_exchange :
    LimitsImmediates (immediates .exchange) .exchange (immediateLimits .exchange) := by
  refine ⟨rfl, by simp [immediates, Gas.Expr.WellFormed, Gas.Term.WellFormed], fun x => ?_,
    fun values => ?_⟩
  · rw [decode_exchange, Option.map_eq_none_iff, decodePair_eq_none_iff]
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
    omega
  · simp only [decode_exchange, Gas.Expr.eval, Gas.ofBool, immediateEnv]
    constructor
    · rintro ⟨x, h⟩
      obtain ⟨⟨n, m⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, h1, h2, h3⟩ := encodePair_of_decodePair hn
      refine ⟨rfl, ?_⟩
      simp
      omega
    · rintro ⟨h, limit⟩
      obtain ⟨n, m, rfl⟩ : ∃ n m, values = [n, m] :=
        match values, h with | [n, m], _ => ⟨n, m, rfl⟩
      simp at limit
      exact ⟨encodePair n m, by
        rw [decodePair_encodePair (by omega) (by omega) (by omega)]; rfl⟩

/-- The limits of an opcode's immediates say which values its bytes encode, and which bytes encode
none. -/
theorem limits_immediates (op : Op) :
    LimitsImmediates (immediates op) op (immediateLimits op) := by
  cases op
  case push n => exact limits_push n
  case dupn => exact limits_single rfl rfl decode_dupn
  case swapn => exact limits_single rfl rfl decode_swapn
  case exchange => exact limits_exchange
  all_goals
    refine ⟨fun _ _ h => (nomatch h), fun values => ⟨?_, ?_⟩⟩
    · rintro ⟨_, -, h⟩; cases h; exact ⟨rfl, fun _ h => (nomatch h)⟩
    · rintro ⟨h, -⟩; cases List.length_eq_zero_iff.mp h; exact ⟨[], rfl, rfl⟩

/-! ## The program counter

Each part of an instruction keeps the program counter, and `advance` moves it at the end. -/

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {evm : Evm fork Meter} {p : Nat}

/-- A frame has stopped, or its program counter is `p`. -/
private abbrev Lands (p : Nat) (after : Evm fork Meter) : Prop :=
  after.running = true → after.pc = p

omit [GasMeter Meter] in
private theorem popWord_pc (h : evm.pc = p) : Gives (fun r => r.2.pc = p) (popWord evm) := by
  unfold popWord
  exact (Gives.any _).bind fun _ _ => .ok h

omit [GasMeter Meter] in
private theorem pushWord_pc (h : evm.pc = p) (x : U256) :
    Gives (fun e => e.pc = p) (pushWord evm x) := by
  unfold pushWord
  exact (Gives.any _).bind fun _ _ => .ok h

private theorem chargeGas_pc (h : evm.pc = p) (n : Nat) :
    Gives (fun e => e.pc = p) (chargeGas evm n) := by
  unfold chargeGas
  exact (Gives.any _).bind fun _ _ => .ok h

private theorem chargeStateGas_pc (h : evm.pc = p) (n : Nat) :
    Gives (fun e => e.pc = p) (chargeStateGas evm n) := by
  unfold chargeStateGas
  exact (Gives.any _).bind fun _ _ => .ok h

private theorem chargeGasAndMemory_pc (h : evm.pc = p) (n : Nat) (ranges : List (U256 × U256)) :
    Gives (fun e => e.pc = p) (chargeGasAndMemory evm n ranges) :=
  (chargeGas_pc h _).bind fun _ h => .ok h

omit [GasMeter Meter] in
private theorem popTopics_pc (n : Nat) {evm : Evm fork Meter} (h : evm.pc = p) :
    Gives (fun r => r.2.pc = p) (popTopics evm n) := by
  induction n generalizing evm with
  | zero => exact .ok h
  | succ n ih => exact (popWord_pc h).bind fun _ h => (ih h).bind fun _ h => .ok h

omit [GasMeter Meter] in
private theorem accessAddress_pc (evm : Evm fork Meter) (a : Address) :
    (accessAddress evm a).2.pc = evm.pc := by
  unfold accessAddress; split <;> rfl

omit [GasMeter Meter] in
private theorem accessStorageKey_pc (evm : Evm fork Meter) (a : Address) (k : Bytes32) :
    (accessStorageKey evm a k).2.pc = evm.pc := by
  unfold accessStorageKey; split <;> rfl

omit [GasMeter Meter] in
private theorem lands_advance (h : evm.pc = p) (n : Nat) : Lands (p + n) (advance evm n) := fun _ =>
  congrArg (· + n) h

private theorem lands_halt (evm : Evm fork Meter) (e : EvmError) :
    Lands p (exceptionalHalt evm e) := fun h => absurd h Bool.false_ne_true

/-- Closes `e.pc = p` for a frame `e` that a part of an instruction made from one at `p`. -/
local macro "same_pc" : tactic => `(tactic| first
  | assumption
  | exact (accessAddress_pc _ _).trans (by assumption)
  | exact (accessStorageKey_pc _ _ _).trans (by assumption))

/-- Follows an instruction to its end, one part at a time. -/
local macro "follow" : tactic => `(tactic| repeat' first
  | exact Gives.error
  | exact Gives.ok (lands_advance (by same_pc) _)
  | exact Gives.ok fun h => absurd h Bool.false_ne_true
  | refine Gives.keepReads (fun _ => lands_halt _ _) ?_
  | refine Gives.bind (popWord_pc (p := _) (by same_pc)) fun _ _ => ?_
  | refine Gives.bind (pushWord_pc (p := _) (by same_pc) _) fun _ _ => ?_
  | refine Gives.bind (chargeGas_pc (p := _) (by same_pc) _) fun _ _ => ?_
  | refine Gives.bind (chargeStateGas_pc (p := _) (by same_pc) _) fun _ _ => ?_
  | refine Gives.bind (chargeGasAndMemory_pc (p := _) (by same_pc) _ _) fun _ _ => ?_
  | refine Gives.bind (popTopics_pc _ (p := _) (by same_pc)) fun _ _ => ?_
  | refine Gives.bind (Gives.any _) fun _ _ => ?_
  | split
  | dsimp only)

set_option hygiene false in
/-- Splits a table of instructions into one goal for each instruction, unfolded. -/
local macro "each_instruction" table:ident : tactic => `(tactic| (
  cases op <;> simp only [$table:ident, Option.some.injEq, reduceCtorEq] at hf
  all_goals (try split at hf) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hf)
  all_goals subst hf))

private theorem stackOnly_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : stackOnlyStep fork op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction stackOnlyStep
  all_goals first
    | unfold unaryOp
    | unfold binaryOp
    | unfold ternaryOp
    | unfold expStep
    | unfold keccak256Step
    | unfold popStep
    | unfold pushN
    | unfold dupN
    | unfold swapN
    | unfold dupnStep
    | unfold swapnStep
    | unfold exchangeStep
  all_goals follow

private theorem memoryData_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : memoryDataStep op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction memoryDataStep
  all_goals first
    | unfold mloadStep
    | unfold mstoreStep
    | unfold mstore8Step
    | unfold mcopyStep
    | unfold calldataloadStep
    | unfold copyToMemory
    | unfold returndatacopyStep
    | unfold readFrame
  all_goals follow

private theorem returnOp_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : returnOpStep fork op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction returnOpStep
  · unfold returnStep haltWithOutput
    follow
  · unfold revertStep haltWithOutput
    refine Gives.bind (P := fun e => e.running = false) ?_ fun _ stopped => .ok fun running =>
      absurd (stopped.symm.trans running) Bool.false_ne_true
    exact (Gives.any _).bind fun _ _ => (Gives.any _).bind fun _ _ => (Gives.any _).bind fun _ _ =>
      .ok rfl

private theorem environment_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : environmentStep fork op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction environmentStep
  all_goals first
    | unfold readFrame
    | unfold readNumber readFrame
    | unfold blockhashStep
    | unfold blobhashStep
  all_goals follow

private theorem account_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : accountStep fork op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction accountStep
  all_goals first
    | unfold balanceStep
    | unfold readFrame
    | unfold extcodesizeStep
    | unfold extcodecopyStep
    | unfold extcodehashStep
  all_goals follow

private theorem storage_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : storageStep op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction storageStep
  all_goals first
    | unfold sloadStep
    | unfold sstoreStep
  all_goals follow

private theorem transientStorage_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : transientStorageStep fork op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction transientStorageStep
  all_goals first
    | unfold tloadStep
    | unfold tstoreStep
  all_goals follow

private theorem logOp_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : logOpStep op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction logOpStep
  unfold logStep
  follow

private theorem selfdestructOp_lands {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : selfdestructOpStep fork op = some run) (h : evm.pc = p) :
    Gives (Lands (p + (1 + immediateSize op))) (run evm) := by
  each_instruction selfdestructOpStep
  unfold selfdestructStep finishSelfdestruct
  follow

/-- An instruction leaves the program counter past the opcode and its immediates, or it jumps. -/
private theorem instruction_movesPast {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) (evm : Evm fork Meter) :
    Gives (MovesPast op evm) (run evm) := by
  have past : Gives (Lands (evm.pc + (1 + immediateSize op))) (run evm) →
      Gives (MovesPast op evm) (run evm) := fun lands after h running =>
    .inl ((lands after h running).trans (Nat.add_assoc _ _ _).symm)
  apply instruction_cases hrun <;> intro hf
  · exact past (stackOnly_lands hf rfl)
  · clear hrun past
    each_instruction controlFlowStep
    · intro after h running
      cases h
      exact absurd running Bool.false_ne_true
    · intro after h _
      obtain ⟨⟨d, e1⟩, h1, h⟩ := bind_ok_iff.mp h
      obtain ⟨e2, -, h⟩ := bind_ok_iff.mp h
      split at h <;> cases h
      exact .inr ⟨.inl rfl, d, by rw [Gas.popWord_stack h1]; rfl, rfl⟩
    · intro after h _
      obtain ⟨⟨d, e1⟩, h1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨c, e2⟩, h2, h⟩ := bind_ok_iff.mp h
      obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
      split at h
      · cases h
        exact .inl (congrArg (· + 1) (chargeGas_pc (popWord_pc (popWord_pc rfl _ h1) _ h2) _ _ h3))
      · split at h <;> cases h
        exact .inr ⟨.inr rfl, d, by rw [Gas.popWord_stack h1]; rfl, rfl⟩
    all_goals
      intro after h _
      obtain ⟨e1, h1, h⟩ := bind_ok_iff.mp h
      have h1 := chargeGas_pc rfl _ _ h1
    · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
      cases h
      exact .inl (congrArg (· + 1) (pushWord_pc h1 _ _ h2))
    · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
      cases h
      exact .inl (congrArg (· + 1) (pushWord_pc h1 _ _ h2))
    · cases h
      exact .inl (congrArg (· + 1) h1)
  · exact past (memoryData_lands hf rfl)
  · exact past (returnOp_lands hf rfl)
  · exact past (environment_lands hf rfl)
  · exact past (account_lands hf rfl)
  · exact past (storage_lands hf rfl)
  · exact past (transientStorage_lands hf rfl)
  · exact past (logOp_lands hf rfl)
  · exact past (selfdestructOp_lands hf rfl)

/-! ### Calls and creations -/

/-- A step gives a frame that lands on `p`, or starts a child and goes on to such a frame. -/
private def StepLands (p : Nat) : StepResult fork Meter → Prop
  | .next after => Lands p after
  | .child _ _ resume => ∀ child, Gives (Lands p) (resume child)

omit [GasMeter Meter] in
private theorem popScheme_pc (kind : CreateKind) (h : evm.pc = p) :
    Gives (fun r => r.2.pc = p) (kind.popScheme evm) := by
  cases kind
  · exact .ok h
  · exact (popWord_pc h).bind fun _ h => .ok h

private theorem incorporateChild_pc (caller child : Evm fork Meter) :
    (incorporateChild fork caller child).pc = caller.pc := by
  unfold incorporateChild; split <;> rfl

private theorem skipCall_lands (h : evm.pc = p) (m r : Nat) :
    Gives (Lands (p + 1)) (skipCall evm m r) :=
  Gives.bind (P := fun e => e.pc = p) (pushWord_pc (by exact h) _) fun _ h =>
    .ok (lands_advance h 1)

private theorem resumeCall_lands (h : evm.pc = p) (n : Nat) (s z : U256) (child : Evm fork Meter) :
    Gives (Lands (p + 1)) (resumeCall fork evm n s z child) := by
  have h' := (incorporateChild_pc evm child).trans h
  unfold resumeCall
  refine Gives.bind (P := fun e => e.pc = p) (pushWord_pc ?_ _) fun _ h => .ok fun _ => ?_
  · dsimp only; split <;> exact h'
  · exact congrArg (· + 1) h

private theorem resumeCreate_lands (h : evm.pc = p) (n : Nat) (a : Address)
    (child : Evm fork Meter) : Gives (Lands (p + 1)) (resumeCreate fork evm n a child) := by
  have h' := (incorporateChild_pc evm child).trans h
  unfold resumeCreate
  dsimp only
  refine Gives.bind (P := fun e => e.pc = p) (pushWord_pc ?_ _) fun _ h => .ok (lands_advance h 1)
  dsimp only; split <;> exact h'

omit [GasMeter Meter] in
private theorem popCallOperands_pc (kind : CallKind) (h : evm.pc = p) :
    Gives (fun r => r.2.pc = p) (popCallOperands kind evm) := by
  refine (popWord_pc h).bind fun _ h => (popWord_pc h).bind fun p2 h2 => ?_
  have value : Gives (fun r => r.2.pc = p) (popCallValue kind p2.2) := by
    unfold popCallValue
    split
    · exact popWord_pc h2
    · exact .ok h2
  exact value.bind fun _ h => (popWord_pc h).bind fun _ h => (popWord_pc h).bind fun _ h =>
    (popWord_pc h).bind fun _ h => (popWord_pc h).bind fun _ h => .ok h

private theorem accessDelegation_pc (h : evm.pc = p) (a : Address) (n : Nat) :
    Gives (fun r => r.2.pc = p) (accessDelegation evm a n) := by
  unfold accessDelegation bindDelegation
  refine (Gives.any _).bind fun _ _ => ?_
  dsimp only
  split
  · exact (Gives.any _).bind fun _ _ => (Gives.any _).bind fun _ _ =>
      .ok ((accessAddress_pc _ _).trans h)
  · exact .ok h

private theorem payCall_pc (h : evm.pc = p) (kind : CallKind) (call : CallOperands) (m x n : Nat) :
    Gives (fun r => r.2.pc = p) (payCall kind call m x n evm) := by
  rw [payCall_eq]
  split
  · exact (chargeGas_pc h _).bind fun _ h => (chargeStateGas_pc h _).bind fun _ h =>
      (chargeGas_pc h _).bind fun _ h => .ok h
  · exact (chargeGas_pc h _).bind fun _ h => .ok h

private theorem finishCall_lands (h : evm.pc = p) (kind : CallKind) (call : CallOperands)
    (c : Callee) (m n x : Nat) : Gives (StepLands (p + 1)) (finishCall kind call c m n x evm) := by
  unfold finishCall finishCallUsing
  split
  · exact .error
  dsimp only
  split
  · exact .map (skipCall_lands (by exact h) _ _)
  unfold genericCall
  split
  · exact .map (skipCall_lands (by exact h) _ _)
  · exact .ok fun _ => resumeCall_lands (by exact h) _ _ _ _

private theorem callStep_lands (kind : CallKind) (h : evm.pc = p) :
    Gives (StepLands (p + 1)) (callStep kind evm) := by
  rw [callStep_eq]
  refine (popCallOperands_pc kind h).bind fun r h1 => ?_
  dsimp only
  split
  · exact .error
  refine (Gives.any _).bind fun _ _ => ?_
  have h2 := (accessAddress_pc r.2 r.1.address).trans h1
  refine .keepReads (fun _ => lands_halt _ _) ((accessDelegation_pc (by exact h2) _ _).bind
    fun _ h3 => ?_)
  refine .keepReads (fun _ => lands_halt _ _) ((payCall_pc h3 _ _ _ _ _).bind fun _ h4 => ?_)
  exact finishCall_lands h4 _ _ _ _ _ _

private theorem createStep_lands (kind : CreateKind) (h : evm.pc = p) :
    Gives (StepLands (p + 1)) (createStep kind evm) := by
  unfold createStep createStepUsing
  by_cases static : fork ≥ .glamsterdam ∧ evm.message.isStatic
  · simp only [static, and_self, ↓reduceIte]
    exact .error
  simp only [static, ↓reduceIte]
  refine (popWord_pc h).bind fun _ h => (popWord_pc h).bind fun _ h => (popWord_pc h).bind fun _ h =>
    (popScheme_pc kind h).bind fun _ h => (chargeGasAndMemory_pc h _ _).bind fun _ h => ?_
  unfold genericCreateUsing
  split
  · exact .error
  split
  · exact .error
  unfold launchCreateUsing
  dsimp only
  split
  · exact .map (skipCall_lands (by exact h) _ _)
  refine (Gives.any _).bind fun a _ => .keepReads (fun _ => lands_halt _ _) ?_
  refine Gives.bind (P := fun e => e.pc = p)
    (chargeStateGas_pc (by exact (accessAddress_pc _ a).trans h) _) fun _ h => ?_
  refine (chargeGas_pc h _).bind fun _ h => (Gives.any _).bind fun _ _ => ?_
  split
  · exact .ok fun _ => resumeCreate_lands (by exact h) _ _ _
  · exact Gives.bind (P := fun e => e.pc = p) (pushWord_pc (by exact h) _) fun _ h =>
      .ok (lands_advance h 1)

/-- Only calls and creations run a message, and they have no immediates. -/
private theorem messageInstruction_size {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (h : messageInstruction fork op = some run) : immediateSize op = 0 := by
  cases op <;> first | rfl | cases h

/-- Every step that goes on skips the bytes of the opcode's immediates and no others. -/
theorem skipsImmediates (fork : Fork) (op : Op) : SkipsImmediates fork op := by
  intro Meter _ evm hpc hop
  cases hrun : instruction (Meter := Meter) fork op with
  | some run =>
    have hstep : step fork evm = .next <$> run evm := by
      simp only [step, stepWith, hpc, dite_true, hop, hrun, id]
    rw [hstep]
    cases hr : run evm with
    | error e => exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    | ok a =>
      exact ⟨fun _ h => by cases h; exact instruction_movesPast hrun evm _ hr,
        fun _ _ _ h => (nomatch h)⟩
  | none =>
    cases hmessage : messageInstruction (Meter := Meter) fork op with
    | none =>
      have hstep : step fork evm = .error (.unspecifiedOpcode evm.code[evm.pc]) := by
        simp only [step, stepWith, hpc, dite_true, hop, hrun, hmessage, id]; rfl
      rw [hstep]
      exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    | some run =>
      have hstep : step fork evm = run evm := by
        simp only [step, stepWith, hpc, dite_true, hop, hrun, hmessage]
      have lands : Gives (StepLands (evm.pc + 1)) (run evm) := by
        rcases messageInstruction_eq_some hmessage with ⟨kind, rfl⟩ | ⟨kind, rfl⟩
        · exact callStep_lands kind rfl
        · exact createStep_lands kind rfl
      have size := messageInstruction_size hmessage
      rw [hstep]
      refine ⟨fun after h running => .inl ?_, fun _ _ _ h child after h' running => .inl ?_⟩
      · rw [size]; exact lands _ h running
      · rw [size]; exact lands _ h child after h' running

/-! ## The values -/

private theorem immediateBytes_one {op : Op} (h : immediateSize op = 1) (code : ByteArray)
    (pc : Nat) : immediateBytes op code pc = [immediateByte code pc] := by
  simp [immediateBytes, h, bufferRead_eq, immediateByte]

private theorem toOption_eq_some {α : Type} {x : Except EvmError α} {a : α} :
    x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

/-- An opcode steps by its immediates when its instruction does, at each fork that has the opcode. -/
private theorem stepsByImmediates_of_run {op : Op} (price : Nat)
    (h : op.since ≤ fork → ∀ {Meter : Type} [GasMeter Meter], ∃ run,
      instruction (Meter := Meter) fork op = some run ∧ ∀ (evm : Evm fork Meter),
        (∀ e, GasMeter.charge evm.gas price = .error e → run evm = .error e) ∧
        ∀ gas, GasMeter.charge evm.gas price = .ok gas →
          (∀ after, run evm = .ok after ↔ ∃ values stack,
            decodeImmediates op (immediateBytes op evm.code evm.pc) = some values ∧
            immediateEffect op values evm.stack = some stack ∧
            after = { evm with gas, stack, pc := evm.pc + 1 + immediateSize op }) ∧
          (decodeImmediates op (immediateBytes op evm.code evm.pc) = none →
            run evm = .error (.invalidParameter (immediateByte evm.code evm.pc)))) :
    StepsByImmediates fork op := by
  refine ⟨price, fun {Meter} _ evm hpc hop => ?_⟩
  obtain ⟨run, hrun, h⟩ := h (Gas.since_of_ofByte hop) (Meter := Meter)
  have hstep : step fork evm = .next <$> run evm := by
    simp only [step, stepWith, hpc, dite_true, hop, hrun, id]
  obtain ⟨broke, pays⟩ := h evm
  rw [hstep]
  constructor
  · intro result
    constructor
    · intro hr
      cases hrun : run evm with
      | error e => rw [hrun] at hr; cases hr
      | ok after =>
        rw [hrun] at hr
        cases hr
        cases hc : GasMeter.charge evm.gas price with
        | error e => rw [broke e hc] at hrun; cases hrun
        | ok gas =>
          obtain ⟨values, stack, h1, h2, rfl⟩ := ((pays gas hc).1 after).mp hrun
          exact ⟨gas, values, stack, rfl, h1, h2, rfl⟩
    · rintro ⟨gas, values, stack, hc, h1, h2, rfl⟩
      rw [((pays gas hc).1 _).mpr ⟨values, stack, h1, h2, rfl⟩]; rfl
  · intro gas hc hd
    rw [(pays gas hc).2 hd]; rfl

private theorem steps_push {n : Fin 33} (h0 : n ≠ 0) : StepsByImmediates fork (.push n) := by
  refine stepsByImmediates_of_run GasCosts.OPCODE_PUSH fun _ {Meter} _ =>
    ⟨pushN n, rfl, fun evm => ?_⟩
  have h0' : n.val ≠ 0 := fun h => h0 (Fin.ext h)
  constructor
  · intro e hc
    simp [pushN, h0', chargeGas, hc, bind, Except.bind]
  intro gas hc
  constructor
  · intro after
    simp only [pushN, h0', ↓reduceIte, chargeGas, hc, bind, Except.bind, pure, Except.pure,
      pushWord, decodeImmediates, h0, Option.some.injEq, immediateBytes, immediateSize, exists_and_left,
      exists_eq_left', immediateEffect, toOption_eq_some, pushData]
    cases evm.stack.push _ with
    | error e => simp
    | ok stack => simp [advance, Nat.add_assoc, eq_comm]
  · intro hd; simp [decodeImmediates, h0] at hd

private theorem steps_dupn : StepsByImmediates fork .dupn := by
  refine stepsByImmediates_of_run GasCosts.OPCODE_DUPN fun since {Meter} _ =>
    ⟨dupnStep, Gas.orElse_ite_pos since, fun evm => ⟨fun e hc => dupnStep_of_charge_eq_error hc, ?_⟩⟩
  intro gas hc
  rw [immediateBytes_one rfl, decode_dupn]
  simp only [dupnStep, chargeGas, hc, bind, Except.bind, pure, Except.pure]
  cases decodeSingle (immediateByte evm.code evm.pc) with
  | none => simp
  | some n =>
    simp only [Option.map_some, Option.some.injEq, exists_and_left, exists_eq_left', immediateEffect,
      reduceCtorEq, false_implies, and_true]
    intro after
    cases evm.stack.val[n - 1]? with
    | none => simp
    | some x =>
      simp only [pushWord, bind, Except.bind, pure, Except.pure, Option.bind_some, toOption_eq_some]
      cases evm.stack.push x with
      | error e => simp
      | ok stack => simp [advance, immediateSize, eq_comm]

private theorem steps_swapn : StepsByImmediates fork .swapn := by
  refine stepsByImmediates_of_run GasCosts.OPCODE_SWAPN fun since {Meter} _ =>
    ⟨swapnStep, Gas.orElse_ite_pos since,
      fun evm => ⟨fun e hc => swapnStep_of_charge_eq_error hc, ?_⟩⟩
  intro gas hc
  rw [immediateBytes_one rfl, decode_swapn]
  simp only [swapnStep, chargeGas, hc, bind, Except.bind, pure, Except.pure]
  cases decodeSingle (immediateByte evm.code evm.pc) with
  | none => simp
  | some n =>
    simp only [Option.map_some, Option.some.injEq, exists_and_left, exists_eq_left', immediateEffect,
      reduceCtorEq, false_implies, and_true]
    intro after
    cases exchangeItems evm.stack 0 n with
    | none => simp
    | some stack => simp [advance, immediateSize, eq_comm]

private theorem steps_exchange : StepsByImmediates fork .exchange := by
  refine stepsByImmediates_of_run GasCosts.OPCODE_EXCHANGE fun since {Meter} _ =>
    ⟨exchangeStep, Gas.orElse_ite_pos since,
      fun evm => ⟨fun e hc => exchangeStep_of_charge_eq_error hc, ?_⟩⟩
  intro gas hc
  rw [immediateBytes_one rfl, decode_exchange]
  simp only [exchangeStep, chargeGas, hc, bind, Except.bind, pure, Except.pure]
  cases decodePair (immediateByte evm.code evm.pc) with
  | none => simp
  | some r =>
    obtain ⟨n, m⟩ := r
    simp only [Option.map_some, Option.some.injEq, exists_and_left, exists_eq_left', immediateEffect,
      reduceCtorEq, false_implies, and_true]
    intro after
    cases exchangeItems evm.stack n m with
    | none => simp
    | some stack => simp [advance, immediateSize, eq_comm]

/-- The names of an opcode's immediates describe what its steps read from the code after its byte. -/
theorem describes_immediates (op : Op) : DescribesImmediates (immediates op) op := by
  refine ⟨fun _ _ => immediates_length, (skipsImmediates · op), fun named fork => ?_⟩
  cases op
  case push n =>
    refine steps_push fun h => named ?_
    simp [immediates, h]
  case dupn => exact steps_dupn
  case swapn => exact steps_swapn
  case exchange => exact steps_exchange
  all_goals exact absurd rfl named

/-! ## The stack -/

private theorem split_at {l : List U256} {i : Nat} {x : U256} (h : l[i]? = some x) :
    ∃ above rest, above.length = i ∧ l = above ++ x :: rest := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨l.take i, l.drop (i + 1), by simp; omega, by simp⟩

/-- Exchanging two words changes only those two. -/
private theorem exchangeItems_split {stack result : Stack} {i j : Nat} (lt : i < j)
    (h : exchangeItems stack i j = some result) :
    ∃ a b above between rest, above.length = i ∧ between.length = j - i - 1 ∧
      stack.val = above ++ a :: (between ++ b :: rest) ∧
      result.val = above ++ b :: (between ++ a :: rest) := by
  unfold exchangeItems at h
  split at h
  case h_2 => cases h
  case h_1 a b ha hb =>
    cases h
    obtain ⟨above, tail, rfl, hl⟩ := split_at ha
    obtain ⟨k, rfl⟩ : ∃ k, j = above.length + (k + 1) := ⟨j - above.length - 1, by omega⟩
    rw [hl, List.getElem?_append_right (by omega)] at hb
    simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ] at hb
    obtain ⟨between, rest, rfl, rfl⟩ := split_at hb
    refine ⟨a, b, above, between, rest, rfl, by omega, hl, ?_⟩
    simp [hl]

/-- The drawing of an opcode's stack describes what its immediates do. -/
theorem describes_stack (op : Op) : DescribesStack op (immediateStack op) := by
  cases op
  case dupn =>
    intro bytes values stack result hlen hd h
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [decode_dupn] at hd
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨-, h1, -⟩ := encodeSingle_of_decodeSingle hn
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨above, rest, len, hs⟩ := split_at ha
    refine ⟨fun _ => a, [above], rest, ?_, rfl, by simpa [fillStack] using hs, ?_⟩
    · simp [keptCounts, immediateStack.above, immediateStack.n, Gas.Expr.eval, immediateEnv, len]
      omega
    · rw [toOption_eq_some] at h
      unfold Stack.push at h
      split at h <;> cases h
      simp [fillStack, hs]
  case swapn =>
    intro bytes values stack result hlen hd h
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [decode_swapn] at hd
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨-, h1, -⟩ := encodeSingle_of_decodeSingle hn
    obtain ⟨a, b, above, between, rest, len, len', hs, hr⟩ := exchangeItems_split (by omega) h
    cases List.length_eq_zero_iff.mp len
    refine ⟨fun name => if name = "a" then a else b, [between], rest, ?_, rfl,
      by simpa [fillStack] using hs, by simpa [fillStack] using hr⟩
    simp [keptCounts, immediateStack.above, immediateStack.n, Gas.Expr.eval, immediateEnv, len']
    omega
  case exchange =>
    intro bytes values stack result hlen hd h
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [decode_exchange] at hd
    obtain ⟨⟨n, m⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨-, h1, h2, h3⟩ := encodePair_of_decodePair hn
    obtain ⟨a, b, above, between, rest, len, len', hs, hr⟩ := exchangeItems_split (by omega) h
    refine ⟨fun name => if name = "a" then a else b, [above, between], rest, ?_, rfl,
      by simpa [fillStack] using hs, by simpa [fillStack] using hr⟩
    simp [keptCounts, immediateStack.between, immediateStack.n, Gas.Expr.eval, immediateEnv, len, len']
    omega
  all_goals rfl

end EvmComputer
