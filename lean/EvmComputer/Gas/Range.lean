module

public import EvmComputer.Gas.Steps

/-!
# Least and greatest gas

Generic lemmas that turn the facts each group proves about an opcode, `Means` and `HaltsIff`,
into its `GasRange`:

* soundness: a step that `Charges c` charges the opcode's formula, `c = e.eval (envOf … evm 0)`,
  for an opcode with an instruction (`charges_eq_of_instruction`), or one whose formula adds
  `childgas` with coefficient 1 (`charges_eq_of_linear`);
* witnesses: a frame that `HaltsIff` says does not halt charges something
  (`charges_of_haltsIff`), and for an opcode with an instruction the child and abort obligations
  reduce to its instruction (`charges_of_haltsIff_instruction`);
* `gasRange_of_sound`, which needs only bounds on the formula and frames where it takes its least
  and greatest values;
* `frame`, a concrete frame with one opcode byte of code, a given stack and gas.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Soundness -/

/-- A step of an opcode that has an instruction runs it. -/
theorem step_of_instruction {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction (Meter := Meter) fork op = some run) {evm : Evm fork Meter}
    (hpc : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op) :
    step fork evm = StepResult.next <$> run evm := by
  simp only [step, stepWith, hpc, dite_true, hop, hrun, id]

/-- Each step that `Charges` charges the formula of a cost `Means` gives, for an opcode with an
instruction: such a step starts no child and burns nothing. -/
theorem charges_eq_of_instruction {op : Op} {e : Expr}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction (Meter := Meter) fork op = some run) (hm : Means fork op e Meter)
    {evm : Evm fork Meter} {c : Int} (h : Charges fork op evm c) :
    c = e.eval (envOf (addressOperand op) evm 0) := by
  obtain ⟨hpc, hop, hmod, -, ⟨after, hstep, herr, hc⟩ | ⟨_, _, _, _, _, hstep, -⟩⟩ := h
  · have hb : burned (stepWithCharges fork evm).2 = 0 := by
      simp only [stepWithCharges, stepWith, hpc, dite_true, hop, hrun]; rfl
    have hg := hm.2.1 evm after hpc hop hmod hstep herr
    rw [hb] at hg hc
    dsimp only at hg
    omega
  · rw [step_of_instruction hrun hpc hop] at hstep
    cases hr : run evm <;> simp [hr, Functor.map, Except.map] at hstep

/-- Each step that `Charges` charges the formula of a cost `Means` gives, with `childgas` 0, when
the formula adds `childgas` with coefficient 1: a step that starts a child, and a creation that
burns the gas of its message, charge the formula plus what the child used or burned. -/
theorem charges_eq_of_linear {op : Op} {e : Expr} (hm : Means fork op e Meter)
    (hlin : ∀ (evm : Evm fork Meter) (u : Nat),
      e.eval (envOf (addressOperand op) evm u) = e.eval (envOf (addressOperand op) evm 0) + u)
    {evm : Evm fork Meter} {c : Int} (h : Charges fork op evm c) :
    c = e.eval (envOf (addressOperand op) evm 0) := by
  obtain ⟨hpc, hop, hmod, -, ⟨after, hstep, herr, hc⟩ |
    ⟨caller, message, resume, child, after, hstep, hle, hr, hc⟩⟩ := h
  · have hg := hm.2.1 evm after hpc hop hmod hstep herr
    dsimp only at hg
    have hl := hlin evm (burned (stepWithCharges fork evm).2)
    omega
  · have hg := hm.2.2 evm caller message resume hpc hop hmod hstep child after hle hr
    dsimp only at hg
    have hl := hlin evm (message.gas - heldOf child)
    omega

/-! ## Witnesses -/

/-- A frame that `HaltsIff` covers, with gas for `need` and `cond` 0, does not halt, so its step
charges something, provided a step that starts a child can resume from some frame that ends it. -/
theorem charges_of_haltsIff {op : Op} {need cond : Expr} (h : HaltsIff fork op need cond)
    {evm : Evm fork Nat} (hpc : evm.pc < evm.code.size)
    (hop : Op.ofByte fork evm.code[evm.pc] = some op) (hmod : evm.memory.size % 32 = 0)
    (herr : evm.error = none) (hfits : StackFits op evm)
    (habort : ∀ e, step fork evm = .error e → e.aborts = false)
    (hneed : need.eval (envOf (addressOperand op) evm 0) ≤ evm.gas)
    (hcond : cond.eval (envOf (addressOperand op) evm 0) = 0)
    (hresume : ∀ caller message resume, step fork evm = .ok (.child caller message resume) →
      ∃ child after, child.gas ≤ message.gas ∧ resume child = .ok after) :
    ∃ c, Charges fork op evm c := by
  have hiff := h.2 evm hpc hop hmod herr hfits habort
  have hn : ¬Halts (step fork evm) := fun hh => by
    rcases hiff.mp hh with hlt | hne
    · exact absurd hneed (not_le.mpr hlt)
    · exact hne hcond
  rcases hs : step fork evm with e | (after | ⟨caller, message, resume⟩)
  · exact absurd (.inl ⟨e, hs, habort e hs⟩) hn
  · have hok : after.error = none ∨ after.error = some .revert := by
      cases he : after.error with
      | none => exact .inl rfl
      | some e =>
        by_cases hr : e = .revert
        · exact .inr (by rw [hr])
        · exact absurd (.inr ⟨after, e, hs, he, hr⟩) hn
    exact ⟨_, hpc, hop, hmod, herr, .inl ⟨after, hs, hok, rfl⟩⟩
  · obtain ⟨child, after, hle, hr⟩ := hresume caller message resume hs
    exact ⟨_, hpc, hop, hmod, herr, .inr ⟨caller, message, resume, child, after, hs, hle, hr, rfl⟩⟩

/-- An instruction never fails with an error that aborts the whole run. -/
abbrev NeverAborts (run : Evm fork Nat → Except EvmError (Evm fork Nat)) : Prop :=
  ∀ evm e, run evm = .error e → e.aborts = false

/-- `charges_of_haltsIff` for an opcode with an instruction: it starts no child, and its step
aborts only when its instruction does. -/
theorem charges_of_haltsIff_instruction {op : Op} {need cond : Expr}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (hrun : instruction (Meter := Nat) fork op = some run) (h : HaltsIff fork op need cond)
    {evm : Evm fork Nat} (hpc : evm.pc < evm.code.size)
    (hop : Op.ofByte fork evm.code[evm.pc] = some op) (hmod : evm.memory.size % 32 = 0)
    (herr : evm.error = none) (hfits : StackFits op evm)
    (habort : ∀ e, run evm = .error e → e.aborts = false)
    (hneed : need.eval (envOf (addressOperand op) evm 0) ≤ evm.gas)
    (hcond : cond.eval (envOf (addressOperand op) evm 0) = 0) :
    ∃ c, Charges fork op evm c := by
  have hstep := step_of_instruction hrun hpc hop
  refine charges_of_haltsIff h hpc hop hmod herr hfits ?_ hneed hcond ?_
  · intro e he
    rw [hstep] at he
    cases hr : run evm <;> simp [hr, Functor.map, Except.map] at he
    exact he ▸ habort _ hr
  · intro _ _ _ he
    rw [hstep] at he
    cases hr : run evm <;> simp [hr, Functor.map, Except.map] at he

/-! ## Ranges -/

/-- The least and greatest gas of an opcode whose steps charge `f` of the frame: bounds on `f`
over the frames that charge, and frames that charge where `f` takes those values. -/
theorem gasRange_of_sound {op : Op} {f : Evm fork Meter → Int} {lo : Nat} {hi : Option Nat}
    (sound : ∀ evm c, Charges fork op evm c → c = f evm)
    (lower : ∀ evm c, Charges fork op evm c → (lo : Int) ≤ f evm)
    (wlo : ∃ evm, (∃ c, Charges fork op evm c) ∧ f evm = lo)
    (upper : match hi with
      | some hi => (∀ evm c, Charges fork op evm c → f evm ≤ hi) ∧
          ∃ evm, (∃ c, Charges fork op evm c) ∧ f evm = hi
      | none => ∃ evm, (∃ c, Charges fork op evm c) ∧ 2 ^ 64 ≤ f evm) :
    GasRange fork op lo hi Meter := by
  have wit : ∀ {evm : Evm fork Meter} {v : Int}, (∃ c, Charges fork op evm c) → f evm = v →
      Charges fork op evm v := fun ⟨c, hc⟩ hv => by
    rw [← hv, ← sound _ _ hc]; exact hc
  refine ⟨fun evm c hc => sound evm c hc ▸ lower evm c hc, ?_, ?_⟩
  · obtain ⟨evm, hc, hv⟩ := wlo
    exact ⟨evm, wit hc hv⟩
  · cases hi with
    | some hi =>
      obtain ⟨up, evm, hc, hv⟩ := upper
      exact ⟨fun evm c hc => sound evm c hc ▸ up evm c hc, evm, wit hc hv⟩
    | none =>
      obtain ⟨evm, hc, hv⟩ := upper
      obtain ⟨c, hc'⟩ := hc
      exact ⟨evm, c, hc', sound _ _ hc' ▸ hv⟩

/-! ## A frame -/

/-- A message in a block and a transaction whose numbers and addresses are all 0, with no blob
hashes, a blob base fee of 0, not static, at depth 0. -/
def baseMessage (fork : Fork) : Message fork where
  blockEnv :=
    { chainId := 0, coinbase := default, number := 0, gasLimit := 0, timestamp := 0,
      difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 0,
      prevRandao := fun _ => default, excessBlobGas := fun _ => 0,
      parentBeaconBlockRoot := fun _ => default, slotNumber := fun _ => 0,
      blobGasPrice := some 0 }
  txEnv := { origin := default, gasPrice := 0, blobVersionedHashes := fun _ => [] }
  caller := default
  target := none
  currentTarget := default
  gas := 0
  value := 0
  calldata := .empty
  codeAddress := none
  code := .empty
  depth := 0
  shouldTransferValue := false
  isStatic := false
  disablePrecompiles := false

/-- The state of a transaction on an empty state, which has written and read nothing. -/
def baseState : EthLib.Execution.State.TransactionState :=
  .ofBlock
    { preState := { accounts := ∅, storage := ∅, code := ∅ }, accountWrites := ∅,
      storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }

/-- The substate of a transaction that has accessed and logged nothing. -/
def baseSubstate : Substate :=
  { accountsToDelete := ∅, logs := #[], simulatedLogs := #[], touchedAccounts := ∅,
    refundCounter := 0, accessedAddresses := ∅, accessedStorageKeys := ∅ }

/-- A frame that runs the single byte `byte` of code from position 0, with `stack` (its first
1024 words), `gas` left, empty memory and return data, position 0 a valid jump destination, no
error, `baseMessage`, `baseState` and `baseSubstate`. Other fields can be set with
`{ frame byte stack gas with … }`. -/
def frame (byte : UInt8) (stack : List U256) (gas : Nat) : Evm fork Nat where
  pc := 0
  stack := ⟨stack.take STACK_LIMIT, List.length_take_le _ _⟩
  memory := .empty
  code := ⟨#[byte]⟩
  validJumpDestinations := #[true]
  gas := gas
  running := true
  message := baseMessage fork
  output := .empty
  returnData := .empty
  state := baseState
  substate := baseSubstate
  error := none

section Frame

variable {byte : UInt8} {stack : List U256} {gas : Nat}

theorem frame_pc :
    (frame (fork := fork) byte stack gas).pc < (frame (fork := fork) byte stack gas).code.size :=
  Nat.zero_lt_one

/-- The opcode of a frame is that of its byte. -/
theorem frame_ofByte {op : Op} (h : Op.ofByte fork byte = some op) {evm : Evm fork Nat}
    (he : evm = frame byte stack gas) (hpc : evm.pc < evm.code.size) :
    Op.ofByte fork evm.code[evm.pc] = some op := by
  subst he; exact h

theorem frame_memory : (frame (fork := fork) byte stack gas).memory.size % 32 = 0 := rfl

theorem frame_error : (frame (fork := fork) byte stack gas).error = none := rfl

theorem frame_gas : (frame (fork := fork) byte stack gas).gas = gas := rfl

theorem frame_stack (h : stack.length ≤ 1024) :
    (frame (fork := fork) byte stack gas).stack.val = stack :=
  List.take_of_length_le h

/-- The stack of a frame fits an opcode that takes `k` words and leaves `l`, whatever its
immediate byte. -/
theorem frame_stackFits {op : Op} {k l : Nat} (hw : ∀ imm, op.stackWords imm = some (k, l))
    (h : stack.length ≤ 1024) (hk : k ≤ stack.length) (hl : stack.length - k + l ≤ 1024) :
    StackFits op (frame (fork := fork) byte stack gas) :=
  ⟨k, l, hw _, by rw [frame_stack h]; exact hk, by rw [frame_stack h]; exact hl⟩

/-- The value of an operand in a frame, read as a number, for an opcode with no address
operand. -/
theorem frame_operand {addr : Nat → Bool} (h : stack.length ≤ 1024) {i : Nat}
    (ha : addr i = false) {used : Nat} :
    envOf addr (frame (fork := fork) byte stack gas) used (.operand i) =
      (stack.getD i 0).toNat := by
  simp [envOf, Term.value, frame_stack h, ha]

end Frame

end EvmComputer.Gas
