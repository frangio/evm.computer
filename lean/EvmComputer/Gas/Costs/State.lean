module

public import EvmComputer.Gas.Steps
public import EvmComputer.Operands
import EthLib.Base.Proofs.Address

/-!
# Costs of the opcodes that read accounts and storage

BALANCE, EXTCODESIZE, EXTCODEHASH and SLOAD pay one price before Berlin. From Berlin they pay a warm
access, and more when the access is cold. Each reads whether it is cold in the frame before the
step, which is the flag of the access.

SSTORE and SELFDESTRUCT pay their cost on each step that does not halt exceptionally; a halt takes
all the gas. EXTCODECOPY adds the price of the words it copies and the growth of memory, which
matches EthLib's for a memory of whole words, as in every frame EthLib runs.
-/

@[expose] public section

namespace EvmComputer.Gas

open EthLib.Base (Fork U256 Address toAddressMasked bind_ok_iff)
open EthLib.Execution.Evm
open GasCosts

variable {fork : Fork}

namespace StateCosts

/-! ## Frames -/

/-- A pop changes only the stack. -/
theorem popWord_frame {evm after : Evm fork Nat} {x : U256}
    (h : popWord evm = .ok (x, after)) :
    ∃ s, after = { evm with stack := s } ∧ evm.stack.val = x :: s.val := by
  obtain ⟨⟨_, s⟩, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨s, rfl, Stack.pop_eq_ok_iff.mp h1⟩

theorem addressOf_toNat (w : U256) : addressOf w.toNat = toAddressMasked w := by
  simp [addressOf]

theorem keyOf_toNat (w : U256) : keyOf w.toNat = U256.toBeBytes w := by
  simp [keyOf]

theorem addressOf_this (a : Address) : addressOf a.toNat = a := by
  have := EthLib.Base.toAddressMasked_toU256 a
  simpa [addressOf, Address.toU256] using this

/-- An address operand names the same account as its word. -/
theorem addressOf_mod (n : Nat) : addressOf (n % 2 ^ 160) = addressOf n := by
  apply Vector.toList_inj.mp
  simp only [addressOf, EthLib.Base.toList_toAddressMasked, BitVec.toNat_ofNat]
  rw [← EthLib.Base.ByteOrder.toBE_mod 20 (n % 2 ^ 160 % 2 ^ 256),
    ← EthLib.Base.ByteOrder.toBE_mod 20 (n % 2 ^ 256)]
  congr 2
  have hd : 2 ^ 160 ∣ 2 ^ 256 := Nat.pow_dvd_pow 2 (by decide)
  rw [show (256 : Nat) ^ 20 = 2 ^ 160 by rfl, Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mod]

/-- The value of `accountPrice` in a frame whose top word is `w`, for a price that is that of an
access from Berlin. -/
theorem accountPrice_eval [Early fork] {addr : Nat → Bool} (ha : addr 0 = true)
    {evm : Evm fork Nat} {price : Bool → Nat}
    (hp : .berlin ≤ fork → ∀ c, price c = accountAccessCost fork c)
    {w : U256} {rest : List U256} (hs : evm.stack.val = w :: rest) :
    (accountPrice fork price).eval (envOf addr evm 0) =
      price (coldAccount evm (toAddressMasked w)) := by
  by_cases hb : .berlin ≤ fork
  · rw [hp hb]
    simp only [accountPrice, hb, accountAccess, Expr.eval, envOf, Term.value, hs,
      List.getD_cons_zero, ha, ↓reduceIte, Fn.value, addressOf_mod, addressOf_toNat, bit,
      accountAccessCost]
    by_cases hc : toAddressMasked w ∈ evm.substate.accessedAddresses <;>
      simp [hb, hc, GasCosts.WARM_ACCESS, not_glamsterdam]
  · simp [accountPrice, coldAccount, hb, Expr.eval]

theorem balanceCost_berlin (h : .berlin ≤ fork) (c : Bool) :
    balanceCost fork c = accountAccessCost fork c := by
  simp [balanceCost, h]

theorem externalBaseCost_berlin [Early fork] (h : .berlin ≤ fork) (c : Bool) :
    externalBaseCost fork c = accountAccessCost fork c := by
  simp [externalBaseCost, h, not_glamsterdam]

theorem extcodehashCost_berlin (h : .berlin ≤ fork) (c : Bool) :
    extcodehashCost fork c = accountAccessCost fork c := by
  simp [extcodehashCost, h]

theorem balanceStep_takes [Early fork] :
    TakesBy (balanceStep (fork := fork) (Meter := Nat)) fun evm =>
      (accountPrice fork (balanceCost fork)).eval (envOf (addressOperand .balance) evm 0) := by
  intro evm after h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popWord_frame h1
  simp only [accessAddress_eq] at h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  dsimp only
  rw [accountPrice_eval rfl balanceCost_berlin hs, show (advance e3).gas = e3.gas from rfl, pushWord_gas h3,
    show (recordAccountRead e2 (toAddressMasked w)).gas = e2.gas from rfl, chargeGas_nat h2]

theorem extcodesizeStep_takes [Early fork] :
    TakesBy (extcodesizeStep (fork := fork) (Meter := Nat)) fun evm =>
      (accountPrice fork (externalBaseCost fork)).eval (envOf (addressOperand .extcodesize) evm 0) := by
  intro evm after h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popWord_frame h1
  simp only [accessAddress_eq] at h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  dsimp only
  rw [accountPrice_eval rfl externalBaseCost_berlin hs, show (advance e3).gas = e3.gas from rfl, pushWord_gas h3,
    show (recordAccountRead e2 (toAddressMasked w)).gas = e2.gas from rfl, chargeGas_nat h2]

theorem extcodehashStep_takes [Early fork] :
    TakesBy (extcodehashStep (fork := fork) (Meter := Nat)) fun evm =>
      (accountPrice fork (extcodehashCost fork)).eval (envOf (addressOperand .extcodehash) evm 0) := by
  intro evm after h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popWord_frame h1
  simp only [accessAddress_eq] at h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  dsimp only
  rw [accountPrice_eval rfl extcodehashCost_berlin hs, show (advance e3).gas = e3.gas from rfl, pushWord_gas h3,
    show (recordAccountRead e2 (toAddressMasked w)).gas = e2.gas from rfl, chargeGas_nat h2]

/-- Whether an access to a slot of the running contract is cold: never before Berlin. -/
abbrev coldSlot (evm : Evm fork Nat) (k : EthLib.Base.Bytes32) : Bool :=
  decide (.berlin ≤ fork ∧ k ∉ evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)

/-- The substate after an access to a slot, which joins the accessed keys from Berlin. -/
abbrev accessedSlot (evm : Evm fork Nat) (k : EthLib.Base.Bytes32) : Substate :=
  if .berlin ≤ fork then
    { evm.substate with
      accessedStorageKeys := evm.substate.accessedStorageKeys.insert evm.message.currentTarget
        ((evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅).insert k) }
  else evm.substate

theorem accessStorageKey_eq (evm : Evm fork Nat) (k : EthLib.Base.Bytes32) :
    accessStorageKey evm evm.message.currentTarget k =
      (coldSlot evm k, { evm with substate := accessedSlot evm k }) := by
  by_cases h : .berlin ≤ fork <;> simp [accessStorageKey, coldSlot, accessedSlot, h]

theorem slotPrice_eval {evm : Evm fork Nat} {w : U256} {rest : List U256}
    (hs : evm.stack.val = w :: rest) :
    (slotPrice fork).eval (envOf (addressOperand .sload) evm 0) =
      sloadCost fork (coldSlot evm (U256.toBeBytes w)) := by
  by_cases hb : .berlin ≤ fork
  · simp only [slotPrice, hb, slotAccess, Expr.eval, envOf, Term.value, Fn.value, addressOperand,
      Bool.false_eq_true, ↓reduceIte, hs, List.getD_cons_zero, keyOf_toNat, addressOf_this, bit,
      sloadCost]
    by_cases hc :
        U256.toBeBytes w ∈ evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅ <;>
      simp [hb, hc, GasCosts.WARM_ACCESS, GasCosts.COLD_STORAGE_ACCESS]
  · simp [slotPrice, coldSlot, hb, Expr.eval]

theorem sloadStep_takes :
    TakesBy (sloadStep (fork := fork) (Meter := Nat)) fun evm =>
      (slotPrice fork).eval (envOf (addressOperand .sload) evm 0) := by
  intro evm after h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popWord_frame h1
  simp only [accessStorageKey_eq] at h
  obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  dsimp only
  rw [show (advance e3).gas = e3.gas from rfl, pushWord_gas h3,
    show ∀ e : Evm fork Nat, ∀ a k, (recordStorageRead e a k).gas = e.gas from fun _ _ _ => rfl,
    chargeGas_nat h2, slotPrice_eval hs]

/-! ## SSTORE and SELFDESTRUCT

These halt through `keepReads`, which turns an out-of-gas or a static write into a step that
succeeds with a halted frame of no gas. So they pay their cost only on a step that does not halt
exceptionally, the steps that `Means` covers. -/

theorem toNat_eq_zero_iff (x : U256) : x.toNat = 0 ↔ x = 0#256 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]

/-- The value of `sstoreExpr` in a frame whose top words are the key and the new value. -/
theorem sstore_eval [Early fork] {evm : Evm fork Nat} {word new : U256} {rest : List U256}
    (hs : evm.stack.val = word :: new :: rest) :
    (sstoreExpr fork).eval (envOf (addressOperand .sstore) evm 0) =
      (sstoreCost fork (evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes)
        (evm.state.getStorage evm.message.currentTarget word.toBeBytes) new
        (coldSlot evm word.toBeBytes) : Int) := by
  have ho : (envOf (addressOperand .sstore) evm 0) (.app .original (.operand 0)) =
      (evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes).toNat := by
    simp [envOf, Term.value, Fn.value, addressOperand, hs, keyOf_toNat]
  have hc : (envOf (addressOperand .sstore) evm 0) (.app .current (.operand 0)) =
      (evm.state.getStorage evm.message.currentTarget word.toBeBytes).toNat := by
    simp [envOf, Term.value, Fn.value, addressOperand, hs, keyOf_toNat]
  have hv : (envOf (addressOperand .sstore) evm 0) (.operand 1) = new.toNat := by
    simp [envOf, Term.value, addressOperand, hs]
  have hk : (envOf (addressOperand .sstore) evm 0) (.app2 .coldSlot .this (.operand 0)) =
      bit (word.toBeBytes ∉ evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅) := by
    simp [envOf, Term.value, Fn.value, addressOperand, hs, keyOf_toNat, addressOf_this]
  generalize evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes = o at ho ⊢
  generalize evm.state.getStorage evm.message.currentTarget word.toBeBytes = c at hc ⊢
  have e1 : ∀ x y : U256, ((x.toNat : Int) = y.toNat) = (x = y) := fun x y => by
    rw [Int.ofNat_inj, BitVec.toNat_inj]
  have e0 : ∀ x : U256, ((x.toNat : Int) = 0) = (x = 0#256) := fun x => by
    rw [← toNat_eq_zero_iff, Int.natCast_eq_zero]
  by_cases hb : .berlin ≤ fork
  · have hi : .istanbul ≤ fork := from_earlier hb
    simp only [sstoreExpr, hb, ↓reduceIte, Expr.eval, ho, hc, hv, hk, Int.ofNat_zero, e1, e0,
      sstoreCost, sstoreCase, sstoreReadCost, sstoreResetCost, hi, not_glamsterdam,
      ge_iff_le, true_and, ofBool, bit]
    by_cases h1 : c = new <;> by_cases h2 : o = c <;> by_cases h3 : o = 0#256 <;>
      by_cases h4 : c = 0#256 <;> by_cases h5 : new = 0#256 <;>
      by_cases h6 : word.toBeBytes ∈
        evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅ <;>
      simp_all [GasCosts.WARM_ACCESS, GasCosts.COLD_STORAGE_ACCESS, GasCosts.STORAGE_SET,
        GasCosts.COLD_STORAGE_WRITE]
  by_cases hi : .istanbul ≤ fork
  · simp only [sstoreExpr, hb, hi, ↓reduceIte, Expr.eval, ho, hc, hv, e1, e0, coldSlot, false_and,
      sstoreCost, sstoreCase, sstoreReadCost, sstoreResetCost, sloadCost,
      not_glamsterdam, ge_iff_le, true_and, ofBool, decide_false, Bool.false_eq_true]
    by_cases h1 : c = new <;> by_cases h2 : o = c <;> by_cases h3 : o = 0#256 <;>
      by_cases h4 : c = 0#256 <;> by_cases h5 : new = 0#256 <;>
      simp_all [GasCosts.STORAGE_SET, GasCosts.COLD_STORAGE_WRITE]
  · simp only [sstoreExpr, hb, hi, ↓reduceIte, Expr.eval, hc, hv, e0, coldSlot, false_and,
      sstoreCost, sstoreCase, sstoreResetCost, ge_iff_le, ofBool]
    by_cases h4 : c = 0#256 <;> by_cases h5 : new = 0#256 <;>
      simp_all [GasCosts.STORAGE_SET, GasCosts.COLD_STORAGE_WRITE]

theorem sstoreStateGas_eq [Early fork] (o c n : U256) : sstoreStateGas fork o c n = 0 := by
  by_cases h : .istanbul ≤ fork <;>
    simp [sstoreStateGas, sstoreCase, not_glamsterdam, h]

theorem selfdestructStateGas_eq [Early fork] (b : Bool) : selfdestructStateGas fork b = 0 := by
  simp [selfdestructStateGas, not_glamsterdam]

/-- An instruction takes `cost` of the frame it starts from on each run that succeeds without an
exceptional halt: those that leave no error, or REVERT's. -/
abbrev TakesUnlessHalt (run : Evm fork Nat → Except EvmError (Evm fork Nat))
    (cost : Evm fork Nat → Int) : Prop :=
  ∀ evm after, run evm = .ok after → (after.error = none ∨ after.error = some .revert) →
    (after.gas : Int) = evm.gas - cost evm

theorem bind_error {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {e : ε}
    (h : x >>= g = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ g a = .error e := by
  cases x <;> simp_all [bind, Except.bind]

theorem chargeGas_error {evm : Evm fork Nat} {n : Nat} {e : EvmError}
    (h : chargeGas evm n = .error e) : e = .outOfGas := by
  rcases bind_error h with h | ⟨_, -, h⟩
  · simp only [GasMeter.charge] at h; split at h <;> cases h; rfl
  · cases h

theorem chargeStateGas_error {evm : Evm fork Nat} {n : Nat} {e : EvmError}
    (h : chargeStateGas evm n = .error e) : e = .outOfGas := by
  rcases bind_error h with h | ⟨_, -, h⟩
  · simp only [GasMeter.chargeState] at h; split at h <;> cases h; rfl
  · cases h

theorem mapError_state {α : Type} {x : Except EthLib.Execution.State.StateError α} {e : EvmError}
    (h : x.mapError EvmError.state = .error e) : e ≠ .revert := by
  rintro rfl
  cases x <;> simp [Except.mapError] at h

theorem chargeStateGas_nat {evm after : Evm fork Nat} {n : Nat}
    (h : chargeStateGas evm n = .ok after) : (after.gas : Int) = evm.gas - n := by
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact charge_nat (amount := n) h1

theorem sstoreStep_takes [Early fork] :
    TakesUnlessHalt (sstoreStep (fork := fork)) fun evm =>
      (sstoreExpr fork).eval (envOf (addressOperand .sstore) evm 0) := by
  intro evm after h hok
  unfold sstoreStep at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨⟨word, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s1, rfl, hs1⟩ := popWord_frame h1
  obtain ⟨⟨new, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨s2, rfl, hs2⟩ := popWord_frame h2
  clear h1 h2
  dsimp only at hs2 h
  split at h
  · cases h
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
  · obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
    obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
    split at h
    · cases h
    obtain ⟨state, -, h⟩ := bind_ok_iff.mp h
    cases h
    simp only [accessStorageKey_eq] at h4
    have g4 := chargeGas_nat h4
    have g5 := chargeStateGas_nat h5
    rw [show (advance { e5 with state, substate := { e5.substate with
      refundCounter := e5.substate.refundCounter +
        sstoreRefund fork _ _ new } }).gas = e5.gas from rfl, g5, g4]
    dsimp only
    rw [sstore_eval (by rw [hs1, hs2]), sstoreStateGas_eq]
    simp only [refillStateGas, recordStorageRead, GasMeter.refill, coldSlot]
    omega
  · simp only [id, exceptionalHalt, reduceCtorEq, Option.some.injEq, false_or] at hok
    subst hok
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd (chargeGas_error he) (by decide)
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd (chargeStateGas_error he) (by decide)
    split at he
    · cases he
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd rfl (mapError_state he)
    · cases he

theorem selfdestructCreatesAccount_record (tx : EthLib.Execution.State.TransactionState)
    (a o b : Address) :
    selfdestructCreatesAccount fork (tx.recordAccountRead a) o b =
      selfdestructCreatesAccount fork tx o b := rfl

theorem selfdestruct_eval [Early fork] {evm : Evm fork Nat} {w : U256} {rest : List U256}
    (hs : evm.stack.val = w :: rest) :
    (selfdestructExpr fork).eval (envOf (addressOperand .selfdestruct) evm 0) =
      (selfdestructCost fork (coldAccount evm (toAddressMasked w))
        (selfdestructCreatesAccount fork evm.state evm.message.currentTarget
          (toAddressMasked w)) : Int) := by
  have hb' : .berlin ≤ fork → .spuriousDragon ≤ fork := fun h => from_earlier h
  have hs' : .spuriousDragon ≤ fork → .tangerineWhistle ≤ fork := fun h => from_earlier h
  simp only [selfdestructCreatesAccount, selfdestructCost, selfdestructExpr, selfdestructBaseCost,
    selfdestructNewAccountCost, accountAccessCost,
    ge_iff_le, not_glamsterdam, coldAccount]
  by_cases hsd : .spuriousDragon ≤ fork
  · have htw := hs' hsd
    by_cases hb : .berlin ≤ fork <;>
      simp only [hsd, htw, hb, ↓reduceIte, Expr.eval, envOf, Term.value, Fn.value, addressOperand,
        beq_self_eq_true, addressOf_mod, hs, List.getD_cons_zero, addressOf_toNat, addressOf_this,
        bit, ofBool, true_and, false_and] <;>
      by_cases hc : toAddressMasked w ∈ evm.substate.accessedAddresses <;>
      by_cases hd : evm.state.isAccountAlive (toAddressMasked w) <;>
      by_cases hz : (evm.state.getAccount evm.message.currentTarget).balance = 0#256 <;>
      simp [hc, hd, hz, toNat_eq_zero_iff]
  · have hb : ¬.berlin ≤ fork := fun h => hsd (hb' h)
    by_cases htw : .tangerineWhistle ≤ fork <;>
      simp only [hsd, htw, hb, ↓reduceIte, Expr.eval, envOf, Term.value, Fn.value, addressOperand,
        beq_self_eq_true, addressOf_mod, hs, List.getD_cons_zero, addressOf_toNat,
        bit, ofBool, false_and] <;>
      by_cases hd : evm.state.accountExists (toAddressMasked w) <;> simp [hd]

theorem selfdestructStep_takes [Early fork] :
    TakesUnlessHalt (selfdestructStep fork) fun evm =>
      (selfdestructExpr fork).eval (envOf (addressOperand .selfdestruct) evm 0) := by
  intro evm after h hok
  unfold selfdestructStep at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popWord_frame h1
  clear h1
  simp only [accessAddress_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
  · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
    unfold finishSelfdestruct at h
    split at h
    · cases h
    obtain ⟨st, -, h⟩ := bind_ok_iff.mp h
    cases h
    show (e3.gas : Int) = _
    rw [chargeStateGas_nat h3, chargeGas_nat h2]
    dsimp only
    rw [selfdestruct_eval hs, selfdestructStateGas_eq]
    simp only [recordAccountRead, selfdestructCreatesAccount_record, coldAccount]
    omega
  · simp only [id, exceptionalHalt, reduceCtorEq, Option.some.injEq, false_or] at hok
    subst hok
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd (chargeGas_error he) (by decide)
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd (chargeStateGas_error he) (by decide)
    unfold finishSelfdestruct at he
    split at he
    · cases he
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd rfl (mapError_state he)
    · cases he

/-! ## EXTCODECOPY -/

/-- The growth of memory over one range of size not 0, for a memory of whole words. -/
theorem mem_arith (m x : Nat) (hm : m % 32 = 0) :
    memPrice (Max.max ((m : Int) / 32) (-(-(x : Int) / 32))) - memPrice ((m : Int) / 32) =
      ((if ceil32 x ≤ ceil32 m then 0
        else memoryGasCost (ceil32 x) - memoryGasCost (ceil32 m) + 0 : Nat) : Int) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = 32 * a := ⟨m / 32, by omega⟩
  have hb : ceil32 x = 32 * ((x + 31) / 32) := by
    simp only [ceil32, wordCount, Nat.ceilDiv, WORD_BYTES]; omega
  have ha : ceil32 (32 * a) = 32 * a := by
    simp only [ceil32, wordCount, Nat.ceilDiv, WORD_BYTES]; omega
  generalize hbdef : (x + 31) / 32 = b at hb
  have hx : -(-(x : Int) / 32) = (b : Int) := by omega
  have hwa : wordCount (32 * a) = a := by
    simp only [wordCount, Nat.ceilDiv, WORD_BYTES]; omega
  have hwb : wordCount (32 * b) = b := by
    simp only [wordCount, Nat.ceilDiv, WORD_BYTES]; omega
  rw [hx, hb, ha, show ((32 * a : Nat) : Int) / 32 = (a : Int) by omega]
  simp only [memoryGasCost, hwa, hwb, MEMORY_PER_WORD, memPrice, Nat.pow_two]
  have hA : ((a : Int) * a) = ((a * a : Nat) : Int) := (Int.natCast_mul a a).symm
  have hB : ((b : Int) * b) = ((b * b : Nat) : Int) := (Int.natCast_mul b b).symm
  by_cases hab : b ≤ a
  · have : Max.max (a : Int) b = a := by omega
    rw [this]
    simp only [show 32 * b ≤ 32 * a by omega, ↓reduceIte]
    omega
  · have : Max.max (a : Int) b = b := by omega
    have hle : a * a ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    rw [this, hA, hB]
    simp only [show ¬32 * b ≤ 32 * a by omega, ↓reduceIte]
    generalize a * a = A at hle ⊢
    generalize b * b = B at hle ⊢
    have : A / 512 ≤ B / 512 := Nat.div_le_div_right hle
    omega

/-- The growth of memory over one range, for a memory of whole words. -/
theorem mem_one (env : Env) (o s : Term) (start size : U256) (ho : env o = start.toNat)
    (hs : env s = size.toNat) (hm : env .msize % 32 = 0) :
    (Expr.mem [(.term o, .term s)]).eval env =
      (extendMemory (env .msize) [(start, size)]).cost := by
  simp only [Expr.eval, Expr.memWords, ho, hs]
  by_cases hz : size = 0#256
  · subst hz
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Int.natCast_zero, ne_eq, not_true_eq_false,
      ↓reduceIte]
    rw [Int.max_eq_left (by omega)]
    simp [extendMemory]
  · have hz' : (size.toNat : Int) ≠ 0 := by
      rw [ne_eq, Int.ofNat_eq_zero, toNat_eq_zero_iff]; exact hz
    have hz0 : ¬size = 0 := hz
    simp only [hz', ne_eq, not_false_eq_true, ↓reduceIte]
    rw [show ((start.toNat : Int) + size.toNat) = ((start.toNat + size.toNat : Nat) : Int) by
      rw [Int.natCast_add], mem_arith _ _ hm]
    simp only [extendMemory, hz0, ↓reduceIte]
    split <;> rfl

/-- `3 × ⌈size / 32⌉`, the price of the words that a copy of `size` bytes moves. -/
theorem copy_eval (n : Nat) :
    3 * -(-(n : Int) / 32) = ((OPCODE_COPY_PER_WORD * wordCount n : Nat) : Int) := by
  simp only [OPCODE_COPY_PER_WORD, wordCount, Nat.ceilDiv, WORD_BYTES]; omega

/-- The value of `extcodecopyExpr` is EthLib's price, in a frame whose memory is whole words. -/
theorem extcodecopy_eval [Early fork] {evm : Evm fork Nat} {w start offset size : U256}
    {rest : List U256} (hm : evm.memory.size % 32 = 0)
    (hs : evm.stack.val = w :: start :: offset :: size :: rest) :
    (extcodecopyExpr fork).eval (envOf (addressOperand .extcodecopy) evm 0) =
      ((externalBaseCost fork (coldAccount evm (toAddressMasked w)) +
        OPCODE_COPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost : Nat) : Int) := by
  have hev : (extcodecopyExpr fork).eval (envOf (addressOperand .extcodecopy) evm 0) =
      (accountPrice fork (externalBaseCost fork)).eval
        (envOf (addressOperand .extcodecopy) evm 0) +
      3 * -(-(size.toNat : Int) / 32) +
      (Expr.mem [(.term (.operand 1), .term (.operand 3))]).eval
        (envOf (addressOperand .extcodecopy) evm 0) := by
    simp only [extcodecopyExpr, Expr.eval, envOf, Term.value, addressOperand, hs,
      List.getD_cons_succ, List.getD_cons_zero]
    rfl
  rw [hev, accountPrice_eval rfl externalBaseCost_berlin hs, copy_eval,
    mem_one (envOf (addressOperand .extcodecopy) evm 0) (.operand 1) (.operand 3) start size
      (by simp [envOf, Term.value, addressOperand, hs])
      (by simp [envOf, Term.value, addressOperand, hs]) hm]
  simp only [envOf, Term.value]
  push_cast
  omega

/-- EXTCODECOPY takes `extcodecopyExpr` from a frame whose memory is whole words. -/
theorem extcodecopyStep_takes [Early fork] (evm after : Evm fork Nat) (hm : evm.memory.size % 32 = 0)
    (h : extcodecopyStep evm = .ok after) :
    (after.gas : Int) = evm.gas -
      (extcodecopyExpr fork).eval (envOf (addressOperand .extcodecopy) evm 0) := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s1, rfl, hs1⟩ := popWord_frame h1
  obtain ⟨⟨start, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨s2, rfl, hs2⟩ := popWord_frame h2
  obtain ⟨⟨offset, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨s3, rfl, hs3⟩ := popWord_frame h3
  obtain ⟨⟨size, e4⟩, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨s4, rfl, hs4⟩ := popWord_frame h4
  clear h1 h2 h3 h4
  dsimp only at hs2 hs3 hs4
  simp only [accessAddress_eq] at h
  obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨e6, h6, h⟩ := bind_ok_iff.mp h5
  cases h
  show (e6.gas : Int) = _
  rw [chargeGas_nat h6, extcodecopy_eval hm (by rw [hs1, hs2, hs3, hs4])]

/-- A step of an opcode whose instruction is `run` starts no child, so the opcode pays what `run`
takes on each run from a memory of whole words that does not halt exceptionally. -/
theorem means_of_run {op : Op} {e : Expr} (since : op.since ≤ fork)
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (hrun : instruction (Meter := Nat) fork op = some run)
    (hc : ∀ evm after, evm.memory.size % 32 = 0 → run evm = .ok after →
      (after.error = none ∨ after.error = some .revert) →
      (after.gas : Int) = evm.gas - e.eval (envOf (addressOperand op) evm 0)) :
    Means fork op e := by
  refine ⟨since, ?_, ?_⟩
  · intro evm after hpc hop hm hstep herr
    have hb : burned (stepWithCharges fork evm).2 = 0 := by
      simp only [stepWithCharges, stepWith, hpc, dite_true, hop, hrun]; rfl
    rw [hb]
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a =>
      simp only [hr, Functor.map, Except.map] at hstep
      cases hstep
      exact hc evm _ hm hr herr
  · intro evm caller message resume hpc hop _ hstep
    simp only [step, stepWith, hpc, dite_true, hop, hrun] at hstep
    cases hr : run evm with
    | error e => simp only [hr, Functor.map, Except.map, id] at hstep; cases hstep
    | ok a => simp only [hr, Functor.map, Except.map] at hstep; cases hstep

end StateCosts

/-! ## The costs -/

open StateCosts

/-- Each cost is what EthLib's interpreter takes at a fork that has the opcode. -/
theorem stateCost_means [Early fork] {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : stateCost fork op = some e) : Means fork op e := by
  cases op <;> simp only [stateCost, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact means_of_instruction since ⟨_, rfl, balanceStep_takes⟩
  · exact means_of_instruction since ⟨_, rfl, extcodesizeStep_takes⟩
  · exact means_of_run since rfl fun evm after hm h _ => extcodecopyStep_takes evm after hm h
  · exact means_of_instruction since ⟨_, by instruction_from since, extcodehashStep_takes⟩
  · exact means_of_instruction since ⟨_, rfl, sloadStep_takes⟩
  · exact means_of_run since rfl fun evm after _ h herr => sstoreStep_takes evm after h herr
  · exact means_of_run since rfl fun evm after _ h herr => selfdestructStep_takes evm after h herr

theorem stateCost_wellFormed {op : Op} {e : Expr} (h : stateCost fork op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  cases op <;> simp only [stateCost, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [accountPrice, slotPrice, extcodecopyExpr, sstoreExpr, selfdestructExpr] <;>
    split_ifs <;>
    simp [accountAccess, slotAccess, Expr.WellFormed, Expr.RangesWellFormed, Term.WellFormed, inputs]

/-! ## Error conditions

Each opcode halts exactly when its gas is short of its cost or its own condition holds. A step that
goes on keeps the frame's error, so `HaltsIff` reads only frames that hold no error yet. -/

namespace StateCosts

/-- A run that fails only with an error that aborts, or goes on with the frame's error. -/
def Clean (r : Except EvmError (Evm fork Nat)) (err : Option EvmError) : Prop :=
  (∃ e, r = .error e ∧ e.aborts = true) ∨ ∃ after, r = .ok after ∧ after.error = err

theorem haltsIff_of_run {op : Op} {need cond : Expr} (since : op.since ≤ fork)
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (hrun : instruction (Meter := Nat) fork op = some run) (takes : Nat)
    (htakes : ∀ imm, ∃ l, op.stackWords imm = some (takes, l))
    (hA : ∀ evm after, evm.memory.size % 32 = 0 → run evm = .ok after →
      (after.error = none ∨ after.error = some .revert) →
      (need.eval (envOf (addressOperand op) evm 0) ≤ evm.gas ∧
        cond.eval (envOf (addressOperand op) evm 0) = 0))
    (hB : ∀ evm, evm.memory.size % 32 = 0 → takes ≤ evm.stack.val.length →
      need.eval (envOf (addressOperand op) evm 0) ≤ evm.gas →
      cond.eval (envOf (addressOperand op) evm 0) = 0 → Clean (run evm) evm.error) :
    HaltsIff fork op need cond := by
  refine ⟨since, ?_⟩
  intro evm hpc hop hm herr hfits hab
  obtain ⟨t, l, hw, ht, -⟩ := hfits
  obtain ⟨l', hw'⟩ := htakes (immediateByte evm.code evm.pc)
  rw [hw'] at hw
  cases hw
  have hstep : step fork evm = (StepResult.next <$> run evm) := by
    simp only [step, stepWith, hpc, dite_true, hop, hrun, id]
  rw [hstep] at hab ⊢
  cases hr : run evm with
  | error e =>
    have ha := hab e (by simp [hr, Functor.map, Except.map])
    simp only [Functor.map, Except.map]
    refine iff_of_true (.inl ⟨e, rfl, ha⟩) ?_
    by_contra hn
    simp only [not_or, not_lt, ne_eq, Decidable.not_not] at hn
    rcases hB evm hm ht hn.1 hn.2 with ⟨e', he', hab'⟩ | ⟨_, he', -⟩
    · rw [hr] at he'; cases he'; simp [ha] at hab'
    · rw [hr] at he'; cases he'
  | ok after =>
    simp only [Functor.map, Except.map]
    by_cases hc : after.error = none ∨ after.error = some .revert
    · refine iff_of_false ?_ ?_
      · rintro (⟨e, he, -⟩ | ⟨a, e, ha, hae, hne⟩)
        · cases he
        · cases ha; rcases hc with hc | hc <;> rw [hc] at hae <;> cases hae; exact hne rfl
      · have := hA evm after hm hr hc
        omega
    · have hsome : ∃ e, after.error = some e ∧ e ≠ .revert := by
        cases h : after.error with
        | none => exact absurd (.inl h) hc
        | some e => exact ⟨e, rfl, fun h' => hc (.inr (by rw [h, h']))⟩
      obtain ⟨e, he, hne⟩ := hsome
      refine iff_of_true (.inr ⟨after, e, rfl, he, hne⟩) ?_
      by_contra hn
      simp only [not_or, not_lt, ne_eq, Decidable.not_not] at hn
      rcases hB evm hm ht hn.1 hn.2 with ⟨e', he', -⟩ | ⟨a, he', hae⟩
      · rw [hr] at he'; cases he'
      · rw [hr] at he'; cases he'; rw [hae, herr] at he; cases he

theorem ok_bind {ε α β : Type} (x : α) (g : α → Except ε β) :
    (Except.ok x : Except ε α) >>= g = g x := rfl

theorem popWord_of_pos {evm : Evm fork Nat} (h : 0 < evm.stack.val.length) :
    ∃ x s, evm.stack.val = x :: s.val ∧ popWord evm = .ok (x, { evm with stack := s }) := by
  rcases hstack : evm.stack with ⟨_ | ⟨x, rest⟩, hl⟩
  · simp [hstack] at h
  ·
    refine ⟨x, ⟨rest, Nat.le_of_succ_le hl⟩, rfl, ?_⟩
    simp [popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure]

theorem chargeGas_ok {evm : Evm fork Nat} {n : Nat} (h : n ≤ evm.gas) :
    chargeGas evm n = .ok { evm with gas := evm.gas - n } := by
  simp [chargeGas, GasMeter.charge, Nat.not_lt.mpr h, bind, Except.bind, pure, Except.pure]

theorem pushWord_ok {evm : Evm fork Nat} {x : U256} (h : evm.stack.val.length < STACK_LIMIT) :
    pushWord evm x = .ok { evm with stack := ⟨x :: evm.stack.val, h⟩ } := by
  simp [pushWord, Stack.push, Nat.ne_of_lt h, bind, Except.bind, pure, Except.pure]

theorem balanceStep_clean [Early fork] (evm : Evm fork Nat) (ht : 1 ≤ evm.stack.val.length)
    (hneed : (accountPrice fork (balanceCost fork)).eval (envOf (addressOperand .balance) evm 0) ≤ evm.gas) :
    Clean (balanceStep evm) evm.error := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  have hlen : s.val.length < STACK_LIMIT := by
    have := evm.stack.property; rw [hs] at this; simp only [List.length_cons] at this
    exact this
  rw [accountPrice_eval rfl balanceCost_berlin hs] at hneed
  unfold balanceStep
  rw [h1]
  simp only [ok_bind, accessAddress_eq]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind]
  rw [pushWord_ok hlen]
  exact .inr ⟨_, rfl, rfl⟩

theorem clean_mapError {α : Type} {x : Except EthLib.Execution.State.StateError α}
    {g : α → Except EvmError (Evm fork Nat)} {err : Option EvmError}
    (hg : ∀ a, Clean (g a) err) : Clean (x.mapError EvmError.state >>= g) err := by
  cases x with
  | error e => exact .inl ⟨_, rfl, rfl⟩
  | ok a => exact hg a

theorem pop_lt {evm : Evm fork Nat} {w : U256} {s : Stack} (hs : evm.stack.val = w :: s.val) :
    s.val.length < STACK_LIMIT := by
  have := evm.stack.property; rw [hs] at this; simp only [List.length_cons] at this
  exact this

theorem extcodesizeStep_clean [Early fork] (evm : Evm fork Nat) (ht : 1 ≤ evm.stack.val.length)
    (hneed : (accountPrice fork (externalBaseCost fork)).eval (envOf (addressOperand .extcodesize) evm 0) ≤ evm.gas) :
    Clean (extcodesizeStep evm) evm.error := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  rw [accountPrice_eval rfl externalBaseCost_berlin hs] at hneed
  unfold extcodesizeStep
  rw [h1]
  simp only [ok_bind, accessAddress_eq]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind]
  refine clean_mapError fun code => ?_
  rw [pushWord_ok (pop_lt hs)]
  exact .inr ⟨_, rfl, rfl⟩

theorem extcodehashStep_clean [Early fork] (evm : Evm fork Nat) (ht : 1 ≤ evm.stack.val.length)
    (hneed : (accountPrice fork (extcodehashCost fork)).eval (envOf (addressOperand .extcodehash) evm 0) ≤ evm.gas) :
    Clean (extcodehashStep evm) evm.error := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  rw [accountPrice_eval rfl extcodehashCost_berlin hs] at hneed
  unfold extcodehashStep
  rw [h1]
  simp only [ok_bind, accessAddress_eq]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind]
  rw [pushWord_ok (pop_lt hs)]
  exact .inr ⟨_, rfl, rfl⟩

theorem sloadStep_clean (evm : Evm fork Nat) (ht : 1 ≤ evm.stack.val.length)
    (hneed : (slotPrice fork).eval (envOf (addressOperand .sload) evm 0) ≤ evm.gas) :
    Clean (sloadStep evm) evm.error := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  rw [slotPrice_eval hs] at hneed
  unfold sloadStep
  rw [h1]
  simp only [ok_bind, accessStorageKey_eq]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind]
  rw [pushWord_ok (pop_lt hs)]
  exact .inr ⟨_, rfl, rfl⟩

theorem extcodecopyStep_clean [Early fork] (evm : Evm fork Nat) (ht : 4 ≤ evm.stack.val.length)
    (hm : evm.memory.size % 32 = 0)
    (hneed : (extcodecopyExpr fork).eval (envOf (addressOperand .extcodecopy) evm 0) ≤ evm.gas) :
    Clean (extcodecopyStep evm) evm.error := by
  obtain ⟨w, s1, hs1, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  obtain ⟨start, s2, hs2, h2⟩ := popWord_of_pos (evm := { evm with stack := s1 })
    (by simp only [hs1, List.length_cons] at ht ⊢; omega)
  dsimp only at hs2
  obtain ⟨offset, s3, hs3, h3⟩ := popWord_of_pos (evm := { evm with stack := s2 })
    (by simp only [hs1, hs2, List.length_cons] at ht ⊢; omega)
  dsimp only at hs3
  obtain ⟨size, s4, hs4, h4⟩ := popWord_of_pos (evm := { evm with stack := s3 })
    (by simp only [hs1, hs2, hs3, List.length_cons] at ht ⊢; omega)
  dsimp only at hs4 h2 h3 h4
  rw [extcodecopy_eval hm (by rw [hs1, hs2, hs3, hs4])] at hneed
  unfold extcodecopyStep
  rw [h1]
  simp only [ok_bind]
  rw [h2]
  simp only [ok_bind]
  rw [h3]
  simp only [ok_bind]
  rw [h4]
  simp only [ok_bind, accessAddress_eq, chargeGasAndMemory]
  rw [chargeGas_ok (by exact_mod_cast hneed)]
  simp only [ok_bind, pure, Except.pure]
  refine clean_mapError fun code => ?_
  exact .inr ⟨_, rfl, rfl⟩

theorem clean_keepReads {evm : Evm fork Nat} {rest : Except EvmError (Evm fork Nat)}
    {err : Option EvmError} (h : Clean rest err) : Clean (keepReads evm id rest) err := by
  rcases h with ⟨e, rfl, he⟩ | ⟨a, rfl, ha⟩
  · exact .inl ⟨e, by simp [keepReads, he], he⟩
  · exact .inr ⟨a, rfl, ha⟩

theorem chargeGas_message {evm after : Evm fork Nat} {n : Nat}
    (h : chargeGas evm n = .ok after) : after.message = evm.message := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

theorem chargeStateGas_message {evm after : Evm fork Nat} {n : Nat}
    (h : chargeStateGas evm n = .ok after) : after.message = evm.message := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h; rfl

theorem chargeStateGas_zero (evm : Evm fork Nat) :
    chargeStateGas evm 0 = .ok { evm with gas := evm.gas - 0 } := by
  simp [chargeStateGas, GasMeter.chargeState, bind, Except.bind, pure, Except.pure]

theorem sstoreCond_eval (evm : Evm fork Nat) :
    (sstoreCond fork).eval (envOf (addressOperand .sstore) evm 0) = 0 ↔
      (.istanbul ≤ fork → 2300 < evm.gas) ∧ evm.message.isStatic = false := by
  by_cases hi : .istanbul ≤ fork <;> by_cases hg : (evm.gas : Int) ≤ 2300 <;>
    cases h : evm.message.isStatic <;>
    simp [sstoreCond, hi, Expr.eval, envOf, Term.value, bit, ofBool, h, hg] <;> omega

theorem selfdestructCond_eval (evm : Evm fork Nat) :
    selfdestructCond.eval (envOf (addressOperand .selfdestruct) evm 0) = 0 ↔
      evm.message.isStatic = false := by
  cases h : evm.message.isStatic <;>
    simp [selfdestructCond, Expr.eval, envOf, Term.value, bit, h]

/-- An SSTORE that goes on without an exceptional halt passed the stipend and static checks. -/
theorem sstoreStep_checks [Early fork] {evm after : Evm fork Nat} (h : sstoreStep evm = .ok after)
    (hok : after.error = none ∨ after.error = some .revert) :
    (.istanbul ≤ fork → 2300 < evm.gas) ∧ evm.message.isStatic = false := by
  unfold sstoreStep at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨⟨word, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s1, rfl, hs1⟩ := popWord_frame h1
  obtain ⟨⟨new, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨s2, rfl, hs2⟩ := popWord_frame h2
  clear h1 h2
  dsimp only at hs2 h
  split at h
  · cases h
  rename_i hstip
  simp only [GasMeter.gasLeft, CALL_STIPEND, ge_iff_le, not_and, not_le] at hstip
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
  · obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
    obtain ⟨e5, h5, h⟩ := bind_ok_iff.mp h
    split at h
    · cases h
    rename_i hstat
    rw [chargeStateGas_message h5, chargeGas_message h4] at hstat
    exact ⟨hstip, by simpa [refillStateGas, recordStorageRead, accessStorageKey_eq] using hstat⟩
  · simp only [id, exceptionalHalt, reduceCtorEq, Option.some.injEq, false_or] at hok
    subst hok
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd (chargeGas_error he) (by decide)
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd (chargeStateGas_error he) (by decide)
    split at he
    · cases he
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd rfl (mapError_state he)
    · cases he

theorem sstoreStep_clean [Early fork] (evm : Evm fork Nat) (ht : 2 ≤ evm.stack.val.length)
    (hneed : (sstoreExpr fork).eval (envOf (addressOperand .sstore) evm 0) ≤ evm.gas)
    (hstip : .istanbul ≤ fork → 2300 < evm.gas) (hstat : evm.message.isStatic = false) :
    Clean (sstoreStep evm) evm.error := by
  obtain ⟨word, s1, hs1, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  obtain ⟨new, s2, hs2, h2⟩ := popWord_of_pos (evm := { evm with stack := s1 })
    (by simp only [hs1, List.length_cons] at ht ⊢; omega)
  dsimp only at hs2 h2
  rw [sstore_eval (by rw [hs1, hs2])] at hneed
  unfold sstoreStep
  simp only [not_glamsterdam, false_and, ite_false]
  rw [h1]
  simp only [ok_bind]
  rw [h2]
  simp only [ok_bind]
  split
  · rename_i hc
    have := hstip hc.1
    simp only [GasMeter.gasLeft, CALL_STIPEND] at hc
    omega
  apply clean_keepReads
  simp only [accessStorageKey_eq, sstoreStateGas_eq]
  rw [chargeGas_ok (by simpa [refillStateGas, recordStorageRead, GasMeter.refill] using hneed)]
  simp only [ok_bind]
  rw [chargeStateGas_zero]
  simp only [ok_bind, refillStateGas, recordStorageRead]
  simp only [hstat, Bool.false_eq_true, ↓reduceIte]
  refine clean_mapError fun st => ?_
  exact .inr ⟨_, rfl, rfl⟩

/-- A SELFDESTRUCT that goes on without an exceptional halt passed the static check. -/
theorem selfdestructStep_checks [Early fork] {evm after : Evm fork Nat}
    (h : selfdestructStep fork evm = .ok after)
    (hok : after.error = none ∨ after.error = some .revert) : evm.message.isStatic = false := by
  unfold selfdestructStep at h
  simp only [not_glamsterdam, false_and, ite_false] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, rfl, hs⟩ := popWord_frame h1
  clear h1
  simp only [accessAddress_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, -, rfl⟩
  · obtain ⟨e2, h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
    unfold finishSelfdestruct at h
    split at h
    · cases h
    rename_i hstat
    rw [chargeStateGas_message h3, chargeGas_message h2] at hstat
    simpa [recordAccountRead] using hstat
  · simp only [id, exceptionalHalt, reduceCtorEq, Option.some.injEq, false_or] at hok
    subst hok
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd (chargeGas_error he) (by decide)
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd (chargeStateGas_error he) (by decide)
    unfold finishSelfdestruct at he
    split at he
    · cases he
    rcases bind_error he with he | ⟨_, -, he⟩
    · exact absurd rfl (mapError_state he)
    · cases he

theorem selfdestructStep_clean [Early fork] (evm : Evm fork Nat) (ht : 1 ≤ evm.stack.val.length)
    (hneed : (selfdestructExpr fork).eval (envOf (addressOperand .selfdestruct) evm 0) ≤ evm.gas)
    (hstat : evm.message.isStatic = false) :
    Clean (selfdestructStep fork evm) evm.error := by
  obtain ⟨w, s, hs, h1⟩ := popWord_of_pos (evm := evm) (by omega)
  rw [selfdestruct_eval hs] at hneed
  unfold selfdestructStep
  simp only [not_glamsterdam, false_and, ite_false]
  rw [h1]
  simp only [ok_bind, accessAddress_eq, checkGas,
    not_glamsterdam, false_and, ite_false]
  simp only [pure, Except.pure, ok_bind]
  apply clean_keepReads
  rw [chargeGas_ok (by simpa [recordAccountRead, selfdestructCreatesAccount_record] using hneed)]
  simp only [ok_bind, selfdestructStateGas_eq]
  rw [chargeStateGas_zero]
  simp only [ok_bind, finishSelfdestruct, recordAccountRead, hstat, Bool.false_eq_true, ite_false]
  refine clean_mapError fun st => ?_
  exact .inr ⟨_, rfl, rfl⟩

end StateCosts

/-! ## The error conditions -/

/-- Each opcode of `stateHalt` halts, at a fork that has it, exactly when its gas is short or its
condition holds. -/
theorem stateHalt_iff [Early fork] {op : Op} {need cond : Expr} (since : op.since ≤ fork)
    (h : stateHalt fork op = some (need, cond)) : HaltsIff fork op need cond := by
  cases op <;> simp only [stateHalt, stateCost, Option.map_some, Option.map_none,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact haltsIff_of_run since (by instruction_from since) 1 (fun _ => ⟨1, rfl⟩)
      (fun evm after _ h _ => ⟨by
        have := balanceStep_takes evm after h; dsimp only at this; omega,
        by simp [Expr.eval]⟩)
      (fun evm _ ht hneed _ => balanceStep_clean evm ht hneed)
  · exact haltsIff_of_run since (by instruction_from since) 1 (fun _ => ⟨1, rfl⟩)
      (fun evm after _ h _ => ⟨by
        have := extcodesizeStep_takes evm after h; dsimp only at this; omega,
        by simp [Expr.eval]⟩)
      (fun evm _ ht hneed _ => extcodesizeStep_clean evm ht hneed)
  · exact haltsIff_of_run since (by instruction_from since) 4 (fun _ => ⟨0, rfl⟩)
      (fun evm after hm h _ => ⟨by have := extcodecopyStep_takes evm after hm h; omega,
        by simp [Expr.eval]⟩)
      (fun evm hm ht hneed _ => extcodecopyStep_clean evm ht hm hneed)
  · exact haltsIff_of_run since (by instruction_from since) 1 (fun _ => ⟨1, rfl⟩)
      (fun evm after _ h _ => ⟨by
        have := extcodehashStep_takes evm after h; dsimp only at this; omega,
        by simp [Expr.eval]⟩)
      (fun evm _ ht hneed _ => extcodehashStep_clean evm ht hneed)
  · exact haltsIff_of_run since (by instruction_from since) 1 (fun _ => ⟨1, rfl⟩)
      (fun evm after _ h _ => ⟨by
        have := sloadStep_takes evm after h; dsimp only at this; omega,
        by simp [Expr.eval]⟩)
      (fun evm _ ht hneed _ => sloadStep_clean evm ht hneed)
  · exact haltsIff_of_run since (by instruction_from since) 2 (fun _ => ⟨0, rfl⟩)
      (fun evm after _ h hok => ⟨by
        have := sstoreStep_takes evm after h hok; dsimp only at this; omega,
        (sstoreCond_eval evm).mpr (sstoreStep_checks h hok)⟩)
      (fun evm _ ht hneed hcond =>
        sstoreStep_clean evm ht hneed ((sstoreCond_eval evm).mp hcond).1
          ((sstoreCond_eval evm).mp hcond).2)
  · exact haltsIff_of_run since (by instruction_from since) 1 (fun _ => ⟨0, rfl⟩)
      (fun evm after _ h hok => ⟨by
        have := selfdestructStep_takes evm after h hok; dsimp only at this; omega,
        (selfdestructCond_eval evm).mpr (selfdestructStep_checks h hok)⟩)
      (fun evm _ ht hneed hcond =>
        selfdestructStep_clean evm ht hneed ((selfdestructCond_eval evm).mp hcond))

theorem stateHalt_wellFormed {op : Op} {need cond : Expr}
    (h : stateHalt fork op = some (need, cond)) :
    need.WellFormed ((inputs op).getD []).length ∧
      cond.WellFormed ((inputs op).getD []).length := by
  obtain ⟨e, he, hp⟩ := Option.map_eq_some_iff.mp h
  cases hp
  refine ⟨stateCost_wellFormed he, ?_⟩
  cases op <;> first
    | exact trivial
    | (simp only [sstoreCond, selfdestructCond]; split_ifs <;> simp [Expr.WellFormed, Term.WellFormed])
    | simp [selfdestructCond, Expr.WellFormed, Term.WellFormed]

end EvmComputer.Gas
