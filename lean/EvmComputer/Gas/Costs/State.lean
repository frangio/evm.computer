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
theorem popWord_frame {Meter : Type} {evm after : Evm fork Meter} {x : U256}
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

private theorem eval_num {env : Env} {n : Nat} : (Expr.num n).eval env = n := rfl
private theorem eval_term {env : Env} {t : Term} : (Expr.term t).eval env = env t := rfl
private theorem eval_add {env : Env} {a b : Expr} : (Expr.add a b).eval env = a.eval env + b.eval env := rfl
private theorem eval_sub {env : Env} {a b : Expr} : (Expr.sub a b).eval env = a.eval env - b.eval env := rfl
private theorem eval_mul {env : Env} {a b : Expr} : (Expr.mul a b).eval env = a.eval env * b.eval env := rfl
private theorem eval_divCeil {env : Env} {a b : Expr} : (Expr.divCeil a b).eval env = -(-a.eval env / b.eval env) := rfl
private theorem eval_ite {env : Env} {a c : Expr} :
    (Expr.ite a c).eval env = if c.eval env ≠ 0 then a.eval env else 0 := rfl
private theorem eval_eq {env : Env} {a b : Expr} : (Expr.eq a b).eval env = ofBool (a.eval env = b.eval env) := rfl
private theorem eval_ne {env : Env} {a b : Expr} : (Expr.ne a b).eval env = ofBool (a.eval env ≠ b.eval env) := rfl
private theorem eval_le {env : Env} {a b : Expr} : (Expr.le a b).eval env = ofBool (a.eval env ≤ b.eval env) := rfl
private theorem eval_and {env : Env} {a b : Expr} :
    (Expr.and a b).eval env = ofBool (a.eval env ≠ 0 ∧ b.eval env ≠ 0) := rfl
private theorem eval_or {env : Env} {a b : Expr} :
    (Expr.or a b).eval env = ofBool (a.eval env ≠ 0 ∨ b.eval env ≠ 0) := rfl
private theorem eval_not {env : Env} {a : Expr} : (Expr.not a).eval env = ofBool (a.eval env = 0) := rfl
private theorem eval_mem {env : Env} {ranges : List (Expr × Expr)} :
    (Expr.mem ranges).eval env =
      memPrice (Expr.memWords env ((env .msize : Int) / 32) ranges) - memPrice ((env .msize : Int) / 32) := rfl
private theorem memWords_nil {env : Env} {w : Int} : Expr.memWords env w [] = w := rfl
private theorem memWords_cons {env : Env} {w : Int} {o s : Expr} {rest : List (Expr × Expr)} :
    Expr.memWords env w ((o, s) :: rest) =
      Expr.memWords env (Max.max w (if s.eval env ≠ 0 then -(-(o.eval env + s.eval env) / 32) else 0)) rest := rfl

private theorem val_operand {addr : Nat → Bool} {evm : Evm fork Nat} {u i : Nat} :
    Term.value addr evm u (.operand i) =
      if addr i then (evm.stack.val.getD i 0).toNat % 2 ^ 160 else (evm.stack.val.getD i 0).toNat := rfl
private theorem val_this {addr : Nat → Bool} {evm : Evm fork Nat} {u : Nat} :
    Term.value addr evm u .this = evm.message.currentTarget.toNat := rfl
private theorem val_msize {addr : Nat → Bool} {evm : Evm fork Nat} {u : Nat} :
    Term.value addr evm u .msize = evm.memory.size := rfl
private theorem val_static {addr : Nat → Bool} {evm : Evm fork Nat} {u : Nat} :
    Term.value addr evm u .static = bit evm.message.isStatic := rfl
private theorem val_gasleft {addr : Nat → Bool} {evm : Evm fork Nat} {u : Nat} :
    Term.value addr evm u .gasleft = evm.gas := rfl
private theorem val_app {addr : Nat → Bool} {evm : Evm fork Nat} {u : Nat} {f : Fn} {a : Term} :
    Term.value addr evm u (.app f a) = f.value evm (a.value addr evm u) 0 := rfl
private theorem val_app2 {addr : Nat → Bool} {evm : Evm fork Nat} {u : Nat} {f : Fn} {a b : Term} :
    Term.value addr evm u (.app2 f a b) = f.value evm (a.value addr evm u) (b.value addr evm u) := rfl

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
    simp only [accountPrice, hb, accountAccess, eval_add, eval_num, eval_ite, eval_term, envOf,
      val_app, val_operand, hs, List.getD_cons_zero, ha, ↓reduceIte, Fn.value, addressOf_mod,
      addressOf_toNat, bit, accountAccessCost, coldAccount, true_and, GasCosts.WARM_ACCESS,
      not_glamsterdam]
    by_cases hc : toAddressMasked w ∈ evm.substate.accessedAddresses <;> simp [hc]
  · simp only [accountPrice, coldAccount, hb, false_and, decide_false, ↓reduceIte, eval_num]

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
    show (recordAccountRead e2 (toAddressMasked w)).gas = e2.gas from rfl, chargeGas_held h2]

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
    show (recordAccountRead e2 (toAddressMasked w)).gas = e2.gas from rfl, chargeGas_held h2]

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
    show (recordAccountRead e2 (toAddressMasked w)).gas = e2.gas from rfl, chargeGas_held h2]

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
  · simp only [slotPrice, hb, slotAccess, eval_add, eval_num, eval_ite, eval_term, envOf,
      val_app2, val_this, val_operand, Fn.value, addressOperand, Bool.false_eq_true, ↓reduceIte,
      hs, List.getD_cons_zero, keyOf_toNat, addressOf_this, bit, sloadCost, coldSlot, true_and,
      GasCosts.WARM_ACCESS, GasCosts.COLD_STORAGE_ACCESS]
    by_cases hc :
        U256.toBeBytes w ∈ evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅ <;>
      simp [hc]
  · simp only [slotPrice, coldSlot, hb, false_and, decide_false, ↓reduceIte, eval_num]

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
    chargeGas_held h2, slotPrice_eval hs]

/-! ## SSTORE and SELFDESTRUCT

These halt through `keepReads`, which turns an out-of-gas or a static write into a step that
succeeds with a halted frame of no gas. So they pay their cost only on a step that does not halt
exceptionally, the steps that `Means` covers. -/

theorem toNat_eq_zero_iff (x : U256) : x.toNat = 0 ↔ x = 0#256 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]

private theorem ofBool_ne_zero (p : Prop) [Decidable p] : (ofBool (decide p) ≠ 0) = p := by
  by_cases h : p <;> simp [h, ofBool]

private theorem bit_ne_zero (p : Prop) [Decidable p] : ((bit p : Int) ≠ 0) = p := by
  by_cases h : p <;> simp [h, bit]

/-- The values of the slot, and the new value, in a frame whose top words are the key and the new
value. -/
private theorem sstore_env {evm : Evm fork Nat} {word new : U256} {rest : List U256}
    (hs : evm.stack.val = word :: new :: rest) :
    (envOf (addressOperand .sstore) evm 0) (.app .original (.operand 0)) =
      (evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes).toNat ∧
    (envOf (addressOperand .sstore) evm 0) (.app .current (.operand 0)) =
      (evm.state.getStorage evm.message.currentTarget word.toBeBytes).toNat ∧
    (envOf (addressOperand .sstore) evm 0) (.operand 1) = new.toNat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [envOf, val_app, val_operand, Fn.value, addressOperand, Bool.false_eq_true, ↓reduceIte,
      hs, List.getD_cons_succ, List.getD_cons_zero, keyOf_toNat]

/-- The value of `sstoreExpr` in a frame whose top words are the key and the new value. -/
theorem sstore_eval [Early fork] {evm : Evm fork Nat} {word new : U256} {rest : List U256}
    (hs : evm.stack.val = word :: new :: rest) :
    (sstoreExpr fork).eval (envOf (addressOperand .sstore) evm 0) =
      (sstoreCost fork (evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes)
        (evm.state.getStorage evm.message.currentTarget word.toBeBytes) new
        (coldSlot evm word.toBeBytes) : Int) := by
  obtain ⟨ho, hc, hv⟩ := sstore_env hs
  have hk : (envOf (addressOperand .sstore) evm 0) (.app2 .coldSlot .this (.operand 0)) =
      bit (word.toBeBytes ∉ evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅) := by
    simp only [envOf, val_app2, val_this, val_operand, Fn.value, addressOperand, Bool.false_eq_true,
      ↓reduceIte, hs, List.getD_cons_zero, keyOf_toNat, addressOf_this]
  generalize evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes = o at ho ⊢
  generalize evm.state.getStorage evm.message.currentTarget word.toBeBytes = c at hc ⊢
  have e1 : ∀ x y : U256, ((x.toNat : Int) = y.toNat) = (x = y) := fun x y => by
    rw [Int.ofNat_inj, BitVec.toNat_inj]
  have e0 : ∀ x : U256, ((x.toNat : Int) = 0) = (x = 0) := fun x =>
    propext ((Int.natCast_eq_zero).trans (toNat_eq_zero_iff x))
  have e1' : ∀ x y : U256, ((x.toNat : Int) ≠ y.toNat) = (x ≠ y) := fun x y => by
    rw [ne_eq, e1, ne_eq]
  have e0' : ∀ x : U256, ((x.toNat : Int) ≠ 0) = (x ≠ 0) := fun x => by
    rw [ne_eq, e0, ne_eq]
  by_cases hb : .berlin ≤ fork
  · have hi : .istanbul ≤ fork := from_earlier hb
    simp only [sstoreExpr, hb, ↓reduceIte, eval_add, eval_num, eval_ite, eval_and, eval_eq, eval_ne,
      eval_term, ho, hc, hv, hk, Int.ofNat_zero, ofBool_ne_zero, bit_ne_zero, e1, e0, e1', e0',
      sstoreCost, sstoreCase, sstoreReadCost, sstoreResetCost, hi, not_glamsterdam, ge_iff_le,
      coldSlot, true_and, GasCosts.WARM_ACCESS, GasCosts.COLD_STORAGE_ACCESS, GasCosts.STORAGE_SET,
      GasCosts.COLD_STORAGE_WRITE]
    have hcold : (if word.toBeBytes ∉
        evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅ then ((2100 : Nat) : Int)
        else 0) =
        ((if decide (word.toBeBytes ∉
          evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅) = true then 2100
          else 0 : Nat) : Int) := by
      by_cases h6 : word.toBeBytes ∈
          evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅ <;> simp [h6]
    rw [hcold]
    generalize (if decide (word.toBeBytes ∉
      evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅) = true then 2100 else 0 : Nat) = k
    by_cases h1 : c = new
    · subst h1
      have hne : ¬((o = 0 ∧ c = 0) ∧ c ≠ 0) := fun ⟨⟨_, ha⟩, hb⟩ => hb ha
      simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false, and_false, Int.add_zero, Int.natCast_add]
      omega
    · by_cases h2 : o = c
      · subst h2
        by_cases h3 : o = 0
        · subst h3; simp only [h1, Ne.symm h1, ↓reduceIte, ne_eq, not_false_eq_true,
            not_true_eq_false, and_self, false_and, Int.add_zero, Int.natCast_add]; omega
        · simp only [h1, h3, ↓reduceIte, ne_eq, not_false_eq_true, not_true_eq_false, false_and,
            and_self, Int.add_zero, Int.natCast_add]; omega
      · have hne : ¬(o = 0 ∧ c = 0) := fun ⟨ha, hb⟩ => h2 (ha.trans hb.symm)
        simp only [h1, h2, hne, ↓reduceIte, ne_eq, not_false_eq_true, false_and, and_false,
          Int.add_zero, Int.natCast_add]; omega
  by_cases hi : .istanbul ≤ fork
  · simp only [sstoreExpr, hb, hi, ↓reduceIte, eval_add, eval_num, eval_ite, eval_and, eval_eq,
      eval_ne, eval_term, ho, hc, hv, Int.ofNat_zero, ofBool_ne_zero, e1, e0, e1', e0', coldSlot,
      false_and, sstoreCost, sstoreCase, sstoreReadCost, sstoreResetCost, sloadCost,
      not_glamsterdam, ge_iff_le, decide_false, Bool.false_eq_true, GasCosts.STORAGE_SET,
      GasCosts.COLD_STORAGE_WRITE]
    by_cases h1 : c = new
    · subst h1
      have hne : ¬((o = 0 ∧ c = 0) ∧ c ≠ 0) := fun ⟨⟨_, ha⟩, hb⟩ => hb ha
      simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false, and_false, Int.add_zero]
    · by_cases h2 : o = c
      · subst h2
        by_cases h3 : o = 0
        · subst h3; simp only [h1, Ne.symm h1, ↓reduceIte, ne_eq, not_false_eq_true,
            not_true_eq_false, and_self, false_and, Int.add_zero]; rfl
        · simp only [h1, h3, ↓reduceIte, ne_eq, not_false_eq_true, not_true_eq_false, false_and,
            and_self, Int.add_zero]; rfl
      · have hne : ¬(o = 0 ∧ c = 0) := fun ⟨ha, hb⟩ => h2 (ha.trans hb.symm)
        simp only [h1, h2, hne, ↓reduceIte, ne_eq, not_false_eq_true, false_and, and_false,
          Int.add_zero]
  · simp only [sstoreExpr, hb, hi, ↓reduceIte, eval_add, eval_num, eval_ite, eval_and, eval_eq,
      eval_ne, eval_term, hc, hv, Int.ofNat_zero, ofBool_ne_zero, e0, e0', coldSlot, false_and,
      sstoreCost, sstoreCase, sstoreResetCost, ge_iff_le, GasCosts.STORAGE_SET,
      GasCosts.COLD_STORAGE_WRITE]
    by_cases h4 : c = 0#256 <;> by_cases h5 : new = 0#256 <;>
      simp [h4, h5]

/-- The value of `sstoreRefundExpr` in a frame whose top words are the key and the new value. -/
theorem sstoreRefund_eval [Early fork] {evm : Evm fork Nat} {word new : U256} {rest : List U256}
    (hs : evm.stack.val = word :: new :: rest) :
    (sstoreRefundExpr fork).eval (envOf (addressOperand .sstore) evm 0) =
      sstoreRefund fork (evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes)
        (evm.state.getStorage evm.message.currentTarget word.toBeBytes) new := by
  obtain ⟨ho, hc, hv⟩ := sstore_env hs
  generalize evm.state.getStorageOriginal evm.message.currentTarget word.toBeBytes = o at ho ⊢
  generalize evm.state.getStorage evm.message.currentTarget word.toBeBytes = c at hc ⊢
  have e1 : ∀ x y : U256, ((x.toNat : Int) = y.toNat) = (x = y) := fun x y => by
    rw [Int.ofNat_inj, BitVec.toNat_inj]
  have e0 : ∀ x : U256, ((x.toNat : Int) = 0) = (x = 0) := fun x =>
    propext ((Int.natCast_eq_zero).trans (toNat_eq_zero_iff x))
  simp only [sstoreRefundExpr, sstoreRefund, sstoreCase, sstoreReadCost, sstoreResetCost, sloadCost, not_glamsterdam,
    ge_iff_le, ↓reduceIte, GasCosts.STORAGE_SET, GasCosts.WARM_ACCESS, GasCosts.COLD_STORAGE_WRITE,
    GasCosts.COLD_STORAGE_ACCESS]
  generalize storageClearRefund fork = r
  have hb' : .berlin ≤ fork → .istanbul ≤ fork := fun h => from_earlier h
  by_cases hi : .istanbul ≤ fork <;> by_cases hb : .berlin ≤ fork <;>
    try exact absurd (hb' hb) hi
  all_goals
    simp only [hb, hi, ↓reduceIte, eval_add, eval_sub, eval_num, eval_ite,
      eval_and, eval_eq, eval_ne, eval_term, ho, hc, hv, Int.ofNat_zero, ofBool_ne_zero, ne_eq, e1,
      e0, decide_eq_true_eq]
    by_cases h1 : o = 0 <;> by_cases h2 : c = 0 <;> by_cases h3 : new = 0 <;>
      by_cases h4 : o = new <;> by_cases h5 : c = new <;> subst_vars <;>
      simp_all [Int.sub_eq_add_neg, Int.add_comm]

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
    have e0' : (((evm.state.getAccount evm.message.currentTarget).balance.toNat : Int) ≠ 0) =
        ((evm.state.getAccount evm.message.currentTarget).balance ≠ 0#256) := by
      rw [ne_eq, Int.natCast_eq_zero, toNat_eq_zero_iff, ne_eq]
    by_cases hb : .berlin ≤ fork
    · simp only [hsd, htw, hb, ↓reduceIte, eval_add, eval_num, eval_ite, eval_and, eval_ne,
        eval_term, envOf, val_app, val_this, val_operand, Fn.value, addressOperand,
        beq_self_eq_true, addressOf_mod, hs, List.getD_cons_zero, addressOf_toNat, addressOf_this,
        Int.ofNat_zero, ofBool_ne_zero, bit_ne_zero, e0', true_and]
      have hcold : (if toAddressMasked w ∉ evm.substate.accessedAddresses then ((2600 : Nat) : Int)
          else 0) = ((if decide (toAddressMasked w ∉ evm.substate.accessedAddresses) = true then 2600
          else 0 : Nat) : Int) := by
        by_cases hc : toAddressMasked w ∈ evm.substate.accessedAddresses <;> simp [hc]
      rw [hcold]
      cases evm.state.isAccountAlive (toAddressMasked w) <;>
        by_cases hz : (evm.state.getAccount evm.message.currentTarget).balance = 0#256 <;>
        simp [hz, bit]
    · simp only [hsd, htw, hb, ↓reduceIte, eval_add, eval_num, eval_ite, eval_and, eval_ne,
        eval_term, envOf, val_app, val_this, val_operand, Fn.value, addressOperand,
        beq_self_eq_true, addressOf_mod, hs, List.getD_cons_zero, addressOf_toNat, addressOf_this,
        Int.ofNat_zero, ofBool_ne_zero, e0', false_and, decide_false, Bool.false_eq_true]
      cases evm.state.isAccountAlive (toAddressMasked w) <;>
        by_cases hz : (evm.state.getAccount evm.message.currentTarget).balance = 0#256 <;>
        simp [hz, bit]
  · have hb : ¬.berlin ≤ fork := fun h => hsd (hb' h)
    by_cases htw : .tangerineWhistle ≤ fork
    · simp only [hsd, htw, hb, ↓reduceIte, eval_add, eval_num, eval_ite, eval_not, eval_term,
        envOf, val_app, val_operand, Fn.value, addressOperand, beq_self_eq_true, addressOf_mod,
        hs, List.getD_cons_zero, addressOf_toNat, ofBool_ne_zero, false_and, decide_false,
        Bool.false_eq_true]
      cases evm.state.accountExists (toAddressMasked w) <;> simp [bit]
    · simp [hsd, htw, hb, eval_num]

/-- The value of `selfdestructRefundExpr`: the refund, unless the account is already deleted. -/
theorem selfdestructRefund_eval (evm : Evm fork Nat) :
    (selfdestructRefundExpr fork).eval (envOf (addressOperand .selfdestruct) evm 0) =
      ((if evm.message.currentTarget ∈ evm.substate.accountsToDelete then 0
        else selfdestructRefund fork : Nat) : Int) := by
  by_cases hl : .london ≤ fork
  · simp [selfdestructRefundExpr, selfdestructRefund, hl, eval_num]
  · by_cases hd : evm.message.currentTarget ∈ evm.substate.accountsToDelete <;>
      simp [selfdestructRefundExpr, selfdestructRefund, hl, hd, eval_ite, eval_num, eval_not,
        eval_term, envOf, val_app, val_this, Fn.value, addressOf_this, bit, ofBool]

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
  simp only [eval_mem, memWords_cons, memWords_nil, eval_term, ho, hs]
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
    simp only [extcodecopyExpr, eval_add, eval_mul, eval_divCeil, eval_num, eval_term, envOf,
      val_operand, addressOperand, hs, List.getD_cons_succ, List.getD_cons_zero]
    rfl
  rw [hev, accountPrice_eval rfl externalBaseCost_berlin hs, copy_eval,
    mem_one (envOf (addressOperand .extcodecopy) evm 0) (.operand 1) (.operand 3) start size
      (by simp only [envOf, val_operand, addressOperand, hs, List.getD_cons_succ,
        List.getD_cons_zero]; rfl)
      (by simp only [envOf, val_operand, addressOperand, hs, List.getD_cons_succ,
        List.getD_cons_zero]; rfl) hm]
  simp only [envOf, val_msize]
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

private theorem wf_ite {p : Prop} [Decidable p] {a b : Expr} {n : Nat}
    (ha : a.WellFormed n) (hb : b.WellFormed n) : (if p then a else b).WellFormed n := by
  split <;> assumption

private theorem accountPrice_wf (fork : Fork) (price : Bool → Nat) {n : Nat} (h : 0 < n) :
    (accountPrice fork price).WellFormed n :=
  wf_ite ⟨trivial, trivial, by decide, h⟩ trivial

private theorem slotPrice_wf (fork : Fork) : (slotPrice fork).WellFormed 1 :=
  wf_ite ⟨trivial, trivial, rfl, trivial, Nat.zero_lt_one⟩ trivial

private theorem extcodecopyExpr_wf (fork : Fork) : (extcodecopyExpr fork).WellFormed 4 :=
  ⟨⟨accountPrice_wf fork _ (by decide), trivial, (by decide : 3 < 4), trivial⟩,
    List.cons_ne_nil _ _, (by decide : 1 < 4), (by decide : 3 < 4), trivial⟩

private theorem sstoreExpr_wf (fork : Fork) : (sstoreExpr fork).WellFormed 2 :=
  have h0 : 0 < 2 := by decide
  have h1 : 1 < 2 := by decide
  have ho : Term.WellFormed 2 (.app .original (.operand 0)) := ⟨by decide, h0⟩
  have hc : Term.WellFormed 2 (.app .current (.operand 0)) := ⟨by decide, h0⟩
  have hf : fillsSlot.WellFormed 2 := ⟨⟨⟨ho, trivial⟩, hc, trivial⟩, h1, trivial⟩
  have hch : changesSlot.WellFormed 2 := ⟨⟨⟨ho, trivial⟩, ho, hc⟩, hc, h1⟩
  wf_ite
    ⟨⟨⟨trivial, trivial, rfl, trivial, h0⟩, trivial, hf⟩, trivial, hch⟩
    (wf_ite
      ⟨⟨trivial, trivial, hf⟩, trivial, hch⟩
      ⟨trivial, trivial, ⟨hc, trivial⟩, h1, trivial⟩)

private theorem selfdestructExpr_wf (fork : Fork) : (selfdestructExpr fork).WellFormed 1 :=
  have h0 : 0 < 1 := Nat.zero_lt_one
  wf_ite
    ⟨wf_ite ⟨trivial, trivial, by decide, h0⟩ trivial,
      trivial, ⟨by decide, h0⟩, ⟨by decide, trivial⟩, trivial⟩
    (wf_ite ⟨trivial, trivial, by decide, h0⟩ trivial)

theorem sstoreRefundExpr_wf (fork : Fork) : (sstoreRefundExpr fork).WellFormed 2 := by
  unfold sstoreRefundExpr
  split <;> simp [Expr.WellFormed, Term.WellFormed]

theorem selfdestructRefundExpr_wf (fork : Fork) : (selfdestructRefundExpr fork).WellFormed 1 := by
  unfold selfdestructRefundExpr
  split <;> simp [Expr.WellFormed, Term.WellFormed]

private theorem sstoreCond_wf (fork : Fork) : (sstoreCond fork).WellFormed 2 :=
  wf_ite ⟨⟨trivial, trivial⟩, trivial⟩ trivial

end StateCosts

/-! ## The costs -/

open StateCosts

private theorem instruction_extcodehash (h : .constantinople ≤ fork) :
    instruction (Meter := Nat) fork .extcodehash = some extcodehashStep := by
  simp only [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, h, ↓reduceIte]
  rfl

/-- Each cost is what EthLib's interpreter takes at a fork that has the opcode. -/
theorem stateCost_means [Early fork] {op : Op} {e : Expr} (since : op.since ≤ fork)
    (h : stateCost fork op = some e) : Means fork op e := by
  cases op <;> simp only [stateCost, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact means_of_instruction since ⟨_, rfl, balanceStep_takes⟩
  · exact means_of_instruction since ⟨_, rfl, extcodesizeStep_takes⟩
  · exact means_of_run since rfl fun evm after hm h _ => extcodecopyStep_takes evm after hm h
  · exact means_of_instruction since ⟨_, instruction_extcodehash since, extcodehashStep_takes⟩
  · exact means_of_instruction since ⟨_, rfl, sloadStep_takes⟩
  · exact means_of_run since rfl fun evm after _ h herr => sstoreStep_takes evm after h herr
  · exact means_of_run since rfl fun evm after _ h herr => selfdestructStep_takes evm after h herr

theorem stateCost_wellFormed {op : Op} {e : Expr} (h : stateCost fork op = some e) :
    e.WellFormed ((inputs op).getD []).length := by
  cases op <;> simp only [stateCost, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact accountPrice_wf fork _ (by decide)
  · exact accountPrice_wf fork _ (by decide)
  · exact extcodecopyExpr_wf fork
  · exact accountPrice_wf fork _ (by decide)
  · exact slotPrice_wf fork
  · exact sstoreExpr_wf fork
  · exact selfdestructExpr_wf fork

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
    (hA : ∀ evm after : Evm fork Nat, evm.memory.size % 32 = 0 → run evm = .ok after →
      (after.error = none ∨ after.error = some .revert) →
      (need.eval (envOf (addressOperand op) evm 0) ≤ evm.gas ∧
        cond.eval (envOf (addressOperand op) evm 0) = 0))
    (hB : ∀ evm : Evm fork Nat, evm.memory.size % 32 = 0 → takes ≤ evm.stack.val.length →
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
        show ¬((evm.gas : Int) < _ ∨ _)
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

theorem popWord_of_pos {Meter : Type} {evm : Evm fork Meter} (h : 0 < evm.stack.val.length) :
    ∃ x s, evm.stack.val = x :: s.val ∧ popWord evm = .ok (x, { evm with stack := s }) := by
  rcases hstack : evm.stack with ⟨_ | ⟨x, rest⟩, hl⟩
  · simp [hstack] at h
  ·
    refine ⟨x, ⟨rest, Nat.le_of_succ_le hl⟩, rfl, ?_⟩
    simp [popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure]

theorem chargeGas_ok {evm : Evm fork Nat} {n : Nat} (h : n ≤ evm.gas) :
    chargeGas evm n = .ok { evm with gas := evm.gas - n } := by
  simp [chargeGas, GasMeter.charge, Nat.not_lt.mpr h, bind, Except.bind, pure, Except.pure]

theorem pushWord_ok {Meter : Type} {evm : Evm fork Meter} {x : U256} (h : evm.stack.val.length < STACK_LIMIT) :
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

theorem pop_lt {Meter : Type} {evm : Evm fork Meter} {w : U256} {s : Stack} (hs : evm.stack.val = w :: s.val) :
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
    simp [sstoreCond, hi, eval_or, eval_le, eval_term, eval_num, envOf, val_gasleft, val_static,
      bit, ofBool, h, hg] <;> omega

theorem selfdestructCond_eval (evm : Evm fork Nat) :
    selfdestructCond.eval (envOf (addressOperand .selfdestruct) evm 0) = 0 ↔
      evm.message.isStatic = false := by
  cases h : evm.message.isStatic <;>
    simp [selfdestructCond, eval_term, envOf, val_static, bit, h]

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
  · exact haltsIff_of_run since rfl 1 (fun _ => ⟨1, rfl⟩)
      (fun evm after _ h _ => ⟨by
        have := balanceStep_takes evm after h; simp only [GasMeter.gasHeld] at this; omega, rfl⟩)
      (fun evm _ ht hneed _ => balanceStep_clean evm ht hneed)
  · exact haltsIff_of_run since rfl 1 (fun _ => ⟨1, rfl⟩)
      (fun evm after _ h _ => ⟨by
        have := extcodesizeStep_takes evm after h; simp only [GasMeter.gasHeld] at this; omega, rfl⟩)
      (fun evm _ ht hneed _ => extcodesizeStep_clean evm ht hneed)
  · exact haltsIff_of_run since rfl 4 (fun _ => ⟨0, rfl⟩)
      (fun evm after hm h _ => ⟨by have := extcodecopyStep_takes evm after hm h; omega, rfl⟩)
      (fun evm hm ht hneed _ => extcodecopyStep_clean evm ht hm hneed)
  · exact haltsIff_of_run since (instruction_extcodehash since) 1 (fun _ => ⟨1, rfl⟩)
      (fun evm after _ h _ => ⟨by
        have := extcodehashStep_takes evm after h; simp only [GasMeter.gasHeld] at this; omega, rfl⟩)
      (fun evm _ ht hneed _ => extcodehashStep_clean evm ht hneed)
  · exact haltsIff_of_run since rfl 1 (fun _ => ⟨1, rfl⟩)
      (fun evm after _ h _ => ⟨by
        have := sloadStep_takes evm after h; simp only [GasMeter.gasHeld] at this; omega, rfl⟩)
      (fun evm _ ht hneed _ => sloadStep_clean evm ht hneed)
  · exact haltsIff_of_run since rfl 2 (fun _ => ⟨0, rfl⟩)
      (fun evm after _ h hok => ⟨by
        have := sstoreStep_takes evm after h hok; dsimp only at this; omega,
        (sstoreCond_eval evm).mpr (sstoreStep_checks h hok)⟩)
      (fun evm _ ht hneed hcond =>
        sstoreStep_clean evm ht hneed ((sstoreCond_eval evm).mp hcond).1
          ((sstoreCond_eval evm).mp hcond).2)
  · exact haltsIff_of_run since rfl 1 (fun _ => ⟨0, rfl⟩)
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
  cases op <;> first | exact trivial | exact sstoreCond_wf fork

end EvmComputer.Gas
