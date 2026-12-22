module

public import EvmComputer.Behavior.Instructions
import EthLib.Execution.Proofs.State.Tracker

/-!
# SSTORE, SELFDESTRUCT and PREVRANDAO

SSTORE changes only its price and its refund. SELFDESTRUCT behaves the same at two forks on the same
side of Dencun, and PREVRANDAO at two on the same side of Paris.
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork Address U256 Bytes32)
open EthLib.Execution.Evm
open EthLib.Execution.State
open Gas (Early not_glamsterdam)

variable {f g : Fork} {ρ : Prop}

/-! ## Changes of an account -/

theorem SameReads.refl (s : TransactionState) : SameReads s s :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem SameReads.trans {s t u : TransactionState} (h : SameReads s t) (k : SameReads t u) :
    SameReads s u :=
  ⟨fun a => (h.account a).trans (k.account a), fun c => (h.code c).trans (k.code c),
    fun a c ha => (h.storage a c ha).trans (k.storage a c (h.account a ▸ ha)),
    fun a c => (h.original a c).trans (k.original a c),
    fun a c => (h.transient a c).trans (k.transient a c), h.created.trans k.created⟩

/-- The deletion of an empty account changes no read. -/
theorem sameReads_destroyAccount {s : TransactionState} {a : Address}
    (h : s.accountExistsAndIsEmpty a = true) : SameReads s (s.destroyAccount a) := by
  have empty := TransactionState.eq_empty_of_accountExistsAndIsEmpty h
  refine ⟨fun x => ?_, fun _ => rfl, fun x k hx => ?_, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  · rw [TransactionState.getAccount_destroyAccount]
    split
    · subst x; exact empty
    · rfl
  · rw [TransactionState.getStorage_destroyAccount, if_neg]
    rintro rfl
    exact hx empty

theorem getAccount_setAccount (s : TransactionState) (a x : Address) (y : Account) :
    ((s.recordAccountRead a).setAccount a (some y)).getAccount x =
      if x = a then y else s.getAccount x := by
  unfold TransactionState.getAccount
  split
  · subst x
    rw [TransactionState.getAccountOptional_setAccount_self]; rfl
  · rename_i hne
    rw [TransactionState.getAccountOptional_setAccount_of_ne _ _ hne]; rfl

/-- The same change of an account in two states with the same reads gives two states with the same
reads, when it leaves an empty account empty. -/
theorem sameReads_setAccount {s t : TransactionState} (h : SameReads s t) (a : Address)
    {y : Account} (hy : s.getAccount a = EMPTY_ACCOUNT → y = EMPTY_ACCOUNT) :
    SameReads ((s.recordAccountRead a).setAccount a (some y))
      ((t.recordAccountRead a).setAccount a (some y)) := by
  refine ⟨fun x => ?_, h.code, fun x k hx => ?_, h.original, h.transient, h.created⟩
  · rw [getAccount_setAccount, getAccount_setAccount, h.account x]
  · rw [getAccount_setAccount] at hx
    refine h.storage x k fun hs => ?_
    split at hx
    · subst x; exact hx (hy hs)
    · exact hx hs

/-- Two results that change a state agree: both fail with the same error, or the states agree. -/
def ChangeAgree (f g : Fork) (x y : Except StateError TransactionState) : Prop :=
  (∃ e, x = .error e ∧ y = .error e) ∨ ∃ s t, x = .ok s ∧ y = .ok t ∧ StateAgree f g s t

theorem ChangeAgree.bind {x y : Except StateError TransactionState}
    {k l : TransactionState → Except StateError TransactionState} (h : ChangeAgree f g x y)
    (next : ∀ s t, StateAgree f g s t → ChangeAgree f g (k s) (l t)) :
    ChangeAgree f g (x >>= k) (y >>= l) := by
  rcases h with ⟨e, rfl, rfl⟩ | ⟨s, t, rfl, rfl, h⟩
  · exact .inl ⟨e, rfl, rfl⟩
  · exact next s t h

theorem ChangeAgree.result {x y : Except StateError TransactionState} (h : ChangeAgree f g x y) :
    ResultAgree (StateAgree f g) (x.mapError EvmError.state) (y.mapError EvmError.state) := by
  rcases h with ⟨e, rfl, rfl⟩ | ⟨s, t, rfl, rfl, h⟩
  · exact .error _
  · exact .ok h

/-- The same change of an account at two forks: from Paris, it deletes the account that it leaves
empty. From states that are not equal, it must leave an empty account empty. -/
theorem modifyState_agree (hfg : f ≤ g) {s t : TransactionState} (h : StateAgree f g s t)
    (a : Address) {k : Account → Except StateError Account}
    (hk : s = t ∨ ∀ y, k EMPTY_ACCOUNT = .ok y → y = EMPTY_ACCOUNT) :
    ChangeAgree f g (s.modifyState f a k) (t.modifyState g a k) := by
  have ha : s.getAccount a = t.getAccount a := by
    rcases h with rfl | ⟨-, -, h⟩
    · rfl
    · exact h.account a
  cases hy : k (t.getAccount a) with
  | error e =>
    refine .inl ⟨e, ?_, ?_⟩ <;>
      simp only [TransactionState.modifyState, TransactionState.getAccount_recordAccountRead, ha,
        hy] <;> rfl
  | ok y =>
    refine .inr ⟨_, _, TransactionState.modifyState_eq_ok_iff.mpr ⟨y, by rw [ha, hy], rfl⟩,
      TransactionState.modifyState_eq_ok_iff.mpr ⟨y, hy, rfl⟩, ?_⟩
    by_cases hg : .paris ≤ g
    · by_cases hf : .paris ≤ f
      · -- Both delete an empty account, and start from the same state.
        rcases h with rfl | ⟨lt, -, -⟩
        · simp only [ge_iff_le, hf, hg]; exact .refl _
        · exact absurd hf (Nat.not_le.mpr lt)
      · refine .inr ⟨Nat.not_le.mp hf, hg, ?_⟩
        have set : SameReads ((s.recordAccountRead a).setAccount a (some y))
            ((t.recordAccountRead a).setAccount a (some y)) := by
          rcases h with rfl | ⟨-, -, h⟩
          · exact .refl _
          rcases hk with rfl | hk
          · exact .refl _
          · exact sameReads_setAccount h a fun e => hk y (by rw [← e, ha, hy])
        simp only [ge_iff_le, hf, hg, decide_false, decide_true, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte]
        split
        · exact set.trans (sameReads_destroyAccount ‹_›)
        · exact set
    · have hf : ¬.paris ≤ f := fun h => hg (Nat.le_trans h hfg)
      rcases h with rfl | ⟨-, ge, -⟩
      · simp only [ge_iff_le, hf, hg]; exact .refl _
      · exact absurd ge hg

/-! ## SSTORE -/

/-- SSTORE behaves the same at two forks, and adds the same refund when their rules give one. -/
theorem sstoreStep_agree [Early f] [Early g]
    (refund : ρ → ∀ o c n, sstoreRefund f o c n = sstoreRefund g o c n) :
    InstructionAgree ρ (sstoreStep (fork := f) (Meter := Nat)) (sstoreStep (fork := g)) := by
  intro a b h
  unfold sstoreStep
  simp only [not_glamsterdam, false_and, ↓reduceIte, pure_bind]
  refine .thenAgree (popWord_agree h) ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  refine .thenAgree (popWord_agree h1) ?_
  rintro ⟨y, a2⟩ ⟨_, b2⟩ ⟨rfl, h2⟩
  dsimp only
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  rw [h2.message.currentTarget, h2.state]
  have h3 := recordStorageRead_agree
    (accessStorageKey_agree h2 b2.message.currentTarget x.toBeBytes) b2.message.currentTarget
    x.toBeBytes
  refine .keepReads (RanOut.keepReads _) (RanOut.keepReads _) rfl rfl
    (fun e => (exceptionalHalt_agree h3 e).weaken.next) ?_
  refine .thenAgree (chargeGas_agree (refill_agree h3 _ _) _ _) fun a4 b4 h4 => ?_
  refine .thenAgree (chargeStateGas_agree h4 _ _) fun a5 b5 h5 => ?_
  dsimp only
  rw [h5.message.isStatic]
  split
  · exact .of_result (.error _)
  refine .thenAgree (S := Eq) (.of_eq (by rw [h5.state])) ?_
  rintro s _ rfl
  refine .of_result (.ok (FrameAgree.next (FrameAgree.weaken (advance_agree (by exact { h5 with
    state := rfl
    substate := { h5.substate with
      refundCounter := fun r => by simp only [h5.substate.refundCounter r, refund r] } })))))

/-! ## SELFDESTRUCT -/

theorem selfdestructTransfer_agree [Early f] [Early g] (hfg : f ≤ g)
    (dencun : .dencun ≤ f ↔ .dencun ≤ g) (s : TransactionState) (x y : Address) :
    ChangeAgree f g (selfdestructTransfer f s x y) (selfdestructTransfer g s x y) := by
  have zero : ∀ s t, StateAgree f g s t →
      ChangeAgree f g (s.setAccountBalance f x 0) (t.setAccountBalance g x 0) := fun s t h =>
    modifyState_agree hfg h x (.inr fun y e => by cases e; rfl)
  unfold selfdestructTransfer
  by_cases hf : .dencun ≤ f
  · -- Both forks are from Paris, and change states alike.
    have hg := dencun.mp hf
    have same : ∀ s x k, TransactionState.modifyState f s x k =
        TransactionState.modifyState g s x k := fun s x k => by
      simp only [TransactionState.modifyState, ge_iff_le,
        show Fork.paris ≤ f from Nat.le_trans (by decide) hf,
        show Fork.paris ≤ g from Nat.le_trans (by decide) hg]
    simp only [ge_iff_le, hf, hg, ↓reduceIte, Early.lt, true_and, TransactionState.moveEther,
      TransactionState.setAccountBalance, same]
    generalize (do
      let state ← _
      _ : Except StateError TransactionState) = r
    cases r with
    | error e => exact .inl ⟨e, rfl, rfl⟩
    | ok s => exact .inr ⟨s, s, rfl, rfl, .refl s⟩
  · have hg : ¬.dencun ≤ g := fun h => hf (dencun.mpr h)
    simp only [ge_iff_le, hf, hg, ↓reduceIte]
    exact (modifyState_agree hfg (.refl s) y (.inl rfl)).bind zero

theorem StateAgree.created {s t : TransactionState} (h : StateAgree f g s t) :
    s.createdAccounts = t.createdAccounts := by
  rcases h with rfl | ⟨-, -, h⟩
  · rfl
  · exact h.created

theorem finishSelfdestruct_agree [Early f] [Early g] (hfg : f ≤ g)
    (dencun : .dencun ≤ f ↔ .dencun ≤ g) {a : Evm f Nat} {b : Evm g Nat}
    (h : FrameAgree Eq ρ a b) (x : Address) {m n : Nat} (refund : ρ → m = n) :
    ResultAgree (FrameAgree (StateAgree f g) ρ) (finishSelfdestruct f x m a)
      (finishSelfdestruct g x n b) := by
  unfold finishSelfdestruct
  rw [h.message.isStatic, h.message.currentTarget, h.state]
  split
  · exact .error _
  refine (selfdestructTransfer_agree hfg dencun _ _ _).result.bind fun s t hst => ?_
  have sub := h.substate
  have before : f < .dencun ↔ g < .dencun := by
    exact ⟨fun h => Nat.not_le.mp fun k => Nat.not_le.mpr h (dencun.mpr k),
      fun h => Nat.not_le.mp fun k => Nat.not_le.mpr h (dencun.mp k)⟩
  refine .ok { h with
    state := hst
    running := rfl
    substate := { sub with
      accountsToDelete := by simp only [sub.accountsToDelete, hst.created, before]
      logs := by simp only [pushTransferLog, not_glamsterdam, false_and, ↓reduceIte, sub.logs]
      simulatedLogs := by
        simp only [pushSimulatedTransferLog, not_glamsterdam, ↓reduceIte, sub.simulatedLogs]
      refundCounter := fun r => by simp only [sub.refundCounter r, refund r]
      touchedAccounts := fun hf hg => ?_ } }
  -- Both forks are before Paris, so the states are equal.
  rcases hst with rfl | ⟨-, ge, -⟩
  · simp only [ge_iff_le, hf.1, hf.2, hg.1, hg.2, true_and, sub.touchedAccounts hf hg]
  · exact absurd hg.2 (Nat.not_lt.mpr ge)

/-- SELFDESTRUCT behaves the same at two forks on the same side of Dencun, and adds the same refund
when their rules give one. -/
theorem selfdestructStep_agree [Early f] [Early g] (hfg : f ≤ g)
    (dencun : .dencun ≤ f ↔ .dencun ≤ g) (refund : ρ → selfdestructRefund f = selfdestructRefund g) :
    InstructionAgree ρ (selfdestructStep f) (selfdestructStep g) := by
  intro a b h
  unfold selfdestructStep
  simp only [not_glamsterdam, false_and, ↓reduceIte, pure_bind, checkGas_early]
  refine .thenAgree (popWord_agree h) ?_
  rintro ⟨x, a1⟩ ⟨_, b1⟩ ⟨rfl, h1⟩
  have h2 := recordAccountRead_agree (accessAddress_agree h1 (EthLib.Base.toAddressMasked x))
    (EthLib.Base.toAddressMasked x)
  refine .thenAgree (S := fun _ _ => True) (.ok trivial) fun _ _ _ => ?_
  refine .keepReads (RanOut.keepReads _) (RanOut.keepReads _) rfl rfl
    (fun e => (exceptionalHalt_agree h2 e).weaken.next) ?_
  refine .thenAgree (chargeGas_agree h2 _ _) fun a3 b3 h3 => ?_
  refine .thenAgree (chargeStateGas_agree h3 _ _) fun a4 b4 h4 => ?_
  refine .of_result ((finishSelfdestruct_agree hfg dencun h4 _ fun r => ?_).mono
    fun _ _ h => h.next)
  rw [h2.message.currentTarget, h2.substate.accountsToDelete, refund r]

/-! ## The opcodes -/

theorem sameStep_sstore [Early f] [Early g] (hfg : f ≤ g)
    (refund : ρ → ∀ o c n, sstoreRefund f o c n = sstoreRefund g o c n) :
    SameStep ρ f g .sstore :=
  sameStep_of_instruction hfg rfl rfl (sstoreStep_agree refund)

theorem sameStep_selfdestruct [Early f] [Early g] (hfg : f ≤ g)
    (dencun : .dencun ≤ f ↔ .dencun ≤ g) (refund : ρ → selfdestructRefund f = selfdestructRefund g) :
    SameStep ρ f g .selfdestruct :=
  sameStep_of_instruction hfg rfl rfl (selfdestructStep_agree hfg dencun refund)

theorem sameStep_prevrandao (hfg : f ≤ g) (paris : .paris ≤ f ↔ .paris ≤ g) :
    SameStep ρ f g .prevrandao := by
  by_cases hf : .paris ≤ f
  · have hg := paris.mp hf
    refine sameStep_of_instruction hfg
      (r := readFrame _ fun evm => EthLib.Base.U256.fromBeBytes (evm.message.blockEnv.prevRandao hf))
      (r' := readFrame _ fun evm => EthLib.Base.U256.fromBeBytes (evm.message.blockEnv.prevRandao hg))
      (by simp only [instruction, environmentStep, hf, ↓reduceDIte]; rfl)
      (by simp only [instruction, environmentStep, hg, ↓reduceDIte]; rfl)
      (.of_frames fun a b h => readFrame_agree h _ _ fun a b h => ?_)
    rw [h.message.prevRandao hf hg]
  · have hg : ¬.paris ≤ g := fun h => hf (paris.mpr h)
    exact sameStep_of_instruction hfg
      (r := readNumber _ fun evm => evm.message.blockEnv.difficulty)
      (r' := readNumber _ fun evm => evm.message.blockEnv.difficulty)
      (by simp only [instruction, environmentStep, hf, ↓reduceDIte]; rfl)
      (by simp only [instruction, environmentStep, hg, ↓reduceDIte]; rfl)
      (.of_frames fun a b h => readNumber_agree h _ _ h.message.difficulty)

end EvmComputer.Behavior
