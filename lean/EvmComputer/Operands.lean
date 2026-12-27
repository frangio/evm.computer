module

public import EvmComputer.Operands.Data
public import EthLib.Execution.Evm.OpTables
public import EvmComputer.Gas.Syntax

/-!
# Operands

Proofs that `inputs` and `outputs` match EthLib's `Op.stackWords` in length, and that every
opcode's operand names are distinct valid identifiers suitable for gas formula text.
-/

public section

namespace EvmComputer

open EthLib.Execution.Evm (Op)

private theorem letters_length (k : Nat) : (letters k).length = k := by
  simp [letters]

/-- An opcode has one name for each word that EthLib's tables say it takes. -/
theorem inputs_length {op : Op} {names : List String} (h : inputs op = some names) (imm : UInt8) :
    ∃ leaves, op.stackWords imm = some (names.length, leaves) := by
  cases op <;> cases h
  all_goals first
    | exact ⟨_, rfl⟩
    | (simp [Op.stackWords, letters_length]; try omega)

/-- An opcode has one text for each word that EthLib's tables say it leaves. -/
theorem outputs_length {op : Op} {texts : List String} (h : outputs op = some texts) (imm : UInt8) :
    ∃ takes, op.stackWords imm = some (takes, texts.length) := by
  cases op <;> cases h
  all_goals first
    | exact ⟨_, rfl⟩
    | (simp [Op.stackWords, letters_length]; try omega)

/-- Whether a name is an ASCII letter followed by ASCII letters and digits, as `Gas.IsName` asks. -/
def isName (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isAlpha && cs.all Char.isAlphanum
  | [] => false

theorem isName_spec {s : String} (h : isName s = true) : Gas.IsName s := by
  unfold isName at h
  split at h
  · rename_i c cs hs
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨c, cs, hs, h.1, h.2⟩
  · cases h

private theorem namesOk_of_decide {names : List String}
    (hnd : names.Nodup)
    (hall : names.all (fun n => isName n && !Gas.reserved.contains n) = true) :
    Gas.NamesOk names := by
  refine ⟨hnd, fun n hn => ?_⟩
  have := List.all_eq_true.mp hall n hn
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨isName_spec this.1, by simpa using this.2⟩

private theorem namesOk_sublist {l₁ l₂ : List String} (hsub : l₁.Sublist l₂)
    (h : Gas.NamesOk l₂) : Gas.NamesOk l₁ :=
  ⟨h.1.sublist hsub, fun n hn => h.2 n (hsub.subset hn)⟩

private theorem range_sublist {a b : Nat} (h : a ≤ b) : (List.range a).Sublist (List.range b) := by
  have hb : b = a + (b - a) := (Nat.add_sub_cancel' h).symm
  rw [hb, List.range_add]
  exact List.sublist_append_left _ _

/-- The names of an opcode's operands can name operands in the text of a gas formula: they are
distinct names that are not words of the formula language. -/
theorem inputs_namesOk {op : Op} {names : List String} (h : inputs op = some names) :
    Gas.NamesOk names := by
  have ok_letters17 : Gas.NamesOk (letters 17) :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_log4 : Gas.NamesOk (["offset", "size"] ++ ["topic0", "topic1", "topic2", "topic3"]) :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_abN : Gas.NamesOk ["a", "b", "N"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_call : Gas.NamesOk ["requested", "address", "value", "argsOffset", "argsSize", "retOffset", "retSize"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_dcall : Gas.NamesOk ["requested", "address", "argsOffset", "argsSize", "retOffset", "retSize"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_exp : Gas.NamesOk ["base", "exponent"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_bx : Gas.NamesOk ["b", "x"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_ix : Gas.NamesOk ["i", "x"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_sv : Gas.NamesOk ["shift", "value"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_os : Gas.NamesOk ["offset", "size"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_bn : Gas.NamesOk ["blockNumber"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_idx : Gas.NamesOk ["index"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_y : Gas.NamesOk ["y"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_cb : Gas.NamesOk ["counter", "b"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_ov : Gas.NamesOk ["offset", "value"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_kv : Gas.NamesOk ["key", "value"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_extc : Gas.NamesOk ["address", "destOffset", "offset", "size"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_c2 : Gas.NamesOk ["value", "offset", "size", "salt"] :=
    namesOk_of_decide (by decide +kernel) (by decide +kernel)
  have ok_empty : Gas.NamesOk [] := namesOk_sublist (List.nil_sublist _) ok_abN
  have ok_ab : Gas.NamesOk ["a", "b"] := namesOk_sublist (by decide) ok_abN
  have ok_a : Gas.NamesOk ["a"] := namesOk_sublist (by decide) ok_abN
  have ok_x : Gas.NamesOk ["x"] := namesOk_sublist (by decide) ok_bx
  have ok_i : Gas.NamesOk ["i"] := namesOk_sublist (by decide) ok_ix
  have ok_addr : Gas.NamesOk ["address"] := namesOk_sublist (by decide) ok_extc
  have ok_off : Gas.NamesOk ["offset"] := namesOk_sublist (by decide) ok_os
  have ok_key : Gas.NamesOk ["key"] := namesOk_sublist (by decide) ok_kv
  have ok_cnt : Gas.NamesOk ["counter"] := namesOk_sublist (by decide) ok_cb
  have ok_copy : Gas.NamesOk ["destOffset", "offset", "size"] := namesOk_sublist (by decide) ok_extc
  have ok_c1 : Gas.NamesOk ["value", "offset", "size"] := namesOk_sublist (by decide) ok_c2
  cases op <;> cases h
  all_goals first
    | assumption
    | (rename_i n; exact namesOk_sublist ((range_sublist (by omega)).map _) ok_letters17)
    | (rename_i n; exact namesOk_sublist (List.Sublist.append_left (List.take_sublist _ _) _) ok_log4)

/-- The names of an opcode's operands are distinct, and none holds a space. -/
theorem inputs_wellFormed {op : Op} {names : List String} (h : inputs op = some names) :
    names.Nodup ∧ ∀ name ∈ names, ' ' ∉ name.toList := by
  have ⟨hnd, hok⟩ := inputs_namesOk h
  refine ⟨hnd, fun name hmem hspace => ?_⟩
  obtain ⟨c, cs, hlist, halpha, halnum⟩ := (hok name hmem).1
  rw [hlist] at hspace
  cases hspace with
  | head => exact absurd halpha (by decide)
  | tail _ hcs => exact absurd (halnum ' ' hcs) (by decide)

end EvmComputer
