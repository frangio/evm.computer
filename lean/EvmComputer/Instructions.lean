import Lean.Elab.BuiltinNotation
import EthLib.Execution.Evm.Op
import EthLib.Execution.Proofs.Evm.Op
import EthLib.Base.Hex
import EvmComputer.Instructions.Data
import EvmComputer.Gas
import EvmComputer.Gas.Parse
import EvmComputer.Gas.Wasm
import EvmComputer.Precompiles
import EvmComputer.Behavior
import EvmComputer.Immediates

/-!
# Instructions

The list of EVM instructions that the site shows, read from EthLib's `Op`.

EthLib gives each opcode its byte (`Op.toByte`) and the fork that adds it (`Op.since`).
The list comes from EthLib's decoder, and the mnemonics from the names of `Op`'s constructors.

`Describes e op` says what an entry means, through EthLib's own readers of hex and fork names.
The theorems state that every entry describes an opcode, that every opcode is described by
exactly one entry, which appears once, and that the names are distinct.

`DescribesHistory` says what a history means: at every fork before Glamsterdam that has the opcode or
the precompile, the last era that has started gives the gas and the errors of EthLib at that fork,
and a fork is tagged `refund` or `behavior` exactly when EthLib's refund or behavior differs from
the fork before it.

This is a plain file, not a module: `names_nodup` evaluates `Nat.repr` and `String` equality
in the kernel, and a module does not see those bodies of the Lean core.
-/

namespace EvmComputer

open EthLib.Base (Fork byteHexDigits hexBytes?)
open EthLib.Execution.Evm (Op)
open Gas (Expr gasCost)

/-- EthLib's hex reader reads the code of a byte back as that byte,
and the code has only digits and uppercase letters. -/
theorem hex_spec (b : UInt8) :
    hexBytes? (hex b).toList = some ⟨#[b]⟩ ∧ (hex b).toList.all (fun c => c.isDigit || c.isUpper) := by
  have digit_ok : ∀ n : Fin 16,
      EthLib.Base.hexValue? (EthLib.Base.hexDigitChar n).toUpper = some (UInt8.ofNat n.val) ∧
      ((EthLib.Base.hexDigitChar n).toUpper.isDigit || (EthLib.Base.hexDigitChar n).toUpper.isUpper) = true := by
    decide +kernel
  let hi : Fin 16 := ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩
  let lo : Fin 16 := ⟨b.toNat % 16, by omega⟩
  have hlist : (hex b).toList =
      [(EthLib.Base.hexDigitChar hi).toUpper, (EthLib.Base.hexDigitChar lo).toUpper] := by
    simp [hex, byteHexDigits, hi, lo]
  rw [hlist]
  have ⟨hhi_v, hhi_c⟩ := digit_ok hi
  have ⟨hlo_v, hlo_c⟩ := digit_ok lo
  refine ⟨?_, by simp only [List.all_cons, List.all_nil, Bool.and_true, hhi_c, hlo_c]⟩
  simp only [hexBytes?, EthLib.Base.hexBytesFrom?, hhi_v, hlo_v]
  change some (ByteArray.empty.push (16 * UInt8.ofNat hi.val + UInt8.ofNat lo.val)) = some ⟨#[b]⟩
  have hb : 16 * UInt8.ofNat hi.val + UInt8.ofNat lo.val = b := by
    apply UInt8.toNat_inj.mp
    change (16 * (b.toNat / 16 % 256) % 256 + b.toNat % 16 % 256) % 256 = b.toNat
    have := b.toNat_lt
    omega
  rw [hb]
  rfl

private theorem decapitalize_capitalize {s : String}
    (h : ((s.toByteArray.data.toList.head?.map fun b => 97 ≤ b && b ≤ 122).getD true) = true) :
    s.capitalize.decapitalize = s := by
  apply String.toList_inj.mp
  cases hs : s.toList with
  | nil =>
    simp only [String.capitalize, String.decapitalize, String.Pos.Raw.set, String.Pos.Raw.get,
      String.toList_ofList, hs, String.Pos.Raw.utf8SetAux]
  | cons c cs =>
    have hba : s.toByteArray.data.toList =
        String.utf8EncodeChar c ++ cs.utf8Encode.data.toList := by
      have : s.toByteArray = (c :: cs).utf8Encode := by
        rw [← hs, ← String.toByteArray_ofList, String.ofList_toList]
      rw [this]
      simp [List.utf8Encode]
    rw [hba] at h
    have hc : 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 122 := by
      unfold String.utf8EncodeChar at h
      dsimp only at h
      split at h
      · simp only [List.cons_append, List.head?_cons, Option.map_some, Option.getD_some,
          Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
        change 97 ≤ c.val.toNat % 256 ∧ c.val.toNat % 256 ≤ 122 at h
        omega
      · split at h
        · simp only [List.cons_append, List.head?_cons, Option.map_some, Option.getD_some,
            Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
          change _ ∧ (c.val.toNat / 64 % 32 + 192) % 256 ≤ 122 at h
          omega
        · split at h
          · simp only [List.cons_append, List.head?_cons, Option.map_some, Option.getD_some,
              Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
            change _ ∧ (c.val.toNat / 4096 % 16 + 224) % 256 ≤ 122 at h
            omega
          · simp only [List.cons_append, List.head?_cons, Option.map_some, Option.getD_some,
              Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
            change _ ∧ (c.val.toNat / 262144 % 8 + 240) % 256 ≤ 122 at h
            omega
    have lower_ok : ∀ n : Fin 26,
        (Char.ofNat (97 + n.val)).toUpper.toLower = Char.ofNat (97 + n.val) := by
      decide +kernel
    have hcc : c.toUpper.toLower = c := by
      have hceq : c = Char.ofNat (97 + (c.val.toNat - 97)) := by
        apply Char.ext
        simp only [Char.ofNat, Char.ofNatAux]
        split
        · apply UInt32.toNat_inj.mp
          change c.val.toNat = 97 + (c.val.toNat - 97)
          omega
        · rename_i hlt
          exfalso; apply hlt; left; omega
      rw [hceq]
      exact lower_ok ⟨c.val.toNat - 97, by omega⟩
    simp only [String.capitalize, String.decapitalize, String.Pos.Raw.set, String.Pos.Raw.get,
      String.toList_ofList, hs, String.Pos.Raw.utf8GetAux, String.Pos.Raw.utf8SetAux,
      ↓reduceIte, hcc]

theorem mem_forks (fork : Fork) : fork ∈ forks :=
  List.mem_map.mpr ⟨fork.ctorIdx, List.mem_range.mpr (by cases fork <;> decide),
    by cases fork <;> rfl⟩

private def mnemonicHash (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun acc b => (acc * 31 + b.toNat) % 1048576) 0

private theorem fork_name_hash_nodup : (forks.map (fun f => mnemonicHash f.name)).Nodup := by
  decide +kernel

private theorem fork_name_injective : Function.Injective Fork.name := by
  intro a b hab
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (mem_forks a)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (mem_forks b)
  by_cases hij : i = j
  · subst hij; rfl
  · exfalso
    have hp := List.pairwise_iff_getElem.mp fork_name_hash_nodup
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact hp i j (by simpa using hi) (by simpa using hj) hlt (by simp [hab])
    · exact hp j i (by simpa using hj) (by simpa using hi) hlt (by simp [hab])

/-- EthLib's lookup of a fork by its name reads the shown name back, once uncapitalized. -/
theorem forkName_spec (f : Fork) : Fork.ofName? (forkName f).decapitalize = some f := by
  have hdecap : (forkName f).decapitalize = f.name :=
    decapitalize_capitalize (by cases f <;> decide +kernel)
  rw [hdecap, Fork.ofName?]
  change List.find? (fun x => x.name == f.name) forks = some f
  rw [List.find?_eq_some_iff_append]
  refine ⟨beq_self_eq_true _, ?_⟩
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_forks f)
  refine ⟨l₁, l₂, hl, fun x hx => ?_⟩
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro hxeq
  have := fork_name_injective hxeq
  subst this
  have hnd : forks.Nodup :=
    List.Pairwise.of_map (fun f => mnemonicHash f.name)
      (fun _ _ h e => h (congrArg (fun f => mnemonicHash f.name) e))
      fork_name_hash_nodup
  rw [hl, List.nodup_append] at hnd
  exact hnd.2.2 x hx x (.head _) rfl

/-- The list is exhaustive: it holds every opcode. -/
theorem mem_all (op : Op) : op ∈ all :=
  List.mem_filterMap.mpr ⟨op.toByte.toNat, List.mem_range.mpr op.toByte.toNat_lt,
    by simp [Op.decode_toByte]⟩

private theorem nodup_filterMap {α β : Type} {f : α → Option β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a₁ a₂ b, a₁ ∈ l → a₂ ∈ l → f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨hna, hnl⟩ := List.nodup_cons.mp hl
    cases hf : f a with
    | none =>
      simp only [List.filterMap_cons_none hf]
      exact ih hnl (fun a₁ a₂ b h1 h2 => hinj a₁ a₂ b (.tail _ h1) (.tail _ h2))
    | some b =>
      simp only [List.filterMap_cons_some hf, List.nodup_cons]
      refine ⟨fun hb => ?_, ih hnl (fun a₁ a₂ b' h1 h2 => hinj a₁ a₂ b' (.tail _ h1) (.tail _ h2))⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      exact hna (hinj a a' b (.head _) (.tail _ ha') hf hfa' ▸ ha')

/-- The list holds each opcode once. -/
theorem all_nodup : all.Nodup := by
  refine nodup_filterMap List.nodup_range fun a₁ a₂ op h1 h2 hd1 hd2 => ?_
  have h1' : a₁ < 256 := List.mem_range.mp h1
  have h2' : a₂ < 256 := List.mem_range.mp h2
  have heq : UInt8.ofNat a₁ = UInt8.ofNat a₂ :=
    (Op.toByte_of_decode hd1).symm.trans (Op.toByte_of_decode hd2)
  have hnat := congrArg UInt8.toNat heq
  change a₁ % 256 = a₂ % 256 at hnat
  omega

/-- What the gas fields of rules mean at a fork: either the opcode has no formula, shown as `?`, or
the gas is the text of a formula that EthLib's interpreter pays at the fork, and the calculator asks
for that formula's inputs. The text names one formula, by `gas_names_one_formula`. -/
def DescribesGas (fork : Fork) (r : Rules) (op : Op) : Prop :=
  let names := (inputs op).getD []
  (r.gas = "?" ∧ r.calculator = none) ∨
    ∃ g : Expr, g.WellFormed names.length ∧ g.text names = r.gas ∧ Gas.Means fork op g ∧
      r.calculator = some ((g.inputs (Gas.addressOperand op)).map fun i => (i.text names, i.isFact))

/-- What the error field of rules means at a fork: either not described yet, or the texts of a gas
need and a condition such that the opcode halts with an error at the fork exactly when its gas left
is below the need or the condition holds. -/
def DescribesHalts (fork : Fork) (r : Rules) (op : Op) : Prop :=
  let names := (inputs op).getD []
  r.halts = none ∨
    ∃ need cond : Expr, need.WellFormed names.length ∧ cond.WellFormed names.length ∧
      r.halts = some (need.text names, cond.text names) ∧ Gas.HaltsIff fork op need cond

/-- An opcode's rules at a fork describe it there. -/
theorem rules_describe (fork : Fork) (op : Op) :
    DescribesGas fork ((opTimeline op).rules fork) op ∧
      DescribesHalts fork ((opTimeline op).rules fork) op := by
  constructor
  · cases h : gasCost fork op with
    | none => exact .inl ⟨by simp [Timeline.rules, opTimeline, h],
        by simp [Timeline.rules, opTimeline, h]⟩
    | some g =>
      exact .inr ⟨g, Gas.gasCost_wellFormed h, by simp [Timeline.rules, opTimeline, h],
        Gas.gasCost_means h, by simp [Timeline.rules, opTimeline, h]⟩
  · cases h : Gas.gasHalt fork op with
    | none => exact .inl (by simp [Timeline.rules, opTimeline, h])
    | some p =>
      obtain ⟨need, cond⟩ := p
      exact .inr ⟨need, cond, (Gas.gasHalt_wellFormed h).1, (Gas.gasHalt_wellFormed h).2,
        by simp [Timeline.rules, opTimeline, h], Gas.gasHalt_iff h⟩

/-- An opcode has a formula and an error condition at every fork that has it before Glamsterdam, so
no era shows `?` there. -/
theorem priced_isSome {fork : Fork} {op : Op} (h : Gas.Priced fork op) :
    (gasCost fork op).isSome ∧ (Gas.gasHalt fork op).isSome := by
  have hs := h
  simp only [gasCost, Gas.gasHalt, h, ite_true]
  cases op <;> first
    | exact ⟨rfl, rfl⟩
    | exact absurd (Nat.lt_of_le_of_lt hs.1 hs.2) (by decide)

/-! ## History -/

/-- The fork of an era, by EthLib's lookup of a fork by its name. -/
def Era.StartsAt (era : Era) (fork : Fork) : Prop := Fork.ofName? era.fork.decapitalize = some fork

/-- What the history of an opcode or a precompile means, given the fork that adds it, what rules
say at a fork, and when two forks have the same refund and the same behavior.

* The first era is the introduction, at the fork that adds it.
* The rules or the tags of each later era show a change: `gas` when its formula is not that of the
  era before it, and `halts` when its error condition is not.
* Between a fork and the next, both before Glamsterdam, `refund` marks the next exactly when the
  refund changes, and `behavior` exactly when the behavior does.
* At each fork from the first and before Glamsterdam, the last era that starts at or before the fork
  says what holds there. What Glamsterdam adds has one era. -/
def DescribesHistory (history : List Era) (since : Fork) (describes : Fork → Rules → Prop)
    (sameRefund sameBehavior : Fork → Fork → Prop) : Prop :=
  (∃ first rest, history = first :: rest ∧ first.StartsAt since ∧ first.changes = ["introduced"]) ∧
  history.IsChain (fun a b =>
    ("gas" ∈ b.changes ↔ a.gas ≠ b.gas) ∧
      ("halts" ∈ b.changes ↔ a.halts.map (·.2) ≠ b.halts.map (·.2)) ∧
      (a.toRules ≠ b.toRules ∨ b.changes ≠ [])) ∧
  (∀ before fork, Behavior.Next before fork → since ≤ before → fork < .glamsterdam →
    ((∃ era ∈ history, era.StartsAt fork ∧ "refund" ∈ era.changes) ↔ ¬sameRefund before fork) ∧
    ((∃ era ∈ history, era.StartsAt fork ∧ "behavior" ∈ era.changes) ↔
      ¬sameBehavior before fork)) ∧
  ∀ fork, since ≤ fork → (fork < .glamsterdam ∨ fork = since) →
    ∃ earlier current later start, history = earlier ++ current :: later ∧
      current.StartsAt start ∧ start ≤ fork ∧
      (∀ next ∈ later, ∃ s, next.StartsAt s ∧ fork < s) ∧ describes fork current.toRules

namespace Timeline

variable (t : Timeline)

theorem era_startsAt (start : Fork × List String) : (t.era start).StartsAt start.1 :=
  forkName_spec start.1

theorem erasFrom_sublist (before : Option Rules) (fs : List Fork) :
    ((t.erasFrom before fs).map (·.1)).Sublist fs := by
  induction fs generalizing before with
  | nil => simp [erasFrom]
  | cons f fs ih =>
    unfold erasFrom
    split
    · exact (ih _).cons _
    · exact (ih _).cons_cons _

/-- At a fork of the list, the rules are those before the list when no era has started, and
otherwise those of the last era that has. -/
theorem erasFrom_current {before : Option Rules} {fs : List Fork}
    (sorted : fs.Pairwise (· < ·)) {fork : Fork} (hf : fork ∈ fs) :
    (before = some (t.rules fork) ∧ ∀ s ∈ t.erasFrom before fs, fork < s.1) ∨
      ∃ earlier current later, t.erasFrom before fs = earlier ++ current :: later ∧
        current.1 ≤ fork ∧ t.rules current.1 = t.rules fork ∧ ∀ s ∈ later, fork < s.1 := by
  induction fs generalizing before with
  | nil => cases hf
  | cons f fs ih =>
    obtain ⟨hlt, sorted⟩ := List.pairwise_cons.mp sorted
    have later : ∀ b, ∀ s ∈ t.erasFrom b fs, f < s.1 := fun b s hs =>
      hlt _ ((t.erasFrom_sublist b fs).subset (List.mem_map_of_mem hs))
    unfold erasFrom
    split
    · rename_i same
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .inl ⟨same.1, later _⟩
      · exact ih sorted hf
    · right
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨[], _, _, rfl, Nat.le_refl _, rfl, later _⟩
      · rcases ih (before := some (t.rules f)) sorted hf with ⟨same, h⟩ | ⟨a, c, l, h, h1, h2, h3⟩
        · exact ⟨[], _, _, rfl, Nat.le_of_lt (hlt _ hf), Option.some.inj same, h⟩
        · exact ⟨_ :: a, c, l, by rw [h]; rfl, h1, h2, h3⟩

/-- The tags of `other` are only `refund` and `behavior`. -/
def OtherTags : Prop := ∀ fork, ∀ tag ∈ t.other fork, tag = "refund" ∨ tag = "behavior"

variable {t}

theorem erasFrom_isChain (tags : t.OtherTags) (fs : List Fork) (a : Era) :
    (a :: (t.erasFrom (some a.toRules) fs).map t.era).IsChain (fun a b =>
      ("gas" ∈ b.changes ↔ a.gas ≠ b.gas) ∧
        ("halts" ∈ b.changes ↔ a.halts.map (·.2) ≠ b.halts.map (·.2)) ∧
        (a.toRules ≠ b.toRules ∨ b.changes ≠ [])) := by
  induction fs generalizing a with
  | nil => simp [erasFrom]
  | cons f fs ih =>
    unfold erasFrom
    split
    · exact ih a
    · rename_i differ
      have gas : "gas" ∉ t.other f := fun h => by rcases tags f _ h with h | h <;> revert h <;> decide
      have halts : "halts" ∉ t.other f := fun h => by rcases tags f _ h with h | h <;> revert h <;> decide
      rw [List.map_cons, List.isChain_cons_cons]
      refine ⟨⟨?_, ?_, ?_⟩, ih (t.era (f, _))⟩
      · simp only [era, changes, List.mem_append, gas, or_false]
        split <;> split
        · simp only [List.not_mem_nil, or_self, ne_eq, not_true_eq_false, *]
        · simp only [List.not_mem_nil, List.mem_singleton, false_or, ne_eq, not_true_eq_false, *]
          decide
        · simp only [List.not_mem_nil, List.mem_singleton, or_false, ne_eq, not_false_eq_true, *]
        · simp only [List.mem_singleton, true_or, ne_eq, not_false_eq_true, *]
      · simp only [era, changes, List.mem_append, halts, or_false]
        split <;> split
        · simp only [List.not_mem_nil, or_self, ne_eq, not_true_eq_false, *]
        · simp only [List.not_mem_nil, List.mem_singleton, false_or, ne_eq, not_false_eq_true, *]
        · simp only [List.not_mem_nil, List.mem_singleton, or_false, ne_eq, not_true_eq_false, *]
          decide
        · simp only [List.mem_singleton, or_true, ne_eq, not_false_eq_true, *]
      · by_cases same : a.toRules = t.rules f
        · refine .inr fun h => differ ⟨by rw [same], ?_⟩
          simp only [era, changes, List.append_eq_nil_iff] at h
          exact h.2
        · exact .inl same

/-- After the first fork, a tag of `other` is on a fork's era exactly when the fork brings it. -/
theorem erasFrom_tag {tag : String} (hg : tag ≠ "gas") (hh : tag ≠ "halts") {before : Rules}
    {fs : List Fork} (sorted : fs.Pairwise (· < ·)) {fork : Fork} (hf : fork ∈ fs) :
    (∃ s ∈ t.erasFrom (some before) fs, s.1 = fork ∧ tag ∈ s.2) ↔ tag ∈ t.other fork := by
  induction fs generalizing before with
  | nil => cases hf
  | cons f fs ih =>
    obtain ⟨hlt, sorted⟩ := List.pairwise_cons.mp sorted
    have later : ∀ b, ∀ s ∈ t.erasFrom b fs, s.1 ≠ f := fun b s hs e =>
      Nat.lt_irrefl _ (e ▸ hlt _ ((t.erasFrom_sublist b fs).subset (List.mem_map_of_mem hs)))
    unfold erasFrom
    split
    · rename_i same
      rcases List.mem_cons.mp hf with rfl | hf
      · simp only [same.2, List.not_mem_nil, iff_false]
        rintro ⟨s, hs, e, -⟩
        exact later _ s hs e
      · exact ih sorted hf
    · rcases List.mem_cons.mp hf with rfl | hf
      · have own : tag ∈ t.changes (some before) fork ↔ tag ∈ t.other fork := by
          simp only [changes, List.mem_append]
          constructor
          · rintro ((h | h) | h)
            · split at h
              · cases h
              · exact absurd (List.mem_singleton.mp h) hg
            · split at h
              · cases h
              · exact absurd (List.mem_singleton.mp h) hh
            · exact h
          · exact .inr
        rw [← own]
        constructor
        · rintro ⟨s, hs, e, ht⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ht
          · exact absurd e (later _ s hs)
        · exact fun h => ⟨_, .head _, rfl, h⟩
      · rw [← ih (before := t.rules f) sorted hf]
        constructor
        · rintro ⟨s, hs, e, ht⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact absurd (hlt _ hf) (e ▸ Nat.lt_irrefl _)
          · exact ⟨s, hs, e, ht⟩
        · rintro ⟨s, hs, h⟩
          exact ⟨s, .tail _ hs, h⟩

end Timeline

theorem forks_sorted : forks.Pairwise (· < ·) := by decide

theorem coveredForks_sorted (since : Fork) : (coveredForks since).Pairwise (· < ·) :=
  forks_sorted.sublist List.filter_sublist

theorem mem_coveredForks {since fork : Fork} :
    fork ∈ coveredForks since ↔ since ≤ fork ∧ (fork < .glamsterdam ∨ fork = since) := by
  simp [coveredForks, mem_forks]

theorem coveredForks_head (since : Fork) : ∃ rest, coveredForks since = since :: rest := by
  have h : (coveredForks since).head? = some since := by cases since <;> decide
  exact List.head?_eq_some_iff.mp h

/-- The history of a timeline describes what the timeline is of, when its rules do at each fork and
its tags name the forks that change the refund and the behavior. -/
theorem Timeline.describesHistory (t : Timeline) {since : Fork}
    {describes : Fork → Rules → Prop} {sameRefund sameBehavior : Fork → Fork → Prop}
    (forks : t.forks = coveredForks since) (tags : t.OtherTags)
    (rules : ∀ fork ∈ coveredForks since, describes fork (t.rules fork))
    (other : ∀ before fork, Behavior.Next before fork → since ≤ before → fork < .glamsterdam →
      ("refund" ∈ t.other fork ↔ ¬sameRefund before fork) ∧
        ("behavior" ∈ t.other fork ↔ ¬sameBehavior before fork)) :
    DescribesHistory t.history since describes sameRefund sameBehavior := by
  obtain ⟨rest, hhead⟩ := coveredForks_head since
  have sorted := coveredForks_sorted since
  have eras : t.eras = (since, ["introduced"]) :: t.erasFrom (some (t.rules since)) rest := by
    simp [Timeline.eras, forks, hhead, Timeline.erasFrom, Timeline.changes]
  refine ⟨⟨t.era (since, ["introduced"]), _, by simp only [Timeline.history, eras]; rfl,
    t.era_startsAt _, rfl⟩, ?_, ?_, ?_⟩
  · simp only [Timeline.history, eras, List.map_cons]
    exact Timeline.erasFrom_isChain tags rest (t.era (since, ["introduced"]))
  · intro before fork next hs early
    have lt : since < fork := Nat.lt_of_le_of_lt hs next.1
    have hf : fork ∈ rest := by
      have h := mem_coveredForks.mpr ⟨Nat.le_of_lt lt, .inl early⟩
      rw [hhead] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd lt (Nat.lt_irrefl _)
      · exact h
    have tagged : ∀ tag : String, tag ≠ "gas" → tag ≠ "halts" → tag ≠ "introduced" →
        ((∃ era ∈ t.history, era.StartsAt fork ∧ tag ∈ era.changes) ↔ tag ∈ t.other fork) := by
      intro tag h1 h2 h3
      rw [hhead] at sorted
      rw [← Timeline.erasFrom_tag (before := t.rules since) h1 h2 (List.pairwise_cons.mp sorted).2 hf]
      simp only [Timeline.history, List.mem_map, eras]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hstart, ht⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact absurd (List.mem_singleton.mp ht) h3
        · exact ⟨s, hs, Option.some.inj ((t.era_startsAt s).symm.trans hstart), ht⟩
      · rintro ⟨s, hs, rfl, ht⟩
        exact ⟨_, ⟨s, .tail _ hs, rfl⟩, t.era_startsAt s, ht⟩
    rw [tagged "refund" (by decide) (by decide) (by decide),
      tagged "behavior" (by decide) (by decide) (by decide)]
    exact other before fork next hs early
  · intro fork hs covered
    have hmem : fork ∈ coveredForks since := mem_coveredForks.mpr ⟨hs, covered⟩
    rcases t.erasFrom_current (before := none) sorted hmem with
      ⟨h, -⟩ | ⟨a, c, l, h, hle, hrules, hlater⟩
    · cases h
    · refine ⟨a.map t.era, t.era c, l.map t.era, c.1, ?_, t.era_startsAt c, hle, ?_, ?_⟩
      · simp only [Timeline.history, Timeline.eras, forks, h, List.map_append, List.map_cons]
      · intro next hn
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
        exact ⟨s.1, t.era_startsAt s, hlater s hs⟩
      · show describes fork (t.rules c.1)
        rw [hrules]
        exact rules fork hmem

theorem otherChanges_tags (refund behavior : List Fork) (fork : Fork) :
    (∀ tag ∈ otherChanges refund behavior fork, tag = "refund" ∨ tag = "behavior") ∧
      ("refund" ∈ otherChanges refund behavior fork ↔ fork ∈ refund) ∧
      ("behavior" ∈ otherChanges refund behavior fork ↔ fork ∈ behavior) := by
  unfold otherChanges
  split <;> split <;> simp_all

/-- What the history of an opcode means: `DescribesHistory` of its gas, its errors, the refund that
its step adds, and its behavior, by `Behavior.SameRefund` and `Behavior.SameBehavior`. -/
def DescribesOpHistory (history : List Era) (op : Op) : Prop :=
  DescribesHistory history op.since
    (fun fork r => DescribesGas fork r op ∧ DescribesHalts fork r op)
    (Behavior.SameRefund · · op) (Behavior.SameBehavior · · op)

/-- An opcode's history describes it. -/
theorem describesHistory_entry (op : Op) : DescribesOpHistory (entry op).history op := by
  refine (opTimeline op).describesHistory rfl (fun f => (otherChanges_tags _ _ f).1)
    (fun fork _ => rules_describe fork op) fun before fork next since early => ?_
  have : Gas.Early fork := ⟨early⟩
  have : Gas.Early before := ⟨Nat.lt_trans next.1 early⟩
  have tags := otherChanges_tags (Behavior.refundForks op) (Behavior.behaviorForks op) fork
  exact ⟨tags.2.1.trans (Behavior.mem_refundForks since next),
    tags.2.2.trans (Behavior.mem_behaviorForks since next)⟩

/-- What an entry's gas range means: either not known yet, or the least and greatest gas that
steps of the opcode take at `gasFork`, not counting a child's, each taken by some step. -/
def DescribesRange (e : Entry) (op : Op) : Prop :=
  e.gasRange = none ∨ ∃ lo hi, e.gasRange = some (lo, hi) ∧ Gas.GasRange Gas.gasFork op lo hi

/-- What an entry's immediate limits mean: they are the texts of limits that hold of the opcode's
immediates (`LimitsImmediates`), with the bytes as `hex_spec` reads them. -/
def DescribesLimits (e : Entry) (op : Op) : Prop :=
  ∃ limits, LimitsImmediates e.immediates op limits ∧
    e.immediateLimits = limits.map fun l =>
      (l.values.text e.immediates, hex l.firstInvalid, hex l.lastInvalid)

/-- What an entry means: EthLib's readers read its code and fork back as the opcode's byte and
fork, its name is the opcode's mnemonic, its immediates, inputs and outputs are the opcode's, and
its gas fields describe a formula that holds of the opcode at `gasFork`, as do its error fields and
gas range. Its immediates name the values that the opcode's steps read from the code after its byte
(`DescribesImmediates`), within its limits (`DescribesLimits`). Its history describes the opcode at every fork before Glamsterdam. -/
def Describes (e : Entry) (op : Op) : Prop :=
  hexBytes? e.code.toList = some ⟨#[op.toByte]⟩ ∧ e.name = mnemonic op ∧
    Fork.ofName? e.fork.decapitalize = some op.since ∧
    e.immediates = immediates op ∧ DescribesImmediates e.immediates op ∧
    DescribesLimits e op ∧
    e.inputs = inputs op ∧ e.outputs = outputs op ∧ DescribesGas Gas.gasFork e.toRules op ∧
    DescribesHalts Gas.gasFork e.toRules op ∧ DescribesRange e op ∧ DescribesOpHistory e.history op

/-- The entry of an opcode describes it. -/
theorem describes_entry (op : Op) : Describes (entry op) op := by
  refine ⟨(hex_spec op.toByte).1, rfl, forkName_spec op.since, rfl, describes_immediates op,
    ⟨_, limits_immediates op, rfl⟩, rfl, rfl,
    (rules_describe Gas.gasFork op).1, (rules_describe Gas.gasFork op).2, ?_,
    describesHistory_entry op⟩
  cases h : Gas.gasRange op with
  | none => exact .inl (by simp [entry, h])
  | some p => exact .inr ⟨p.1, p.2, by simp [entry, h], Gas.gasRange_spec (by simp [h])⟩

/-- The gas text of an opcode names one formula, so it has one meaning. -/
theorem gas_names_one_formula {op : Op} {g h : Expr}
    (hg : g.WellFormed ((inputs op).getD []).length)
    (hh : h.WellFormed ((inputs op).getD []).length)
    (e : g.text ((inputs op).getD []) = h.text ((inputs op).getD [])) : g = h := by
  have ok : Gas.NamesOk ((inputs op).getD []) := by
    cases hi : inputs op with
    | none => exact ⟨List.nodup_nil, by simp⟩
    | some names => exact inputs_namesOk hi
  exact Expr.text_injective ok hg hh e

/-- An entry describes at most one opcode. -/
theorem Describes.unique {e : Entry} {x y : Op} (hx : Describes e x) (hy : Describes e y) :
    x = y :=
  Op.toByte_injective (by simpa using hx.1.symm.trans hy.1)

/-- Soundness: every entry describes an opcode. -/
theorem entries_sound {e : Entry} (h : e ∈ entries) : ∃ op, Describes e op := by
  obtain ⟨op, -, rfl⟩ := List.mem_map.mp h
  exact ⟨op, describes_entry op⟩

/-- Completeness: every opcode has an entry that describes it. -/
theorem entries_complete (op : Op) : ∃ e ∈ entries, Describes e op :=
  ⟨entry op, List.mem_map_of_mem (mem_all op), describes_entry op⟩

/-- Only one entry describes each opcode. -/
theorem entries_describe_once {op : Op} {a b : Entry} (ha : a ∈ entries) (hb : b ∈ entries)
    (da : Describes a op) (db : Describes b op) : a = b := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
  rw [(describes_entry x).unique da, (describes_entry y).unique db]

/-- No entry appears twice. -/
theorem entries_nodup : entries.Nodup :=
  List.Pairwise.map entry
    (fun x y ne eq => ne ((describes_entry x).unique (eq ▸ describes_entry y))) all_nodup

private inductive MnemonicTree where
  | leaf (v : Option Op)
  | node (l r : MnemonicTree)

private def MnemonicTree.get : MnemonicTree → Nat → Option Op
  | .leaf v, _ => v
  | .node l r, k => if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)

private def buildMnemonicTree (mkLeaf : Lean.Expr → Lean.Expr) (mkNone : Lean.Expr)
    (mkSome : Lean.Expr → Lean.Expr) : Nat → List (Nat × Option Lean.Expr) → Lean.MetaM Lean.Expr
  | _, [] => return mkLeaf mkNone
  | _, [(_, some e)] => return mkLeaf (mkSome e)
  | fuel, xs =>
    if xs.all (·.2.isNone) then return mkLeaf mkNone
    else match fuel with
    | 0 => throwError "hash collision in mnemonic_injective"
    | fuel + 1 => do
      let ls := xs.filterMap fun (h, e) => if h % 2 == 0 then some (h / 2, e) else none
      let rs := xs.filterMap fun (h, e) => if h % 2 == 1 then some (h / 2, e) else none
      return Lean.mkApp2 (Lean.mkConst ``MnemonicTree.node)
        (← buildMnemonicTree mkLeaf mkNone mkSome fuel ls)
        (← buildMnemonicTree mkLeaf mkNone mkSome fuel rs)

private def mnemonicTree : MnemonicTree := by_elab do
  let .inductInfo info ← Lean.getConstInfo ``Op | throwError "Op is not an inductive type"
  let mut items : List (Nat × Option Lean.Expr) := []
  let hash (s : String) : Nat :=
    s.toByteArray.data.toList.foldl (fun acc b => (acc * 31 + b.toNat) % 1048576) 0
  let mkFin (n i : Nat) : Lean.MetaM Lean.Expr :=
    Lean.Meta.mkAppM ``Fin.ofNat #[Lean.mkNatLit n, Lean.mkNatLit i]
  for ctor in info.ctors do
    let base := ctor.getString!.toUpper
    if ctor == ``Op.push then
      for i in List.range 33 do
        let e := Lean.mkApp (Lean.mkConst ctor) (← mkFin 33 i)
        items := (hash s!"{base}{i}", some e) :: items
    else if ctor == ``Op.dup then
      for i in List.range 16 do
        let e := Lean.mkApp (Lean.mkConst ctor) (← mkFin 16 i)
        items := (hash s!"{base}{i + 1}", some e) :: items
    else if ctor == ``Op.swap then
      for i in List.range 16 do
        let e := Lean.mkApp (Lean.mkConst ctor) (← mkFin 16 i)
        items := (hash s!"{base}{i + 1}", some e) :: items
    else if ctor == ``Op.log then
      for i in List.range 5 do
        let e := Lean.mkApp (Lean.mkConst ctor) (← mkFin 5 i)
        items := (hash s!"{base}{i}", some e) :: items
    else
      items := (hash base, some (Lean.mkConst ctor)) :: items
  for a in Precompiles.addresses do
    items := (hash (Precompiles.name a), none) :: items
  let opTy := Lean.mkConst ``Op
  let mkLeaf (e : Lean.Expr) := Lean.mkApp (Lean.mkConst ``MnemonicTree.leaf) e
  let mkNone := Lean.mkApp (Lean.mkConst ``Option.none [.zero]) opTy
  let mkSome (e : Lean.Expr) := Lean.mkApp2 (Lean.mkConst ``Option.some [.zero]) opTy e
  buildMnemonicTree mkLeaf mkNone mkSome 20 items

private def checkOp (op : Op) : Bool :=
  let m := mnemonic op
  (mnemonicTree.get (mnemonicHash m) == some op) && !m.toByteArray.data.toList.contains (64 : UInt8)

private theorem mnemonic_inv_and_no_at (op : Op) :
    mnemonicTree.get (mnemonicHash (mnemonic op)) = some op ∧
      (64 : UInt8) ∉ (mnemonic op).toByteArray.data.toList := by
  have h : checkOp op = true := by
    cases op <;> first | (rename_i n; revert n; decide +kernel) | decide +kernel
  simp only [checkOp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact ⟨h.1, fun hmem => by rw [List.contains_iff_mem.mpr hmem] at h; cases h.2⟩

private theorem mnemonic_injective : Function.Injective mnemonic := by
  intro a b h
  exact Option.some.inj (by rw [← (mnemonic_inv_and_no_at a).1, h, (mnemonic_inv_and_no_at b).1])

/-- No two entries share a name. -/
theorem names_nodup : (entries.map Entry.name).Nodup := by
  rw [entries, List.map_map]
  exact List.Pairwise.map mnemonic (fun _ _ ne eq => ne (mnemonic_injective eq)) all_nodup

/-! ## Precompiles -/

open EthLib.Execution.Evm.Precompiles (ADDRESSES addedAt)

/-- What the gas fields of a precompile's rules mean at a fork: either it has no formula, shown as
`?`, or they describe a formula on the numbers that it reads from the call data that is EthLib's
price at the fork (`Precompiles.PriceIs`). The text names one formula, by
`precompile_gas_names_one_formula`. A precompile's rules give no error condition. -/
def DescribesPrecompileGas (fork : Fork) (r : Rules) (a : Nat) : Prop :=
  r.halts = none ∧
    ((r.gas = "?" ∧ r.calculator = none) ∨
      ∃ g : Expr, g.WellFormed (Precompiles.inputs a).length ∧
        g.text (Precompiles.inputs a) = r.gas ∧ Precompiles.PriceIs fork a g ∧
        r.calculator = some ((g.inputs fun _ => false).map
          fun i => (i.text (Precompiles.inputs a), i.isFact)))

/-- What a precompile entry means: EthLib's lookup of a fork by name reads its fork back as the
fork that adds the precompile at the address, its name is the address's name, its call data and
output are the address's (`Precompiles.layout_bytes` checks their sizes), its gas fields describe its
price at `gasFork`, and its history describes its prices and its outputs
(`Behavior.SamePrecompile`) at every fork before Glamsterdam that has it. A precompile adds no
refund. -/
def DescribesPrecompile (e : PrecompileEntry) (a : Nat) : Prop :=
  e.name = Precompiles.name a ∧ e.inputs = Precompiles.inputs a ∧
    e.callData = Precompiles.callData a ∧ e.output = Precompiles.output a ∧
    DescribesPrecompileGas Gas.gasFork e.toRules a ∧
    ∃ f, addedAt a = some f ∧ Fork.ofName? e.fork.decapitalize = some f ∧
      DescribesHistory e.history f (DescribesPrecompileGas · · a) (fun _ _ => True)
        (Behavior.SamePrecompile · · a)

/-- Each formula names only the numbers that its precompile reads. -/
theorem precompile_gasCost_wellFormed {fork : Fork} {a : Nat} {g : Expr} (ha : a ∈ ADDRESSES)
    (h : Precompiles.gasCost fork a = some g) : g.WellFormed (Precompiles.inputs a).length := by
  unfold Precompiles.gasCost at h
  split at h
  case isFalse => cases h
  simp only [ADDRESSES, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [Precompiles.priceExpr, Precompiles.modexpExpr, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> (try split) <;> (try split) <;>
    simp only [Expr.WellFormed, Gas.Term.WellFormed, Precompiles.inputs, Precompiles.wordExpr,
      Precompiles.pairExpr, Precompiles.size, Precompiles.modexpLength, Precompiles.complexityExpr,
      Precompiles.firstComplexityExpr, Precompiles.iterationsExpr, Precompiles.blake2fExpr,
      List.length_cons, List.length_nil] <;>
    decide

/-- A precompile's rules at a fork describe it there. -/
theorem precompile_rules_describe (fork : Fork) {a : Nat} (ha : a ∈ ADDRESSES) :
    DescribesPrecompileGas fork ((precompileTimeline a).rules fork) a := by
  refine ⟨rfl, ?_⟩
  cases h : Precompiles.gasCost fork a with
  | none => exact .inl ⟨by simp [Timeline.rules, precompileTimeline, h],
      by simp [Timeline.rules, precompileTimeline, h]⟩
  | some g =>
    exact .inr ⟨g, precompile_gasCost_wellFormed ha h,
      by simp [Timeline.rules, precompileTimeline, h], Precompiles.gasCost_priceIs ha h,
      by simp [Timeline.rules, precompileTimeline, h]⟩

/-- The entry of each precompile of EthLib's table describes it. -/
theorem describes_precompileEntry {a : Nat} (ha : a ∈ ADDRESSES) :
    DescribesPrecompile (precompileEntry a) a := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp
    ((EthLib.Execution.Evm.Precompiles.addedAt_isSome_iff a).mpr ha)
  refine ⟨rfl, rfl, rfl, rfl, precompile_rules_describe _ ha, f, hf,
    by simp [precompileEntry, Precompiles.since_eq, hf, forkName_spec], ?_⟩
  refine (precompileTimeline a).describesHistory
    (by simp [precompileTimeline, Precompiles.since_eq, hf]) (fun f => (otherChanges_tags _ _ f).1)
    (fun fork _ => precompile_rules_describe fork ha) fun before fork next since early => ?_
  have tags := otherChanges_tags [] (Precompiles.behaviorForks a) fork
  refine ⟨tags.2.1.trans (by simp), tags.2.2.trans (Behavior.mem_precompile_behaviorForks ?_ next)⟩
  simp [EthLib.Execution.Evm.Precompiles.isPrecompile, hf, since]

/-- Every entry describes a precompile of EthLib's table, and every precompile has one, in the
order of the table, which lists each address once (`ADDRESSES`). -/
theorem precompileEntries_describe :
    precompileEntries.length = ADDRESSES.length ∧
      ∀ (k : Nat) (h : k < ADDRESSES.length),
        DescribesPrecompile
          (precompileEntries[k]'(by simpa [precompileEntries, Precompiles.addresses_eq] using h))
          ADDRESSES[k] :=
  ⟨by simp [precompileEntries, Precompiles.addresses_eq], fun k h => by
    simpa [precompileEntries, Precompiles.addresses_eq] using
      describes_precompileEntry (List.getElem_mem h)⟩

/-- The names of the numbers that a precompile's formula reads can name operands in its text. -/
theorem precompile_inputs_namesOk {a : Nat} (ha : a ∈ ADDRESSES) :
    Gas.NamesOk (Precompiles.inputs a) := by
  have all : (Precompiles.inputs a).all (fun n => isName n && !Gas.reserved.contains n) = true ∧
      (Precompiles.inputs a).Nodup := by
    unfold Precompiles.inputs
    split <;> decide +kernel
  refine ⟨all.2, fun n hn => ?_⟩
  have := List.all_eq_true.mp all.1 n hn
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨isName_spec this.1, by simpa using this.2⟩

/-- The gas text of a precompile names one formula, so it has one meaning. -/
theorem precompile_gas_names_one_formula {a : Nat} (ha : a ∈ ADDRESSES) {g h : Expr}
    (hg : g.WellFormed (Precompiles.inputs a).length)
    (hh : h.WellFormed (Precompiles.inputs a).length)
    (e : g.text (Precompiles.inputs a) = h.text (Precompiles.inputs a)) : g = h :=
  Expr.text_injective (precompile_inputs_namesOk ha) hg hh e

private theorem precompileEntries_map_name :
    precompileEntries.map PrecompileEntry.name = Precompiles.addresses.map Precompiles.name := by
  simp [precompileEntries, List.map_map, Function.comp, precompileEntry]

/-- No two precompiles share a name. -/
theorem precompile_names_nodup : (precompileEntries.map PrecompileEntry.name).Nodup := by
  rw [precompileEntries_map_name]
  decide +kernel

/-- No opcode's mnemonic is a precompile's name, checked one opcode at a time. -/
theorem mnemonic_not_precompile_name (op : Op) :
    mnemonic op ∉ precompileEntries.map PrecompileEntry.name := by
  rw [precompileEntries_map_name]
  have hnone : ∀ s ∈ Precompiles.addresses.map Precompiles.name,
      mnemonicTree.get (mnemonicHash s) = none := by decide +kernel
  intro h
  have h' := hnone _ h
  rw [(mnemonic_inv_and_no_at op).1] at h'
  cases h'

/-- No two entries, of instructions or of precompiles, share a name: each name is one link of
the site and one function of the calculator. -/
theorem all_names_nodup :
    (entries.map Entry.name ++ precompileEntries.map PrecompileEntry.name).Nodup := by
  refine List.nodup_append.mpr ⟨names_nodup, precompile_names_nodup, fun x hx y hy hxy => ?_⟩
  rw [entries, List.map_map] at hx
  obtain ⟨op, -, rfl⟩ := List.mem_map.mp hx
  subst hxy
  exact mnemonic_not_precompile_name op hy

/-! ## The calculator -/

/-- The timelines are those of the opcodes and of the precompiles. -/
theorem mem_timelines {t : Timeline} : t ∈ timelines ↔
    (∃ op, t = opTimeline op) ∨ ∃ a ∈ ADDRESSES, t = precompileTimeline a := by
  simp only [timelines, List.mem_append, List.mem_map, Precompiles.addresses_eq]
  constructor
  · rintro (⟨op, -, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact .inl ⟨op, rfl⟩
    · exact .inr ⟨a, ha, rfl⟩
  · rintro (⟨op, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact .inl ⟨op, mem_all op, rfl⟩
    · exact .inr ⟨a, ha, rfl⟩

theorem timelines_names_nodup : (timelines.map Timeline.name).Nodup := by
  have names := all_names_nodup
  rw [entries, precompileEntries, List.map_map, List.map_map] at names
  rw [timelines, List.map_append, List.map_map, List.map_map]
  exact names

private theorem name_no_at {t : Timeline} (ht : t ∈ timelines) :
    (64 : UInt8) ∉ t.name.toByteArray.data.toList := by
  rcases mem_timelines.mp ht with ⟨op, rfl⟩ | ⟨a, ha, rfl⟩
  · exact (mnemonic_inv_and_no_at op).2
  · have all : ∀ a ∈ ADDRESSES, (64 : UInt8) ∉ (Precompiles.name a).toByteArray.data.toList := by
      decide +kernel
    exact all a ha

private theorem forks_nodup {t : Timeline} (ht : t ∈ timelines) : t.forks.Nodup := by
  have covered : ∀ since, (coveredForks since).Nodup := fun since =>
    (coveredForks_sorted since).imp fun h e => absurd (e ▸ h) (Nat.lt_irrefl _)
  rcases mem_timelines.mp ht with ⟨op, rfl⟩ | ⟨a, -, rfl⟩
  · exact covered _
  · simp only [precompileTimeline]
    cases Precompiles.since a with
    | none => exact List.nodup_nil
    | some f => exact covered f

/-- The name of a past formula names its timeline and its fork. -/
private theorem pastName_injective {f g : Fork} {a b : Timeline}
    (ha : (64 : UInt8) ∉ a.name.toByteArray.data.toList)
    (hb : (64 : UInt8) ∉ b.name.toByteArray.data.toList)
    (h : a.pastName f = b.pastName g) : a.name = b.name ∧ f = g := by
  have key : ∀ (m n : List UInt8), (64 : UInt8) ∉ m → (m ++ 64 :: n).takeWhile (· != 64) = m := by
    intro m n hm
    rw [List.takeWhile_append_of_pos (fun c hc => by
      simp only [bne_iff_ne, ne_eq]; rintro rfl; exact hm hc)]
    simp
  have hbytes : ∀ (t : Timeline) (k : Fork),
      (t.pastName k).toByteArray.data.toList =
        t.name.toByteArray.data.toList ++ 64 :: (forkName k).toByteArray.data.toList := by
    intro t k
    simp only [Timeline.pastName, String.toByteArray_append, ByteArray.data_append,
      Array.toList_append, List.append_assoc]
    rfl
  have h' : a.name.toByteArray.data.toList ++ 64 :: (forkName f).toByteArray.data.toList =
      b.name.toByteArray.data.toList ++ 64 :: (forkName g).toByteArray.data.toList := by
    rw [← hbytes a f, ← hbytes b g, h]
  have hm : a.name.toByteArray.data.toList = b.name.toByteArray.data.toList := by
    rw [← key _ (forkName f).toByteArray.data.toList ha, h', key _ _ hb]
  have toString_eq : ∀ {s₁ s₂ : String},
      s₁.toByteArray.data.toList = s₂.toByteArray.data.toList → s₁ = s₂ := fun heq =>
    String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp heq))
  refine ⟨toString_eq hm, ?_⟩
  rw [hm] at h'
  have hf := toString_eq (List.cons.inj (List.append_cancel_left h')).2
  exact Option.some.inj (by rw [← forkName_spec f, hf, forkName_spec])

private theorem mem_pastFormulas {t : Timeline} {x : String × (Nat → Bool) × Expr}
    (h : x ∈ t.pastFormulas) : ∃ s ∈ t.eras, x.1 = t.pastName s.1 := by
  obtain ⟨s, hs, hx⟩ := List.mem_filterMap.mp h
  dsimp only at hx
  split at hx
  · cases hx
  · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨s, hs, rfl⟩

private theorem pastFormulas_nodup {t : Timeline} (ht : t ∈ timelines) :
    (t.pastFormulas.map (·.1)).Nodup := by
  have hsub : ∀ l : List (Fork × List String), ((l.filterMap fun (fork, _) =>
      if t.isCurrent fork then none
      else (t.gas fork).map (t.pastName fork, t.address, ·)).map (·.1)).Sublist
      ((l.map (·.1)).map t.pastName) := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      by_cases same : t.isCurrent s.1 = true
      · rw [List.filterMap_cons_none (by simp [same])]
        exact ih.cons _
      cases h : t.gas s.1 with
      | none =>
        rw [List.filterMap_cons_none (by simp [h])]
        exact ih.cons _
      | some g =>
        rw [List.filterMap_cons_some (b := (t.pastName s.1, t.address, g)) (by simp [same, h])]
        exact ih.cons_cons _
  have at_ := name_no_at ht
  exact (List.Pairwise.map _ (fun _ _ ne e => ne (pastName_injective at_ at_ e).2)
    ((forks_nodup ht).sublist (t.erasFrom_sublist none _))).sublist (hsub t.eras)

/-- The calculator's module exports one function per formula, each under its own name: the opcode's
mnemonic or the precompile's name, with the fork for a formula of the past. -/
theorem gasFormulas_names_nodup : (gasFormulas.map (·.1)).Nodup := by
  have names := timelines_names_nodup
  have sub : ∀ l : List Timeline,
      ((l.filterMap fun t => (t.gas Gas.gasFork).map (t.name, t.address, ·)).map (·.1)).Sublist
        (l.map Timeline.name) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => cases h : a.gas Gas.gasFork <;> simp [h, ih, List.Sublist.cons]
  rw [gasFormulas, List.map_append, List.nodup_append]
  refine ⟨names.sublist (sub timelines), ?_, ?_⟩
  · rw [List.map_flatMap, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun t ht => pastFormulas_nodup ht, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb ne => ?_) (List.pairwise_map.mp names)
    intro m hm n hn e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
    obtain ⟨s, -, hs⟩ := mem_pastFormulas hx
    obtain ⟨t, -, ht⟩ := mem_pastFormulas hy
    exact ne (pastName_injective (name_no_at ha) (name_no_at hb) (hs.symm.trans (e.trans ht))).1
  · intro n hn m hm e
    subst e
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((sub timelines).subset hn)
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
    obtain ⟨t', -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨s, -, hs⟩ := mem_pastFormulas hx
    apply name_no_at ht
    rw [← hxn, hs]
    simp only [Timeline.pastName, String.toByteArray_append, ByteArray.data_append,
      Array.toList_append, List.mem_append]
    exact .inl (.inr (by decide))

/-- A formula of a timeline with the text of the one at `gasFork` is the one at `gasFork`. -/
private theorem gas_eq_current {t : Timeline} (ht : t ∈ timelines) {fork : Fork} {g : Expr}
    (h : t.gas fork = some g) (same : t.isCurrent fork = true) : t.gas Gas.gasFork = some g := by
  simp only [Timeline.isCurrent, decide_eq_true_eq] at same
  obtain ⟨text, inputs⟩ := same
  cases h' : t.gas Gas.gasFork with
  | none => simp [Timeline.rules, h, h'] at inputs
  | some g' =>
    simp only [Timeline.rules, h, h', Option.map_some, Option.getD_some] at text
    rcases mem_timelines.mp ht with ⟨op, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [gas_names_one_formula (Gas.gasCost_wellFormed h) (Gas.gasCost_wellFormed h') text]
    · rw [precompile_gas_names_one_formula ha (precompile_gasCost_wellFormed ha h)
        (precompile_gasCost_wellFormed ha h') text]

/-- The calculator's function for each era of an opcode or a precompile: the function that the
module exports under the era's name is the compiled function of the formula at the era's fork, so by
`Gas.gasModule_runs` and `Gas.gasModule_returns_eval` it returns the formula's value, or traps when
a value leaves [0, 2⁶³). -/
theorem calculator_function {t : Timeline} (ht : t ∈ timelines) {start : Fork × List String}
    (hs : start ∈ t.eras) {g : Expr} (h : t.gas start.1 = some g) :
    ∃ k, gasFormulas[k]? = some ((t.era start).function, t.address, g) ∧
      (Gas.gasModule gasFormulas).findExport (t.era start).function = some k := by
  have mem : ((t.era start).function, t.address, g) ∈ gasFormulas := by
    simp only [Timeline.era, Timeline.functionName, gasFormulas]
    split
    · rename_i same
      exact List.mem_append_left _ (List.mem_filterMap.mpr
        ⟨t, ht, by simp [gas_eq_current ht h same]⟩)
    · rename_i differ
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht,
        List.mem_filterMap.mpr ⟨start, hs, by simp [differ, h]⟩⟩)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨k, hk, Gas.gasModule_findExport gasFormulas_names_nodup hk⟩

/-- The calculator's function at `gasFork`, which the module exports under the opcode's mnemonic or
the precompile's name. -/
theorem calculator_function_gasFork {t : Timeline} (ht : t ∈ timelines) {g : Expr}
    (h : t.gas Gas.gasFork = some g) :
    ∃ k, gasFormulas[k]? = some (t.name, t.address, g) ∧
      (Gas.gasModule gasFormulas).findExport t.name = some k := by
  have mem : (t.name, t.address, g) ∈ gasFormulas :=
    List.mem_append_left _ (List.mem_filterMap.mpr ⟨t, ht, by simp [h]⟩)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨k, hk, Gas.gasModule_findExport gasFormulas_names_nodup hk⟩

end EvmComputer
