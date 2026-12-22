import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Interpreter.Wasm.Semantics

/-!
# `⌈log256(a)⌉` and `⌊log2(a)⌋` in WebAssembly

The compiled code computes `⌈log256(a)⌉` of a nonzero 64-bit `a` as `(71 − clz(a − 1)) / 8`:
`a − 1` has `64 − clz(a − 1)` significant bits, and `⌈log256(a)⌉` is the bytes that hold them.
It computes `⌊log2(a)⌋` as `63 − clz(a)`, the index of the highest of `a`'s `64 − clz(a)` bits.
`clz64 64` is Talos's `i64.clz`.
-/

namespace EvmComputer.Gas

/-- The top-bit test in `clz64` is `2^63 ≤ a`. -/
private theorem topbit (a : UInt64) : a &&& 0x8000000000000000 ≠ 0 ↔ 2^63 ≤ a.toNat := by
  have hlt := a.toNat_lt
  have key : a &&& 0x8000000000000000 = 0 ↔ a.toNat &&& 2^63 = 0 := by
    rw [← UInt64.toNat_inj]; simp
  rw [Ne, key]
  have ht : a.toNat.testBit 63 = decide (a.toNat / 2^63 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  constructor
  · intro h
    by_contra hc
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 63 = i
    · subst hi; rw [ht]; simp; omega
    · simp [hi]
  · intro h h0
    have := congrArg (fun x => x.testBit 63) h0
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, ht] at this
    simp at this; omega

/-- `clz64 k` scans the top `k` bits. -/
private theorem clz64_gen (k : Nat) (hk : k ≤ 64) (a : UInt64) :
    Wasm.clz64 k a = 64 - k + min k (64 - Nat.size a.toNat) := by
  induction k generalizing a with
  | zero => simp [Wasm.clz64]
  | succ k ih =>
    have hlt := a.toNat_lt
    have hs64 : a.toNat.size ≤ 64 := Nat.size_le.2 hlt
    rw [Wasm.clz64, ih (by omega)]
    by_cases h : 2^63 ≤ a.toNat
    · simp only [(topbit a).2 h, ne_eq, not_false_eq_true, ↓reduceIte]
      have : ¬ a.toNat.size ≤ 63 := fun h' => by have := Nat.size_le.1 h'; omega
      omega
    · have hn : ¬ (a &&& 0x8000000000000000 ≠ 0) := fun h' => h ((topbit a).1 h')
      simp only [hn, ↓reduceIte]
      have hs : a.toNat.size ≤ 63 := Nat.size_le.2 (by omega)
      have hsh : (a <<< 1).toNat = a.toNat <<< 1 := by
        rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
      rw [hsh]
      by_cases h0 : a.toNat = 0
      · rw [h0]; simp; omega
      · rw [Nat.size_shiftLeft h0]; omega

/-- Talos's `i64.clz` counts the leading zero bits: 64 minus the bits of the number. -/
theorem clz64_eq (a : UInt64) : Wasm.clz64 64 a = 64 - Nat.size a.toNat := by
  rw [clz64_gen 64 le_rfl]; omega

/-- `⌈log256(a)⌉` of a nonzero 64-bit number, as the compiled code computes it. -/
theorem clog256_eq_clz (a : UInt64) (h : a ≠ 0) :
    Nat.clog 256 a.toNat = (71 - Wasm.clz64 64 (a - 1)) / 8 := by
  have hpos : 1 ≤ a.toNat := by
    have : a.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.1 (by simpa using h'))
    omega
  have hm : (a - 1).toNat = a.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using hpos))
  rw [clz64_eq, hm]
  have hs : (a.toNat - 1).size ≤ 64 := Nat.size_le.2 (by have := a.toNat_lt; omega)
  have key : ∀ y, Nat.clog 256 a.toNat ≤ y ↔ ((a.toNat - 1).size + 7) / 8 ≤ y := by
    intro y
    rw [Nat.clog_le_iff_le_pow (by decide), show (256:ℕ)^y = 2^(8*y) by
      rw [Nat.pow_mul]]
    have := @Nat.size_le (a.toNat - 1) (8*y)
    have : 0 < 2^(8*y) := Nat.two_pow_pos _
    constructor
    · intro h1; have := this; omega
    · intro h1; omega
  have e : 71 - (64 - (a.toNat - 1).size) = (a.toNat - 1).size + 7 := by omega
  rw [e]
  exact Nat.le_antisymm ((key _).2 (Nat.le_refl _)) ((key _).1 (Nat.le_refl _))

/-- `⌊log2(a)⌋` of a nonzero 64-bit number, as the compiled code computes it. -/
theorem log2_eq_clz (a : UInt64) (h : a ≠ 0) : Nat.log 2 a.toNat = 63 - Wasm.clz64 64 a := by
  have hpos : a.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.1 (by simpa using h'))
  have hs : a.toNat.size ≤ 64 := Nat.size_le.2 a.toNat_lt
  have h1 : 1 ≤ a.toNat.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hpos)
  rw [clz64_eq, show 63 - (64 - a.toNat.size) = a.toNat.size - 1 by omega]
  refine Nat.log_eq_of_pow_le_of_lt_pow (Nat.lt_size.1 (by omega)) ?_
  rw [show a.toNat.size - 1 + 1 = a.toNat.size by omega]
  exact Nat.lt_size_self _

end EvmComputer.Gas
