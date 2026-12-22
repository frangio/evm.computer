module

public import EvmComputer.Behavior.Meaning
public import EvmComputer.Precompiles

/-!
# Precompiles

Every precompile gives the same output at each fork that has it, given enough gas, but for MODEXP,
which rejects long inputs from Fusaka.
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork)
open EthLib.Execution.Evm.Precompiles

variable {f g : Fork}

theorem samePrecompile {address : Nat} (hf : isPrecompile f address = true)
    (hg : isPrecompile g address = true)
    (modexp : address = 0x05 → (.fusaka ≤ f ↔ .fusaka ≤ g)) : SamePrecompile f g address := by
  intro data
  let cost (fork : Fork) : Nat := Modexp.requiredGas fork data (Modexp.parseLengths data) +
    AltBn128.ecaddGas fork + AltBn128.ecmulGas fork + AltBn128.ecpairingGas fork data.size
  refine ⟨cost f + cost g, fun gas enough => ?_⟩
  simp only [cost] at enough
  unfold run
  simp only [hf, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> try rfl
  · -- MODEXP: the bound on the lengths is the same.
    have h := modexp rfl
    simp only [Modexp.modexp, Modexp.checkLengthsAt, ge_iff_le, h]
    split
    · rfl
    · simp only [show ¬gas < Modexp.requiredGas f data (Modexp.parseLengths data) by omega,
        show ¬gas < Modexp.requiredGas g data (Modexp.parseLengths data) by omega, ↓reduceIte]
  · rw [AltBn128.ecadd, AltBn128.ecadd]
    simp only [show ¬gas < AltBn128.ecaddGas f by omega, show ¬gas < AltBn128.ecaddGas g by omega,
      ↓reduceIte]
  · rw [AltBn128.ecmul, AltBn128.ecmul]
    simp only [show ¬gas < AltBn128.ecmulGas f by omega, show ¬gas < AltBn128.ecmulGas g by omega,
      ↓reduceIte]
  · rw [AltBn128.ecpairing, AltBn128.ecpairing]
    simp only [show ¬gas < AltBn128.ecpairingGas f data.size by omega,
      show ¬gas < AltBn128.ecpairingGas g data.size by omega, ↓reduceIte]

/-- MODEXP call data whose base has 1025 bytes, all zero, with no exponent and no modulus. -/
def longBase : ByteArray := ⟨(List.replicate 30 (0 : UInt8) ++ [4, 1]).toArray⟩

/-- From Fusaka, MODEXP fails on a base of more than 1024 bytes, whatever the gas. -/
theorem modexp_fusaka : ¬SamePrecompile .pectra .fusaka 0x05 := by
  intro h
  obtain ⟨enough, h⟩ := h longBase
  have h := h (max enough (Modexp.requiredGas .pectra longBase (Modexp.parseLengths longBase)))
    (Nat.le_max_left _ _)
  have check : Modexp.checkLengthsAt .fusaka (Modexp.parseLengths longBase) =
      .error (.lengthTooLarge .base 1025) := rfl
  have before : Modexp.checkLengthsAt .pectra (Modexp.parseLengths longBase) = .ok () := rfl
  unfold run at h
  simp only [show isPrecompile .pectra 0x05 = true from rfl,
    show isPrecompile .fusaka 0x05 = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Modexp.modexp, check, before, Option.some.injEq, Nat.not_lt.mpr (Nat.le_max_right _ _)] at h
  cases h

end EvmComputer.Behavior
