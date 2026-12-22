import EthLib.Base.Fork
import EvmComputer.Gas.Syntax

/-!
# Precompile data

The precompiled contracts that the site shows: each one's address, the fork that adds it, its
name, the names of the numbers its gas formula reads from the call data, and that formula at
`gasFork`.

The addresses and forks are EthLib's (`addresses_eq` and `since_eq` in `EvmComputer.Precompiles`),
written out here so that the exporter does not build EthLib's precompiles. That file also gives
the readers that take the numbers from the call data, and proves each formula.

The names are the EIPs' names of the precompiles, as EthLib gives none.
-/

namespace EvmComputer.Precompiles

open EthLib.Base (Fork)
open Gas (Expr)

/-- The addresses of the precompiles, in increasing order: EthLib's `ADDRESSES`. -/
def addresses : List Nat :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10,
    0x11, 0x100]

/-- The fork that adds the precompile at an address: EthLib's `addedAt`. -/
def since : Nat → Option Fork
  | 0x01 | 0x02 | 0x03 | 0x04 => some .frontier
  | 0x05 | 0x06 | 0x07 | 0x08 => some .byzantium
  | 0x09 => some .istanbul
  | 0x0a => some .dencun
  | 0x0b | 0x0c | 0x0d | 0x0e | 0x0f | 0x10 | 0x11 => some .pectra
  | 0x100 => some .fusaka
  | _ => none

/-- The name of the precompile at an address, as the EIP that adds it names it. -/
def name : Nat → String
  | 0x01 => "ECRECOVER"
  | 0x02 => "SHA256"
  | 0x03 => "RIPEMD160"
  | 0x04 => "IDENTITY"
  | 0x05 => "MODEXP"
  | 0x06 => "ECADD"
  | 0x07 => "ECMUL"
  | 0x08 => "ECPAIRING"
  | 0x09 => "BLAKE2F"
  | 0x0a => "POINT_EVALUATION"
  | 0x0b => "BLS12_G1ADD"
  | 0x0c => "BLS12_G1MSM"
  | 0x0d => "BLS12_G2ADD"
  | 0x0e => "BLS12_G2MSM"
  | 0x0f => "BLS12_PAIRING_CHECK"
  | 0x10 => "BLS12_MAP_FP_TO_G1"
  | 0x11 => "BLS12_MAP_FP2_TO_G2"
  | 0x100 => "P256VERIFY"
  | _ => ""

/-- The names of the numbers that the formula of the precompile at an address reads. -/
def inputs : Nat → List String
  | 0x05 => ["baseLength", "exponentLength", "modulusLength", "exponentHead"]
  | 0x09 => ["size", "rounds"]
  | _ => ["size"]

/-! ## The formulas -/

/-- The size of the call data, the first number of most formulas. -/
def size : Expr := .term (.operand 0)

/-- `base + perWord × ⌈size / 32⌉`. -/
def wordExpr (base perWord : Nat) : Expr :=
  .add (.num base) (.mul (.num perWord) (.divCeil size (.num 32)))

/-- `base + perPair × ⌊size / pair⌋`: a price per whole pair of `pair` bytes. -/
def pairExpr (base perPair pair : Nat) : Expr :=
  .add (.num base) (.mul (.num perPair) (.divFloor size (.num pair)))

/-- MODEXP's multiplication complexity at Fusaka, by EIP-7883:
`max(16, (2 × ⌈max(baseLength, modulusLength) / 8⌉ × ⌈max(baseLength, modulusLength) / 8⌉ if
32 < max(baseLength, modulusLength)))`. It is 16 up to 32 bytes, and above twice the square of
the 8-byte words, which is then at least 50. -/
def complexityExpr : Expr :=
  let len : Expr := .max (.term (.operand 0)) (.term (.operand 2))
  let words : Expr := .divCeil len (.num 8)
  .max (.num 16) (.ite (.mul (.mul (.num 2) words) words) (.lt (.num 32) len))

/-- MODEXP's iterations at Fusaka, by EIP-7883:
`max(16 × (max(exponentLength, 32) − 32) + ⌊log2(exponentHead)⌋, 1)`. -/
def iterationsExpr : Expr :=
  .max (.add (.mul (.num 16) (.sub (.max (.term (.operand 1)) (.num 32)) (.num 32)))
    (.log2 (.term (.operand 3)))) (.num 1)

/-- MODEXP's price at Fusaka, by EIP-7883: at least 500, the complexity times the iterations. -/
def modexpExpr : Expr := .max (.num 500) (.mul complexityExpr iterationsExpr)

/-- BLAKE2F's price: `(rounds if size = 213)`. -/
def blake2fExpr : Expr := .ite (.term (.operand 1)) (.eq size (.num 213))

/-- The gas formula of the precompile at an address at `gasFork`, or none when it has none yet:
the multi-scalar multiplications of BLS12-381 take their discount from a table of 128 entries. -/
def gasCost : Nat → Option Expr
  | 0x01 => some (.num 3000)
  | 0x02 => some (wordExpr 60 12)
  | 0x03 => some (wordExpr 600 120)
  | 0x04 => some (wordExpr 15 3)
  | 0x05 => some modexpExpr
  | 0x06 => some (.num 150)
  | 0x07 => some (.num 6000)
  | 0x08 => some (pairExpr 45000 34000 192)
  | 0x09 => some blake2fExpr
  | 0x0a => some (.num 50000)
  | 0x0b => some (.num 375)
  | 0x0d => some (.num 600)
  | 0x0f => some (pairExpr 37700 32600 384)
  | 0x10 => some (.num 5500)
  | 0x11 => some (.num 23800)
  | 0x100 => some (.num 6900)
  | _ => none

end EvmComputer.Precompiles
