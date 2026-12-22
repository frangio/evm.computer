module

public import EthLib.Base.Fork
public import EvmComputer.Gas.Syntax

/-!
# Precompile data

The precompiled contracts that the site shows: each one's address, the fork that adds it, its
name, the fields of its call data and output, the names of the numbers its gas formula reads
from the call data, that formula at each fork, and the forks that change what it does apart from its
gas. `layout_bytes` in `EvmComputer.Precompiles` checks the sizes of the fields against EthLib's.

The addresses and forks are EthLib's (`addresses_eq` and `since_eq` in `EvmComputer.Precompiles`),
written out here so that the exporter does not build EthLib's precompiles. That file also gives
the readers that take the numbers from the call data, and proves each formula.

The names are the EIPs' names of the precompiles, as EthLib gives none.
-/

@[expose] public section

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

/-! ## Call data and output -/

/-- The size of a field: a number of bytes, or the name of a number that sets it, such as
MODEXP's `baseLength`, or `size` for the whole call data. -/
inductive Size where
  | bytes (n : Nat)
  | named (name : String)
  deriving DecidableEq

/-- One field of the call data or the output, with what it holds when its name does not say. -/
structure Field where
  name : String
  size : Size
  note : String := ""
  deriving DecidableEq

/-- The fields of the call data or the output, in order. When `repeated`, the fields are one
group that the call data repeats. `note` says what the fields do not, such as which sizes fail. -/
structure Layout where
  fields : List Field
  repeated : Bool := false
  note : String := ""
  deriving DecidableEq

/-- The bytes of the fields, once over, when each has a number of bytes. -/
def Layout.bytes (l : Layout) : Option Nat :=
  l.fields.foldr (fun f acc => match f.size, acc with
    | .bytes n, some m => some (n + m)
    | _, _ => none) (some 0)

/-- A field of `n` bytes. -/
def field (name : String) (n : Nat) (note := "") : Field := { name, size := .bytes n, note }

/-- Fields of exactly as many bytes as the call data must have, else `otherwise` happens. -/
def exactly (fields : List Field) (otherwise := "the call fails") : Layout :=
  { fields, note := s!"Exactly {({ fields } : Layout).bytes.getD 0} bytes, or {otherwise}." }

/-- Fields that a short call data fills with zero bytes. -/
def padded (fields : List Field) : Layout := { fields, note := "Missing bytes read as zero." }

/-- One group of fields that the call data repeats, with a note on the number of groups. -/
def pairs (fields : List Field) (note : String) : Layout := { fields, repeated := true, note }

/-- Points of BLS12-381 and its field elements, as EIP-2537 encodes them. -/
def blsFp : Field := field "Fp" 64
def blsFp2 : Field := field "Fp2" 128
def blsG1 : Field := field "G1" 128
def blsG2 : Field := field "G2" 256

/-- The call data of the precompile at an address. -/
def callData : Nat → Layout
  | 0x01 => padded [field "hash" 32, field "v" 32 "27 or 28", field "r" 32, field "s" 32]
  | 0x02 | 0x03 | 0x04 => { fields := [{ name := "data", size := .named "size" }] }
  | 0x05 =>
    { fields := [field "baseLength" 32, field "exponentLength" 32, field "modulusLength" 32,
        { name := "base", size := .named "baseLength" },
        { name := "exponent", size := .named "exponentLength" },
        { name := "modulus", size := .named "modulusLength" }],
      note := "Each field starts where the last ends. Missing bytes read as zero." }
  | 0x06 => padded [field "x1" 32, field "y1" 32, field "x2" 32, field "y2" 32]
  | 0x07 => padded [field "x" 32, field "y" 32, field "s" 32]
  | 0x08 => pairs [field "G1" 64, field "G2" 128] "Whole pairs only, or the call fails."
  | 0x09 => exactly [field "rounds" 4, field "h" 64, field "m" 128, field "t" 16,
      field "f" 1 "1 or 0"]
  | 0x0a => exactly [field "versionedHash" 32, field "z" 32, field "y" 32, field "commitment" 48,
      field "proof" 48]
  | 0x0b => exactly [blsG1, blsG1]
  | 0x0c => pairs [blsG1, field "scalar" 32] "One or more whole pairs, or the call fails."
  | 0x0d => exactly [blsG2, blsG2]
  | 0x0e => pairs [blsG2, field "scalar" 32] "One or more whole pairs, or the call fails."
  | 0x0f => pairs [blsG1, blsG2] "One or more whole pairs, or the call fails."
  | 0x10 => exactly [blsFp]
  | 0x11 => exactly [blsFp2]
  | 0x100 => exactly [field "hash" 32, field "r" 32, field "s" 32, field "qx" 32, field "qy" 32]
      "the output is empty"
  | _ => { fields := [] }

/-- The output of a successful call to the precompile at an address. -/
def output : Nat → Layout
  | 0x01 =>
    { fields := [field "zeros" 12, field "address" 20],
      note := "Empty when the signature is invalid." }
  | 0x02 => { fields := [field "digest" 32] }
  | 0x03 => { fields := [field "zeros" 12, field "digest" 20] }
  | 0x04 => { fields := [{ name := "data", size := .named "size" }] }
  | 0x05 => { fields := [{ name := "result", size := .named "modulusLength" }] }
  | 0x06 | 0x07 => { fields := [field "x" 32, field "y" 32] }
  | 0x08 | 0x0f => { fields := [field "success" 32 "1 or 0"] }
  | 0x09 => { fields := [field "h" 64] }
  | 0x0a => { fields := [field "FIELD_ELEMENTS_PER_BLOB" 32, field "BLS_MODULUS" 32] }
  | 0x0b | 0x0c | 0x10 => { fields := [blsG1] }
  | 0x0d | 0x0e | 0x11 => { fields := [blsG2] }
  | 0x100 => { fields := [field "valid" 32 "1"], note := "Empty when the signature is invalid." }
  | _ => { fields := [] }

/-! ## The formulas -/

/-- The size of the call data, the first number of most formulas. -/
def size : Expr := .term (.operand 0)

/-- `base + perWord × ⌈size / 32⌉`. -/
def wordExpr (base perWord : Nat) : Expr :=
  .add (.num base) (.mul (.num perWord) (.divCeil size (.num 32)))

/-- `base + perPair × ⌊size / pair⌋`: a price per whole pair of `pair` bytes. -/
def pairExpr (base perPair pair : Nat) : Expr :=
  .add (.num base) (.mul (.num perPair) (.divFloor size (.num pair)))

/-- The longer of MODEXP's base and modulus: `max(baseLength, modulusLength)`. -/
def modexpLength : Expr := .max (.term (.operand 0)) (.term (.operand 2))

/-- MODEXP's multiplication complexity at Fusaka, by EIP-7883:
`max(16, (2 × ⌈max(baseLength, modulusLength) / 8⌉ × ⌈max(baseLength, modulusLength) / 8⌉ if
32 < max(baseLength, modulusLength)))`. It is 16 up to 32 bytes, and above twice the square of
the 8-byte words, which is then at least 50. -/
def complexityExpr : Expr :=
  let words : Expr := .divCeil modexpLength (.num 8)
  .max (.num 16) (.ite (.mul (.mul (.num 2) words) words) (.lt (.num 32) modexpLength))

/-- MODEXP's multiplication complexity before Berlin, by EIP-198: of the longer length `x`, `x × x`
up to 64 bytes, `⌊x × x / 4⌋ + 96 × x − 3072` up to 1024, and `⌊x × x / 16⌋ + 480 × x − 199680`
above. -/
def firstComplexityExpr : Expr :=
  let x := modexpLength
  let long (divisor factor less : Nat) : Expr :=
    .sub (.add (.divFloor (.mul x x) (.num divisor)) (.mul (.num factor) x)) (.num less)
  .add (.add (.ite (.mul x x) (.le x (.num 64)))
      (.ite (long 4 96 3072) (.and (.lt (.num 64) x) (.le x (.num 1024)))))
    (.ite (long 16 480 199680) (.lt (.num 1024) x))

/-- MODEXP's iterations, with `perByte` for each byte of the exponent past the first 32:
`max(perByte × (max(exponentLength, 32) − 32) + ⌊log2(exponentHead)⌋, 1)`. -/
def iterationsExpr (perByte : Nat) : Expr :=
  .max (.add (.mul (.num perByte) (.sub (.max (.term (.operand 1)) (.num 32)) (.num 32)))
    (.log2 (.term (.operand 3)))) (.num 1)

/-- MODEXP's price at a fork: by EIP-7883 from Fusaka, at least 500, the complexity times the
iterations; by EIP-2565 from Berlin, at least 200, the square of the words times the iterations,
over 3; and by EIP-198 before, over 20. -/
def modexpExpr (fork : Fork) : Expr :=
  if .fusaka ≤ fork then .max (.num 500) (.mul complexityExpr (iterationsExpr 16))
  else if .berlin ≤ fork then
    let words : Expr := .divCeil modexpLength (.num 8)
    .max (.num 200) (.divFloor (.mul (.mul words words) (iterationsExpr 8)) (.num 3))
  else .divFloor (.mul firstComplexityExpr (iterationsExpr 8)) (.num 20)

/-- BLAKE2F's price: `(rounds if size = 213)`. -/
def blake2fExpr : Expr := .ite (.term (.operand 1)) (.eq size (.num 213))

/-- The gas formula of a precompile from its fork on, by its address. The three of alt_bn128 cost less
from Istanbul, by EIP-1108. The multi-scalar multiplications of BLS12-381 have none yet: they take
their discount from a table of 128 entries. -/
def priceExpr (fork : Fork) : Nat → Option Expr
  | 0x01 => some (.num 3000)
  | 0x02 => some (wordExpr 60 12)
  | 0x03 => some (wordExpr 600 120)
  | 0x04 => some (wordExpr 15 3)
  | 0x05 => some (modexpExpr fork)
  | 0x06 => some (.num (if .istanbul ≤ fork then 150 else 500))
  | 0x07 => some (.num (if .istanbul ≤ fork then 6000 else 40000))
  | 0x08 => some (if .istanbul ≤ fork then pairExpr 45000 34000 192 else pairExpr 100000 80000 192)
  | 0x09 => some blake2fExpr
  | 0x0a => some (.num 50000)
  | 0x0b => some (.num 375)
  | 0x0d => some (.num 600)
  | 0x0f => some (pairExpr 37700 32600 384)
  | 0x10 => some (.num 5500)
  | 0x11 => some (.num 23800)
  | 0x100 => some (.num 6900)
  | _ => none

/-- The gas formula of the precompile at an address at a fork, or none when the fork has no such
precompile or it has no formula yet. -/
def gasCost (fork : Fork) (a : Nat) : Option Expr :=
  if (since a).any (· ≤ fork) then priceExpr fork a else none

/-- The forks after the one that adds a precompile that change what it does apart from its gas:
MODEXP rejects a length above 1024 bytes from Fusaka, by EIP-7823. `EvmComputer.Behavior` proves
that these are all of them before Glamsterdam. -/
def behaviorForks : Nat → List Fork
  | 0x05 => [.fusaka]
  | _ => []

end EvmComputer.Precompiles
