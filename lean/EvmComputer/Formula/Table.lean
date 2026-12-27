import EvmComputer.Formula.Quote
import EvmComputer.Operands.Data
import EvmComputer.Precompiles.Data

namespace EvmComputer.Formula

open EthLib.Base (Fork)
open EthLib.Execution.Evm (Op)

abbrev History (α : Type) := List (Fork × α)

def always (entry : α) : History α := [(.frontier, entry)]

def History.latest (history : History α) (fork : Fork) : Option α :=
  (history.filter (·.1 ≤ fork)).getLast?.map (·.2)

def names (op : Op) : List String := (inputs op).getD []

def costs : (op : Op) → History (Named (Cost (names op).length))
  | .stop => always formula% "gas += 0"
  | .jumpdest => always formula% "gas += 1"
  | .address | .origin | .caller | .callvalue | .calldatasize | .codesize | .gasprice
  | .returndatasize | .coinbase | .timestamp | .number | .prevrandao | .gaslimit | .chainid
  | .basefee | .blobbasefee | .slotnum | .pop | .pc | .msize | .gas => always formula% "gas += 2"
  | .add | .sub | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not | .byte
  | .shl | .shr | .sar | .calldataload | .blobhash | .dup _ | .swap _ | .dupn | .swapn
  | .exchange => always formula% "gas += 3"
  | .push n => always (if n = 0 then formula% "gas += 2" else formula% "gas += 3")
  | .mul | .div | .sdiv | .mod | .smod | .signextend | .clz | .selfbalance => always formula% "gas += 5"
  | .addmod | .mulmod | .jump => always formula% "gas += 8"
  | .jumpi => always formula% "gas += 10"
  | .blockhash => always formula% "gas += 20"
  | .tload | .tstore => always formula% "gas += 100"
  | .exp => [
    (.frontier, formula% "gas += 10 + 10 × ⌈log256(exponent + 1)⌉"),
    (.spuriousDragon, formula% "gas += 10 + 50 × ⌈log256(exponent + 1)⌉")]
  | .keccak256 => always formula% "gas += 30 + 6 × ⌈size / 32⌉ + mem(offset, size)"
  | .calldatacopy | .codecopy | .returndatacopy => always formula% "gas += 3 + 3 × ⌈size / 32⌉ + mem(destOffset, size)"
  | .mcopy => always formula% "gas += 3 + 3 × ⌈size / 32⌉ + mem(offset, size, destOffset, size)"
  | .mload | .mstore => always formula% "gas += 3 + mem(offset, 32)"
  | .mstore8 => always formula% "gas += 3 + mem(offset, 1)"
  | .log 0 => always formula% "gas += 375 + 8 × size + mem(offset, size)"
  | .log 1 => always formula% "gas += 750 + 8 × size + mem(offset, size)"
  | .log 2 => always formula% "gas += 1125 + 8 × size + mem(offset, size)"
  | .log 3 => always formula% "gas += 1500 + 8 × size + mem(offset, size)"
  | .log 4 => always formula% "gas += 1875 + 8 × size + mem(offset, size)"
  | .«return» | .revert => always formula% "gas += mem(offset, size)"
  | .balance => [
    (.frontier, formula% "gas += 20"),
    (.tangerineWhistle, formula% "gas += 400"),
    (.istanbul, formula% "gas += 700"),
    (.berlin, formula% "gas += 100
if cold(address) then
  gas += 2500"),
    (.glamsterdam, formula% "gas += 100
if cold(address) then
  gas += 2900")]
  | .extcodesize => [
    (.frontier, formula% "gas += 20"),
    (.tangerineWhistle, formula% "gas += 700"),
    (.berlin, formula% "gas += 100
if cold(address) then
  gas += 2500"),
    (.glamsterdam, formula% "gas += 200
if cold(address) then
  gas += 2900")]
  | .extcodehash => [
    (.constantinople, formula% "gas += 400"),
    (.istanbul, formula% "gas += 700"),
    (.berlin, formula% "gas += 100
if cold(address) then
  gas += 2500"),
    (.glamsterdam, formula% "gas += 100
if cold(address) then
  gas += 2900")]
  | .extcodecopy => [
    (.frontier, formula% "gas += 20 + 3 × ⌈size / 32⌉ + mem(destOffset, size)"),
    (.tangerineWhistle, formula% "gas += 700 + 3 × ⌈size / 32⌉ + mem(destOffset, size)"),
    (.berlin, formula% "gas += 100
if cold(address) then
  gas += 2500
gas += 3 × ⌈size / 32⌉ + mem(destOffset, size)"),
    (.glamsterdam, formula% "gas += 200
if cold(address) then
  gas += 2900
gas += 3 × ⌈size / 32⌉ + mem(destOffset, size)")]
  | .sload => [
    (.frontier, formula% "gas += 50"),
    (.tangerineWhistle, formula% "gas += 200"),
    (.istanbul, formula% "gas += 800"),
    (.berlin, formula% "gas += 100
if coldSlot(key) then
  gas += 2000")]
  | .sstore => [
    (.frontier, formula% "let now = current(key)
if now = 0 and value ≠ 0 then
  gas += 20000
else
  gas += 5000
if now ≠ 0 and value = 0 then
  refund += 15000"),
    (.istanbul, formula% "let now = current(key)
let before = original(key)
gas += 800
if value ≠ now then
  if now = before then
    if before = 0 then
      gas += 19200
    else
      gas += 4200
      if value = 0 then
        refund += 15000
  else
    if before ≠ 0 then
      if now = 0 then
        refund −= 15000
      else if value = 0 then
        refund += 15000
    if value = before then
      if before = 0 then
        refund += 19200
      else
        refund += 4200"),
    (.berlin, formula% "let now = current(key)
let before = original(key)
gas += 100
if coldSlot(key) then
  gas += 2100
if value ≠ now then
  if now = before then
    if before = 0 then
      gas += 19900
    else
      gas += 2800
      if value = 0 then
        refund += 15000
  else
    if before ≠ 0 then
      if now = 0 then
        refund −= 15000
      else if value = 0 then
        refund += 15000
    if value = before then
      if before = 0 then
        refund += 19900
      else
        refund += 2800"),
    (.london, formula% "let now = current(key)
let before = original(key)
gas += 100
if coldSlot(key) then
  gas += 2100
if value ≠ now then
  if now = before then
    if before = 0 then
      gas += 19900
    else
      gas += 2800
      if value = 0 then
        refund += 4800
  else
    if before ≠ 0 then
      if now = 0 then
        refund −= 4800
      else if value = 0 then
        refund += 4800
    if value = before then
      if before = 0 then
        refund += 19900
      else
        refund += 2800"),
    (.glamsterdam, formula% "let now = current(key)
let before = original(key)
gas += 100
if coldSlot(key) then
  gas += 2000
if value ≠ now then
  if now = before then
    gas += 10000
    if before = 0 then
      state += 97920
    else if value = 0 then
      refund += 11616
  else
    if before ≠ 0 then
      if now = 0 then
        refund −= 11616
      else if value = 0 then
        refund += 11616
    if value = before then
      refund += 10000
      if before = 0 then
        state −= 97920")]
  | .selfdestruct => [
    (.frontier, formula% "if not deleted(this) then
  refund += 24000"),
    (.tangerineWhistle, formula% "gas += 5000
if not exists(address) then
  gas += 25000
if not deleted(this) then
  refund += 24000"),
    (.spuriousDragon, formula% "gas += 5000
if dead(address) and balance(this) ≠ 0 then
  gas += 25000
if not deleted(this) then
  refund += 24000"),
    (.berlin, formula% "gas += 5000
if cold(address) then
  gas += 2600
if dead(address) and balance(this) ≠ 0 then
  gas += 25000
if not deleted(this) then
  refund += 24000"),
    (.london, formula% "gas += 5000
if cold(address) then
  gas += 2600
if dead(address) and balance(this) ≠ 0 then
  gas += 25000"),
    (.glamsterdam, formula% "gas += 5000
if cold(address) then
  gas += 3000
if dead(address) and balance(this) ≠ 0 then
  gas += 9000
  state += 183600")]
  | .call => [
    (.frontier, formula% "gas += 40
if not exists(address) then
  gas += 25000
if value ≠ 0 then
  gas += 9000
gas += mem(argsOffset, argsSize, retOffset, retSize)
gas += requested
gasAfter −= requested
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.tangerineWhistle, formula% "gas += 700
if not exists(address) then
  gas += 25000
if value ≠ 0 then
  gas += 9000
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.spuriousDragon, formula% "gas += 700
if value ≠ 0 then
  gas += 9000
  if dead(address) then
    gas += 25000
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.berlin, formula% "gas += 100
if cold(address) then
  gas += 2500
if value ≠ 0 then
  gas += 9000
  if dead(address) then
    gas += 25000
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.pectra, formula% "gas += 100
if cold(address) then
  gas += 2500
if value ≠ 0 then
  gas += 9000
  if dead(address) then
    gas += 25000
if delegated(address) then
  gas += 100
  if cold(delegate(address)) and delegate(address) ≠ address then
    gas += 2500
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.glamsterdam, formula% "gas += 100
if cold(address) then
  gas += 2900
if value ≠ 0 then
  gas += 11300
  if dead(address) then
    state += 183600
    if not childsucceeds then
      stateAfter −= 183600
if delegated(address) then
  gas += 100
  if cold(delegate(address)) and delegate(address) ≠ address then
    gas += 2900
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund
stateAfter += childstate")]
  | .callcode => [
    (.frontier, formula% "gas += 40
if value ≠ 0 then
  gas += 9000
gas += mem(argsOffset, argsSize, retOffset, retSize)
gas += requested
gasAfter −= requested
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.tangerineWhistle, formula% "gas += 700
if value ≠ 0 then
  gas += 9000
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.berlin, formula% "gas += 100
if cold(address) then
  gas += 2500
if value ≠ 0 then
  gas += 9000
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.pectra, formula% "gas += 100
if cold(address) then
  gas += 2500
if value ≠ 0 then
  gas += 9000
if delegated(address) then
  gas += 100
  if cold(delegate(address)) and delegate(address) ≠ address then
    gas += 2500
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund"),
    (.glamsterdam, formula% "gas += 100
if cold(address) then
  gas += 2900
if value ≠ 0 then
  gas += 11300
if delegated(address) then
  gas += 100
  if cold(delegate(address)) and delegate(address) ≠ address then
    gas += 2900
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
if value ≠ 0 then
  gasAfter −= 2300
refund += childrefund
stateAfter += childstate")]
  | .delegatecall => [
    (.homestead, formula% "gas += 40
gas += mem(argsOffset, argsSize, retOffset, retSize)
gas += requested
gasAfter −= requested
gasAfter += childgas
refund += childrefund"),
    (.tangerineWhistle, formula% "gas += 700
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
refund += childrefund"),
    (.berlin, formula% "gas += 100
if cold(address) then
  gas += 2500
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
refund += childrefund"),
    (.pectra, formula% "gas += 100
if cold(address) then
  gas += 2500
if delegated(address) then
  gas += 100
  if cold(delegate(address)) and delegate(address) ≠ address then
    gas += 2500
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
refund += childrefund"),
    (.glamsterdam, formula% "gas += 100
if cold(address) then
  gas += 2900
if delegated(address) then
  gas += 100
  if cold(delegate(address)) and delegate(address) ≠ address then
    gas += 2900
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
refund += childrefund
stateAfter += childstate")]
  | .staticcall => [
    (.byzantium, formula% "gas += 700
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
refund += childrefund"),
    (.berlin, formula% "gas += 100
if cold(address) then
  gas += 2500
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
refund += childrefund"),
    (.pectra, formula% "gas += 100
if cold(address) then
  gas += 2500
if delegated(address) then
  gas += 100
  if cold(delegate(address)) and delegate(address) ≠ address then
    gas += 2500
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
refund += childrefund"),
    (.glamsterdam, formula% "gas += 100
if cold(address) then
  gas += 2900
if delegated(address) then
  gas += 100
  if cold(delegate(address)) and delegate(address) ≠ address then
    gas += 2900
gas += mem(argsOffset, argsSize, retOffset, retSize)
gasAfter += childgas
refund += childrefund
stateAfter += childstate")]
  | .create => [
    (.frontier, formula% "gas += 32000 + mem(offset, size)
gasAfter += childgas
refund += childrefund"),
    (.shapella, formula% "gas += 32000 + 2 × ⌈size / 32⌉ + mem(offset, size)
gasAfter += childgas
refund += childrefund"),
    (.glamsterdam, formula% "gas += 12000 + 2 × ⌈size / 32⌉ + mem(offset, size)
if value ≤ balance(this) and nonce(this) < 2 ** 64 − 1 and depth < 1024 and dead(created) then
  state += 183600
  if not childsucceeds then
    stateAfter −= 183600
gasAfter += childgas
refund += childrefund
stateAfter += childstate")]
  | .create2 => [
    (.constantinople, formula% "gas += 32000 + 6 × ⌈size / 32⌉ + mem(offset, size)
gasAfter += childgas
refund += childrefund"),
    (.shapella, formula% "gas += 32000 + 8 × ⌈size / 32⌉ + mem(offset, size)
gasAfter += childgas
refund += childrefund"),
    (.glamsterdam, formula% "gas += 12000 + 8 × ⌈size / 32⌉ + mem(offset, size)
if value ≤ balance(this) and nonce(this) < 2 ** 64 − 1 and depth < 1024 and dead(created) then
  state += 183600
  if not childsucceeds then
    stateAfter −= 183600
gasAfter += childgas
refund += childrefund
stateAfter += childstate")]

def halts : (op : Op) → History (Named (Halt (names op).length))
  | .jump => always formula% "not jumpdest(counter)"
  | .jumpi => always formula% "b ≠ 0 and not jumpdest(counter)"
  | .returndatacopy => always formula% "offset + size > returndatasize"
  | .tstore | .log _ | .selfdestruct => always formula% "static"
  | .sstore => [(.frontier, formula% "static"), (.istanbul, formula% "static or gasleft ≤ 2300")]
  | .call => always formula% "static and value ≠ 0"
  | .create | .create2 =>
    [(.frontier, formula% "static"), (.shapella, formula% "static or size > 49152"), (.glamsterdam, formula% "static or size > 131072")]
  | _ => always formula% "false"

def outputFormulas : (op : Op) → Option (Named (Output (names op).length))
  | .add => some formula% "a + b"
  | .mul => some formula% "a × b"
  | .sub => some formula% "a − b"
  | .div => some formula% "if b = 0 then
  0
else
  ⌊a / b⌋"
  | .sdiv => some formula% "if b = 0 then
  0
else
  truncDiv(signed(a), signed(b))"
  | .mod => some formula% "if b = 0 then
  0
else
  a % b"
  | .smod => some formula% "if b = 0 then
  0
else
  signed(a) % signed(b)"
  | .addmod => some formula% "if N = 0 then
  0
else
  (a + b) % N"
  | .mulmod => some formula% "if N = 0 then
  0
else
  (a × b) % N"
  | .exp => some formula% "base ** exponent"
  | .signextend => some formula% "if b < 31 then
  let shift = 248 − 8 × b
  signed(x << shift) >> shift
else
  x"
  | .lt => some formula% "a < b"
  | .gt => some formula% "a > b"
  | .slt => some formula% "signed(a) < signed(b)"
  | .sgt => some formula% "signed(a) > signed(b)"
  | .eq => some formula% "a = b"
  | .iszero => some formula% "a = 0"
  | .and => some formula% "a & b"
  | .or => some formula% "a | b"
  | .xor => some formula% "a ^ b"
  | .not => some formula% "~a"
  | .byte => some formula% "if i < 32 then
  (x >> (248 − 8 × i)) & 255
else
  0"
  | .shl => some formula% "value << shift"
  | .shr => some formula% "value >> shift"
  | .sar => some formula% "signed(value) >> shift"
  | .clz => some formula% "256 − ⌊log2(2 × x + 1)⌋"
  | _ => none

def precompileCosts :
    (address : Nat) → History (Named (Cost (Precompiles.inputs address).length))
  | 0x01 => always formula% "gas += 3000"
  | 0x02 => always formula% "gas += 60 + 12 × ⌈size / 32⌉"
  | 0x03 => always formula% "gas += 600 + 120 × ⌈size / 32⌉"
  | 0x04 => always formula% "gas += 15 + 3 × ⌈size / 32⌉"
  | 0x05 => [
    (.byzantium, formula% "let length = max(baseLength, modulusLength)
let iterations = max(8 × (max(exponentLength, 32) − 32) + ⌊log2(exponentHead)⌋, 1)
let complexity =
  if length ≤ 64 then
    length × length
  else if length ≤ 1024 then
    ⌊length × length / 4⌋ + 96 × length − 3072
  else
    ⌊length × length / 16⌋ + 480 × length − 199680
gas += ⌊complexity × iterations / 20⌋"),
    (.berlin, formula% "let length = max(baseLength, modulusLength)
let words = ⌈length / 8⌉
let iterations = max(8 × (max(exponentLength, 32) − 32) + ⌊log2(exponentHead)⌋, 1)
gas += max(200, ⌊words × words × iterations / 3⌋)"),
    (.fusaka, formula% "let length = max(baseLength, modulusLength)
let words = ⌈length / 8⌉
let iterations = max(16 × (max(exponentLength, 32) − 32) + ⌊log2(exponentHead)⌋, 1)
let complexity =
  if length ≤ 32 then
    16
  else
    2 × words × words
gas += max(500, complexity × iterations)")]
  | 0x06 => [(.byzantium, formula% "gas += 500"), (.istanbul, formula% "gas += 150")]
  | 0x07 => [(.byzantium, formula% "gas += 40000"), (.istanbul, formula% "gas += 6000")]
  | 0x08 => [(.byzantium, formula% "gas += 100000 + 80000 × ⌊size / 192⌋"), (.istanbul, formula% "gas += 45000 + 34000 × ⌊size / 192⌋")]
  | 0x09 => always formula% "if size = 213 then
  gas += rounds"
  | 0x0a => always formula% "gas += 50000"
  | 0x0b => always formula% "gas += 375"
  | 0x0d => always formula% "gas += 600"
  | 0x0f => always formula% "gas += 37700 + 32600 × ⌊size / 384⌋"
  | 0x10 => always formula% "gas += 5500"
  | 0x11 => always formula% "gas += 23800"
  | 0x100 => always formula% "gas += 6900"
  | _ => []

end EvmComputer.Formula
