module

public import EthLib.Execution.Evm.Op

/-!
# Behavior data

The forks that change what an opcode does apart from its gas. `EvmComputer.Behavior` proves that these
are all of them up to Glamsterdam.
-/

@[expose] public section

namespace EvmComputer.Behavior

open EthLib.Base (Fork)
open EthLib.Execution.Evm (Op)

/-- The forks after the one that adds an opcode that change its behavior: what its step does, or
for a creation what runs before and after the code of its message.

* CREATE: a creation that cannot pay for its code fails from Homestead (EIP-2), a contract starts
  with nonce 1 from Spurious Dragon (EIP-161) and has at most 24576 bytes (EIP-170), and its code
  cannot start with `0xef` from London (EIP-3541).
* PREVRANDAO: the randomness of the beacon chain in place of the difficulty (EIP-4399).
* SELFDESTRUCT: it deletes only an account created in the same transaction (EIP-6780).
* The calls: they run the code that a delegation names (EIP-7702).
* The opcodes that move ether to another account, at Glamsterdam: the move adds a log (EIP-7708). There a
  contract can also have 65536 bytes (EIP-7954), and SELFDESTRUCT no longer burns ether (EIP-8246). -/
def behaviorForks : Op → List Fork
  | .create => [.homestead, .spuriousDragon, .london, .glamsterdam]
  | .create2 => [.london, .glamsterdam]
  | .prevrandao => [.paris]
  | .selfdestruct => [.dencun, .glamsterdam]
  | .call => [.pectra, .glamsterdam]
  | .callcode | .delegatecall | .staticcall => [.pectra]
  | _ => []

end EvmComputer.Behavior
