module

public import EthLib.Execution.Evm.Op

/-!
# Behavior data

The forks that change what an opcode does apart from its gas, and those that change the refund that
it adds. `EvmComputer.Behavior` proves that these are all of them before Glamsterdam.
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
* The calls: they run the code that a delegation names (EIP-7702). -/
def behaviorForks : Op → List Fork
  | .create => [.homestead, .spuriousDragon, .london]
  | .create2 => [.london]
  | .prevrandao => [.paris]
  | .selfdestruct => [.dencun]
  | .call | .callcode | .delegatecall | .staticcall => [.pectra]
  | _ => []

/-- The forks after the one that adds an opcode that change the refund that its step adds.

* SSTORE: net metering (EIP-2200), its prices from Berlin (EIP-2929), and the smaller refund to clear
  a slot (EIP-3529).
* SELFDESTRUCT: no refund (EIP-3529). -/
def refundForks : Op → List Fork
  | .sstore => [.istanbul, .berlin, .london]
  | .selfdestruct => [.london]
  | _ => []

end EvmComputer.Behavior
