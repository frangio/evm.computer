import EvmComputer.Formula.Meaning
import EvmComputer.Precompiles

namespace EvmComputer.Formula

open EthLib.Base (Fork)
open EthLib.Execution.Evm.Precompiles (price isPrecompile)

def precompileCostAt (fork : Fork) (address : Nat) :
    Option (Cost (Precompiles.inputs address).length) :=
  if (Precompiles.since address).any (· ≤ fork) then
    ((precompileCosts address).latest fork).map (·.formula)
  else none

structure Prices (fork : Fork) (address : Nat) (cost : Cost n) : Prop where
  exists_ : isPrecompile fork address = true
  gas (reads : Reads Read) (data : ByteArray) :
    (price fork address data).map Int.ofNat = some (cost.gasPaid (fun _ _ => Name.value reads)
      (.ofOperands fun i => (((Precompiles.read address data).getD i 0 : Nat) : Int)))
  refund (reads : Reads Name) (env) : cost.refund reads env = 0
  state (reads : Reads Name) (env) : cost.statePaid reads env = 0

end EvmComputer.Formula
