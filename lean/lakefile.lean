import Lake
open Lake DSL

/-!
Generates the site's instruction data from EthLib, with proofs that it matches EthLib.

`lake exe instructions <path>` writes the JSON file.
`lake build` checks the proofs.
-/

package «evm-computer»

-- The EthLib commit that the data and the proofs describe.
require EthLib from git "https://github.com/ethereum/EthLib" @
  "2de0f470cdc75f278d12cf898c5346c888fda8ca"

-- Talos, the WebAssembly semantics the gas calculator's code is proved against.
require Interpreter from git "https://github.com/cajal-technologies/talos" @
  "33d92eb2ce0c90786dfc58ee9e590e3c74079024" / "interpreter"

@[default_target]
lean_lib EvmComputer where
  globs := #[.submodules `EvmComputer]

@[default_target]
lean_exe instructions where
  root := `Main
