import EvmComputer.Formula.Proofs.Agreement

namespace EvmComputer.Formula

rows .frontier [.create, .call, .callcode]
rows .shapella [.create, .create2]
rows .glamsterdam [.create, .call, .callcode, .delegatecall, .create2, .staticcall]
rows .tangerineWhistle [.call, .callcode, .delegatecall]
rows .spuriousDragon [.call]
rows .berlin [.call, .callcode, .delegatecall, .staticcall]
rows .pectra [.call, .callcode, .delegatecall, .staticcall]
rows .homestead [.delegatecall]
rows .constantinople [.create2]
rows .byzantium [.staticcall]

end EvmComputer.Formula
