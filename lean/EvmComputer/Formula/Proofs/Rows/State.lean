import EvmComputer.Formula.Proofs.Agreement

namespace EvmComputer.Formula

rows .frontier [.balance, .extcodesize, .extcodecopy, .sload, .sstore, .selfdestruct]
rows .tangerineWhistle [.balance, .extcodesize, .extcodecopy, .sload, .selfdestruct]
rows .istanbul [.balance, .extcodehash, .sload, .sstore]
rows .berlin [.balance, .extcodesize, .extcodecopy, .extcodehash, .sload, .sstore, .selfdestruct]
rows .glamsterdam [.balance, .extcodesize, .extcodecopy, .extcodehash, .sstore, .selfdestruct]
rows .constantinople [.extcodehash]
rows .london [.sstore, .selfdestruct]
rows .spuriousDragon [.selfdestruct]

end EvmComputer.Formula
