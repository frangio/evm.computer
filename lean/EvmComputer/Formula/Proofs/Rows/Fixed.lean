import EvmComputer.Formula.Proofs.Agreement

namespace EvmComputer.Formula

rows .frontier [.stop, .add, .mul, .sub, .div, .sdiv, .mod, .smod, .addmod, .mulmod, .exp,
  .signextend, .lt, .gt, .slt, .sgt, .eq, .iszero, .and, .or, .xor, .not, .byte, .keccak256,
  .address, .origin, .caller, .callvalue, .calldataload, .calldatasize, .calldatacopy, .codesize,
  .codecopy, .gasprice, .blockhash, .coinbase, .timestamp, .number, .prevrandao, .gaslimit, .pop,
  .mload, .mstore, .mstore8, .jump, .jumpi, .pc, .msize, .gas, .jumpdest, .push 1, .push 2,
  .push 3, .push 4, .push 5, .push 6, .push 7, .push 8, .push 9, .push 10, .push 11, .push 12,
  .push 13, .push 14, .push 15, .push 16, .push 17, .push 18, .push 19, .push 20, .push 21,
  .push 22, .push 23, .push 24, .push 25, .push 26, .push 27, .push 28, .push 29, .push 30,
  .push 31, .push 32, .dup 0, .dup 1, .dup 2, .dup 3, .dup 4, .dup 5, .dup 6, .dup 7, .dup 8,
  .dup 9, .dup 10, .dup 11, .dup 12, .dup 13, .dup 14, .dup 15, .swap 0, .swap 1, .swap 2,
  .swap 3, .swap 4, .swap 5, .swap 6, .swap 7, .swap 8, .swap 9, .swap 10, .swap 11, .swap 12,
  .swap 13, .swap 14, .swap 15, .log 0, .log 1, .log 2, .log 3, .log 4, .«return»]
rows .spuriousDragon [.exp]
rows .constantinople [.shl, .shr, .sar]
rows .fusaka [.clz]
rows .byzantium [.returndatasize, .returndatacopy, .revert]
rows .istanbul [.chainid, .selfbalance]
rows .london [.basefee]
rows .dencun [.blobhash, .blobbasefee, .tload, .tstore, .mcopy]
rows .glamsterdam [.slotnum, .dupn, .swapn, .exchange]
rows .shapella [.push 0]

end EvmComputer.Formula
