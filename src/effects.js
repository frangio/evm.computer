// What each instruction does to the stack, and what each precompile reads and returns, in the short
// names of the overview. A letter says what kind of word it is and a subscript, after `_`, which one.
// A dot stands for no words.
export const effects = {
  STOP: '· → ·', ADD: 'a b → a + b', MUL: 'a b → a × b', SUB: 'a b → a − b', DIV: 'a b → a / b',
  SDIV: 'a b → a / b', MOD: 'a b → a % b', SMOD: 'a b → a % b', ADDMOD: 'a b c → (a + b) % c',
  MULMOD: 'a b c → (a × b) % c', EXP: 'a b → a ** b', SIGNEXTEND: 'i a → b',

  LT: 'a b → a < b', GT: 'a b → a > b', SLT: 'a b → a < b', SGT: 'a b → a > b', EQ: 'a b → a = b',
  ISZERO: 'a → a = 0', AND: 'a b → a & b', OR: 'a b → a | b', XOR: 'a b → a ^ b', NOT: 'a → ~a',
  BYTE: 'i a → b', SHL: 'a b → b << a', SHR: 'a b → b >> a', SAR: 'a b → b >> a', CLZ: 'a → b',

  KECCAK256: 'i_mem n → h',

  ADDRESS: '· → A', BALANCE: 'A → v', ORIGIN: '· → A', CALLER: '· → A', CALLVALUE: '· → v',
  CALLDATALOAD: 'i_cd → a', CALLDATASIZE: '· → n_cd', CALLDATACOPY: 'i_mem i_cd n → ·',
  CODESIZE: '· → n_code', CODECOPY: 'i_mem i_code n → ·', GASPRICE: '· → v', EXTCODESIZE: 'A → n_code',
  EXTCODECOPY: 'A i_mem i_code n → ·', RETURNDATASIZE: '· → n_rd', RETURNDATACOPY: 'i_mem i_rd n → ·',
  EXTCODEHASH: 'A → h',

  BLOCKHASH: 'a → h', COINBASE: '· → A', TIMESTAMP: '· → a', NUMBER: '· → a', PREVRANDAO: '· → a',
  GASLIMIT: '· → g', CHAINID: '· → a', SELFBALANCE: '· → v', BASEFEE: '· → v', BLOBHASH: 'i_blob → h',
  BLOBBASEFEE: '· → v', SLOTNUM: '· → a',

  POP: 'a → ·', MLOAD: 'i_mem → a', MSTORE: 'i_mem a → ·', MSTORE8: 'i_mem a → ·', SLOAD: 'k → a',
  SSTORE: 'k a → ·', JUMP: 'i_code → ·', JUMPI: 'i_code a → ·', PC: '· → i_code', MSIZE: '· → n_mem',
  GAS: '· → g', JUMPDEST: '· → ·', TLOAD: 'k → a', TSTORE: 'k a → ·', MCOPY: 'i_mem j_mem n → ·',
  PUSH0: '· → a',

  // One row stands for up to 16 numbered variants, under the first.
  PUSH1: '· → a', PUSH17: '· → a', DUP1: 'a → a a', SWAP1: 'a b → b a',

  LOG0: 'i_mem n → ·', LOG1: 'i_mem n t_0 → ·', LOG2: 'i_mem n t_0 t_1 → ·',
  LOG3: 'i_mem n t_0 t_1 t_2 → ·', LOG4: 'i_mem n t_0 t_1 t_2 t_3 → ·',

  // Their immediates say how deep the words are.
  DUPN: '… a → a … a', SWAPN: 'a … b → b … a', EXCHANGE: '… a … b → … b … a',

  CREATE: 'v i_mem n → A', CALL: 'g A v i_in n_in i_out n_out → ok',
  CALLCODE: 'g A v i_in n_in i_out n_out → ok', RETURN: 'i_mem n → ·',
  DELEGATECALL: 'g A i_in n_in i_out n_out → ok', CREATE2: 'v i_mem n a → A',
  STATICCALL: 'g A i_in n_in i_out n_out → ok', REVERT: 'i_mem n → ·', SELFDESTRUCT: 'A → ·',

  ECRECOVER: 'h v r s → A', SHA256: 'm → h', RIPEMD160: 'm → h', IDENTITY: 'm → m',
  MODEXP: 'n_b n_e n_m b e m → b ** e % m', ECADD: 'x_1 y_1 x_2 y_2 → x y', ECMUL: 'x y s → x y',
  ECPAIRING: 'G_1 G_2 → ok', BLAKE2F: 'r h m t f → h', POINT_EVALUATION: 'h z y C P → n p',
  BLS12_G1ADD: 'G_1 G_1 → G_1', BLS12_G1MSM: 'G_1 s → G_1', BLS12_G2ADD: 'G_2 G_2 → G_2',
  BLS12_G2MSM: 'G_2 s → G_2', BLS12_PAIRING_CHECK: 'G_1 G_2 → ok', BLS12_MAP_FP_TO_G1: 'x → G_1',
  BLS12_MAP_FP2_TO_G2: 'x → G_2', P256VERIFY: 'h r s x y → ok',
}

// The immediates that the overview shows beside a name, in the same short names.
export const immediates = { PUSH1: ['a'], PUSH17: ['a'], DUPN: ['n'], SWAPN: ['n'], EXCHANGE: ['n', 'm'] }

// Each numbered variant has its own card. Those after the first leave out the words in between.
const variants = { PUSH: '· → a', DUP: '… a → a … a', SWAP: 'a … b → b … a' }
const family = (name) => name.replace(/\d+$/, '')
export const effectOf = (name) => effects[name] ?? variants[family(name)]
export const immediatesOf = (name) =>
  immediates[family(name) === 'PUSH' && name !== 'PUSH0' ? 'PUSH1' : name] ?? []
