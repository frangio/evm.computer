import assert from 'node:assert/strict'
import test from 'node:test'
import wabt from 'wabt'
import exported from '../data/instructions.json' with { type: 'json' }
import { fromInstructions, overviewGroups, pathOf, readCatalog, rowLabel } from '../src/catalog.js'
import { effects, immediates as shownImmediates } from '../src/effects.js'

test('only standard numbered families share a row, preserving every variant in byte order', () => {
  const opcodes = [
    ['5F', 'PUSH0'], ['60', 'PUSH1'], ['6F', 'PUSH16'], ['70', 'PUSH17'], ['7F', 'PUSH32'], ['80', 'DUP1'],
    ['90', 'SWAP1'], ['9F', 'SWAP16'], ['E6', 'DUPN'], ['E7', 'SWAPN'],
  ].map(([code, name]) => ({ code, name }))
  assert.deepEqual(
    overviewGroups(opcodes).map(({ digit, rows }) => [digit, rows.map(({ items }) => items.map(({ name }) => name))]),
    [
      ['5', [['PUSH0']]],
      ['6', [['PUSH1', 'PUSH16']]],
      ['7', [['PUSH17', 'PUSH32']]],
      ['8', [['DUP1']]],
      ['9', [['SWAP1', 'SWAP16']]],
      ['E', [['DUPN'], ['SWAPN']]],
    ],
  )
  assert.deepEqual(
    overviewGroups(opcodes).flatMap(({ rows }) => rows.map(rowLabel)).slice(0, 3),
    [{ code: '5F', name: 'PUSH0' }, { code: '6…', name: 'PUSH1–16' }, { code: '7…', name: 'PUSH17–32' }],
  )
})

test('every row of the overview has the immediates of the data and an effect that takes as many words as EthLib says', () => {
  const { opcodes, precompiles } = readCatalog(fromInstructions(exported))
  const heads = overviewGroups(opcodes).flatMap(({ rows }) => rows.map(({ items }) => items[0]))
  assert.deepEqual(Object.keys(effects).toSorted(), [...heads, ...precompiles].map(({ name }) => name).toSorted())
  // A side with no words has a dot, and an empty one is a mistake.
  for (const { name, immediates = [], stack } of heads) {
    assert.equal(shownImmediates[name]?.length ?? 0, immediates.length, name)
    const [before, after = ''] = effects[name].split('→').map((side) => side.trim())
    // These draw the same words in both places, with … for the unchanged ones.
    if (stack.before.some((word) => word.kept)) {
      const drawn = (words) => words.map((word) => (word.kept ? '…' : word)).join(' ')
      assert.deepEqual([before, after], [drawn(stack.before), drawn(stack.after)], name)
      continue
    }
    assert.equal(before === '·' ? 0 : before.split(' ').length, stack.before.length, name)
    assert.notEqual(before, '', name)
    assert.notEqual(after, '', name)
    assert.equal(after !== '·', stack.after.length > 0, name)
  }
})

const stop = {
  code: '00',
  name: 'STOP',
  fork: 'Frontier',
  stack: { before: [], after: [] },
  gas: '?',
}

test('accepts sparse, unordered catalogs', () => {
  const invalid = { ...stop, code: 'FE', name: 'INVALID' }
  const exp = { ...stop, code: '0A', name: 'EXP' }
  assert.deepEqual(readCatalog({ version: 1, opcodes: [invalid, stop, exp] }).opcodes, [stop, exp, invalid])
})

test('builds a valid catalog from the EthLib export', () => {
  const instructions = [
    { code: '0A', name: 'EXP', fork: 'Frontier', inputs: ['base', 'exponent'], outputs: ['base ** exponent'], gas: '10 + 50 × ⌈log₂₅₆(exponent + 1)⌉' },
    { code: '52', name: 'MSTORE', fork: 'Frontier', inputs: ['offset', 'value'], outputs: [], gas: '?' },
    { code: 'E6', name: 'DUPN', fork: 'Glamsterdam', inputs: [{ kept: 'n − 1' }, 'a'], outputs: ['a', { kept: 'n − 1' }, 'a'], gas: '?' },
  ]
  const [exp, mstore, dupn] = readCatalog(fromInstructions({ instructions })).opcodes
  assert.deepEqual(exp.stack, { before: ['base', 'exponent'], after: ['base ** exponent'] })
  assert.equal(exp.gas, '10 + 50 × ⌈log₂₅₆(exponent + 1)⌉')
  assert.deepEqual(mstore.stack, { before: ['offset', 'value'], after: [] })
  assert.deepEqual(dupn.stack.after, ['a', { kept: 'n − 1' }, 'a'])
})

test('gives each era of an instruction and of a precompile a calculator with its own prices', async () => {
  const { opcodes, precompiles } = readCatalog(fromInstructions(exported))
  const entries = [...opcodes, ...precompiles]
  const { buffer } = (await wabt()).parseWat('gas.wat', exported.gas.wat).toBinary({})
  const { instance } = await WebAssembly.instantiate(buffer)
  const eras = (name) => entries.find((entry) => entry.name === name).history
  const runAll = (era, values) =>
    instance.exports[era.calculator.function](...era.calculator.inputs.map(({ name }) => BigInt(values[name]))).map(Number)
  const run = (era, values) => runAll(era, values)[0]

  // The prices of EIP-150, EIP-1884 and EIP-2929, for a cold slot.
  assert.deepEqual(
    eras('SLOAD').map((era) => [era.fork, run(era, { 'cold(this, key)': 1 })]),
    [['Frontier', 50], ['TangerineWhistle', 200], ['Istanbul', 800], ['Berlin', 2100]],
  )
  // Writing 2 over a slot that the transaction already changed from 0 to 1, which EIP-2200 made cheap.
  const dirty = { 'cold(this, key)': 0, 'original(key)': 0, 'current(key)': 1, value: 2 }
  assert.deepEqual(
    eras('SSTORE').map((era) => [era.fork, era.changes, run(era, dirty)]),
    [
      ['Frontier', ['introduced'], 5000],
      ['Istanbul', ['gas', 'halts', 'refund'], 800],
      ['Berlin', ['gas', 'refund'], 100],
      ['London', ['refund'], 100],
      ['Glamsterdam', ['gas', 'refund', 'state'], 100],
    ],
  )
  // The refunds of EIP-2200, EIP-2929, EIP-3529 and EIP-8038 for a warm slot, apart from the gas.
  const refunds = (original, current, value) =>
    eras('SSTORE').map((era) => {
      const slot = { 'cold(this, key)': 0, 'original(key)': original, 'current(key)': current, value }
      return runAll(era, slot)[1]
    })
  assert.deepEqual(refunds(1, 1, 0), [15000, 15000, 15000, 4800, 11616]) // clear a slot
  assert.deepEqual(refunds(1, 0, 2), [0, -15000, -15000, -4800, -11616]) // fill it again
  assert.deepEqual(refunds(1, 0, 1), [0, -10800, -12200, -2000, -1616]) // put back its value
  assert.deepEqual(refunds(0, 1, 0), [15000, 19200, 19900, 19900, 10000]) // put back 0
  // EIP-8037 prices a new slot as 64 bytes of state and a new account as 120, at 1530 each, apart from
  // the gas. A slot that the transaction empties again gives its price back.
  const glamsterdam = (name, values) =>
    runAll(eras(name).at(-1), new Proxy(values, { get: (known, key) => known[key] ?? 0 }))
  assert.deepEqual(glamsterdam('SSTORE', { value: 1 }), [10100, 0, 97920])
  assert.deepEqual(glamsterdam('SSTORE', { 'current(key)': 1 }), [100, 10000, -97920])
  assert.deepEqual(glamsterdam('SSTORE', { 'original(key)': 1, 'current(key)': 1, value: 2 }), [10100, 0, 0])
  assert.deepEqual(glamsterdam('CALL', { value: 1, 'dead(address)': 1, childgas: 2300 }), [11400, 0, 183600])
  assert.deepEqual(glamsterdam('CREATE', { 'dead(created)': 1 }), [12000, 0, 183600])
  assert.deepEqual(glamsterdam('SLOTNUM', {}), [2, 0, 0])
  // The ranges of the execution gas at Glamsterdam: a new slot costs the most, state gas apart.
  assert.deepEqual(eras('SSTORE').at(-1).gasRange, { min: 100, max: 12100 })
  assert.deepEqual(eras('CREATE').at(-1).gasRange, { min: 12000, max: null })
  // No earlier fork has state gas.
  for (const { history } of entries) {
    for (const { fork, state } of history) assert.ok(fork === 'Glamsterdam' || state === '0' || state === undefined, fork)
  }
  // EIP-3529 ends the refund of SELFDESTRUCT, which only the first deletion of an account adds.
  const selfdestruct = (era, deleted) =>
    runAll(era, new Proxy({}, { get: (_, name) => (name === 'deleted(this)' ? deleted : 0) }))[1]
  assert.deepEqual(
    eras('SELFDESTRUCT').map((era) => [era.fork, selfdestruct(era, 0), selfdestruct(era, 1)]),
    [
      ['Frontier', 24000, 0],
      ['TangerineWhistle', 24000, 0],
      ['SpuriousDragon', 24000, 0],
      ['Berlin', 24000, 0],
      ['London', 0, 0],
      ['Dencun', 0, 0],
      ['Glamsterdam', 0, 0],
    ],
  )
  assert.equal(eras('CALL').at(-1).refund, 'childrefund')
  // The examples of EIP-1108, for two pairs.
  assert.deepEqual(
    eras('ECPAIRING').map((era) => [era.fork, run(era, { size: 384 })]),
    [['Byzantium', 260000], ['Istanbul', 113000]],
  )
  for (const { history } of entries) {
    for (const { calculator } of history) {
      if (!calculator) continue
      const compiled = instance.exports[calculator.function]
      assert.equal(compiled?.length, calculator.inputs.length, calculator.function)
    }
  }
})

test('rejects duplicate bytes and names', () => {
  for (const other of [
    { ...stop, code: '01' },
    { ...stop, name: 'HALT' },
  ]) {
    assert.throws(() => readCatalog({ version: 1, opcodes: [stop, other] }), /duplicate/)
  }
})

test('rejects incompatible catalogs and presentation strings in structured fields', () => {
  assert.throws(() => readCatalog({ version: 2, opcodes: [stop] }), /version/)
  assert.throws(() => readCatalog({ version: 1, opcodes: [] }), /opcodes/)
  for (const change of [{ code: '0x00' }, { gas: '' }, { stack: { before: [], after: 'a' } }]) {
    assert.throws(() => readCatalog({ version: 1, opcodes: [{ ...stop, ...change }] }), /opcodes\/0/)
  }
})

test('sorts precompiles by address, past one byte, and keeps names unique across both lists', () => {
  const layout = { fields: [{ name: 'data', size: 'size' }], repeated: false }
  const precompile = (code, name) => ({ code, name, fork: 'Frontier', gas: '?', callData: layout, output: layout })
  const precompiles = [precompile('100', 'P256VERIFY'), precompile('11', 'BLS12_MAP_FP2_TO_G2'), precompile('01', 'ECRECOVER')]
  const catalog = readCatalog(fromInstructions({ instructions: [{ ...stop, inputs: [], outputs: [] }], precompiles }))
  assert.deepEqual(
    catalog.precompiles.map((p) => p.code),
    ['01', '11', '100'],
  )
  // An opcode and a precompile may share a code, but not a name.
  assert.equal(catalog.opcodes[0].code, '00')
  assert.throws(
    () => readCatalog({ version: 1, opcodes: [stop], precompiles: [precompile('01', 'STOP')] }),
    /duplicate name STOP/,
  )
  assert.throws(() => readCatalog({ version: 1, opcodes: [stop], precompiles: [precompile('0x01', 'X')] }), /precompiles\/0/)
  assert.deepEqual(
    [catalog.opcodes[0], ...catalog.precompiles].map(pathOf),
    ['/instruction/00', '/precompile/001', '/precompile/011', '/precompile/100'],
  )
  assert.deepEqual(catalog.precompiles[0].callData, layout)
  const { callData, ...noCallData } = precompile('01', 'X')
  assert.throws(() => readCatalog({ version: 1, opcodes: [stop], precompiles: [noCallData] }), /precompiles\/0/)
})
