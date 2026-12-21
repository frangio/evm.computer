import assert from 'node:assert/strict'
import test from 'node:test'
import { fromInstructions, readCatalog, sidebarGroups } from '../src/catalog.js'

test('only standard numbered families collapse, preserving every variant in byte order', () => {
  const names = ['PUSH0', 'PUSH1', 'PUSH32', 'DUP1', 'DUP16', 'SWAP1', 'SWAP16', 'DUPN', 'SWAPN']
  const groups = sidebarGroups(names.map((name) => ({ name })))
  assert.deepEqual(
    groups.map((group) => group.family),
    [null, 'PUSH', 'DUP', 'SWAP', null, null],
  )
  assert.deepEqual(
    groups.flatMap((group) => group.items.map((op) => op.name)),
    names,
  )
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
  assert.deepEqual(readCatalog({ version: 1, opcodes: [invalid, stop, exp] }), [stop, exp, invalid])
})

test('builds a valid catalog from the EthLib export', () => {
  const instructions = [
    { code: '0A', name: 'EXP', fork: 'Frontier', inputs: ['base', 'exponent'], outputs: ['base ** exponent'], gas: '10 + 50 × ⌈log₂₅₆(exponent + 1)⌉' },
    { code: '52', name: 'MSTORE', fork: 'Frontier', inputs: ['offset', 'value'], outputs: [], gas: '?' },
    { code: 'E6', name: 'DUPN', fork: 'Glamsterdam', inputs: null, outputs: null, gas: '?' },
  ]
  const [exp, mstore, dupn] = readCatalog(fromInstructions({ instructions }))
  assert.deepEqual(exp.stack, { before: ['base', 'exponent'], after: ['base ** exponent'] })
  assert.equal(exp.gas, '10 + 50 × ⌈log₂₅₆(exponent + 1)⌉')
  assert.deepEqual(mstore.stack, { before: ['offset', 'value'], after: [] })
  assert.equal(dupn.stack, null)
})

test('rejects ambiguous byte and link identities', () => {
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
