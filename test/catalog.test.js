import assert from 'node:assert/strict'
import test from 'node:test'
import { readCatalog, sidebarGroups } from '../src/catalog.js'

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
  title: 'Stop',
  description: 'Stop execution.',
  category: 'Control',
  fork: 'Frontier',
  stack: { before: [], after: [] },
  gas: { base: 0, variable: false },
}

test('accepts sparse, unordered catalogs and all three gas forms', () => {
  const invalid = { ...stop, code: 'FE', name: 'INVALID', gas: 'all' }
  const exp = { ...stop, code: '0A', name: 'EXP', gas: { base: 10, variable: true } }
  assert.deepEqual(readCatalog({ version: 1, opcodes: [invalid, stop, exp] }), [stop, exp, invalid])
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
  for (const change of [{ code: '0x00' }, { gas: '10+' }, { stack: { before: [], after: 'a' } }]) {
    assert.throws(() => readCatalog({ version: 1, opcodes: [{ ...stop, ...change }] }), /opcodes\/0/)
  }
})
