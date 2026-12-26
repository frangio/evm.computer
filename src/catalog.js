import Ajv from 'ajv'
import schema from '../data/opcodes.schema.json' with { type: 'json' }

const validate = new Ajv().compile(schema)

const eraEntry = ({ fork, changes, gas, refund, state, gasRange, calculator, halts }) => ({
  fork,
  changes,
  gas,
  ...(refund ? { refund } : {}),
  ...(state ? { state } : {}),
  ...(gasRange ? { gasRange } : {}),
  ...(calculator ? { calculator } : {}),
  ...(halts ? { halts } : {}),
})

// Builds the v1 catalog from `lean/`'s export. The stack is null for DUPN, SWAPN and EXCHANGE,
// whose operands depend on their immediate byte.
// Each cost gets a calculator: the WebAssembly function named after the opcode or the precompile, in
// the export's module, takes the inputs of the gas, refund and state gas formulas in order, and returns
// their values. A cost with no inputs shows its values. Each era of a history has its own formulas, and
// names its own function.
export function fromInstructions({ instructions, precompiles = [] }) {
  return {
    version: 1,
    opcodes: instructions.map(({ code, name, fork, immediates, immediateLimits, inputs, outputs, gas, refund, state, gasRange, calculator, halts, history }) => ({
      code,
      name,
      fork,
      ...(immediates ? { immediates } : {}),
      ...(immediateLimits ? { immediateLimits } : {}),
      stack: inputs && outputs ? { before: inputs, after: outputs } : null,
      gas,
      ...(refund ? { refund } : {}),
      ...(state ? { state } : {}),
      ...(gasRange ? { gasRange } : {}),
      ...(calculator ? { calculator } : {}),
      ...(halts ? { halts } : {}),
      ...(history ? { history: history.map(eraEntry) } : {}),
    })),
    precompiles: precompiles.map(({ code, name, fork, gas, refund, state, calculator, callData, output, history }) => ({
      code,
      name,
      fork,
      gas,
      ...(refund ? { refund } : {}),
      ...(state ? { state } : {}),
      ...(calculator ? { calculator } : {}),
      callData,
      output,
      ...(history ? { history: history.map(eraEntry) } : {}),
    })),
  }
}

const byCode = (a, b) => parseInt(a.code, 16) - parseInt(b.code, 16)

function rejectDuplicates(list, key) {
  const seen = new Set()
  for (const item of list) {
    if (seen.has(item[key])) throw new Error(`opcodes.json: duplicate ${key} ${item[key]}`)
    seen.add(item[key])
  }
}

// The opcodes and the precompiles, each in the order of its code. A name is also a WebAssembly
// function, so no two share one, while an opcode and a precompile can share a code.
export function readCatalog(data) {
  if (!validate(data)) {
    const { instancePath, message } = validate.errors[0]
    throw new Error(`opcodes.json${instancePath} ${message}`)
  }
  const precompiles = data.precompiles ?? []
  rejectDuplicates(data.opcodes, 'code')
  rejectDuplicates(precompiles, 'code')
  rejectDuplicates([...data.opcodes, ...precompiles], 'name')
  return { opcodes: data.opcodes.toSorted(byCode), precompiles: precompiles.toSorted(byCode) }
}

// The page of an entry: /instruction/01 for the byte, or /precompile/001 for the address, which has
// three digits since P256VERIFY is at 100. Only a precompile has call data.
export const pathOf = ({ code, callData }) =>
  callData ? `/precompile/${code.padStart(3, '0')}` : `/instruction/${code}`

// The overview's rows, grouped by the first digit of the byte. PUSH1–16, PUSH17–32, DUP1–16 and
// SWAP1–16 are one row each, which holds every variant with that digit.
export function overviewGroups(opcodes) {
  const groups = []
  let row
  for (const op of opcodes) {
    const digit = op.code[0]
    const match = /^(PUSH|DUP|SWAP)([1-9]\d*)$/.exec(op.name)
    const family = match && Number(match[2]) <= (match[1] === 'PUSH' ? 32 : 16) ? match[1] : null
    if (family && row?.family === family && groups.at(-1).digit === digit) {
      row.items.push(op)
      continue
    }
    row = { family, items: [op] }
    if (groups.at(-1)?.digit === digit) groups.at(-1).rows.push(row)
    else groups.push({ digit, rows: [row] })
  }
  return groups
}

// The code and name of a row. The dots in 6… stand for any second digit.
export function rowLabel({ family, items }) {
  const [{ code, name }] = items
  return family ? { code: `${code[0]}…`, name: `${name}–${items.at(-1).name.slice(family.length)}` } : { code, name }
}

// Whether an instruction or an era of its history comes with Glamsterdam, the fork after Fusaka.
export const isUpcoming = ({ fork }) => fork === 'Glamsterdam'

// The gas of an entry in a few characters: 3, 100–2600, or 30+ when it has no upper limit. A
// precompile's formula has no proved range and grows with its inputs, so `least` gives its lower end.
export function gasSummary({ gas, gasRange }, least) {
  if (gas === '?' || /^\d+$/.test(gas)) return gas
  if (!gasRange) return `${least()}+`
  const { min, max } = gasRange
  return max === null ? `${min}+` : min === max ? `${min}` : `${min}–${max}`
}
