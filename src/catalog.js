import Ajv from 'ajv'
import schema from '../data/opcodes.schema.json' with { type: 'json' }

const validate = new Ajv().compile(schema)

const eraEntry = ({ fork, changes, gas, calculator, halts }) => ({
  fork,
  changes,
  gas,
  ...(calculator ? { calculator } : {}),
  ...(halts ? { halts } : {}),
})

// Builds the v1 catalog from `lean/`'s export. The stack is null for DUPN, SWAPN and EXCHANGE,
// whose operands depend on their immediate byte.
// Each gas formula gets a calculator: the WebAssembly function named after the opcode or the
// precompile, in the export's module, takes the formula's inputs in order. A formula with no
// inputs shows its value. Each era of a history has its own formula, and names its own function.
export function fromInstructions({ instructions, precompiles = [] }) {
  return {
    version: 1,
    opcodes: instructions.map(({ code, name, fork, inputs, outputs, gas, gasRange, calculator, halts, history }) => ({
      code,
      name,
      fork,
      stack: inputs && outputs ? { before: inputs, after: outputs } : null,
      gas,
      ...(gasRange ? { gasRange } : {}),
      ...(calculator ? { calculator } : {}),
      ...(halts ? { halts } : {}),
      ...(history ? { history: history.map(eraEntry) } : {}),
    })),
    precompiles: precompiles.map(({ code, name, fork, gas, calculator, callData, output, history }) => ({
      code,
      name,
      fork,
      gas,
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

// The opcodes and the precompiles, each in the order of its code. A name is a link, so no two
// share one, while an opcode and a precompile can share a code.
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

export function sidebarGroups(opcodes) {
  const groups = []
  for (const op of opcodes) {
    const match = /^(PUSH|DUP|SWAP)([1-9]\d*)$/.exec(op.name)
    const family = match && Number(match[2]) <= (match[1] === 'PUSH' ? 32 : 16) ? match[1] : null
    const previous = groups.at(-1)
    if (family && previous?.family === family) previous.items.push(op)
    else groups.push({ family, items: [op] })
  }
  return groups
}
