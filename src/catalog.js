import Ajv from 'ajv'
import schema from '../data/opcodes.schema.json' with { type: 'json' }

const validate = new Ajv().compile(schema)

// Builds the v1 catalog from `lean/`'s export. The stack shows the operand names, and `…` where
// the export has nothing yet: the outputs, and the operands of DUPN, SWAPN and EXCHANGE.
// Each gas formula gets a calculator: the WebAssembly function named after the opcode, in the
// export's module, takes the formula's inputs in order. A formula with no inputs shows its value.
export function fromInstructions({ instructions }) {
  return {
    version: 1,
    opcodes: instructions.map(({ code, name, fork, inputs, gas, calculator, halts }) => ({
      code,
      name,
      fork,
      stack: { before: inputs ?? ['…'], after: ['…'] },
      gas,
      ...(calculator ? { calculator } : {}),
      ...(halts ? { halts } : {}),
    })),
  }
}

export function readCatalog(data) {
  if (!validate(data)) {
    const { instancePath, message } = validate.errors[0]
    throw new Error(`opcodes.json${instancePath} ${message}`)
  }
  for (const key of ['code', 'name']) {
    const seen = new Set()
    for (const op of data.opcodes) {
      if (seen.has(op[key])) throw new Error(`opcodes.json: duplicate ${key} ${op[key]}`)
      seen.add(op[key])
    }
  }
  return data.opcodes.toSorted((a, b) => parseInt(a.code, 16) - parseInt(b.code, 16))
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
