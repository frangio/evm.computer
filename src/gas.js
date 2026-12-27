import wabt from 'wabt'
import instructions from '../data/instructions.json'
import { gasSummary } from './catalog.js'

// The gas formulas' WebAssembly, from the WAT text that `lean/` proves.
export const gasWasm = (await wabt()).parseWat('gas.wat', instructions.gas.wat).toBinary({}).buffer
const { instance } = await WebAssembly.instantiate(gasWasm)

// A function returns the gas, the refund and the state gas, and the summary shows only the gas.
export const gasOf = (op) =>
  gasSummary(op, () => instance.exports[op.name](...op.calculator.inputs.map(() => 0n))[0])
