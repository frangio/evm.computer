# EVM Computer

Use Node.js 22.23.4 or newer. Run `npm ci` and `npm run dev` for local development.
`npm test` checks the data contract. `npm run build` validates the catalog and writes
the static site to `dist/`. Run `npm run preview` to serve that build.

## Pipeline input

The site builds its catalog from `data/instructions.json`, which `npm run data` generates
(see below). That file has each instruction's code, name, fork, the words it takes and leaves,
and gas. `data/opcodes.json` is the earlier demo content and is no longer read. The build checks structure and identity, not EVM semantics.
The producer can validate against [the v1 JSON Schema](data/opcodes.schema.json)
without installing Astro. The build also rejects duplicate codes and names.

```json
{
  "version": 1,
  "opcodes": [
    {
      "code": "03",
      "name": "SUB",
      "fork": "Frontier",
      "stack": { "before": ["a", "b"], "after": ["a − b"] },
      "gas": "3"
    }
  ]
}
```

- Emit one record per instruction, including each PUSH, DUP and SWAP variant. Order is arbitrary.
  `code` is a two-digit uppercase hex byte without `0x`. `name` is the uppercase mnemonic
  used for links such as `#SUB`. The site sorts by byte and opens SUB or the first record.
  The sidebar groups PUSH1–32, DUP1–16 and SWAP1–16 at build time. PUSH0, DUPN and
  SWAPN remain individual entries. The generator never needs to emit group headings.
- Use plain text for all labels and expressions. `fork` names the introducing upgrade.
- `stack.before` and `stack.after` describe the affected stack slice, top first. Omit the
  unchanged tail. Use `[]` for an empty slice and one string per symbolic value. For
  SWAP1, use `["a", "b"]` and `["b", "a"]`. Use `null` for `stack` when the words depend
  on an immediate byte, as for DUPN. The page shows the slices as rows of cells labeled
  pops and pushes, and leaves out an empty row.
- `gas` is the text of a gas formula from `lean/EvmComputer/Gas/`, shown as is, such as `3`
  or `10 + 50 × ⌈log256(exponent + 1)⌉`, or `?` when the cost is not described yet.
- `calculator.inputs` lists the formula's inputs in the order its WebAssembly function takes
  them, each with its text and whether it is a yes/no fact. The function, named after the
  instruction, is in the WAT module at `gas.wat` of `data/instructions.json`.

Astro renders the list and details in `src/pages/index.astro`. The browser script handles
navigation and filtering. CSS follows the system color scheme and defaults to light.
Palette values live in `src/theme.css`.

## Instruction data from EthLib

`lean/` is a Lean package that reads the instructions from [EthLib](https://github.com/ethereum/EthLib),
pinned to one commit in `lean/lakefile.lean`. `npm run data` checks its proofs and writes
`data/instructions.json`: the code, mnemonic and introducing fork of each instruction, the names
of the words it takes and texts for the words it leaves, and the EthLib commit. The texts, such as
`a + b` for ADD, are labels like the names; `lean/EvmComputer/Operands.lean` proves only that each
list is as long as EthLib says. It needs [elan](https://github.com/leanprover/elan); the first run downloads prebuilt Mathlib and
EthLib's dependencies.

`lean/EvmComputer/Instructions.lean` defines what an entry means: `Describes e op` holds when
EthLib's own readers read the entry's code and fork back as the opcode's byte and fork, its name
is the opcode's mnemonic, and its gas is the text of a formula that EthLib's interpreter pays at
Fusaka, the last fork before Glamsterdam. It proves that every entry describes an opcode, that
exactly one entry describes each EthLib opcode, and that names are distinct. Each name is the
uppercase name of the opcode's constructor in EthLib, with the number for PUSH, DUP, SWAP and LOG.

Gas formulas are expressions in the language of `lean/EvmComputer/Gas/Expr.lean`: arithmetic,
`⌈log256⌉`, `max`, `(e if c)`, comparisons, `mem(offset, size; …)`, and terms such as
`cold(address)` or `childgas`, the gas a call's child used. `Gas/Meaning.lean` says what a formula
claims about EthLib's interpreter, and `Gas/Costs/` proves each opcode's formula, group by group.
`Gas/Parse.lean` proves that printing is injective, so each text has one meaning.

The calculator runs WebAssembly that `Gas/Wasm.lean` compiles from each formula. Its correctness
is proved against [Talos](https://github.com/cajal-technologies/talos)'s semantics of
WebAssembly: a function returns the formula's value or traps when a value leaves [0, 2⁶³). The
exporter checks that Talos's decoder reads the shipped WAT text back as the proved module. An
address is never an input: a comparison of two addresses is one yes/no input.

Each entry's `halts` field gives `need` and `when`, both in the same language: `Gas/Meaning.lean`'s
`HaltsIff` says the instruction halts with an error exactly when `gasleft < need` or `when` holds,
given enough stack, and `Gas/Costs/` proves it for each opcode. `need` is the gas formula except
for calls and creations, where it leaves out the gas the child uses.

Only the JSON printing is unproved. To move to a newer EthLib, change the commit in the
lakefile, run `lake update` in `lean/`, and rerun `npm run data`.

## Lime formula

The `/lime/` demo uses [`lime(shade)`](src/lime.js) to approximate the published
[Harmony Lime swatches](https://github.com/evilmartians/harmony/blob/main/source.json).
It returns a CSS `oklch()` color from white (0) to black (1000). For the mirrored
shade, use `lime(1000 - shade)`. The correction term `d` peaks near shade 53.
Its coefficients fit Harmony 50 without moving the white or black endpoints.

```text
x = shade / 1000
d = x²(1 − x)³⁶
L = √(1 − x) × (1 + 0.16x(1 − 2x)) + 16.691d
C = min(0.54(1 − L) − 4.16d, 0.222L)
H = 106.667°
```
