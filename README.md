# EVM Computer

Use Node.js 22.23.4 or newer. Run `npm ci` and `npm run dev` for local development.
`npm test` checks the data contract. `npm run build` validates the catalog and writes
the static site to `dist/`. Run `npm run preview` to serve that build.

## Pipeline input

Replace `data/opcodes.json` with one UTF-8 JSON document before building. The current
catalog is demo content. The build checks structure and identity, not EVM semantics.
The producer can validate against [the v1 JSON Schema](data/opcodes.schema.json)
without installing Astro. The build also rejects duplicate codes and names.

```json
{
  "version": 1,
  "opcodes": [
    {
      "code": "03",
      "name": "SUB",
      "title": "Subtraction",
      "description": "Subtracts the second value on the stack from the top value and pushes the result.",
      "category": "Arithmetic",
      "fork": "Frontier",
      "stack": { "before": ["a", "b"], "after": ["a − b"] },
      "gas": { "base": 3, "variable": false }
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
  SWAP1, use `["a", "b"]` and `["b", "a"]`. The page supplies brackets and arrows.
- `gas.base` is a nonnegative integer. Set `variable` to `true` for additional runtime
  costs (e.g. `{"base": 0, "variable": true}` displays `0+`). Use the string `"all"`
  when the instruction consumes all remaining gas. This is a summary, not a gas formula.

Astro renders the list and details in `src/pages/index.astro`. The browser script handles
navigation and filtering. CSS follows the system color scheme and defaults to light.
Palette values live in `src/theme.css`.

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
