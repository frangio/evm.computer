# EVM Computer

Use Node.js 22.23.4 or newer. Run `npm ci` and `npm run dev` for local development.
`npm test` checks the data contract. `npm run build` validates the catalog and writes
the static site to `dist/`. Run `npm run preview` to serve that build.

## Pipeline input

The site builds its catalog from `data/instructions.json`, which `npm run data` generates
(see below). That file has each instruction's code, name, fork, immediates, the words it takes
and leaves, and gas. The build checks structure and identity, not EVM semantics.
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
  `code` is a two-digit uppercase hex byte without `0x`. `name` is the uppercase mnemonic.
  The entry's page is at its byte, such as `/instruction/03`. The site sorts by byte and opens on
  the overview of all records.
  The overview shows PUSH1–16, PUSH17–32, DUP1–16 and SWAP1–16 as one row each, with codes
  such as `6…`. PUSH0, DUPN and SWAPN remain individual rows. The generator never needs to emit
  group headings.
- Use plain text for all labels and expressions. `fork` names the introducing upgrade.
- `stack.before` and `stack.after` describe the affected stack slice, top first. Omit the
  unchanged tail. Use `[]` for an empty slice and one string per symbolic value. For
  SWAP1, use `["a", "b"]` and `["b", "a"]`. When the immediates say
  how deep the words are, `{ "kept": "n − 1" }` stands for that many unchanged words, as in
  `[{ "kept": "n − 1" }, "a"]` for DUPN. The page shows the slices as rows of cells labeled
  pops and pushes, with `…` over the number of unchanged words, and leaves out an empty row.
- `immediates` lists the names of the values encoded in the code after the instruction's byte, such as
  `["n"]` for DUPN. EXCHANGE has two, `["n", "m"]`, in one byte. Omit it when there are none.
- `immediateLimits` gives the condition `values` that the immediates meet, and the `first` and `last`
  `invalid` byte. Omit it when all bytes are valid. The page shows only the condition,
  as it says nothing else about the encoding.
- `gas` is the text of a gas formula from `lean/EvmComputer/Gas/`, shown as is, such as `3`
  or `10 + 50 × ⌈log256(exponent + 1)⌉`, or `?` when the cost is not described yet.
- `refund` is the text of what the step adds to the transaction's refund counter, in the same
  language. It is `0` for most instructions, and `childrefund` for a call or a creation, which adds
  what its child does. It stays apart from `gas` because the transaction pays it back at its end, up
  to a cap. The page leaves out a refund of `0`.
- `state` is the text of the state gas that the step uses (EIP-8037). It is `0` before Glamsterdam. For a
  call or a creation it is `childstate`, what its child uses, plus any price that applies
  `if childsucceeds`. It stays apart from `gas` because it comes out of the reservoir first. The page
  leaves out a state gas of `0`.
- `gasRange` is the least and greatest execution gas, without a child's. `max` is null when some step
  takes at least 2^64.
- `precompiles` lists the precompiled contracts, each with `code`, `name`, `fork`, `gas`, `refund`,
  `state` and `calculator` as above. `code` is the address in uppercase hex without `0x`, at least two digits,
  such as `0A` or `100`, and its page has three digits, as in `/precompile/00A`. A precompile has
  no stack, and its formula reads numbers from the call data, such as `size`. No precompile shares a
  name with an instruction.
- `calculator.inputs` lists the inputs of the three formulas in the order their WebAssembly function
  takes them, each with its text and whether it is a yes/no fact. The function returns the execution
  gas, the refund and the state gas. The last two are signed and leave out a child's, and the state gas
  is that of a child that succeeds. The function is named after the instruction,
  in the WAT module at `gas.wat` of `data/instructions.json`.
- `history` lists the eras of the instruction or the precompile, oldest first. Each has the `fork`
  that starts it, its `gas`, `refund`, `state`, `halts`, `gasRange` and `calculator`, and `changes`:
  `introduced` for the first, then `gas` when the gas formula changed, `halts` when the error condition
  `when` did, `refund` when the refund did, `state` when the state gas did, and `behavior` when what it
  does apart from gas did. An era's calculator also names its `function`: the instruction for the
  formulas that the page shows first, or a name such as `SLOAD@Istanbul`. The page lists each fork with
  its changes, and shows the rules of Glamsterdam under the history when that fork changes them.

The page first shows an instruction's rules at Fusaka, the last fork before Glamsterdam, or at
Glamsterdam for the four instructions that it adds.

Astro renders the overview and the details from `src/components/`. The stack effects in the
overview, and the immediates beside the names, use short names, which `src/effects.js`
lists by hand; `npm test` checks that each instruction has as many immediates and takes as many words
as the data says. The browser script `src/app.js` handles navigation and search.
CSS follows the system color scheme and defaults to light. Palette values live in
`src/styles/theme.css`. `src/styles/global.css` puts the reset
([Josh Comeau's](https://www.joshwcomeau.com/css/custom-css-reset/)), theme and base styles in
cascade layers. Component styles are CSS modules outside any layer, so they override those.
Code, names and numbers are in Commit Mono, and words in Inter; `scripts/fonts.sh` rebuilds both
from their sources.

`src/worker.js` runs on Cloudflare for paths with no file. It redirects a code with extra or missing
leading zeros, or in lowercase, to its page, such as `/precompile/a` to `/precompile/00A`. `npm run dev` and
`npm run preview` do not run it; `npx wrangler dev` serves a build with it.

Each page has a card for social networks, such as `/cards/instruction/F1.png`. The build draws them
with `src/card.js` from the same data and fonts.

The favicon's source is `src/favicon.svg`. The build draws it at 16 and 32 pixels into one
`/favicon.ico` with `src/pages/favicon.ico.js`, which moves the sides of the underscore to whole pixels
at each size.

## Instruction data from EthLib

`lean/` is a Lean package that reads the instructions from [EthLib](https://github.com/ethereum/EthLib),
pinned to one commit in `lean/lakefile.lean`. `npm run data` checks its proofs and writes
`data/instructions.json`: the code, mnemonic and introducing fork of each instruction, the names
of its immediates and of the words it takes, and texts for the words it leaves, and the EthLib commit. The texts, such as
`a + b` for ADD, are labels like the names; `lean/EvmComputer/Operands.lean` proves only that each
list of words is as long as EthLib says, except for DUPN, SWAPN and EXCHANGE (see below). It needs [elan](https://github.com/leanprover/elan); the first run downloads prebuilt Mathlib and
EthLib's dependencies.

`lean/EvmComputer/Instructions.lean` defines what an entry means: `Describes e op` holds when
EthLib's own readers read the entry's code and fork back as the opcode's byte and fork, its name
is the opcode's mnemonic, its gas is the text of a formula that EthLib's interpreter pays at the fork that
the page shows first, and its refund and state gas are the texts of what the interpreter adds and uses
there. It proves that every entry describes an opcode, that
exactly one entry describes each EthLib opcode, and that names are distinct. Each name is the
uppercase name of the opcode's constructor in EthLib, with the number for PUSH, DUP, SWAP and LOG.

`lean/EvmComputer/Immediates/Meaning.lean` says what the immediates mean, and `Immediates.lean` proves
it at every fork, for every opcode. A step moves past the opcode's byte and the bytes of its immediates,
and no others, unless it jumps or stops, so an opcode with no names has no immediates. The bytes decode
to one value for each name, by the formulas of EIP-8024 or as a big-endian number for PUSH, and the
step's result is the one that `immediateEffect` gives for those values. The step fails when the bytes
encode none. `immediateLimits` in the data gives the condition that the values meet, such as
`17 ≤ n ∧ n ≤ 235` for DUPN, and the first and last invalid byte, such as `5B` and `7F`. It is absent
when all bytes are valid, as for PUSH. `DescribesStack` says what the stacks of DUPN, SWAPN and EXCHANGE
mean, and is proved too: before and after the step, the same name is the same word, and each `kept`
group is the same words, as many as its text says.

Gas formulas are expressions in the language of `lean/EvmComputer/Gas/Expr.lean`: arithmetic,
`⌈log256⌉`, `⌊log2⌋`, `max`, `(e if c)`, comparisons, `mem(offset, size; …)`, and terms such as
`cold(address)` or `childgas`, the gas a call's child used. A cost is a vector of three components
(`Cost` in `Gas/Syntax.lean`): the execution gas that a step takes, the refund that it adds, and the
state gas that it uses. `Gas/Meaning.lean` says what each claims about EthLib's interpreter (`Means`,
`RefundsExactly`, `StateExactly`), and `Gas/Costs/` proves them for each opcode, group by group.
`Gas.lean` joins the groups: `costAt_pays` holds at every fork.
`Gas/Parse.lean` proves that printing is injective, so each text has one meaning.

Glamsterdam has its own formulas, in `Gas/AmsterdamTable.lean`, as it meters the state that a step adds
apart from its execution (EIP-8037) and prices accesses and writes anew (EIP-8038). State gas comes out
of the reservoir first and then out of the gas left, so a step that pays it needs
`execution + max(0, state − reservoir)` of gas left.

The calculator runs WebAssembly that `Gas/Wasm.lean` compiles from each cost. Its correctness
is proved against [Talos](https://github.com/cajal-technologies/talos)'s semantics of
WebAssembly: a function returns the values of the three components or traps when a value leaves
[0, 2⁶³), where only the refund and the state gas can be negative. The
exporter checks that Talos's decoder reads the shipped WAT text back as the proved module. An
address is never an input: a comparison of two addresses is one yes/no input.

`lean/EvmComputer/Precompiles/Data.lean` gives each precompile of EthLib's table its EIP name and
a gas formula over numbers read from the call data, such as the size, or MODEXP's lengths.
`Precompiles.lean` reads those numbers with EthLib's own readers and proves that at Fusaka EthLib
charges, for every call data, the formula's value on them. The two BLS12-381 multi-scalar multiplications show `?`: their discount comes
from a table of 128 entries. Precompiles have no `halts` field.

Each entry's `halts` field gives `need` and `when`, both in the same language: `Gas/Meaning.lean`'s
`HaltsIff` says the instruction halts with an error exactly when `gasleft < need` or `when` holds,
given enough stack, and `Gas/Costs/` proves it for each opcode. `need` is the gas formula except
for calls and creations, where it leaves out the gas the child uses.

Each entry's `history` comes from the same formulas at every fork. The tables in `Gas/Table.lean`
take the fork, up to Fusaka, and `costAt` in `Gas/AmsterdamTable.lean` adds Glamsterdam.
`Instructions/Data.lean` evaluates every fork and starts an era where the texts change.
`DescribesHistory` in `Instructions.lean` says what that means: at each fork that has the
instruction, the last era that has started gives what EthLib's interpreter pays, what it refunds, the
state gas that it uses and when it halts.
The precompiles have a history of the same form, without `halts`. EthLib gives them the same prices at
Glamsterdam as at Fusaka.

`gasRange` is proved for each opcode at Fusaka and at Glamsterdam (`rangeAt_spec`, `rangeAt_isSome`): bounds on the formula, and frames whose steps take both ends.

The forks tagged `behavior` are written by hand in `Behavior/Data.lean` and
`Precompiles/Data.lean`, and `Behavior.lean` proves the lists exact: a fork is listed if and only if
EthLib's step there differs from the step at the fork before it. `Behavior/Meaning.lean` says what
is compared: the steps from any two frames that are equal but for gas, and for a creation also what
runs before and after its init code. It does not compare how a call's message starts, where before
Paris an absent target gets an empty account, nor which precompiles exist. At Glamsterdam it lists the
opcodes that move ether, which then add a log (EIP-7708); it does not compare how a creation ends there,
where the limit on code grows (EIP-7954). If a new EthLib changes an
instruction's behavior, the proof fails until the list has the fork.

Only the JSON printing is unproved. To move to a newer EthLib, change the commit in the
lakefile, run `lake update` in `lean/`, and rerun `npm run data`.
