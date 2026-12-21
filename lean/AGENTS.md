Run `lake exe cache get` in this directory before any `lake build`, `lake exe`, or Lean
file check. It downloads prebuilt Mathlib; without it, Lake compiles Mathlib from source,
which takes far longer. `npm run data` already runs it.
