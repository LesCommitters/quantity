# For AI assistants

Exact dimensioned quantities in Lean 4 (v4.35.0, Lean core only), held to the
[quantity-spec](https://github.com/LesCommitters/quantity-spec) conformance suite. Read [README.md](README.md) for what
it offers and [CONTRIBUTING.md](CONTRIBUTING.md) for the details below.

## Commands

- `lake build`: the library, its proofs, and its `#guard` tests (`Quantity/*Tests.lean`, imported by `Quantity.lean`).
- `lake exe spec`: the vendored suite (`tools/spec/data`, pinned in `pin.json`). `--op <name>` runs one operation,
  `--report <file>` writes the disagreements.
- `tools/fuzz/run.sh 1`: property-based fuzzing of the codecs.

## Done means

- `lake build` passes, with no `sorry`, no `native_decide`, no new axiom.
- `lake exe spec` exits 0: 0 disagreements, and nothing skipped but the cases the specification marks with `requires`
  a capability Lean's host lacks (today `unbounded-duration`).
- The fuzz run passes. A new branch has a `#guard` test or a proof.
- A change to the public API has its CHANGELOG entry and how to migrate; a feature ported from effect-quantity updates
  PORTING.md. A README example changed is changed in `Quantity/ReadmeTests.lean` too, which compiles them.

## Rules

- Nothing rounds implicitly: every rounding names its scale or quantum and its mode.
- A partial operation returns `Outcome` (a value or a named reason) and never panics; work stays bounded by the length
  of the input, not by the size of the numbers it denotes (guard huge exponents and factors before computing).
- The suite is the authority. When the library disagrees with a case, fix the library; never edit the vendored suite
  or teach the runner to excuse a case. If the specification itself looks wrong, say so as an issue on quantity-spec.
- Lean core only: no Mathlib, no new dependency.
- The README sells: recommended patterns only. Caveats and migrations go to CHANGELOG, development to CONTRIBUTING.

## Lean pitfalls here

- `at`, `until` and `meta` are keywords: never field or variable names.
- The library lives in `namespace Quantity` and quantities in `Quantity.Quantity`: `open Quantity Quantity` reaches both.
- A proof over `Rat` positivity wants `by grind`, not `by decide`.

## Where things live

The Modules table in the README maps each module. `tools/spec/Spec.lean` is the conformance runner, `tools/fuzz` the
fuzzers, `QBench.lean` the benchmark, PORTING.md the feature map against effect-quantity.
