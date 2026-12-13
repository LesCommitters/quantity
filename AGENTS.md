# For AI assistants

Exact dimensioned quantities in Lean 4 (v4.35.0, Lean core only), held to the
[quantity-spec](https://github.com/LesCommitters/quantity-spec) conformance suite. Read [README.md](README.md) for what
it offers and [CONTRIBUTING.md](CONTRIBUTING.md) for the details below.

## Commands

The checks are in [CONTRIBUTING.md](CONTRIBUTING.md). The fast loop, while editing:

- `lake env lean Quantity/<Module>Tests.lean` checks one file against the built library, in seconds; `lake build`
  rebuilds everything (minutes from cold).
- `lake exe spec --op <name>` runs one operation of the suite; `--report <file>` writes each disagreement.
- `#print axioms <theorem>` shows what a proof rests on: only `propext`, `Classical.choice`, `Quot.sound`.

## Done means

- `lake build` passes, with no `sorry` and no `native_decide`; `#print axioms` names only the three standard ones.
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
- Kinds are a type index, `Quantity k κ`: an operation of one kind takes `{κ}` and keeps it in its result type; a
  product or quotient returns `Quantity _` (no kind). Never add a run-time kind check: two kinds must not compile, and
  kinds read at run time go through `AnyKind.join`. The constructor is private: build with `make`, `adopt`, `map`,
  and prove with their `@[simp]` lemmas (`make_unit`, `adopt_amount`, ...), not by unfolding them.

## Where things live

The Modules table in the README maps each module. `tools/spec/Spec.lean` is the conformance runner, `tools/fuzz` the
fuzzers, `QBench.lean` the benchmark, PORTING.md the feature map against effect-quantity.
