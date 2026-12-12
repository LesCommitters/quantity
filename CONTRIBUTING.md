# Contributing

The toolchain is pinned in `lean-toolchain`. Every theorem rests on Lean's standard axioms only: no `sorry`, no
`native_decide`.

## Checks

- `lake build` builds the library, its proofs and its `#guard` tests (`*Tests.lean`).
- `lake exe spec` runs the [quantity-spec](https://github.com/LesCommitters/quantity-spec) conformance suite vendored
  in `tools/spec/data` (its release and SHA-256 pinned in `pin.json`, the profile in `tools/spec/profile.json`), and
  tallies each operation: agreed, disagreed, not run. It fails on any disagreement, and on any case not run but those
  the specification marks as needing a capability Lean's host lacks (`requires: ["unbounded-duration"]`: `Std.Time` has no
  unbounded duration), which it reports by name. `--op <name>` runs one operation,
  `--report <file>` writes each disagreement, `--trace` names each case as it runs.
- `tools/fuzz/run.sh [seed...]` runs property-based fuzzing of the codecs.
- `lake exe qbench` runs the benchmark.

CI runs the build, the suite and the fuzzing on every pull request.

## A new release of the suite

Copy the release's suite (`<profile>.jsonl.gz`) and the files of its `spec/` the runner reads (codecs, codec rules,
probes, properties, the vocabulary) into `tools/spec/data`, its profile into `tools/spec/profile.json`, and its
version and SHA-256 (as its `suites.lock` states it) into `pin.json`. A case the library disagrees with is fixed in
the library, never in the runner's reading of it.

## Changes

Each change that alters the public API is listed in [CHANGELOG.md](CHANGELOG.md), with how to migrate.
[PORTING.md](PORTING.md) maps the library against effect-quantity: update its Lean column in the commit that ports a
feature.
The README's examples compile in `Quantity/ReadmeTests.lean`: change one, change it there.
