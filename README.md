# Quantity

Physical, economic and other dimensioned quantities in Lean 4, with exact arithmetic and proofs. It needs only Lean core
and has no Mathlib dependency.

- **Exact.** An amount is an exact decimal, and a unit is a dimension times an exact rational factor: `ft` is `0.3048 m`,
  `°F` is `5/9 K`. Nothing rounds implicitly. Every rounding names its scale and mode.
- **Dimensions in the type.** `Quantity k` carries its dimension `k`. Adding metres to seconds does not compile, and a
  product's dimension is the product of the dimensions.
- **Partial operations say why.** An operation that has no result returns `Outcome`: a value, or the reason there is
  none (`outOfDomain`, `outOfRange`, ...). It never panics on input written in a few characters: work is bounded by
  the length of the input, not by the size of the numbers it denotes.
- **Proved laws.** Dimensions and units are commutative groups. Conversions are exact and invertible. Allocation sums
  to the total. A codec reads back what it writes.

## Modules

| Module | Contents |
| --- | --- |
| `Quantity.Kind`, `Quantity.Text`, `Quantity.Tree` | Dimensions as canonical exponent maps (`kg·m·s^-2`), their text form, and declared trees of kinds |
| `Quantity.Decimal`, `Quantity.Unit`, `Quantity.Intern` | Exact decimals and rounding, units as a dimension and an exact factor, sharing of equal values |
| `Quantity.Quantity` | Quantities: arithmetic, conversion, comparison, powers |
| `Quantity.Share` | Rounding to a quantum, division with remainder, allocation by largest remainder, partitions, proration |
| `Quantity.Point` | Affine scales and points (temperatures): points do not add, a point and a difference do |
| `Quantity.Level` | Logarithmic levels (dB, octaves, pH), certified by exact comparisons |
| `Quantity.Vocabulary`, `Quantity.SI` | Symbol tables by dimension, and the International System of Units with exact non-SI units |
| `Quantity.Codec` | Reading and writing quantities as text: notations, grouping, compact and preferred units, paired codecs |
| `Quantity.Laws` | The laws above, packaged as algebraic structures |

## Use

```toml
[[require]]
name = "quantity"
git = "https://github.com/LesCommitters/quantity"
rev = "main"
```

```lean
import Quantity
open Quantity
```

## Checks

- `lake build` builds the library, its proofs and its `#guard` tests (`*Tests.lean`).
- `lake env lean --run tools/golden/Golden.lean tools/golden/data` runs the vendored
  [units-golden](https://github.com/sledorze/units-golden) conformance dataset. Add `--complexity` to check the
  declared time bounds, and `--results out.jsonl` to write conformance results.
- `tools/fuzz/run.sh [seed...]` runs property-based fuzzing of the codecs.
- `lake exe qbench` runs the benchmark.

The toolchain is pinned in `lean-toolchain`.

`PORTING.md` maps this library against a TypeScript implementation of the same model, feature by feature.

## License

MIT, see `LICENSE`. The vendored golden data in `tools/golden/data` is CC0.
