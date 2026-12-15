# Quantity

[![CI](https://github.com/LesCommitters/quantity/actions/workflows/ci.yml/badge.svg)](https://github.com/LesCommitters/quantity/actions/workflows/ci.yml)
[![quantity-spec](https://img.shields.io/badge/quantity--spec-held-brightgreen)](https://github.com/LesCommitters/quantity-spec)
[![license](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

Money, measurements and temperatures in Lean 4: exact amounts, dimensions in the types, and the laws proved. It
needs only Lean core and no Mathlib.

```lean
import Quantity
open Quantity Quantity   -- the library, and the operations on quantities (make, allocate, ...)

-- A currency is a dimension, and a cent is exactly 10^-2 of it.
def eur : Dimension := Dimension.base "EUR"
def EUR : QUnit eur := ⟨QUnit'.base eur, rfl⟩
def cent : QUnit eur := ⟨QUnit'.decimal eur (-2), rfl⟩

-- Split three ways, to the cent: the shares sum to the total.
#eval (allocate (make 100 EUR) [1, 1, 1] (make 1 cent)).map (·.map (·.amount))
-- Except.ok [33.34, 33.33, 33.33]

-- make 3 SI.m + make 2 SI.s   does not compile: a length plus a time
-- make 3 SI.m + make 2 EUR    does not compile either
```

That the shares sum to the total is a theorem, not a test. In words: whenever `allocate` succeeds, the values of
its shares sum to the value of the total.

```lean
theorem allocate_sum {x quantum : Quantity k κ} {ratios : List Nat} {ps} (h : allocate x ratios quantum = .ok ps) :
    (ps.map value).sum = x.value
```

## Use

Add it to your `lakefile.toml`, then run `lake update`:

```toml
[[require]]
name = "quantity"
git = "https://github.com/LesCommitters/quantity"
rev = "v0.2.0"
```

```lean
import Quantity
open Quantity
```

## Why Quantity

- **Exact.** An amount is an exact decimal, and a unit is a dimension times an exact rational factor: a foot is
  `0.3048 m`, a degree Fahrenheit `5/9 K`. Nothing rounds implicitly: every rounding names its scale and mode.
- **Dimensions in the type.** `Quantity k` carries its dimension `k`. Metres and seconds do not add, and a product's
  dimension is the product of the dimensions.
- **Partial operations say why.** An operation with no result returns `Outcome`: a value, or the reason there is none
  (`outOfDomain`, `outOfRange`, …). It never panics, and its work is bounded by the length of its input, not by the
  size of the numbers it denotes.
- **Money that adds up.** Rounding to a quantum, allocation by ratios, partitions and proration, with parts that sum
  to the total.
- **The physics, not just the arithmetic.** Temperatures are points on a scale; levels (dB, pH) are logarithmic; kinds
  keep apart what shares a dimension, such as a torque and an energy, or a net and a gross price.
- **Text in and out.** Codecs read and write quantities under any notation, with compact units, ladders and fractions,
  and read back what they write.

## Built to be relied on

- **Proved, not only tested.** Over 300 theorems, with no `sorry` and no axiom of its own: dimensions and units are
  commutative groups, conversions are exact and invertible, allocations sum to the total, a codec reads back what it
  writes.
- **Held to a public specification.** CI runs [quantity-spec](https://github.com/LesCommitters/quantity-spec), an open
  conformance suite of over 100,000 cases derived from the mathematics and physics of quantities. The library agrees
  with every case it can be given: all but one, whose input is an unbounded duration, which Lean's `Std.Time` cannot
  hold.
  Its TypeScript sibling, [effect-quantity](https://github.com/LesCommitters/effect-quantity), passes the same suite.
- **Fuzzed, and its examples checked.** CI also fuzzes the codecs with generated values, and every example in this README is compiled and
  checked.

## Units: exact factors

Any unit is a dimension and an exact factor, which Lean checks is positive. Conversions are exact:

```lean
-- A unit is a dimension and an exact factor, proved positive: a foot is exactly 0.3048 m.
def ft : QUnit SI.length := ⟨⟨SI.length, 3048 / 10000, by grind⟩, rfl⟩

def run : Quantity SI.length := make 100 ft

#eval (run.convert SI.m).map (·.amount)                    -- Except.ok 30.48, exactly
#eval (run + make 5 SI.m).convert SI.m |>.map (·.amount)   -- Except.ok 35.48
```

## Writing and reading text

```lean
def money : Except String Codec := do
  codec (← vocabulary [("EUR", [("€", 0), ("k€", 3)])])
    { Notation.en with precision := some { scale := some 2, mode := .halfEven } }

def reformat (t : String) : Except String String := do
  let c ← money
  let ⟨_, _, x⟩ ← (decode c t).mapError (·.name)
  (encode c x).mapError (·.name)

#eval reformat "1,234.5 €"   -- Except.ok "1,234.50 €"
#eval reformat "1.5 k€"      -- Except.ok "1,500.00 €": the text depends on the value alone
#eval reformat "12 $"        -- Except.error "unknownSymbol"
```

A refusal names its reason: a text read names the flag it would need or what is wrong with it (`ReadReason`), a
value written names why it has no text (`WriteReason`: `inexact`, `out-of-range`, `non-terminating`, ...).

## Kinds: a net price is not a gross price

`Quantity k κ` also carries a kind `κ`. Two kinds of one dimension do not add, compare or round together, and a
quantity of no kind takes the other's:

```lean
def net (a : Decimal) : Quantity eur (some "net") := (make a EUR).asKind "net"
def gross (a : Decimal) : Quantity eur (some "gross") := (make a EUR).asKind "gross"

#eval (net 1200 + net 300).amount                          -- 1500
#eval (net 1200 + make 50 EUR).kind                        -- some "net": no kind takes the other's
-- net 1200 + gross 1   does not compile: two kinds of price
```

## Modules

| Module | Contents |
| --- | --- |
| `Quantity.Dimension`, `Quantity.Text`, `Quantity.Tree` | Dimensions as canonical exponent maps (`kg·m·s^-2`), their text form, and declared trees of kinds |
| `Quantity.Decimal`, `Quantity.Unit`, `Quantity.Intern` | Exact decimals and rounding, units as a dimension and an exact factor, sharing of equal values |
| `Quantity.Quantity` | Quantities and their kinds: arithmetic, conversion, comparison, powers |
| `Quantity.Share` | Rounding to a quantum, division with remainder, allocation by largest remainder, partitions, proration |
| `Quantity.Point` | Affine scales and points (temperatures): points do not add, a point and a difference do |
| `Quantity.Level` | Logarithmic levels (dB, octaves, pH), certified by exact comparisons |
| `Quantity.Vocabulary`, `Quantity.SI` | Symbol tables by dimension with the kinds their symbols name, the International System of Units with exact non-SI units, durations |
| `Quantity.Codec` | Reading and writing quantities as text: notations, grouping, compact units and ladders, significant digits, fractions, paired and merged codecs |
| `Quantity.Generate` | Values generated for a range, for property tests: within bounds, in a unit, written by a codec |
| `Quantity.Laws` | The laws above, packaged as algebraic structures |

## Status

Version 0.2.0 agrees with quantity-spec 0.11.2 and builds on Lean v4.35.0. Before 1.0 the API may still change
between minor versions; the [CHANGELOG](CHANGELOG.md) says what changed. [PORTING.md](PORTING.md) maps this library
against effect-quantity, feature by feature.

Issues and pull requests are welcome: [CONTRIBUTING.md](CONTRIBUTING.md) (and, for AI assistants,
[AGENTS.md](AGENTS.md)) says how to build, test and run the conformance suite.

## License

MIT, see `LICENSE`.
