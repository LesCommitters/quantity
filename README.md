# Quantity

[![CI](https://github.com/LesCommitters/quantity/actions/workflows/ci.yml/badge.svg)](https://github.com/LesCommitters/quantity/actions/workflows/ci.yml)

Physical, economic and other dimensioned quantities in Lean 4, with exact arithmetic and proofs. It needs only Lean core
(v4.35.0) and has no Mathlib dependency. The [quantity-spec](https://github.com/LesCommitters/quantity-spec) conformance
suite holds it to the same specification as its TypeScript sibling,
[effect-quantity](https://github.com/LesCommitters/effect-quantity).

- **Exact.** An amount is an exact decimal, and a unit is a dimension times an exact rational factor: `ft` is `0.3048 m`,
  `°F` is `5/9 K`. Nothing rounds implicitly. Every rounding names its scale and mode.
- **Dimensions in the type.** `Quantity k` carries its dimension `k`. Adding metres to seconds does not compile, and a
  product's dimension is the product of the dimensions.
- **Partial operations say why.** An operation that has no result returns `Outcome`: a value, or the reason there is
  none (`outOfDomain`, `outOfRange`, ...). It never panics, and its work is bounded by the length of its input, not by
  the size of the numbers it denotes.
- **Proved laws.** Dimensions and units are commutative groups. Conversions are exact and invertible. Allocation sums
  to the total. A codec reads back what it writes.
- **Kinds in the type.** Torque and energy share a dimension but are not one kind, nor are an absorbed dose and a dose
  equivalent, or a net and a gross price. `Quantity k κ` carries its kind `κ`: two kinds do not add, compare or round
  together (that does not compile), a quantity of no kind takes the other's, and a value is written in a text of its
  own kind.
- **Held to a public specification.** The tests run [quantity-spec](https://github.com/LesCommitters/quantity-spec),
  an open conformance suite of over 100,000 cases derived from the mathematics and physics of quantities (arithmetic,
  rounding, allocation, temperatures, kinds, and text read and written under every notation), and agree with every
  one. The single exception is a case whose input is an unbounded duration, which Lean's `Std.Time` cannot hold.

## A first look

```lean
import Quantity
open Quantity Quantity   -- the library, and its quantities

-- A unit is a dimension times an exact factor: a foot is exactly 0.3048 m.
def ft : QUnit SI.length := ⟨⟨SI.length, 3048 / 10000, by grind⟩, rfl⟩

def run : Quantity SI.length := make 100 ft

#eval (run.convert SI.m).map (·.amount)                    -- Except.ok 30.48, exactly
#eval (run + make 5 SI.m).convert SI.m |>.map (·.amount)   -- Except.ok 35.48
-- run + make 3 SI.s   does not compile: a length plus a time

-- Money, and two kinds of it.
def eur : Dimension := Dimension.base "EUR"
def EUR : QUnit eur := ⟨QUnit'.base eur, rfl⟩
def cent : QUnit eur := ⟨QUnit'.decimal eur (-2), rfl⟩
def net (a : Decimal) : Quantity eur (some "net") := (make a EUR).asKind "net"
def gross (a : Decimal) : Quantity eur (some "gross") := (make a EUR).asKind "gross"

#eval (net 1200 + net 300).amount                          -- 1500
#eval (net 1200 + make 50 EUR).kind                        -- some "net": no kind takes the other's
-- net 1200 + gross 1   does not compile: two kinds of price

-- Split three ways, to the cent: the shares sum to the total.
#eval (allocate (make 100 EUR) [1, 1, 1] (make 1 cent)).map (·.map (·.amount))
-- Except.ok [33.34, 33.33, 33.33]
```

That the shares sum to the total is a theorem, not a test:

```lean
theorem allocate_sum {x quantum : Quantity k κ} {ratios : List Nat} {ps} (h : allocate x ratios quantum = .ok ps) :
    (ps.map value).sum = x.value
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

## Use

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

## Contributing

[CONTRIBUTING.md](CONTRIBUTING.md) (and, for AI assistants, [AGENTS.md](AGENTS.md)) says how to build, test and run the conformance suite; [CHANGELOG.md](CHANGELOG.md)
lists the changes. [PORTING.md](PORTING.md) maps this library against effect-quantity, feature by feature.

## License

MIT, see `LICENSE`.
