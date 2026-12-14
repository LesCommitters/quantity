# Changelog

## 0.2.0

Still agrees with the whole of quantity-spec 0.11.1 (profile quantity-lean). A kind can no longer be relabelled.

### Breaking changes, and how to migrate

- **No relabelling of a kind**: `Quantity`'s constructor is private, so `⟨unit, amount, h⟩` no longer builds a
  quantity of any kind. Make one with `make` (of no kind), give it a kind with `asKind` or by adoption, and change it
  with the operations or `map`. A kind changes only by `forget`, then `asKind`.

### Added

- `Quantity.map` and `Quantity.map₂`: an operation of one kind the library lacks, written on quantities of no kind; the
  result keeps the operands' kind, which they cannot change.
- `make_unit`, `make_amount`, `adopt_unit`, `adopt_amount`, `forget_unit`, `forget_amount`, `qunit_make` (`@[simp]`).

## 0.1.0

The first tagged release. The library reads, writes and computes as quantity-spec 0.11.1 states (its own profile, quantity-lean: every operation of effect-quantity 0.7.0), and
agrees with the whole suite.

### Breaking changes, and how to migrate

- **Kinds are in the type** (VIM 1.2). `Quantity k` becomes `Quantity k κ`, `κ : Option String` defaulting to `none`:
  quantities of two kinds no longer add, subtract, compare, round or allocate together, which does not compile, where
  `+` used to keep the left operand's kind. The `kind` field, `withKind`, `joinKind` and `kindsAgree` are gone:
  `q.asKind "net"` makes a quantity of a kind, `q.forget` drops it, a quantity of no kind takes the other's (a
  coercion), `q.kind` reads it. Products and quotients have no kind.
- **Reading returns the kind**: `decode` gives `Decoded` (`Σ k, Σ κ, Quantity k κ`): match `⟨_, _, x⟩` where it was
  `⟨_, x⟩`. `decodeAs` gives `AnyKind k`. Quantities read at run time meet through `AnyKind.join`, `none` for two
  kinds.

- **Writing depends on the value alone** (quantity-spec D78). `UnitChoice.asIs` is gone; the default unit is `.base`.
  To write in a chosen unit, prefer it: `unit := .preferred [("m", ["km"])]`.
- **Preferred units are ladders**: `.preferred [("m", ["km", "m", "mm"])]` writes each value in the largest unit
  keeping its amount at least one. A single preference is a list of one: `[("EUR", ["k€"])]`.
- **Precision**: `scale : Option Int` (a negative scale rounds to tens, hundreds), or `significant : Option Nat`
  digits; exactly one of them. `{ scale := 2, ... }` becomes `{ scale := some 2, ... }`.
- **Fractions per dimension**: `fractionsBy : List String` writes those dimensions as fractions whatever the
  precision.
- **Refusals name their reason**: `decode` returns `Except ReadReason`, `encode` `Except WriteReason`; `.name` gives
  the specification's text. `roundTrip` and `decodeAs` keep `Except String`.
- **Reading** follows every parse with the flags it uses (D66); a line break is not white space; `maximumLength`
  defaults to 16384.
- **Pairs** (D68, D74): `pair` refuses only different marks. A pair writes in the symbols its decoder reads as the
  very unit, with the decoder's reading, and refuses a text its decoder would not read back (`unreadable`,
  `out-of-range`), where it used to refuse the pair. `pair_reads` and `pair_bounds` give way to `pair_marks`.
- **Merges** (D68): a plain notation yields to the other's; a `write` stated by one codec only is the merge's.
- **Vocabularies**: a derived dimension is declared in its normal form, over declared base names; an empty kind is
  refused; two symbols of a unit no codec chooses unnamed (`min`, `minute`) merge.
- **Durations**: `SI.toDuration` refuses more than 2^63 − 1 nanoseconds either way (`out-of-range`);
  `toDuration_fromDuration` takes that bound.
- `Compiled` keeps the codec and its unit index only.

### Added

- **Kinds of quantity** (VIM 1.2, D87 to D89): `Quantity.kind`, joined by sums, kept by conversions and roundings,
  dropped by products; vocabularies name kinds (`withKinds`), and a value is written in a text of its kind.
- Writing: compact units, ladders, significant digits, read-back check; `compactText`, `textIn`, `amountIn`.
- `Quantity.generate`: values generated for a range (D75).
- `lake exe spec`: the quantity-spec suite, with a runner of the library's own. The units-golden runner is retired.
