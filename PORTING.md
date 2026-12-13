# Porting effect-quantity's features to Lean

Every feature of effect-quantity 0.7.0 (`@lescommitters/effect-quantity`: `Dimension.ts`, `Quantity.ts`,
`QuantityKind.ts`, `QuantityPoint.ts`, `QuantitySI.ts`, `QuantityCodec.ts`, `QuantityCompiler.ts`,
`QuantitySchema.ts`), and the logarithmic levels designed alongside them, with their state here. Both libraries run
the quantity-spec 0.11.0 suite with the same operations and levels (profiles quantity-ts and quantity-lean); this one agrees on every case
(`lake exe spec`) but an unbounded duration, which `Std.Time` cannot hold. Update the **Lean** column in
the commit that ports a feature.

Legend: ✅ ported · 🟡 partial (what is missing is said) · ⬜ to port · ➖ TypeScript-only (the Lean form is said).

Names: TypeScript `Dimension` is Lean `Kind`, `Unit` is `QUnit'` (typed: `QUnit k`), `Vocabulary` is `Vocabulary` (its
symbol table a `Jargon`). Every theorem rests on Lean's standard axioms only: no `sorry`, no `native_decide`.

## Progress

| Section | ✅ | 🟡 | ⬜ | ➖ |
| --- | --- | --- | --- | --- |
| 1. Dimensions (`Dimension.ts` → `Kind`) | 21 | 2 | 0 | 5 |
| 2. Units (`Quantity.Unit` → `QUnit'`) | 15 | 0 | 0 | 2 |
| 3. Vocabularies (`Vocabulary` → `Vocabulary`, its table a `Jargon`) | 11 | 0 | 0 | 1 |
| 4. Quantities: model and construction | 10 | 0 | 0 | 1 |
| 5. Arithmetic | 13 | 0 | 0 | 0 |
| 6. Factors | 4 | 0 | 0 | 0 |
| 7. Rounding, division, allocation | 14 | 0 | 0 | 1 |
| 8. Comparison and instances | 8 | 0 | 0 | 0 |
| 9. Aggregation | 4 | 0 | 0 | 0 |
| 10. Conversion and display | 4 | 1 | 0 | 0 |
| 11. Codecs | 11 | 0 | 0 | 1 |
| 12. Writing options | 20 | 0 | 0 | 0 |
| 13. Reading options | 22 | 0 | 0 | 1 |
| 14. Entry points and errors | 5 | 1 | 0 | 1 |
| 15. Compiler (TypeScript-only) | 0 | 0 | 0 | 3 |
| 16. Schema integration (Effect-only) | 1 | 0 | 0 | 4 |
| 17. Guarantees | 6 | 1 | 0 | 0 |
| 18. Laws (property tests in TypeScript → theorems) | 15 | 3 | 0 | 1 |
| 19. Performance | 5 | 4 | 0 | 1 |
| 20. Points on scales (`QuantityPoint.ts` → `Point`) | 10 | 0 | 0 | 0 |
| 21. The SI (`QuantitySI.ts` → `SI`) | 3 | 0 | 0 | 0 |
| 22. Logarithmic levels (Lean first, from the design sketch) | 9 | 0 | 0 | 1 |
| **Total** | **211** | **12** | **0** | **23** |

Lean-only features, to keep (and possibly offer back to Effect), are in section 23.

## Porting shape

- **Dimensions in types.** TypeScript computes dimensions at the type level (`Multiply`, `SameAs`, `Problem<…>`
  errors). In Lean the index is a value: `Quantity (k : Kind)`, with `sum : Quantity k → Quantity k → Quantity k`
  and `multiply : Quantity a → Quantity b → Quantity (a.mul b)`. `exp_mul`, `mul_comm` and the other proved laws
  make the indices meet (`€/seat × seat = €` is `Kind.mul_div_cancel`).
- **Runtime dimensions and kinds.** `decode` returns `Decoded` (`Σ k, Σ κ, Quantity k κ`); `refine` is a decidable
  check (`DecidableEq Kind`), and `AnyKind.join` brings quantities of run-time kinds into one kind, or refuses two.
- **Never throw** becomes total functions: `Option` or `Except` where TypeScript returns `Option` or `Result`.
  Literal checks become `decide` side conditions or subtypes (`{n // validName n}`).
- **Amounts** are `Decimal`s: a rational with a proof that it is `m / 10^n` (TypeScript: safe-integer `number`, or
  `bigint` beyond, with a decimal exponent). Units carry exact positive rational factors. Nothing overflows.
- **Theorems are stated on values** (`amount × factor`), so they hold whatever units the operands are in.
- **Property tests become theorems** where the statement is algebraic (section 18). Where it is about text, a
  `#guard` table plus a round-trip theorem.

## 1. Dimensions (`Dimension.ts` → `Kind`)

| Feature | TypeScript | Lean | Lean name / form |
| --- | --- | --- | --- |
| Canonical exponent map over named bases | `Dimension<D>` | ✅ | `Kind` (sorted, no zero entries: `Canon`) |
| Exponents record | `Exponents` | ✅ | `Kind.entries` |
| Dimensionless | `dimensionless` | ✅ | `Kind.one` |
| Base dimension from a name | `make` | ✅ | `Kind.ofName : Name → Kind` (`ofName_wellNamed`); unchecked `Kind.base` |
| Valid names | `isValidName` | ✅ | `validName` |
| Branded valid name | `Name` | ✅ | `Name := {n : String // validName n}`, `Name.make?` |
| From exponents | `fromExponents` | ✅ | `Kind.ofEntries` |
| Exponent of a base | `exponent` | ✅ | `Kind.exp` |
| Is dimensionless | `isDimensionless` | ✅ | `k = Kind.one` (decidable) |
| Product | `multiply` | ✅ | `Kind.mul` |
| Inverse | `invert` | ✅ | `Kind.inv` |
| Quotient | `divide` | ✅ | `Kind.div` |
| Integer power | `pow` | ✅ | `Kind.zpow` |
| Equality | `Equivalence`, `equals` | ✅ | `DecidableEq Kind`, `LawfulBEq` |
| Hash | `Hash` (Equal) | ✅ | `Hashable`, `LawfulHashable` |
| Total order (for sorting, Order) | `Order` | ✅ | `Ord Kind` (`Kind.compare`, lexicographic on entries; `Kind.compare_eq_iff`) |
| Product of a collection | `ReducerMultiply` | ✅ | `mulAll`; `CommGroup Kind` (Laws) |
| Text, normal form | `format` | ✅ | `Kind.print` (`ToString`, `Repr`) |
| Reading the normal form | `parse`, `parseUnsafe` | ✅ | `Kind.parse` (`Option`), `Kind.parseE` (message) |
| Errors with messages | `DimensionError`, `isDimensionError` | 🟡 | `Kind.parseE : Except String Kind`; a message, no error structure |
| Guard | `isDimension` | ➖ | types guarantee it |
| Type-level product, inverse, quotient, power | `Multiply`, `Invert`, `Divide`, `Pow` | ➖ | value-level `Kind.mul` and friends in indices |
| Same-dimension check | `IsSame`, `SameAs` | ➖ | equal indices, or `h : a = b` |
| Literal name checks (`ValidName`) | compile-time | 🟡 | `decide`-able `validName`; no automatic side condition yet |
| Integer-literal exponents (`IntegerLiteral`) | compile-time | ➖ | exponents are `Int` |
| `fromExponents` refuses invalid entries | compile-time | ✅ | `Kind.ofValidEntries` (proof argument), `Kind.ofEntries?` |
| Interning of dimensions | runtime cache | ✅ | `Interner`, `ProductCache` (invariant proved) |
| Bounds on type-level arithmetic (±64, powers ≤ 16) | widening to `Exponents` | ➖ | no bound needed |

## 2. Units (`Quantity.Unit` → `QUnit'`)

| Feature | TypeScript | Lean | Lean name / form |
| --- | --- | --- | --- |
| Unit: a dimension and an exact positive factor | `Unit<D>` | ✅ | `QUnit'` (`kind`, `factor : Rat`, `pos`); `QUnit'.decimal k s` for `10^s` |
| Make a unit | `makeUnit` | ✅ | structure constructor, `QUnit'.decimal`, `defineUnit` (`1 mi = 1609.344 m`) |
| Scale, checked safe integer | `Scale`, `toScale` | ➖ | exact rational factors: no bound to check |
| Dimensionless unit | `one` | ✅ | `QUnit'.one` |
| Product | `multiplyUnit` | ✅ | `QUnit'.mul` |
| Inverse | `invertUnit` | ✅ | `QUnit'.inv` |
| Quotient | `divideUnit` | ✅ | `QUnit'.div` |
| Integer power | `powUnit` | ✅ | `QUnit'.pow` (`Int` exponent) |
| Equality | `UnitEquivalence` | ✅ | `QUnit'.ext` (kind and factor), `DecidableEq` |
| Text | `formatUnit` | ✅ | `QUnit'.print` (`EUR×10^3`, `m×0.3048`, `K×5/9`) |
| Reading through a vocabulary | `parseUnit`, `parseUnitUnsafe` | ✅ | `Vocabulary.parseUnit` (`Option`), `parseUnitE` (message) |
| Grammar: `·`/`*`, one `/` with one factor, `t^n`, superscripts, `1/s` | parser | ✅ | `QUnit'.parse`, `readFactor`, `splitSuper` |
| Unit power-of-ten bound on reading (`maximumExponent`) | reader | ✅ | `decode` (the vocabulary's own units always read) |
| Guard | `isUnit` | ➖ | types |
| Typed unit indexed by its dimension | `Unit<D>` | ✅ | `QUnit k := {u : QUnit' // u.kind = k}` |
| Refine a unit to a dimension | `refineUnit` | ✅ | `Vocabulary.unitOf?` (decidable `u.kind = k`) |
| Units with chosen first alias written | encoder | ✅ | `UnitChoice.preferred` (section 12) |

## 3. Vocabularies (`Vocabulary` → `Vocabulary`, its table a `Jargon`)

| Feature | TypeScript | Lean | Lean name / form |
| --- | --- | --- | --- |
| Symbols naming units | `vocabulary`, `UnitTable`, `VocabularyUnits` | ✅ | `Vocabulary.jargon : List (String × QUnit')` |
| Declared base dimensions | definition keys | ✅ | `Vocabulary.bases` |
| Validity: names, duplicates | `VocabularyCheck` (compile time), `makeVocabulary` (runtime) | ✅ | `vocabulary` refuses, `Jargon.valid` |
| Unknown symbol is an error (no implicit dimension) | reader | ✅ | `readToken` |
| Aliases (several symbols, one unit) | definition | ✅ | several table entries; symbols written before dimension names (`tokenOf`) |
| Symbol not a dimension name; no all-digit symbol; reserved characters | checks | ✅ | `vocabulary` (messages), `validName` |
| Definition shape `{ EUR: { "€": 0, "k€": 3 } }` | `VocabularyDefinition` | ✅ | `vocabulary [("EUR", [("€", 0), ("k€", 3)])]`, factors `Factor` (power of ten or exact decimal) |
| Typed lookup `units["€"]` | `Vocabulary<Units>` | ✅ | `Vocabulary.unit?`, `unitOf?` |
| Dimensions a vocabulary covers | `DimensionsOf` | ✅ | `Vocabulary.kinds` |
| Merge two vocabularies or codecs (conflicts refused) | `merge` | ✅ | `Vocabulary.merge : … → Except String Vocabulary` |
| Guard | `isVocabulary` | ➖ | types |
| Per-vocabulary unit cache | `parsedUnits` | ✅ | `Codec.compile` (symbols in a hash map) |

## 4. Quantities: model and construction

| Feature | TypeScript | Lean | Lean form |
| --- | --- | --- | --- |
| Exact decimal amount in a unit | `Quantity<D>` | ✅ | `structure Quantity (k : Kind)`: `unit`, `amount : Decimal`; `value = amount × factor` |
| Construct from a decimal and a unit | `make` | ✅ | `Quantity.make`, `ofValue` (with an `IsDecimal` proof) |
| Decimal amount | `Scalar`, `.amount` | ✅ | `Decimal` (`val : Rat`, `IsDecimal val`: `m / 10^n`) |
| Guard | `isQuantity` | ➖ | types |
| Runtime dimension check | `hasDimension` | ✅ | `Some.hasKind` |
| Refine to a dimension | `refine` | ✅ | `Some.refine`, `decodeAs` |
| Read from text | `decode`, `decodeUnsafe` | ✅ | `decode : Codec → String → Except ReadReason (Σ k, Quantity k)` |
| Quantity error with message and input | `QuantityError`, `isQuantityError` | ✅ | `ReadReason` (the flag a parse needs, or what the text lacks), `WriteReason`, `Undefined`; `.name` is the specification's text |
| Kinds of quantity: joined by sums, kept by conversions and roundings, dropped by products (VIM 1.2) | `QuantityKind.ts` | ✅ | In the type, `Quantity k κ`: two kinds do not compile together; `asKind`, `forget`, the `CoeTail` adopting a quantity of no kind; `AnyKind.join` for kinds read at run time; `Vocabulary.withKinds`, `kindOf?` |
| Decoded type (dimension unknown until refined) | `Decoded` | ✅ | `Some := Σ k, Quantity k` |
| Equal values denote equal quantities across units | `Equal` | ✅ | `equiv` (value equality), `BEq`, `beq_iff` |

## 5. Arithmetic

| Feature | TypeScript | Lean | Lean form |
| --- | --- | --- | --- |
| Sum, same dimension, common unit | `sum` | ✅ | `+` (`value_add`); the first unit when the second converts into it exactly |
| Difference | `subtract` | ✅ | `-` (`value_sub`) |
| Product, dimensions multiply | `multiply` | ✅ | `mul : Quantity a → Quantity b → Quantity (a.mul b)` (`value_mul`) |
| Exact quotient when it exists | `divide` | ✅ | `divide : … → Outcome (Quantity (a.div b))`, honest `nonTerminating` |
| Quotient rounded at a scale and mode | `divideRounded` | ✅ | `divideRounded` |
| Integer power | `pow` | ✅ | `pow` (`pow_value`; zero to a negative power is `divisionByZero`) |
| Negation | `negate` | ✅ | `-` (`value_neg`) |
| Absolute value | `abs` | ✅ | `abs` (`value_abs`) |
| Sign | `sign` | ✅ | `sign` |
| Zero, positive, negative | `isZero`, `isPositive`, `isNegative` | ✅ | same names |
| Dimensionless ratio of two of one dimension | `ratio` | ✅ | `ratio` (`ratio_value`) |
| Ratio rounded | `ratioRounded` | ✅ | `ratioRounded` |
| Mixed-unit sums staying exact | alignment | ✅ | `common` unit (gcd of factors when neither converts) |

## 6. Factors

| Feature | TypeScript | Lean | Lean form |
| --- | --- | --- | --- |
| Integer factor | `times` (integer literal) | ✅ | `timesInt` |
| Big integer factor | `timesBigInt` | ✅ | `timesInt` (`Int` is unbounded) |
| Decimal factor | `timesBigDecimal` | ✅ | `timesDecimal` |
| Floating factor, `None` when not finite | `timesNumber` (shortest decimal) | ✅ | `timesFloat` via `decimalOfFloat` |

## 7. Rounding, division, allocation

| Feature | TypeScript | Lean | Lean form |
| --- | --- | --- | --- |
| Rounding modes (floor, ceil, to-zero, from-zero, half-*) | `BigDecimal.RoundingMode` | ✅ | `RoundingMode` (ten modes), `roundRat` (`roundRat_within`, `roundRat_nearest`) |
| Rounding to a quantum, explicit mode | `round` | ✅ | `round` (`round_multiple`, `round_within`, `round_nearest`, `round_exact`) |
| Floor, ceil, truncate to a quantum | `floor`, `ceil`, `truncate` | ✅ | same names |
| Rounding spec (scale, mode) | `Rounding` | ✅ | `Precision` |
| Quotient and remainder | `divideAndRemainder` | ✅ | `divideAndRemainder_spec` (truncated, `x = q·y + r`) |
| Remainder | `remainder` | ✅ | `remainder` |
| Allocation by ratios, to a quantum, parts summing exactly | `allocate` | ✅ | `allocate_sum`, `largestRemainder_within` |
| Equal parts | `split` | ✅ | `split` |
| Partition by quantities | `partition` | ✅ | `partition_sum` (bands sum to the whole) |
| Proration | `prorate` | ✅ | `prorate_within` |
| Decomposition into decreasing units | `decompose` | ✅ | `decompose_sum` (`1.75 h` is `1 h 45 min`) |
| Precision per dimension (scale, mode, minimum decimals) | `Precision` | ✅ | `Notation.precision`, `precisionBy` |
| Excess decimals on reading: keep, reject, round | `excessDecimals` | ✅ | `Excess` |
| Negative minimum treated as 0 | precision | ➖ | `minimum : Nat` |
| Exactness: no implicit rounding anywhere | design | ✅ | rounding only through a `RoundingMode`; exact or `Outcome` otherwise |

## 8. Comparison and instances

| Feature | TypeScript | Lean | Lean form |
| --- | --- | --- | --- |
| Equivalence by value across units | `Equivalence`, `equals` | ✅ | `equiv` (refl, symm, trans), `BEq` |
| Hash agreeing with equality | `hash` | ✅ | `Hashable` by value, `hash_equiv` |
| Order: dimension, then value | `Order` | ✅ | `Ord` by value within a kind (kinds are indices); `Ord Kind` for the dimension |
| Less, less or equal, greater, greater or equal | `isLessThan` and the three others | ✅ | `LT`, `LE` (decidable, `lt_def`, `le_def`) |
| Min, max, clamp | `min`, `max`, `clamp` | ✅ | `min_mem`, `max_mem`, `min_assoc`, `max_assoc`, `clamp_between` |
| Between | `between` | ✅ | `between` |
| Equals within a tolerance | `equalsWithin`, `equalsWithinRelative` | ✅ | same names |
| `Equal`/`Hash` protocol, `Pipeable`, `Inspectable` | Effect instances | ✅ | `ToString`, `Repr` |

## 9. Aggregation

| Feature | TypeScript | Lean | Lean form |
| --- | --- | --- | --- |
| Product reducer | `ReducerMultiply` | ✅ | `productAll` (`productAll_value`) |
| Sum reducer in a unit (empty collections) | `makeReducerSum` | ✅ | `sumIn` (`sumIn_value`) |
| Sum of a non-empty collection | `sumAll` | ✅ | `sumAll` (`sumAll_value`) |
| Sums grouped by dimension | `sumByDimension` | ✅ | `sumByKind` (`sumByKind_total`) |

## 10. Conversion and display

| Feature | TypeScript | Lean | Lean form |
| --- | --- | --- | --- |
| Convert to another unit of the dimension (exact) | `convert` | ✅ | `convert` (`convert_value`, `convert_nonTerminating`), `convertRounded` (`convertRounded_within`) |
| Normal form (stripped digits) | `normalize` | ✅ | `normalize` (`normalize_eq`: equivalent quantities, one normal form) |
| Compact unit (largest vocabulary unit that keeps the amount ≥ 1) | `toCompact` | ✅ | `compactUnit`, `UnitChoice.compact` |
| Display: amount and unit | `format` | ✅ | `ToString` |
| Dimensionless shown as its plain value (`12.5 %` → `0.125`) | `format` | 🟡 | a plain number is written alone; a named dimensionless unit (`%`) is written as given |

## 11. Codecs

| Feature | TypeScript | Lean | Lean form |
| --- | --- | --- | --- |
| Encoder: how quantities are written | `Encoder`, `encoder` | ✅ | `Encoder` |
| Decoder: how text is read | `Decoder`, `decoder` | ✅ | `Decoder` |
| Codec: both, round-tripping | `Codec`, `codec`, `makeCodec` | ✅ | `Codec`, `codec` (checked); `readPlain_writePlain` and round-trip tables |
| Codec options | `CodecOptions`, `EncoderOptions`, `DecoderOptions` | ✅ | `Notation`, `Reading` |
| Pairing an encoder and a decoder | `codec(encoder, decoder)` | ✅ | `pair`, `Paired.encode`, `Paired.decode` |
| Marks (decimal, group, grouping) kept in types | `Marks`, `PlainMarks` | ➖ | runtime check (`codec`) |
| Pairing: same marks; written in the symbols the decoder reads as the very unit | `Pairable` (compile time), `pairLexicons` | ✅ | `pair` checks marks (`pair_marks`), `Paired.encode` writes with the decoder's symbols and reading |
| Merge: a plain notation yields, other marks refused, a `write` stated by one kept | `merge` | ✅ | `Codec.merge`, `mergeNotations` (`Except`), `Codec.merge_unit` |
| Option checks (separators differ, precision, units) | `CodecCheck` | ✅ | `codec` (messages) |
| Options compared field by field (order independent) | `sameNotation` | ✅ | `sameNotation`, `DecidableEq Notation` |
| Predefined notations: `en`, `fr`, `de`, `ch`, `si`, `in` | `notations` | ✅ | `Notation.en`, `fr`, `de`, `ch`, `si`, `india` (`in` is a Lean keyword) |
| Predefined readings: `lenient`, `strict` | `readings` | ✅ | `Reading.lenient`, `Reading.strict` |

## 12. Writing options

| Feature | TypeScript | Lean |
| --- | --- | --- |
| Decimal separator `.` or `,` | `decimal` | ✅ |
| Group separator (any, spaces included) | `group` | ✅ |
| Western grouping by 3 | `grouping` | ✅ |
| Indian grouping (3 then 2) | `grouping: "indian"` | ✅ |
| Space between amount and unit (incl. none, narrow spaces) | `space` | ✅ |
| Unit after the amount | `position: "after"` | ✅ |
| Unit before the amount (`€12.50`, `-€12.50`) | `position: "before"` | ✅ |
| Negatives with a minus | `negative: "minus"` | ✅ |
| Accounting negatives in parentheses | `negative: "parentheses"` | ✅ |
| Precision for all dimensions | `precision` | ✅ |
| Precision per dimension | `precision: { EUR: … }` | ✅ (`precisionBy`) |
| Minimum decimals (trailing zeros dropped down to it) | `precision.minimum` | ✅ (`Precision.minimum`) |
| The text depends on the value alone (no "unit as given") | D78 | ✅ (`.base` by default) |
| Ladder of preferred units per dimension | `unit: { m: ["km", "m", "mm"] }` | ✅ (`.preferred [("m", ["km", "m", "mm"])]`) |
| Significant digits, negative scales | `significant`, `scale` | ✅ (`Precision.significant`, `scale : Option Int`) |
| Fractions per dimension | `write: { "*": …, m: "fraction" }` | ✅ (`fractionsBy`) |
| Base unit of the dimension | `unit: "base"` | ✅ |
| Compact unit | `unit: "compact"` | ✅ |
| Preferred symbol per dimension (and alias chosen) | `unit: { EUR: "k€" }` | ✅ |
| Fractions for amounts with no finite decimal | `fractions` | ✅ (`1/60 h`, reduced) |

## 13. Reading options

| Feature | TypeScript | Lean |
| --- | --- | --- |
| The written form, always | reader | ✅ |
| `5e10`, `5E-2` | `scientific` | ✅ |
| `1.5×10^3`, `1.5×10³`, `·`, `*` | `timesTen` | ✅ |
| Leading `+`, also in exponents | `plus` | ✅ |
| Unicode minus `−` | `unicodeMinus` | ✅ |
| `.5` | `bareFraction` | ✅ |
| `5.` | `trailingPoint` | ✅ |
| `007` | `leadingZeros` | ✅ |
| Extra spaces and tabs | `extraSpace` | ✅ |
| Unit attached (`5€`) | `attachedUnit` | ✅ |
| Lookalike separators (any space, `’` for `'`) | `lookalikes` | ✅ |
| Ungrouped digits when the codec groups | `ungrouped` | ✅ |
| Amount alone, dimensionless | `unitless` | ✅ |
| Unit before the amount | `unitBefore` | ✅ |
| Accounting parentheses | `parentheses` | ✅ |
| Units in any letter case (refused when two differ only by case) | `anyCase` | ✅ |
| Compound amounts `1 km 200 m`, exact sum, units decreasing | `compound` | ✅ |
| Excess decimals: keep, reject, round | `excessDecimals` | ✅ |
| Largest exponent read | `maximumExponent` | ✅ |
| Longest text read | `maximumLength` | ✅ |
| Fractions (`1/3 h`, `1 1/2 h`, `½ h`), read exactly as the unit divided | `fractions` | ✅ |
| Spaces as products in units (`kg m`) | `spaceProduct` | ✅ |
| Unknown option refused | option check | ➖ (structure fields) |

## 14. Entry points and errors

| Feature | TypeScript | Lean |
| --- | --- | --- |
| Encode to text, failing when the vocabulary cannot name the unit | `encode` | ✅ |
| Decode | `decode` | ✅ (`decodeAs` refines) |
| Decode or throw (tests) | `decodeUnsafe` | ➖ (`#guard` on `toOption`) |
| Read a unit | `parseUnit` | ✅ (`parseUnitE`) |
| Refusals naming the problem | `QuantityError` | ✅ (`ReadReason`, `WriteReason`) |
| A digit-group hint (`digit groups need a codec with grouping`) | reader | 🟡 (`digits not in groups`) |
| Unit ending in a digit refused before an unspaced amount | writer | ✅ |

## 15. Compiler (TypeScript-only)

| Feature | TypeScript | Lean |
| --- | --- | --- |
| Compile a codec's writer to specialised code | `QuantityCompiler.compile` | ➖ Lean compiles natively; specialise by `@[specialize]`/`@[inline]` on the notation |
| Ahead-of-time module | `compileModule` | ➖ |
| Install generated writers | `installCompiled` | ➖ |

## 16. Schema integration (Effect-only)

| Feature | TypeScript | Lean |
| --- | --- | --- |
| `Schema.Dimension`, `Schema.DimensionFromString` | Schema | ➖ (a `ToJson`/`FromJson` pair if needed) |
| `Schema.Quantity` (JSON, no vocabulary) | Schema | ➖ (`ToJson`/`FromJson`) |
| `Schema.QuantityFromString(codec)` | Schema | ➖ |
| Arbitraries: values generated for a range (D75) | Schema | ✅ (`Quantity.generate`, seeded) |
| Representation revivers, codegen entries | Schema | ➖ |

## 17. Guarantees

| Guarantee | TypeScript | Lean |
| --- | --- | --- |
| Mismatched dimensions do not compile | `SameAs`, readable `Problem` errors | ✅ (indices on `Quantity`) |
| Well-typed calls do not throw | literal checks + `Option`/`Result` | ✅ total functions, `Outcome`/`Except` with reasons |
| Invalid names refused | `isValidName`, literal checks | ✅ `validName`, `Jargon.valid`, `vocabulary` |
| Invalid scales unrepresentable | `Scale` brand | ✅ positive rational factors (`pos`) |
| Unknown units are errors | reader | ✅ messages |
| Every codec reads back what it writes | property tests | 🟡 amounts proved (`readPlain_writePlain`); full texts by round-trip tables |
| Exact: no implicit rounding | design | ✅ `nonTerminating` proved honest (`div_nonTerminating`, `convert_nonTerminating`) |

## 18. Laws (property tests in TypeScript → theorems)

| Law | TypeScript | Lean |
| --- | --- | --- |
| Dimensions: commutative | property | ✅ `Kind.mul_comm` |
| Dimensions: associative | property | ✅ `Kind.mul_assoc` |
| Dimensions: identity | property | ✅ `Kind.one_mul`, `Kind.mul_one` |
| Dimensions: inverse | property | ✅ `Kind.mul_inv` |
| Exponent of a product, a power, an inverse | property | ✅ `exp_mul`, `exp_zpow`, `exp_inv` |
| Quotient cancels | property | ✅ `Kind.mul_div_cancel` |
| Extensionality (equal exponents, equal dimensions) | `Equal` | ✅ `Kind.ext'` |
| Normal form from entries | property | ✅ `Kind.ofEntries_entries` |
| Interning returns an equal value | property | ✅ `Interner.intern`, `ProductCache.mul` (subtypes) |
| Dimension text round-trip (`parse ∘ format`) | property | 🟡 `#guard` cases; no theorem |
| Unit text round-trip | property | 🟡 `#guard` cases |
| Quantity equality is value equality across units | property | ✅ `equiv`, `beq_iff` |
| Hash agrees with equality | property | ✅ `hash_equiv` |
| Sum: commutative, associative, zero, inverse | property | ✅ `add_comm`, `add_assoc`, `add_zero`, `add_neg` (on values) |
| Allocation: parts sum to the whole | property | ✅ `allocate_sum`, `largestRemainder_sum` |
| Rounding: idempotent, within one quantum | property | ✅ `round_exact`, `round_within`, `round_nearest` |
| Codec round-trip (`decode ∘ encode = id`) for every notation | property (incl. Indian, accounting) | 🟡 amounts proved; texts by tables over ten notations |
| Merge: commutative, associative, idempotent where defined | property | ✅ `merge_comm`, `merge_assoc`, `merge_self`, `merge_agree`, `merge_unit` (on what symbols mean) |
| Compiled writer agrees with the interpreted one | property | ➖ |

## 19. Performance

| Feature | TypeScript | Lean |
| --- | --- | --- |
| Interned dimensions and units | intern tables (4096 dimensions, 64 scales each) | ✅ `Interner` |
| Products by lookup | product cache | ✅ `ProductCache` (invariant proved) |
| Linear merge of exponent maps | `merge` | ✅ `merge` (well-founded, no fuel) |
| Small-number fast path, bignum beyond | `number`/`bigint` digits | 🟡 `Int`/`Rat` (GMP beyond small) |
| Unit text cache per vocabulary | `parsedUnits` | ✅ `Codec.compile`: decoding 3.6× faster (interpreted, 706 → 196 µs per text) |
| Recent-texts cache, no hashing | `decode` | ➖ decoding is pure; a caller holding state memoizes |
| Fast path for the usual written form | `readSimple` | 🟡 symbols by one hash lookup (`Compiled.decode`); no separate reader for the usual form |
| Writer assembled once per codec, unit suffix joined once | `makeWriter` | 🟡 units' symbols indexed once (`Compiled.encode`); the suffix is joined per call |
| Shortest decimal of a float by arithmetic | `timesNumber` | ✅ `decimalOfFloat` |
| Benchmark vs hand-written | `scratchpad/refute/final.ts` | 🟡 `lake exe qbench` (kinds only) |

## 20. Points on scales (`QuantityPoint.ts` → `Point`)

| Feature | TypeScript | Lean |
| --- | --- | --- |
| Scale: unit, origin, symbol | `Scale`, `makeScale` | ✅ `Scale` |
| Point: an offset on a scale | `Point`, `make` | ✅ `Point`, `Point.make` |
| Absolute quantity | `absolute` | ✅ `value_absolute` |
| Amount on its scale | `amount` | ✅ `Point.amount` |
| Difference of points, any scales | `difference` | ✅ `value_difference` |
| Translation | `translate` | ✅ `absolute_translate`, `translate_translate`, `translate_difference` |
| Conversion between scales, exact | `convert` | ✅ `convert_absolute` |
| Conversion rounded | `convertRounded` | ✅ `convertRounded_within` |
| Equivalence, order, hash | `Equivalence`, `Order`, `isLessThan`, `isGreaterThan` | ✅ by absolute value |
| Text | `format` | ✅ `Point.format` |

## 21. The SI (`QuantitySI.ts` → `SI`)

| Feature | TypeScript | Lean |
| --- | --- | --- |
| Vocabulary: bases, prefixed, named derived, exact non-SI units (no `rad`, `sr`) | `SI.vocabulary` | ✅ `SI.vocabulary` |
| Temperature scales: Kelvin, Celsius, Fahrenheit | `kelvin`, `celsius`, `fahrenheit` | ✅ |
| Durations, exactly, within ±(2^63 − 1) ns | `fromDuration`, `toDuration` | ✅ `Std.Time.Duration`; `toDuration_fromDuration`, `toDuration_value` |

## 22. Logarithmic levels (Lean first, from the design sketch)

| Feature | Lean |
| --- | --- |
| Scales: reference, base, steps per base, power or field quantity, counting down (pH) | ✅ `LogScale`, `LogScale.make?` |
| Exact levels: a whole power of the base, else `nonTerminating` | ✅ `level`, `level_finite` |
| Honesty: in base 2 or 10 a non-integer logarithm is irrational | ✅ `level_irrational`, `log_irrational`, `bpow_irrational` (2-adic) |
| Silence as `Level.nothing` (−∞ dB), not a number | ✅ |
| Products become sums (a monoid morphism) | ✅ `exactLog_mul`, `level_timesDecimal` |
| Levels and gains: points and displacements | ✅ `Level.add`, `Level.gainTo`, `add_gainTo`, `gainTo_add`, `add_add` |
| Back to quantities | ✅ `toQuantity`, `toQuantity_level` |
| Rounded levels certified by exact comparisons of powers | ✅ `levelFloor_certified`, `levelNearest_certified` |
| Sums of powers rounded once | ✅ `sumPowers` (powers, so amplitudes squared), `sumPowers_certified` |
| Neper (base `e`) | ➖ not rational: no exact level |

## 23. Lean-only features (not in TypeScript)

| Feature | Lean | Back-port to Effect? |
| --- | --- | --- |
| Kind tree: children flowing into parents (`Fee` under `Cents`), checked against the dimensions in use | `Tree` (`Tree.make?`, `Tree.validEntries`), `childKind`, `Kind.flowsBy`, `Kind.root` | candidate |
| Restriction and dropping of names, laws (`drop_mul`, `drop_drop`) | `Kind.restrict`, `Kind.drop` | with the tree |
| Proved invariants (canonical form, merge bound) | `Canon`, `merge_canon`, `merge_bound` | ➖ (property tests there) |
| The algebra as structures: commutative groups of dimensions, units and factors; morphisms (unit to dimension, unit to factor) forming a category; values multiplying along dimensions; gains acting on levels | `CommGroup`, `GroupHom` (`id`, `comp`, laws), `unitKind`, `unitFactor`, `valueMul`, `Action`, `gainAction`; the category `CommGroups` (a `Category` with its laws, `Functor`), with `gradingHom`, `factorHom` among its morphisms | candidate (as documented laws) |
| Abuses refused by construction: invalid dimension names; symbols holding a character of numbers or layout (`1h`, `e3`, `€0b`, no-break spaces); hand-built codecs, encoders, decoders or indexes; silent empty vocabularies; texts a pair's decoder would refuse or round (never written); texts forcing huge powers; levels rounded down on the scale itself, within a work budget; points never below a scale's lowest point, where it has one (the SI temperature scales have none); trees whose children are never dimensions in use; texts never longer than the codec reads. Eleven rounds of independent attack, the last two finding nothing. Fuzzes in `tools/fuzz` (symbols, units, pairs) | `Kind.base` (name proved valid by `decide`), `Kind.base?`, `numberChar`, `Vocabulary.checked`, `Codec.checked`, `Compiled.units_eq`, the read-back check of `writeText`, `maxUnitExponent`, `vocabularyOrPanic`, `oriented`, `maxPowerBits` | candidate (symbol, pair and level checks) |
| Integer logarithm by bit-length guess, verified, proved equal to the division loop (`@[csimp]`) | `ilogNatFast`, `ilogNat_fast` | ➖ (TypeScript uses floating logarithms with exact checks) |
