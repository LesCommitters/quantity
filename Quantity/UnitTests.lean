import Quantity.Unit
/-! Tests of units read from formal and jargon text (a plain leaf). -/

namespace Quantity

/-- A table a program might declare: euros and their thousands, percent, basis points. -/
def finance : Jargon := [("€", (QUnit'.decimal (Dimension.base "EUR") 0)), ("k€", (QUnit'.decimal (Dimension.base "EUR") 3)), ("%", (QUnit'.decimal (Dimension.one) (-2))), ("bp", (QUnit'.decimal (Dimension.one) (-4)))]

-- `k€` is `€` at 10³; `%` and `bp` are dimensionless rates
#guard QUnit'.parse finance ["m", "l"] "k€" == some (QUnit'.decimal (Dimension.base "EUR") 3)
#guard QUnit'.parse finance ["m", "l"] "%" == some (QUnit'.decimal (Dimension.one) (-2))
-- a rate keeps the amount's dimension: `€·bp` is euros at 10⁻⁴
#guard QUnit'.parse finance ["m", "l"] "€·bp" == some (QUnit'.decimal (Dimension.base "EUR") (-4))
-- `m²`, `m^2` and `m·m` are one unit; `l·5/m²`'s dimension is `l·m^-2`
#guard QUnit'.parse [] ["m", "l"] "m²" == QUnit'.parse [] ["m", "l"] "m^2" && QUnit'.parse [] ["m", "l"] "m^2" == QUnit'.parse [] ["m", "l"] "m·m"
#guard (QUnit'.parse [] ["m", "l"] "l/m²").map (·.dimension.print) == some "l·m^-2"
-- `€/m²` times `m²` is `€` (cancellation through the table)
#guard ((QUnit'.parse finance ["m", "l"] "€/m²").bind fun a => (QUnit'.parse finance ["m", "l"] "m²").map a.mul) == QUnit'.parse finance ["m", "l"] "€"

-- names and division refused when not normal (a typo, whitespace, an ambiguous `/`, `1` in a product)
#guard QUnit'.parse [] ["m"] "mm" == none && QUnit'.parse [] ["m", "s"] "m · s" == none
#guard QUnit'.parse [] ["a", "b", "c"] "a/b·c" == none && QUnit'.parse [] ["a", "b", "c"] "a/b/c" == none
#guard QUnit'.parse [] ["m"] "1·m" == none && QUnit'.parse [] ["m"] "m/1" == none
-- superscripts: `m⁻¹` and `m¹⁰` are exponents; an exponent written `1_0` or `+2` is refused
#guard QUnit'.parse [] ["m"] "m⁻¹" == QUnit'.parse [] ["m"] "m^-1" && QUnit'.parse [] ["m"] "m¹⁰" == QUnit'.parse [] ["m"] "m^10"
#guard QUnit'.parse [] ["m"] "m^1_0" == none && QUnit'.parse [] ["m"] "m^+2" == none
-- an invalid table is refused (a token twice, a token with a superscript)
#guard QUnit'.parse [("€", (QUnit'.decimal (Dimension.base "EUR") 0)), ("€", (QUnit'.decimal (Dimension.base "EUR") 3))] [] "€" == none
#guard QUnit'.parse [("m³", (QUnit'.decimal (Dimension.base "l") 3))] [] "l" == none
-- the normal form's names: `a·b`, `1`, `` and ` a` are no names
#guard Dimension.parse "a·b" == some ((Dimension.base "a").mul (Dimension.base "b")) && Dimension.parse " a" == none && Dimension.parse "^2" == none

-- a denominator of several symbols in parentheses (NIST SP 811 6.1.6: `m·kg/(s^3·A)`); without them, or with the solidus
-- repeated, it stays ambiguous and refused
#guard QUnit'.parse [] ["m", "l"] "l/(m·m)" == QUnit'.parse [] ["m", "l"] "l·m^-2"
#guard (QUnit'.parse [] ["m", "l"] "l/(m·m)").isSome
#guard QUnit'.parse [] ["m", "l"] "l/m·m" == none
#guard QUnit'.parse [] ["m", "l"] "l/m/m" == none
#guard QUnit'.parse [] ["m", "l"] "l/()" == none
#guard QUnit'.parse [] ["m", "l"] "l/(m" == none

end Quantity
