import Quantity.SI
/-! Tests of points on scales, vocabularies and the SI. -/

namespace Quantity.SITests
open Quantity SI

-- the vocabulary is valid and reads composed units
#guard (vocabulary [("m", [("km", 3)])]).toOption.isSome
#guard SI.vocabulary.jargon.length == 79
#guard (SI.vocabulary.parseUnit "km/h").map (·.factor) == some (1000 / 3600)
#guard (SI.vocabulary.parseUnit "N").map (·.kind) == (SI.vocabulary.parseUnit "kg·m·s^-2").map (·.kind)
#guard (SI.vocabulary.parseUnit "T").map (·.kind.print) == some "A^-1·kg·s^-2"
#guard (SI.vocabulary.unit? "ft").map (·.factor) == some (3048 / 10000)
#guard SI.vocabulary.symbolsOf ⟨Kind.parse "s^-1" |>.getD Kind.one, 1, by decide⟩ == ["Hz", "Bq"]
-- refused declarations, with their reason
#guard (vocabulary [("m", [("km", 3), ("km", 6)])]) matches .error _
#guard (vocabulary [("m", [("12", 3)])]) matches .error _
#guard (vocabulary [("m", [("x", "-1")])]) matches .error _
#guard (vocabulary [("m", [("s", 3)]), ("s", [])]) matches .error _
-- merging: the same symbol for two units is refused
#guard (Vocabulary.merge (vocabularyOrPanic [("m", [("km", 3)])]) (vocabularyOrPanic [("m", [("km", 3)])])) matches .ok _
#guard (Vocabulary.merge (vocabularyOrPanic [("m", [("km", 3)])]) (vocabularyOrPanic [("m", [("km", 6)])])) matches .error _

-- temperatures: 30 °C is 303.15 K and 86 °F; a difference is a quantity
def hot : Point temperature := Point.make! 30 celsius
#guard (hot.convert fahrenheit).toOption.map (·.amount.toOption.map toString) == some (some "86")
#guard (hot.convert kelvin).toOption.map toString == some "303.15 K"
#guard hot.absolute.value == 30315 / 100
#guard (Point.difference (Point.make! 50 fahrenheit) (Point.make! 32 fahrenheit)).value == 10
-- 1 °F in Celsius has no finite decimal; rounded it is
#guard ((Point.make! 1 fahrenheit).convert celsius).toOption.isNone
#guard ((Point.make! 1 fahrenheit).convertRounded celsius 2 .halfEven).toOption.map toString == some "-17.22 °C"
#guard (Point.make! 0 celsius) == (Point.make! (Decimal.make 27315 (-2)) kelvin)
-- no temperature below absolute zero: made, moved, converted or rounded
#guard (Point.make? (-300) celsius) matches .error .outOfDomain
#guard (Point.make? (Decimal.make (-27315) (-2)) celsius) matches .ok _
#guard (Point.make? (-1) kelvin) matches .error .outOfDomain
#guard (hot.translate (Quantity.make (-400) K)) matches .error .outOfDomain
#guard (hot.translate (Quantity.make (-10) K)).toOption.map (·.absolute.value) == some (29315 / 100)
#guard ((Point.make! (Decimal.make (-45967) (-2)) fahrenheit).convertRounded fahrenheit 0 .halfEven) matches .error .outOfDomain

-- durations, exactly
#guard (fromDuration (Std.Time.Duration.ofSeconds 90)).value == 90
#guard (toDuration (Quantity.make (Decimal.make 15 (-1)) s)).toOption.map (·.toNanoseconds.val) == some 1500000000
#guard (toDuration (Quantity.make (Decimal.make 1 (-10)) s)).toOption.isNone

-- a symbol with an en dash is refused: the reader takes `–` for a minus (round 13)
#guard (vocabulary [("m", [("k–", 1)])]) matches .error _
#guard (vocabulary [("m", [("–k", 1)])]) matches .error _

end Quantity.SITests
