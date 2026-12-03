import Quantity.Laws
/-! Tests of codecs: notations, layouts, precision, reading options, round trips. -/

namespace Quantity.CodecTests
open Quantity

def billing : Vocabulary := vocabularyOrPanic [("EUR", [("€", 0), ("k€", 3)])]
def eurK : Kind := Kind.base "EUR"
def eur : QUnit eurK := ⟨QUnit'.base eurK, rfl⟩
def e (m : Int) (x : Int) : Quantity eurK := Quantity.make (Decimal.make m x) eur
def cents : Precision := { scale := 2, mode := .halfEven }

def mk (v : Vocabulary) (n : Notation) : Codec := match codec v n with | .ok c => c | .error e => panic! e
def enc (c : Codec) (x : Quantity k) : String := match encode c x with | .ok t => t | .error m => "error: " ++ m
def dec (c : Codec) (t : String) : Option Rat := (decode c t).toOption.map (·.2.value)
def decKind (c : Codec) (t : String) : Option String := (decode c t).toOption.map (·.1.print)
def nn (s : String) : String := s.map fun c => if c == nnbsp || c == thinSpace then ' ' else c

def plain := mk billing {}
def strict := mk billing { read := Reading.strict }

-- the notations, writing
#guard enc (mk billing Notation.en) (e 12345675 (-1)) == "1,234,567.5 €"
#guard nn (enc (mk billing { Notation.fr with precision := some cents }) (e 12345 (-1))) == "1 234,50 €"
#guard enc (mk billing Notation.de) (e 12345675 (-1)) == "1.234.567,5 €"
#guard enc (mk billing Notation.ch) (e 12345675 (-1)) == "1'234'567.5 €"
#guard nn (enc (mk billing Notation.si) (e 12345675 (-1))) == "1 234 567.5 €"
#guard enc (mk billing Notation.india) (e 12345675 (-1)) == "12,34,567.5 €"
#guard enc (mk billing Notation.india) (e 123 0) == "123 €"
#guard enc (mk billing Notation.india) (e 1234 0) == "1,234 €"
-- layouts: before, accounting parentheses, no space
#guard enc (mk billing { position := .before, space := "" }) (e (-1250) (-2)) == "-€12.5"
#guard enc (mk billing { position := .before, space := "", negative := .parentheses, precision := some cents })
  (e (-1250) (-2)) == "(€12.50)"
#guard enc (mk billing { negative := .parentheses }) (e (-5) 0) == "(5 €)"
-- units: as is, base, compact, preferred, a plain number, a dimension's normal form
#guard enc plain (Quantity.make 2 ⟨QUnit'.decimal eurK 3, rfl⟩) == "2 k€"
#guard enc (mk billing { unit := .base }) (Quantity.make 2 ⟨QUnit'.decimal eurK 3, rfl⟩) == "2000 €"
#guard enc (mk billing { unit := .compact }) (e 25000 0) == "25 k€"
#guard enc (mk billing { unit := .compact }) (e 25 0) == "25 €"
#guard enc (mk billing { unit := .preferred [("EUR", "k€")] }) (e 1500 0) == "1.5 k€"
#guard enc plain (Quantity.make 5 ⟨QUnit'.one, rfl⟩) == "5"
-- precision: rounding and minimum decimals
#guard enc (mk billing { precision := some cents }) (e 5 0) == "5.00 €"
#guard enc (mk billing { precision := some { scale := 2, mode := .halfEven, minimum := some 0 } }) (e 5 0) == "5 €"
#guard enc (mk billing { precision := some { scale := 2, mode := .halfEven, minimum := some 0 } }) (e 55 (-1)) == "5.5 €"
#guard enc (mk billing { precision := some cents }) (e 12345 (-3)) == "12.34 €"
-- a unit without finite decimals needs a precision
def hourly : Vocabulary := vocabularyOrPanic [("s", [("min", "60"), ("h", "3600")])]
def sK := Kind.base "s"
def minute : QUnit sK := ⟨⟨sK, 60, by grind⟩, rfl⟩
def hourU : QUnit' := ⟨sK, 3600, by grind⟩
#guard (encode (mk hourly { unit := .preferred [("s", "h")] }) (Quantity.make 1 minute)) matches .error _
#guard enc (mk hourly { unit := .preferred [("s", "h")], precision := some { scale := 4, mode := .halfEven } })
  (Quantity.make 1 minute) == "0.0167 h"
-- codecs are checked
#guard (codec billing { decimal := ';' }) matches .error _
#guard (codec billing { group := some '.', decimal := '.' }) matches .error _
#guard (codec billing { space := "_" }) matches .error _
#guard (codec billing { precision := some { scale := 2, mode := .floor, minimum := some 3 } }) matches .error _
#guard (codec billing { unit := .preferred [("EUR", "$")] }) matches .error _
#guard (codec (vocabularyOrPanic [("m", [("Mm", 6), ("mm", -3)])]) { read := { anyCase := true } }) matches .error _

-- reading: lenient by default, strict reads only the written form
#guard dec plain "5 €" == some 5
#guard dec plain "5e3 €" == some 5000
#guard dec plain "1.5×10^3 €" == some 1500
#guard dec plain "1.5·10³ €" == some 1500
#guard dec plain "2E-2 €" == some (2 / 100)
#guard dec plain "−5 €" == some (-5)
#guard dec plain "+5 €" == some 5
#guard dec plain ".5 €" == some (1 / 2)
#guard dec plain "5. €" == none
#guard dec plain "007 €" == some 7
#guard dec plain "5€" == some 5
#guard dec plain "  5   €  " == some 5
#guard dec plain "€ 5" == some 5
#guard dec plain "5" == some 5
#guard decKind plain "5" == some "1"
#guard dec plain "1.5 k€" == some 1500
#guard dec plain "5 $" == none
#guard dec strict "5 €" == some 5
#guard dec strict "5e3 €" == none
#guard dec strict " 5€" == none
#guard dec strict "5€" == none
#guard dec strict "007 €" == none
#guard dec strict "+5 €" == none
#guard dec strict ".5 €" == none
-- groups: as written, lookalikes, ungrouped, wrong groups
#guard dec (mk billing Notation.en) "1,234,567.5 €" == some (12345675 / 10)
#guard dec (mk billing Notation.fr) "1 234,5 €" == some (12345 / 10)
#guard dec (mk billing Notation.ch) "1’234.5 €" == some (12345 / 10)
#guard dec (mk billing Notation.en) "1234.5 €" == some (12345 / 10)
#guard dec (mk billing { Notation.en with read := Reading.strict }) "1234.5 €" == none
#guard dec (mk billing Notation.en) "12,34.5 €" == none
#guard dec (mk billing Notation.india) "12,34,567.5 €" == some (12345675 / 10)
#guard dec (mk billing Notation.india) "1,234,567.5 €" == none
#guard dec (mk billing Notation.de) "1.234,5 €" == some (12345 / 10)
-- accounting parentheses, read when asked
#guard dec (mk billing { read := { parentheses := true } }) "(12.50 €)" == some (-25 / 2)
#guard dec plain "(12.50 €)" == none
#guard dec (mk billing { read := { parentheses := true } }) "(-12.50 €)" == none
-- units in any case, compound amounts
#guard dec (mk billing { read := { anyCase := true } }) "5 K€" == some 5000
#guard dec (mk SI.vocabulary { read := { compound := true } }) "1 km 200 m" == some 1200
#guard dec (mk SI.vocabulary { read := { compound := true } }) "1 h 30 min" == some 5400
#guard dec (mk SI.vocabulary { read := { compound := true } }) "1 m 2 km" == none
#guard dec (mk SI.vocabulary { read := { compound := true } }) "1 m 2 s" == none
-- excess decimals: kept, refused, rounded
#guard dec (mk billing { precision := some cents }) "1.234 €" == some (1234 / 1000)
#guard dec (mk billing { precision := some cents, read := Reading.strict }) "1.234 €" == none
#guard dec (mk billing { precision := some cents, read := { excessDecimals := .round } }) "1.235 €" == some (124 / 100)
-- bounds
#guard dec plain "1e1001 €" == none
#guard dec (mk billing { read := { maximumLength := 4 } }) "12345 €" == none
-- SI units through the codec
#guard dec (mk SI.vocabulary {}) "90 km/h" == some 25
#guard decKind (mk SI.vocabulary {}) "3 N" == some "kg·m·s^-2"
-- refined to a kind
#guard (decodeAs plain eurK "5 €").toOption.map (·.value) == some 5
#guard (decodeAs plain eurK "5") matches .error _
-- error messages name the input
#guard (decode plain "5 $") matches .error "Invalid Quantity: unknown unit $ in \"5 $\""

/-! Round trips: every notation reads back what it writes. -/
def samples : List (Quantity eurK) :=
  [0, 1, 7, 12, 999, 1000, 1234, 99999, 123456, 1234567, 123456789].flatMap fun m =>
    [0, -1, -2, -3, 2].flatMap fun x => [e m x, e (-m) x]

def roundTrips (n : Notation) : Bool :=
  let c := mk billing n
  samples.all fun x => match encode c x with
    | .ok t => dec c t == some x.value
    | .error _ => false

#guard roundTrips {}
#guard roundTrips Notation.en
#guard roundTrips Notation.fr
#guard roundTrips Notation.de
#guard roundTrips Notation.ch
#guard roundTrips Notation.si
#guard roundTrips Notation.india
#guard roundTrips { Notation.en with position := .before, space := "", negative := .parentheses }
#guard roundTrips { Notation.fr with read := Reading.strict }
#guard roundTrips { Notation.india with read := Reading.strict, negative := .parentheses }

/-! Dimensions in order; errors with messages. -/
#guard compare (Kind.base "a") (Kind.base "b") == .lt
#guard compare (Kind.base "m") (Kind.base "m") == .eq
#guard ([Kind.base "s", Kind.base "kg", Kind.base "m"].mergeSort (fun a b => compare a b != .gt)).map Kind.print == ["kg", "m", "s"]
#guard (Kind.parseE "kg·m·s^-2").toOption.map Kind.print == some "kg·m·s^-2"
#guard (Kind.parseE "kg··m") matches .error _
#guard (SI.vocabulary.parseUnitE "furlong") matches .error "Invalid Unit: furlong is not a unit of the vocabulary"

/-! Names, notations compared, the algebra. -/
#guard (Name.make? "EUR").isSome
#guard (Name.make? "a b").isNone
#guard (Name.make? "1").isNone
#guard (Kind.ofEntries? [("m", 1), ("s", -2)]).map Kind.print == some "m·s^-2"
#guard (Kind.ofEntries? [("m/s", 1)]).isNone
#guard sameNotation Notation.en { group := some ',' }
#guard !sameNotation Notation.en Notation.india
#guard (unitKind.toFun ((SI.vocabulary.unit? "N").getD 1)).print == "kg·m·s^-2"
#guard (unitFactor.toFun ((SI.vocabulary.unit? "km").getD 1)).1 == 1000

/-! Fractions, products of units, the unit bound, pairs and merges. -/
def timeF := mk hourly { unit := .preferred [("s", "h")], fractions := true }
#guard enc timeF (Quantity.make 1 minute) == "1/60 h"
#guard enc timeF (Quantity.make (-90) minute) == "-1.5 h"
#guard enc timeF (Quantity.make (-100) minute) == "-5/3 h"
#guard dec timeF "1/60 h" == some 60
#guard dec timeF "1 1/2 h" == some 5400
#guard dec timeF "½ h" == some 1800
#guard dec timeF "1½ h" == some 5400
#guard dec timeF "-1/3 h" == some (-1200)
#guard dec timeF "1/0 h" == none
#guard dec plain "1/2 €" == none
#guard dec (mk billing { read := { fractions := true } }) "1/4 €" == some (1 / 4)
-- every minute count reads back through fractions
#guard (List.range 200).all fun i =>
  let x := Quantity.make (Decimal.ofInt (i - 100 : Int)) minute
  match encode timeF x with | .ok t => dec timeF t == some x.value | .error _ => false
-- a space as a product of units
#guard dec (mk SI.vocabulary { read := { spaceProduct := true } }) "9.81 m s^-2" == some (981 / 100)
#guard decKind (mk SI.vocabulary { read := { spaceProduct := true } }) "5 kW h" == some "kg·m^2·s^-2"
#guard dec (mk SI.vocabulary {}) "9.81 m s^-2" == none
-- the unit's power of ten is bounded (the vocabulary's own units always read)
#guard dec (mk SI.vocabulary { read := { maximumExponent := 3 } }) "1 km^5" == none
#guard dec (mk SI.vocabulary { read := { maximumExponent := 3 } }) "1 km^3" == some 1000000000
#guard dec (mk SI.vocabulary { read := { maximumExponent := 3 } }) "1 pF" == some (1 / 1000000000000)
-- pairs: same marks, every written unit read alike
def wide := vocabularyOrPanic [("EUR", [("€", 0), ("k€", 3), ("M€", 6)])]
#guard (pair (mk billing {}).encoder (mk wide {}).decoder) matches .ok _
#guard (pair (mk wide {}).encoder (mk billing {}).decoder) matches .error _
#guard (pair (mk billing Notation.en).encoder (mk wide Notation.de).decoder) matches .error _
#guard (match pair (mk billing {}).encoder (mk wide {}).decoder with
  | .ok p => (p.decode "3 M€").toOption.map (·.2.value) == some 3000000 && (p.encode (Quantity.make 2 ⟨QUnit'.decimal eurK 3, rfl⟩)).toOption == some "2 k€"
  | .error _ => false)
-- merges: same notation, no conflicting symbol
#guard (Codec.merge plain (mk SI.vocabulary {})) matches .ok _
#guard (Codec.merge plain (mk SI.vocabulary Notation.fr)) matches .error _
#guard (Codec.merge plain (mk (vocabularyOrPanic [("EUR", [("€", 2)])]) {})) matches .error _

/-! A compiled codec agrees with the plain one. -/
def siC := mk SI.vocabulary {}
def siCompiled := siC.compile
def texts : List String := SI.vocabulary.jargon.map (fun (sym, _) => "1.5 " ++ sym) ++
  ["90 km/h", "3 N", "9.81 m·s^-2", "5 $", "1e3 kWh", "7"]
#guard texts.all fun t => ((siCompiled.decode t).toOption.map fun q => (q.1, q.2.value)) ==
  ((decode siC t).toOption.map fun q => (q.1, q.2.value))
#guard SI.vocabulary.jargon.all fun (_, u) =>
  let x := Quantity.make (Decimal.make 15 (-1)) ⟨u, rfl⟩
  (siCompiled.encode x).toOption == (encode siC x).toOption
#guard ((mk billing { read := { anyCase := true } }).compile.decode "5 K€").toOption.map (·.2.value) == some 5000

/-! Abuses refused (each an attack that once got through). -/
-- a name that is not a name cannot be a dimension: `Kind.base "m^2"` does not compile
example : validName "m^2" = false := by decide
example : validName "" = false := by decide
example : validName "a·b" = false := by decide
-- symbols that read as part of a number are refused
#guard (vocabulary [("s", [("1h", "3600")])]) matches .error _
#guard (vocabulary [("x", [("e3", 0)])]) matches .error _
#guard (vocabulary [("x", [("E-2", 0)])]) matches .error _
#guard (vocabulary [("x", [(".5", 0)])]) matches .error _
#guard (vocabulary [("x", [("½x", 0)])]) matches .error _
#guard (vocabulary [("J", [("eV", "0.0000000000000000001602176634")])]) matches .ok _
#guard (vocabulary [("x", [("e", 0)])]) matches .ok _
-- an invalid declaration is an error, never an empty vocabulary
#guard (vocabulary [("m", [("km", 3), ("km", 6)])]) matches .error _
-- a codec built by hand must prove its checks: these notations fail them
#guard !(Codec.check SI.vocabulary { decimal := '5' }).toBool
#guard !(Codec.check SI.vocabulary { decimal := ',', group := some ',' }).toBool
-- a compiled codec's indexes are its codec's own
example (c : Compiled) : c.units = c.codec.unitIndex := c.units_eq

-- round 2 (a fuzz over symbols, notations and amounts): symbols holding digits or any Unicode space are refused
#guard (vocabulary [("x", [("€0b", 0)])]) matches .error _
#guard (vocabulary [("x", [(String.singleton (Char.ofNat 0xA0), 0)])]) matches .error _
#guard (vocabulary [("x", [(String.singleton (Char.ofNat 0x2007), 0)])]) matches .error _
-- a unit with an exponent, or a fraction, written before the amount reads back
def before := mk SI.vocabulary { position := .before, fractions := true, read := { fractions := true } }
#guard dec before "m^2 5" == some 5
#guard dec before "-m^2 5" == some (-5)
#guard dec before "m^-1 5" == some 5
#guard dec before "h 1/3" == some 1200
-- texts cannot make the reader compute huge powers: exponents past 1000 are refused before any power is computed,
-- and a product of large powers by bit lengths before its exact logarithm
#guard dec plain "1 km^-999999" == none
#guard dec (mk SI.vocabulary {}) "1 m^99999999999999" == none
#guard dec (mk SI.vocabulary {}) ("1 " ++ String.intercalate "·" (List.replicate 140 "km^999")) == none
#guard (decode (mk (vocabularyOrPanic [("X", [("a", "2"), ("b", "3")])]) {}) "1 a^999·b^-630") matches .ok _

-- round 3: a pair is refused when the decoder would refuse or round what the encoder writes
#guard (pair (mk billing {}).encoder (mk billing { precision := some cents, read := Reading.strict }).decoder) matches .error _
#guard (pair (mk billing { precision := some { scale := 3, mode := .halfEven } }).encoder
  (mk billing { precision := some cents, read := { excessDecimals := .round } }).decoder) matches .error _
#guard (pair (mk billing { precision := some cents }).encoder (mk billing { precision := some cents, read := Reading.strict }).decoder) matches .ok _
#guard (pair (mk SI.vocabulary { fractions := true }).encoder (mk SI.vocabulary {}).decoder) matches .error _
#guard (pair (mk SI.vocabulary { fractions := true }).encoder (mk SI.vocabulary { read := { fractions := true } }).decoder) matches .ok _

-- round 4 (an independent attack): compound amounts summed in the last unit, normalised, the sign in front only
def comp := mk SI.vocabulary { read := { compound := true } }
#guard dec comp "1 h 59 min" == some 7140
#guard dec comp "1 h 30 min 15 s" == some 5415
#guard dec comp "1 h 30.5 min" == some 5430
#guard dec comp "-1 h 30 min" == some (-5400)
#guard dec comp "1 km -200 m" == none
#guard dec comp "-1 km -200 m" == none
#guard dec comp "1.5 h 30 min" == none
#guard dec comp "1 h 90 min" == none
#guard dec comp "1 m 100 cm" == none
-- a unit read as a quotient of symbols is written so, and reads back
#guard (match SI.vocabulary.parseUnit "km/h" with
  | some u => (encode (mk SI.vocabulary {}) (Quantity.make 90 ⟨u, rfl⟩)).toOption == some "90 km/h"
  | none => false)
#guard (match SI.vocabulary.parseUnit "N·m" with
  | some u => (encode (mk SI.vocabulary {}) (Quantity.make 3 ⟨u, rfl⟩)).toOption == some "3 J"
  | none => false)

-- round 5: compound amounts with the no-break spaces of French typography, a trailing newline
def compFr := mk SI.vocabulary { Notation.fr with read := { compound := true } }
#guard dec compFr ("1" ++ String.singleton (Char.ofNat 0xA0) ++ "h 59" ++ String.singleton (Char.ofNat 0xA0) ++ "min") == some 7140
#guard dec compFr ("1" ++ String.singleton (Char.ofNat 0x202F) ++ "h 59" ++ String.singleton (Char.ofNat 0x202F) ++ "min") == some 7140
#guard dec comp "1 h 59 min\n" == some 7140
#guard dec plain "5 €\n" == some 5
-- powers of symbols and their quotients are written so; composite preferred units
#guard (match SI.vocabulary.parseUnit "km/h^2" with
  | some u => (encode (mk SI.vocabulary {}) (Quantity.make 5 ⟨u, rfl⟩)).toOption == some "5 km/h^2"
  | none => false)
#guard (match SI.vocabulary.parseUnit "km^2" with
  | some u => (encode (mk SI.vocabulary {}) (Quantity.make 5 ⟨u, rfl⟩)).toOption == some "5 km^2"
  | none => false)
#guard dec (mk SI.vocabulary {}) "5 km/h^2" == some (5000 / 12960000)
#guard (codec SI.vocabulary { unit := .preferred [("m·s^-1", "km/h")] }) matches .ok _
#guard (match SI.vocabulary.parseUnit "m/s" with
  | some u => (encode (mk SI.vocabulary { unit := .preferred [("m·s^-1", "km/h")] }) (Quantity.make 25 ⟨u, rfl⟩)).toOption == some "90 km/h"
  | none => false)

-- round 6: compiled and plain codecs write composite units alike (the compiled one indexes powers once)
#guard ["km/h", "km/h^2", "km^2", "N·m", "mol/L", "N/mi^2", "h/km", "W·h", "km^3/h^3", "ft/s^2"].all fun t =>
  match SI.vocabulary.parseUnit t with
  | some u => let x := Quantity.make 15 ⟨u, rfl⟩
    (encode siC x).toOption == (siCompiled.encode x).toOption
  | none => false

-- round 7: products of units by spaces and compound amounts in one codec
def both := mk SI.vocabulary { read := { spaceProduct := true, compound := true } }
#guard dec both "5 N m" == some 5
#guard dec both "5 kg m/s^2" == some 5
#guard dec both "1 h 30 min" == some 5400
#guard dec both "5 N m 3" == none

-- round 8: a codec never writes a text longer than it reads
#guard (encode (mk SI.vocabulary {}) (Quantity.make (Decimal.make 1 999) SI.m)) matches .error _
#guard (encode (mk SI.vocabulary {}) (Quantity.make (Decimal.make 1 990) SI.m)) matches .ok _
#guard (encode (mk SI.vocabulary { read := { maximumLength := 12 } }) (Quantity.make (Decimal.make 1234567891 (-3)) SI.m)) matches .error _

#guard (pair (mk SI.vocabulary {}).encoder (mk SI.vocabulary { read := { maximumLength := 12 } }).decoder) matches .error _

#guard (decode comp "1 h -30 min") matches .error _
#guard ((decode comp "1 h -30 min").toOption.isNone && match decode comp "1 h -30 min" with
  | .error e => (e.splitOn "signed part").length > 1 | _ => false)

-- never two symbols of one dimension: 5×10^6 m is written in metres, not `m^2/µm`
#guard (encode siC (Quantity.make 5 ⟨QUnit'.decimal SI.length 6, rfl⟩)).toOption == some "5000000 m"
#guard (encode siC (Quantity.make 5 ⟨QUnit'.decimal SI.length 7, rfl⟩)).toOption == some "50000000 m"
#guard (encode siC (Quantity.make 5 ⟨QUnit'.decimal SI.length (-9), rfl⟩)).toOption == some "5 nm"
#guard (siCompiled.encode (Quantity.make 5 ⟨QUnit'.decimal SI.length 6, rfl⟩)).toOption == some "5000000 m"

-- superscripts that are no exponent refused, never dropped
#guard ["5 s⁻", "5 m²⁻", "5 m⁻⁻", "5 m·s⁻"].all fun t => (decode siC t) matches .error _
#guard (dec siC "5 m²") == some 5
-- after a whole part, a proper fraction only: `10 000/3` grouped by spaces is no mixed number
def frf := mk SI.vocabulary { Notation.fr with fractions := true }
#guard ["10 000/3 m", "2 500/3 m", "1 5/3 m", "1 0/3 m"].all fun t => (decode frf t) matches .error _
#guard (match decode frf "1 1/2 m" with | .ok ⟨_, x⟩ => x.value == 3 / 2 | _ => false)
#guard (match decode frf "10000/3 m" with | .ok ⟨_, x⟩ => x.value == 10000 / 3 | _ => false)
-- never written what the codec refuses to read: exponents past 1000, powers of ten past the maximum
#guard (encode siC (Quantity.make 5 ⟨QUnit'.base ((Kind.parse "m^1001").getD Kind.one), rfl⟩)) matches .error _
def ym := mk (vocabularyOrPanic [("m", [("Ym", 2000)])]) {}
def ymRoundTrip : Bool := match ym.vocabulary.parseUnit "Ym^2" with
  | some u => (match encode ym (Quantity.make 5 ⟨u, rfl⟩) with
    | .ok t => (decode ym t).toOption.isSome
    | .error _ => true)
  | none => false
#guard ymRoundTrip

-- a whole part before a fraction character, with or without a space; nothing after a fraction's denominator
def enf := mk SI.vocabulary { Notation.en with fractions := true }
#guard ["1 ½ m", "1½ m"].all fun t => match decode enf t with | .ok ⟨_, x⟩ => x.value == 3 / 2 | _ => false
#guard ["1/3.5 m", "1/3,5 m", "1/3 000 m", "1/3e2 m", "3 4/5 6/7 m", "1/3¾ m", "1/3½ m", "1 ½½ m"].all fun t =>
  (decode enf t) matches .error _
-- composed units of symbols of one dimension each, else the base unit (never `kV^3/J`, `mm^-2`, `Hz^2/cm`)
#guard [("5 km/L", "5000000 m^-2"), ("5 hPa/kg", "500 m^-1·s^-2"), ("5 kV/µF", "5000000000 A^-3·kg^2·m^4·s^-7"),
  ("5 g/cm^3", "5 kg/L"), ("12 kWh/km", "43200 N"), ("1 h^-1", "1 h^-1"), ("1 ft/s^2", "1 ft/s^2")].all fun (t, w) =>
  match decode siC t with
  | .ok ⟨_, x⟩ => (encode siC x).toOption == some w && (siCompiled.encode x).toOption == some w
  | .error _ => false

-- a preferred unit starting like a number is refused by every codec (`Codec.check_preferredPlain`)
#guard (codec SI.vocabulary { group := some ' ', unit := .preferred [("s^-1", "1/s")] }) matches .error _
#guard (codec SI.vocabulary { unit := .preferred [("s^-1", "s^-1")] }) matches .ok _
-- a pair's decoder reads what its encoder writes (`pair_bounds`)
#guard (pair siC.encoder (mk SI.vocabulary { read := { unitless := false } }).decoder) matches .error _
#guard (pair siC.encoder (mk SI.vocabulary { read := { maximumExponent := 1 } }).decoder) matches .error _
-- a unit's exact factor is bounded before it is computed (`eV⁹⁹⁹·…` refused at once)
#guard (decode (mk (vocabularyOrPanic [("J", [("eV", "0.0000000000000000001602176634")])]) {})
  ("1 " ++ String.join (List.replicate 140 "eV⁹⁹⁹·") ++ "eV")) matches .error _
-- zero compact in its base unit; no amount alone from a codec that reads none
#guard (decode siC "0 m").toOption.bind (fun ⟨_, x⟩ => (encode (mk SI.vocabulary { unit := .compact }) x).toOption) == some "0 m"
#guard (decode siC "5").toOption.map (fun ⟨_, x⟩ => (encode (mk SI.vocabulary { read := { unitless := false } }) x) matches .error _) == some true
-- the micro sign and the Greek mu read alike; parentheses around the amount alone; `5 1/m` with spaces as groups
#guard ["5 μm", "5 µm"].all fun t => match decode siC t with | .ok ⟨_, x⟩ => x.value == 1 / 200000 | _ => false
#guard ["(5) m", "(5 m)"].all fun t =>
  match decode (mk SI.vocabulary { negative := .parentheses }) t with | .ok ⟨_, x⟩ => x.value == -5 | _ => false
#guard (decode (mk SI.vocabulary Notation.fr) "5 1/m") matches .error _
#guard (decode (mk SI.vocabulary { Notation.fr with read := Reading.strict }) "5 1/m") matches .error _

-- a unit attached before the amount and ending in a letter is a power, not a unit before (`cm3`)
#guard ["cm3", "ms2", "m2", "kg5", "-m5"].all fun t => (decode siC t) matches .error _
#guard (decode siC "m 2") matches .ok _
-- a grouped integer starts with 1 to 9 (`0,500 m` is no 500 m)
#guard ["0,500 m", "00,500 m", "01,234 m"].all fun t => (decode (mk SI.vocabulary Notation.en) t) matches .error _
#guard (decode (mk SI.vocabulary Notation.de) "0.500 m") matches .error _
#guard (decode (mk SI.vocabulary Notation.en) "1,234 m") matches .ok _

-- a symbol or base name holding an invisible character (soft hyphen, direction mark, override,
-- control, variation selector, word joiner) would look like another one: refused
#guard ["m\u00ad", "m\u200e", "m\u202e", "m\u0007", "m\ufe0f", "\u2060m"].all fun sym =>
  (vocabulary [("L", [(sym, Factor.ten 0)])] matches .error _) && (vocabulary [(sym, [("x", Factor.ten 0)])] matches .error _)
#guard (vocabulary [("L", [("é", Factor.ten 0), ("Å", Factor.ten 1)])] matches .ok _)
-- a text past the codec's length is refused from the value's size, before its digits are worked out
def metres (e : Int) : Quantity ((Kind.parse "m").getD Kind.one) :=
  Quantity.make (Decimal.make 1 e) ⟨QUnit'.decimal ((Kind.parse "m").getD Kind.one) 0, rfl⟩
#guard (encode siC (metres 1000000)) matches .error _
#guard (encode siC (metres (-1000000))) matches .error _
#guard (encode (mk SI.vocabulary { precision := some { scale := 2, mode := .halfEven } }) (metres (-1000000))) matches .ok "0.00 m"
#guard (encode siC (metres 900)) matches .ok _

-- a compact unit is the compact unit of the amount written, rounded (999.6 m to no decimals is 1 km)
def compactWhole := mk SI.vocabulary { unit := .compact, precision := some { scale := 0, mode := .halfEven } }
def rewrite (t : String) : Option String := (decode siC t >>= fun ⟨_, x⟩ => encode compactWhole x).toOption
#guard rewrite "999.6 m" == some "1 km"
#guard rewrite "999.4 m" == some "999 m"
#guard rewrite "0.4 nm" == some "0 m"
#guard ["999.6 m", "0.4 nm", "999.5 km", "1.5 mm", "-999.7 mm"].all fun t =>
  match decode siC t >>= fun ⟨_, x⟩ => encode compactWhole x with
  | .ok w => (decode compactWhole w >>= fun ⟨_, y⟩ => encode compactWhole y).toOption == some w
  | .error _ => false

-- base names with invisible characters or Unicode spaces are no names; huge units refused at once
#guard ["m\u200b", "m\u00ad", "\u202ea", "a\u0000b", "a\u00a0b", "a\u2009b", "a\u2062b", "a\ufeffb"].all
  fun n => (Kind.base? n).isNone
#guard (Kind.base? "m").isSome && (Kind.base? "é").isSome
def squared : Nat → Quantity ((Kind.parse "m").getD Kind.one) → Σ k, Quantity k
  | 0, x => ⟨_, x⟩
  | n + 1, x => match squared n x with | ⟨_, y⟩ => ⟨_, y.mul y⟩
#guard match squared 16 (Quantity.make (Decimal.make 2 0) ⟨QUnit'.decimal ((Kind.parse "m").getD Kind.one) 3, rfl⟩) with
  | ⟨_, y⟩ => (encode siC y) matches .error _

-- a merge writes alike in either order, or is refused
def euroA := match vocabulary [("EUR", [("€", Factor.ten 0)])] with | .ok v => v | .error e => panic! e
def euroB := match vocabulary [("EUR", [("EUR$", Factor.ten 0)])] with | .ok v => v | .error e => panic! e
#guard (euroA.merge euroB) matches .error _
#guard (euroB.merge euroA) matches .error _
#guard (euroA.merge euroA) matches .ok _

-- a vocabulary's factors are bounded as every unit's: refused before a power of ten past them is computed
#guard (vocabulary [("m", [("a", Factor.ten 1000000000000)])]) matches .error _
#guard (vocabulary [("m", [("a", Factor.ten 1000000)])]) matches .error _
#guard (vocabulary [("m", [("a", Factor.times ("1" ++ String.ofList (List.replicate 30000 '0')))])]) matches .error _
#guard (vocabulary [("m", [("a", Factor.ten 30), ("b", Factor.times "0.3048")])]) matches .ok _

end Quantity.CodecTests
