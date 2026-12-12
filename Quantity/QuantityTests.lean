import Quantity.Quantity
/-! Tests of quantities: exact arithmetic across units, conversions, partial operations and their reasons. -/

namespace Quantity.QuantityTests
open Quantity Quantity

def mK : Dimension := Dimension.base "m"
def sK : Dimension := Dimension.base "s"
def m : QUnit mK := ⟨QUnit'.base mK, rfl⟩
def km : QUnit mK := ⟨QUnit'.decimal mK 3, rfl⟩
def ft : QUnit mK := ⟨⟨mK, 3048 / 10000, by grind⟩, rfl⟩
def s : QUnit sK := ⟨QUnit'.base sK, rfl⟩
def minute : QUnit sK := ⟨⟨sK, 60, by decide⟩, rfl⟩
def hour : QUnit sK := ⟨⟨sK, 3600, by decide⟩, rfl⟩
def q (n : Int) (e : Int) (u : QUnit k) : Quantity k := make (Decimal.make n e) u
def show' (x : Quantity k) : String := s!"{x.amount} {x.unit}"
def showO (x : Outcome (Quantity k)) : String := match x with | .ok v => show' v | .error e => toString e

-- 90 km/h is exactly 25 m/s; one minute in hours has no finite decimal
def kmh : QUnit (mK.div sK) := ⟨km.1.div hour.1, by simp [km, hour, QUnit'.div, QUnit'.mul, QUnit'.inv, QUnit'.decimal, Dimension.div]⟩
def ms : QUnit (mK.div sK) := ⟨m.1.div s.1, by simp [m, s, QUnit'.div, QUnit'.mul, QUnit'.inv, QUnit'.base, Dimension.div]⟩
#guard showO ((q 90 0 kmh).convert ms) == "25 m·s^-1"
#guard showO ((q 1 0 minute).convert hour) == "non-terminating"
#guard ((q 1 0 minute).convertRounded hour 4 .halfEven).toOption.map show' == some "0.0167 s×3600"
-- scales, powers and levels past their bounds are refused, not computed (they panicked)
#guard ((q 1 0 minute).convertRounded hour 100000000000 .floor) matches .error .outOfRange
#guard showO ((q 2 0 m).pow 100000000000) == "out-of-range"
#guard showO ((q 2 0 m).pow (-100000000000)) == "out-of-range"
#guard showO ((q 2 0 m).pow 1000) != "out-of-range"
#guard (Quantity.ratioRounded (q 1 0 m) (q 3 0 m) 100000000000 .floor) matches .error .outOfRange
-- mixed units stay exact: 1 ft + 1 m is in the unit dividing both (0.0016 m), value 1.3048 m
#guard ((q 1 0 ft) + (q 1 0 m)).value == 13048 / 10000
-- the first unit when the second converts into it exactly (TypeScript: `sum(1 km, 5 m)` is `1.005 km`)
#guard show' ((q 1 0 km) + (q 5 0 m)) == "1.005 m×10^3"
#guard show' ((q 5 0 m) + (q 1 0 km)) == "1005 m"
-- equality by value across units
#guard (q 1 0 km) == (q 1000 0 m)
#guard !((q 1 0 km) == (q 999 0 m))
-- quotients: exact whatever the amounts, the part with no finite decimal in the unit's factor; none for a zero divisor
def valueO (x : Outcome (Quantity k)) : Option Rat := x.toOption.map (·.value)
#guard valueO (divide (q 1 0 m) (q 3 0 s)) == some (1 / 3)
#guard showO (divide (q 1 0 m) (q 0 0 s)) == "division-by-zero"
#guard showO (divide (q 3 0 m) (q 4 0 s)) == "0.75 m·s^-1"
-- a quotient with a finite decimal keeps the quotient of the units: 0.25 km/h
#guard showO (divide (q 1 0 km) (q 4 0 hour)) == showO (.ok (q 25 (-2) kmh))
-- equal values, same outcome: 1 km ÷ 4 h and 1000 m ÷ 14400 s, 2 h⁻¹ and 7200 s⁻¹
#guard valueO (divide (q 1000 0 m) (q 14400 0 s)) == valueO (divide (q 1 0 km) (q 4 0 hour))
#guard valueO ((q 7200 0 s).pow (-1)) == valueO ((q 2 0 hour).pow (-1))
-- 1 km ÷ 3 min has no finite decimal in km/min, and is exactly 20 km/h
#guard ((divide (q 1 0 km) (q 3 0 minute)).toOption.bind (·.convert kmh |>.toOption)).map show' == some (show' (q 20 0 kmh))
-- powers: 2⁻¹ is 0.5; 0⁻¹ has no value; 3⁻¹ exactly a third
#guard showO ((q 2 0 m).pow (-1)) == "0.5 m^-1"
#guard showO ((q 0 0 m).pow (-1)) == "division-by-zero"
#guard valueO ((q 3 0 m).pow (-1)) == some (1 / 3)
#guard valueO ((q 3 0 m).pow (-2)) == some (1 / 9)
#guard showO ((q 3 0 m).pow 2) == "9 m^2"
-- a rounded quotient is rounded in a unit given: 1 km ÷ 3 m and 1000 m ÷ 3 m alike
def one' : QUnit (mK.div mK) := ⟨m.1.div m.1, by simp [m, QUnit'.div, QUnit'.mul, QUnit'.inv, QUnit'.base, Dimension.div]⟩
#guard valueO (divideRounded (q 1 0 km) (q 3 0 m) one' 2 .halfEven) == some (33333 / 100)
#guard valueO (divideRounded (q 1000 0 m) (q 3 0 m) one' 2 .halfEven) == some (33333 / 100)
-- a power's bound is on the value: 1 m, and 10^-30000 in a unit of 10^30000 m, have the same powers
def bigM : QUnit mK := ⟨⟨mK, (10 : Rat) ^ (30000 : Nat), Rat.pow_pos (by decide)⟩, rfl⟩
#guard valueO ((q 1 (-30000) bigM).pow 100) == some 1
#guard valueO ((q 1 (-30000) bigM).pow (-100)) == some 1
#guard valueO ((q 2 0 m).pow 100) == valueO ((q 2 (-30000) bigM).pow 100)
-- floats read as their shortest decimal
#guard (decimalOfFloat 0.1).toOption.map toString == some "0.1"
#guard (decimalOfFloat (0.0 / 0.0)).toOption.isNone
#guard ((q 3 0 m).timesFloat 0.1).toOption.map show' == some "0.3 m"
-- ratios
#guard (ratio (q 1 0 km) (q 250 0 m)).toOption.map toString == some "4"
#guard ((q 1 0 km).abs).value == 1000 && ((q (-2) 0 m).abs).value == 2

-- zero is zero at every exponent: no power of ten is computed for it (R0005: a panic at 2^51)
#guard (q 0 (2 ^ 51) m + q 1 0 m).value == 1
#guard (q 0 (-(2 ^ 51)) m).value == 0

end Quantity.QuantityTests
