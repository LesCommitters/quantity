import Quantity.Level
/-! Tests of logarithmic levels: dBm, dB SPL, octaves, pH. -/

namespace Quantity.LevelTests
open Quantity

def kindOf (t : String) : Kind := (Kind.parse t).getD Kind.one
def power := kindOf "kg·m^2·s^-3"
def pressure := kindOf "kg·m^-1·s^-2"
def frequency := kindOf "s^-1"
def concentration := kindOf "m^-3·mol"
def W : QUnit power := ⟨QUnit'.decimal power 0, rfl⟩
def mW : QUnit power := ⟨QUnit'.decimal power (-3), rfl⟩
def Pa : QUnit pressure := ⟨QUnit'.decimal pressure 0, rfl⟩
def uPa : QUnit pressure := ⟨QUnit'.decimal pressure (-6), rfl⟩
def Hz : QUnit frequency := ⟨QUnit'.decimal frequency 0, rfl⟩
def molPerL : QUnit concentration := ⟨QUnit'.decimal concentration 3, rfl⟩
def q (m : Int) (e : Int) (u : QUnit k) : Quantity k := Quantity.make (Decimal.make m e) u

def dBm : Option (LogScale power) := LogScale.make? (q 1 0 mW) 10 10 1 false "dBm"
def dBSPL : Option (LogScale pressure) := LogScale.make? (q 20 0 uPa) 10 10 2 false "dB SPL"
def octave : Option (LogScale frequency) := LogScale.make? (q 440 0 Hz) 2 1 1 false "oct"
def pH : Option (LogScale concentration) := LogScale.make? (q 1 0 molPerL) 10 1 1 true "pH"

def show' : Option (Outcome Level) → String
  | some (.ok .nothing) => "nothing"
  | some (.ok (.finite d)) => toString d
  | some (.error u) => toString u
  | none => "no scale"
def on (o : Option (LogScale k)) (f : LogScale k → α) : Option α := o.map f

-- exact levels: whole powers of the base
#guard show' (on dBm (·.level (q 1 0 W))) == "30"
#guard show' (on dBm (·.level (q 1 (-4) W))) == "-10"
#guard show' (on dBSPL (·.level (q 2 0 Pa))) == "100"
#guard show' (on octave (·.level (q 880 0 Hz))) == "1"
#guard show' (on octave (·.level (q 110 0 Hz))) == "-2"
#guard show' (on pH (·.level (q 1 (-7) molPerL))) == "7"
-- silence, negative powers, irrational levels
#guard show' (on dBm (·.level (q 0 0 W))) == "nothing"
#guard show' (on dBm (·.level (q (-1) 0 W))) == "out-of-domain"
#guard show' (on dBm (·.level (q 2 0 mW))) == "non-terminating"
#guard show' (on octave (·.level (q 660 0 Hz))) == "non-terminating"
-- rounded, certified: 2 mW is 3.0103 dBm, 660 Hz 0.585 octave above 440 Hz, pH of 2·10^-7 is 6.699
#guard show' (on dBm (·.levelNearest (q 2 0 mW) 2)) == "3.01"
#guard show' (on dBm (·.levelFloor (q 2 0 mW) 3)) == "3.01"
#guard show' (on octave (·.levelNearest (q 660 0 Hz) 3)) == "0.585"
#guard show' (on octave (·.levelFloor (q 660 0 Hz) 2)) == "0.58"
#guard show' (on pH (·.levelNearest (q 2 (-7) molPerL) 2)) == "6.7"
-- rounding down follows the scale: pH 6.699 rounds down to 6.69, a pH of 10^-7 exactly stays 7
#guard show' (on pH (·.levelFloor (q 2 (-7) molPerL) 2)) == "6.69"
#guard show' (on pH (·.levelFloor (q 1 (-7) molPerL) 2)) == "7"
#guard show' (on pH (·.levelNearest (q 25 (-8) molPerL) 1)) == "6.6"
-- the work budget: 6 decimals of a dBm level are refused at once, not computed for hours
#guard (on dBm (·.levelNearest (q 3 0 mW) 6) |>.map (· matches .error .outOfRange)) == some true
#guard (on dBm (·.levelFloor (q 3 0 mW) 3) |>.map (· matches .ok _)) == some true
#guard show' (on dBm (·.levelNearest (q 1 0 W) 2)) == "30"
#guard show' (on dBm (·.levelNearest (q 5 (-1) mW) 1)) == "-3"
-- two equal incoherent sources: +3.01 dB, rounded once
#guard show' (on dBm (·.sumPowers [q 1 0 mW, q 1 0 mW] 2)) == "3.01"
#guard show' (on dBm (·.sumPowers [q 1 0 mW, q 1 0 mW, q 8 0 mW] 1)) == "10"
-- on an amplitude scale the powers (pressures squared) add: two equal sources are +3.01 dB there too
#guard show' (on dBSPL (·.sumPowers [q 1 0 Pa, q 1 0 Pa] 2)) == "96.99"
#guard show' (on dBSPL (·.levelNearest (q 1 0 Pa) 2)) == "93.98"
#guard show' (on dBm (·.sumPowers [] 2)) == "nothing"
-- only the mantissa is raised: powers of ten have levels at any precision, tiny powers too
#guard show' (on dBm (·.levelNearest (q 1 6 W) 3)) == "90"
#guard show' (on dBm (·.levelNearest (q 1 (-16) W) 3)) == "-130"
#guard show' (on dBm (·.levelNearest (q 4 (-21) W) 2)) == "-173.98"
-- back to quantities
#guard (on dBm (·.toQuantity (.finite 30) |>.toOption)).join.map (·.value) == some 1
#guard (on dBm (·.toQuantity (.finite (-20)) |>.toOption)).join.map (·.value) == some (1 / 100000)
#guard (on dBm (·.toQuantity (.finite 33) |>.toOption)).join.isNone
#guard (on octave (·.toQuantity (.finite (-3)) |>.toOption)).join.map (·.value) == some 55
-- gains: a level moved by a gain, the gain between two levels
#guard (Level.finite 30).add (Decimal.make (-35) (-1)) == .finite (Decimal.make 265 (-1))
#guard ((Level.finite 30).gainTo (.finite 50)).toOption == some 20
#guard (Level.nothing.gainTo (.finite 50)) matches .error .outOfDomain
#guard (on dBm (·.gain 100 |>.toOption)) == some (some 20)
#guard (on dBm (·.gain 3 matches .error .nonTerminating)) == some true
#guard (on dBm (·.gain 0 matches .error .outOfDomain)) == some true
-- scales must be checked
#guard (LogScale.make? (q 0 0 mW) 10 10 1 false "x").isNone
#guard (LogScale.make? (q 1 0 mW) 1 10 1 false "x").isNone

-- a power of the base is exact at any precision (its mantissa is one, no power computed); 4 decimals of 3 mW and
-- of a sum within the budget
#guard (on dBm (·.levelFloor (q 1 6 W) 6) |>.map fun r => r matches .ok (.finite _)) == some true
#guard (on dBm (·.levelFloor (q 1 6 W) 6) |>.map fun r => (match r with | .ok (.finite d) => d.val == 90 | _ => false)) == some true
#guard (on dBm (·.levelFloor (q 1 0 mW) 9) |>.map fun r => (match r with | .ok (.finite d) => d.val == 0 | _ => false)) == some true
#guard (on dBm (·.levelNearest (q 3 0 mW) 4) |>.map (· matches .ok _)) == some true
#guard (on dBm (·.sumPowers [q 1 0 mW, q 1 0 mW] 4) |>.map (· matches .ok _)) == some true

-- decimals and scale exponents written in few characters are refused, not raised (they panicked)
#guard (on dBm (·.levelFloor (q 3 0 mW) 1000000000000) |>.map (· matches .error .outOfRange)) == some true
#guard (on dBm (·.levelNearest (q 3 0 mW) 1000000000000) |>.map (· matches .error .outOfRange)) == some true
#guard (on dBm (·.sumPowers [q 3 0 mW] 1000000000000) |>.map (· matches .error .outOfRange)) == some true
#guard ((LogScale.make? (q 1 0 mW) 10 10 1000000000000 false "dB").map (·.sumPowers [q 3 0 mW] 0)
  |>.map (· matches .error .outOfRange)) == some true

end Quantity.LevelTests
