module

public import Quantity.Vocabulary
public import Std.Time
import all Std.Time.Duration
import all Std.Time.Time.Unit.Nanosecond
import all Std.Time.Internal.UnitVal
import all Std.Time.Internal.Bounded

@[expose] public section
/-!
# The International System of Units

The seven base dimensions named by their units (`m`, `kg`, `s`, `A`, `K`, `mol`, `cd`), the prefixed units people use,
the coherent derived units with special names (`Hz`, `N`, `Pa`, `J`, `W`, `C`, `V`, `F`, `Ω`, `S`, `Wb`, `T`, `H`,
`lm`, `lx`, `Bq`, `Gy`, `Sv`, `kat`), `L` (also `l`), `ha` and exact non-SI units (`in`, `ft`, `yd`, `mi`, `nmi`, `au`,
`lb`, `oz`, `min`, `h`, `d`, `bar`, `Gal`), as quantity-spec's SI vocabulary states them (the spec runner checks they are
the same); the temperature scales; and exact conversions to and from `Std.Time.Duration`.

Dimensions do not tell kinds of quantity apart, as the SI itself notes: `Bq` is `Hz`, `Sv` is `Gy`, a torque in `N·m`
is an energy in `J`; when two symbols name one unit, the first declared is written. The radian and the steradian are
the number `1` in the SI, so they are not symbols here (a vocabulary naming `1` `rad` would write every plain number
in radians): declare angles as a base dimension of your own where they must be kept apart.
-/

namespace Quantity.SI

/-- **The SI vocabulary.** -/
def vocabulary : Vocabulary := vocabularyOrPanic [
  ("m", [("km", 3), ("dm", -1), ("cm", -2), ("mm", -3), ("µm", -6), ("nm", -9), ("in", "0.0254"), ("ft", "0.3048"),
    ("yd", "0.9144"), ("mi", "1609.344"), ("nmi", "1852"), ("au", "149597870700")]),
  ("kg", [("g", -3), ("mg", -6), ("µg", -9), ("t", 3), ("lb", "0.45359237"), ("oz", "0.028349523125")]),
  ("s", [("ms", -3), ("µs", -6), ("ns", -9), ("min", "60"), ("h", "3600"), ("d", "86400")]),
  ("A", [("mA", -3), ("kA", 3)]),
  ("K", [("mK", -3)]),
  ("mol", [("mmol", -3), ("µmol", -6)]),
  ("cd", [("lm", 0)]),
  ("1", [("%", -2), ("‰", -3), ("ppm", -6)]),
  ("m^2", [("ha", 4)]),
  ("m^3", [("L", -3), ("l", -3), ("mL", -6)]),
  ("s^-1", [("Hz", 0), ("kHz", 3), ("MHz", 6), ("GHz", 9), ("Bq", 0)]),
  ("cd·m^-2", [("lx", 0)]),
  ("m^2·s^-2", [("Gy", 0), ("Sv", 0)]),
  ("mol·s^-1", [("kat", 0)]),
  ("A^-1·kg·s^-2", [("T", 0)]),
  ("A^-1·kg·m^2·s^-2", [("Wb", 0)]),
  ("A^-2·kg·m^2·s^-2", [("H", 0)]),
  ("A^2·kg^-1·m^-2·s^4", [("F", 0), ("µF", -6), ("nF", -9), ("pF", -12)]),
  ("A^2·kg^-1·m^-2·s^3", [("S", 0)]),
  ("kg·m·s^-2", [("N", 0), ("kN", 3)]),
  ("kg·m^-1·s^-2", [("Pa", 0), ("hPa", 2), ("kPa", 3), ("MPa", 6), ("bar", 5)]),
  ("kg·m^2·s^-2", [("J", 0), ("kJ", 3), ("MJ", 6), ("Wh", "3600"), ("kWh", "3600000")]),
  ("kg·m^2·s^-3", [("W", 0), ("kW", 3), ("MW", 6)]),
  ("A·s", [("C", 0)]),
  ("A^-1·kg·m^2·s^-3", [("V", 0), ("mV", -3), ("kV", 3)]),
  ("A^-2·kg·m^2·s^-3", [("Ω", 0), ("kΩ", 3)]),
  ("m·s^-2", [("Gal", -2)])]

/-! ## Base units, typed -/

def length : Dimension := Dimension.base "m"
def mass : Dimension := Dimension.base "kg"
def time : Dimension := Dimension.base "s"
def temperature : Dimension := Dimension.base "K"

def m : QUnit length := ⟨QUnit'.base length, rfl⟩
def s : QUnit time := ⟨QUnit'.base time, rfl⟩
def K : QUnit temperature := ⟨QUnit'.base temperature, rfl⟩

/-! ## Temperatures -/

/-- **The Kelvin scale**: thermodynamic temperature, an affine line with no lowest point: a value below `0 K` is a
value (negative absolute temperatures exist in physics). A domain that has a lowest point builds its scale with one
(`Scale.lowest`). -/
def kelvin : Scale temperature := ⟨K, Quantity.make 0 K, "K", none⟩
/-- **The Celsius scale**: kelvins from `273.15 K`. -/
def celsius : Scale temperature := ⟨K, Quantity.make (Decimal.make 27315 (-2)) K, "°C", none⟩
/-- The degree Fahrenheit: `5/9 K`. -/
def degreeFahrenheit : QUnit temperature := ⟨⟨temperature, 5 / 9, by grind⟩, rfl⟩
/-- **The Fahrenheit scale**: degrees of `5/9 K` from `459.67` of them above `0 K`. -/
def fahrenheit : Scale temperature :=
  ⟨degreeFahrenheit, Quantity.make (Decimal.make 45967 (-2)) degreeFahrenheit, "°F", none⟩

/-! ## Durations -/

def nanosecond : QUnit time := ⟨QUnit'.decimal time (-9), rfl⟩

/-- **A duration as a quantity of seconds**, exactly. -/
def fromDuration (d : Std.Time.Duration) : Quantity time :=
  Quantity.make (Decimal.ofInt d.toNanoseconds.val) nanosecond

/-- The most nanoseconds a duration holds either way (quantity-spec D75): `2^63 - 1`, the range of a signed 64-bit
count every host's time type holds. -/
def maxNanoseconds : Nat := 9223372036854775807

/-- **A quantity of time as a duration**, exactly: `outOfRange` when it is not a whole number of nanoseconds, or more
than `maxNanoseconds` of them either way. -/
def toDuration (q : Quantity time) : Outcome Std.Time.Duration :=
  let n := q.value * (10 : Rat) ^ (9 : Nat)
  if n.den = 1 ∧ n.num.natAbs ≤ maxNanoseconds then
    .ok (Std.Time.Duration.ofNanoseconds (Std.Time.Nanosecond.Offset.ofInt n.num))
  else .error .outOfRange

theorem fromDuration_value (d : Std.Time.Duration) :
    (fromDuration d).value = (d.toNanoseconds.val : Rat) / (10 : Rat) ^ (9 : Nat) := by
  simp only [fromDuration, Quantity.value_make, Decimal.val_ofInt, nanosecond, QUnit'.decimal]
  rw [show (-9 : Int) = -((9 : Nat) : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast]
  have := ten_pow_ne 9; grind

/-- A whole number of nanoseconds round-trips through `Std.Time.Duration`. -/
theorem nanos_roundTrip (n : Int) :
    (Std.Time.Duration.ofNanoseconds (Std.Time.Nanosecond.Offset.ofInt n)).toNanoseconds.val = n := by
  simp [Std.Time.Duration.ofNanoseconds, Std.Time.Duration.toNanoseconds, Std.Time.Internal.Bounded.LE.byMod,
    Std.Time.Nanosecond.Offset.ofInt, Std.Time.Internal.UnitVal.mul, Std.Time.Internal.UnitVal.cast]
  show (Int.tdiv n 1000000000) * 1000000000 + n.tmod 1000000000 = n
  have := Int.tmod_add_tdiv_mul n 1000000000
  grind

/-- **A duration read back is itself** (on nanoseconds): `toDuration` inverts `fromDuration` within the range. -/
theorem toDuration_fromDuration (d : Std.Time.Duration) (h : d.toNanoseconds.val.natAbs ≤ maxNanoseconds) :
    (toDuration (fromDuration d)).map (·.toNanoseconds.val) = .ok d.toNanoseconds.val := by
  unfold toDuration
  have e : (fromDuration d).value * (10 : Rat) ^ (9 : Nat) = (d.toNanoseconds.val : Rat) := by
    rw [fromDuration_value]; have := ten_pow_ne 9; grind
  simp only [e, Rat.den_intCast, Rat.num_intCast, h, and_self, ↓reduceIte, Except.map, nanos_roundTrip]

/-- **A quantity converted to a duration keeps its value.** -/
theorem toDuration_value {q : Quantity time} {d} (h : toDuration q = .ok d) : (fromDuration d).value = q.value := by
  unfold toDuration at h; dsimp only at h; split at h
  · rename_i hd
    obtain ⟨hd, _⟩ := hd
    simp only [Except.ok.injEq] at h; subst h
    rw [fromDuration_value, nanos_roundTrip]
    have hn := Quantity.rat_num_of_den_one hd
    have := ten_pow_ne 9; rw [hn]; grind
  · simp at h

end Quantity.SI
