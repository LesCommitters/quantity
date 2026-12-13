module

public import Quantity.Codec

@[expose] public section
/-!
# Values generated for a range

For property tests (quantity-spec D75): quantities of a dimension, each within its bounds exactly (inclusive or
exclusive), in a unit when one is asked, and written by a codec when one is named: its text reads back and is
written as itself. Generation is seeded and pure: one seed, one list.
-/

namespace Quantity

/-- **A range of values to generate**: a dimension; bounds in its base unit, each inclusive unless stated; a unit
the values are held in; a codec that must write them. -/
structure Within where
  dimension : Dimension
  minimum : Option Rat := none
  maximum : Option Rat := none
  exclusiveMinimum : Bool := false
  exclusiveMaximum : Bool := false
  unit : Option QUnit' := none
  codec : Option Codec := none

namespace Within

/-- A step of a 64-bit linear congruential generator. -/
def step (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A number below `n`, and the next state. -/
def below (s : UInt64) (n : Nat) : Nat × UInt64 :=
  let s := step s
  (if n == 0 then 0 else (s >>> 17).toNat % n, s)

/-- Whether a value lies within the range's bounds. -/
def holds (r : Within) (v : Rat) : Bool :=
  (match r.minimum with | some a => if r.exclusiveMinimum then a < v else a ≤ v | none => true) &&
  (match r.maximum with | some b => if r.exclusiveMaximum then v < b else v ≤ b | none => true)

/-- Whether a codec writes a quantity: its text reads back, and is written as itself. -/
def writtenBy (c : Codec) (x : Quantity k κ) : Bool :=
  match encode c x with
  | .ok t => match decode c t with
    | .ok ⟨_, _, y⟩ => (encode c y).toOption == some t
    | .error _ => false
  | .error _ => false

/-- An amount of the range in a unit of factor `f`, with `k` decimals: a whole number of steps `10^-k` within the
bounds, else none. -/
def amountIn (r : Within) (f : Rat) (k : Nat) (s : UInt64) : Option Int × UInt64 :=
  let scale : Rat := (10 ^ k : Nat)
  let lo : Option Int := r.minimum.map fun a => (a / f * scale).ceil
  let hi : Option Int := r.maximum.map fun b => (b / f * scale).floor
  match lo, hi with
  | some a, some b =>
    if b < a then (none, s) else
    let (i, s) := below s ((b - a).toNat + 1)
    (some (a + i), s)
  | some a, none => let (i, s) := below s 1000000; (some (a + i), s)
  | none, some b => let (i, s) := below s 1000000; (some (b - i), s)
  | none, none =>
    let (m, s) := below s 2000001
    (some ((m : Int) - 1000000), s)

/-- One value of the range, or none after a few tries. -/
def sample (r : Within) (s : UInt64) : Option (Quantity r.dimension) × UInt64 := Id.run do
  let u : QUnit r.dimension := match r.unit with
    | some w => if h : w.dimension = r.dimension then ⟨w, h⟩ else ⟨QUnit'.base r.dimension, rfl⟩
    | none => ⟨QUnit'.base r.dimension, rfl⟩
  let bounded := r.minimum.isSome || r.maximum.isSome
  let mut s := s
  for _ in [0:64] do
    let (k, s1) := below s 7
    -- unbounded: shifted by a power of ten too, from 10^-6 to 10^6
    let (e, s2) := if bounded then (6, s1) else below s1 13
    s := s2
    -- bounds with no whole step between them at k decimals: more decimals, up to 24
    let mut found : Option Int := none
    let mut places := k
    while found.isNone && places ≤ 24 do
      let (a, s3) := r.amountIn u.1.factor places s
      s := s3
      if let some a := a then
        if r.holds ((a : Rat) / ((10 ^ places : Nat) : Rat) * u.1.factor) then found := some a
      if found.isNone then places := places + 1
    let some a := found | continue
    let x := Quantity.make (Decimal.make a ((e : Int) - 6 - places)) u
    if !r.holds x.value then continue
    match r.codec with
    | some c => if writtenBy c x then return (some x, s)
    | none => return (some x, s)
  return (none, s)

end Within

/-- **Values generated for a range**: up to `count` quantities from a seed, each within the bounds, in the unit and
written by the codec it names. -/
def generate (r : Within) (seed : Nat := 7) (count : Nat := 40) : List (Quantity r.dimension) := Id.run do
  let mut s : UInt64 := seed.toUInt64
  let mut out : Array (Quantity r.dimension) := #[]
  for _ in [0:count] do
    let (x, s') := r.sample s
    s := s'
    if let some x := x then out := out.push x
  return out.toList

end Quantity
