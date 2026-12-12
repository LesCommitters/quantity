import Quantity.SI
/-! Tests of durations: exact both ways, a part of a nanosecond or a count past 64 bits refused. -/

namespace Quantity.DurationTests
open Quantity Quantity.SI

def secs (m e : Int) : Quantity SI.time := Quantity.make (Decimal.make m e) SI.s
def back (x : Quantity SI.time) : Option Rat := (toDuration x).toOption.map (fromDuration · |>.value)

-- a duration and back, exactly: 1.5 s, -2.5 s, 1 ns, 0, the largest count either way
#guard [secs 15 (-1), secs (-25) (-1), secs 1 (-9), secs 0 0, secs 9223372036854775807 (-9),
  secs (-9223372036854775807) (-9)].all fun x => back x == some x.value
-- a minute is sixty seconds
#guard back (Quantity.make 1 ((SI.vocabulary.unitOf? "min" SI.time).getD SI.s)) == some 60
-- past the range, or a part of a nanosecond: out of range
#guard [secs 9223372036854775808 (-9), secs (-9223372036854775808) (-9), secs 5 (-10)].all fun x =>
  (toDuration x) matches .error .outOfRange

end Quantity.DurationTests
