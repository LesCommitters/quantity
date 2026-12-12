import Quantity.Generate
import Quantity.SI
/-! Tests of values generated for a range: within their bounds exactly, in the unit asked, written by the codec. -/

namespace Quantity.GenerateTests
open Quantity

def mk (v : Vocabulary) (n : Notation) : Codec := match codec v n with | .ok c => c | .error e => panic! e
def km : QUnit' := (SI.vocabulary.unit? "km").getD (QUnit'.base SI.length)

-- unbounded: forty values, of the dimension asked
#guard (generate { dimension := SI.length }).length == 40
-- between bounds, inclusive or not: every value within, exactly (1/3 m to 10/3 m has no finite decimal in metres)
#guard (generate { dimension := SI.length, minimum := some (1/3), maximum := some (10/3) }).all
  fun x => 1/3 ≤ x.value && x.value ≤ 10/3
#guard (generate { dimension := SI.length, minimum := some 1, maximum := some 100, exclusiveMinimum := true }).all
  fun x => 1 < x.value && x.value ≤ 100
#guard (generate { dimension := SI.length, maximum := some (-2), exclusiveMaximum := true }).all fun x => x.value < -2
-- a range with nothing in it generates nothing
#guard (generate { dimension := SI.length, minimum := some 1, maximum := some 1, exclusiveMaximum := true }).isEmpty
-- in the unit asked
#guard (generate { dimension := SI.length, minimum := some (3/2), unit := some km }).all fun x => x.unit == km
-- written by the codec named: a codec rounding to cents writes each value as itself
#guard (generate { dimension := SI.length, codec := some (mk SI.vocabulary { precision := some { scale := some 2, mode := .halfEven } }) }).all
  fun x => (encode (mk SI.vocabulary { precision := some { scale := some 2, mode := .halfEven } }) x).isOk
-- one seed, one list
#guard (generate { dimension := SI.time } 3).map (·.value) == (generate { dimension := SI.time } 3).map (·.value)

end Quantity.GenerateTests
