import Quantity.Share
import Quantity.QuantityTests
/-! Tests of rounding, division with remainder, decomposition, allocation, partition, proration and totals. -/

namespace Quantity.ShareTests
open Quantity Quantity QuantityTests

def eurK : Dimension := Dimension.base "EUR"
def eur : QUnit eurK := ⟨QUnit'.base eurK, rfl⟩
def e (n : Int) (x : Int) : Quantity eurK := q n x eur
def cent : Quantity eurK := e 1 (-2)
def amounts (r : Outcome (List (Quantity k))) : String :=
  match r with | .ok ps => toString (ps.map fun p => p.value.num * 100 / (p.value.den : Int)) | .error u => toString u

-- rounding to a quantum: half-even on a tie, and the reasons
#guard ((e 12345 (-3)).round cent .halfEven).toOption.map (·.value) == some (1234 / 100)
#guard ((e 12355 (-3)).round cent .halfEven).toOption.map (·.value) == some (1236 / 100)
#guard ((e 1 0).round (e 0 0) .floor).toOption.isNone
#guard ((e (-15) (-1)).floor (e 1 0)).toOption.map (·.value) == some (-2)
#guard ((e (-15) (-1)).truncate (e 1 0)).toOption.map (·.value) == some (-1)
-- division with remainder floors by default: -7 = -3·3 + 2; truncated, -7 = -2·3 + -1; Euclidean, 7 = -2·(-3) + 1
#guard (divideAndRemainder (e (-7) 0) (e 3 0)).toOption.map (fun (q, r) => (q, r.value)) == some (-3, 2)
#guard (divideAndRemainder (e (-7) 0) (e 3 0) .truncated).toOption.map (fun (q, r) => (q, r.value)) == some (-2, -1)
#guard (divideAndRemainder (e 7 0) (e (-3) 0) .euclidean).toOption.map (fun (q, r) => (q, r.value)) == some (-2, 1)
#guard (remainder (e 7 0) (e 0 0)).toOption.isNone
-- 1.75 h is 1 h 45 min; units must decrease
#guard ((q 175 (-2) hour).decompose [hour, minute]).toOption.map (·.map (·.amount.val)) == some [1, 45]
#guard ((q 1 0 hour).decompose [minute, hour]).toOption.isNone
-- 100 € in three: the remaining cent to the first part; parts sum to the whole
#guard amounts ((e 100 0).allocate [1, 1, 1] cent) == "[3334, 3333, 3333]"
#guard amounts ((e (-100) 0).split 3 cent) == "[-3334, -3333, -3333]"
-- all-zero weights, or none, are an invalid parameter: out-of-domain (a zero divisor is a quantity)
#guard amounts ((e 5 0).allocate [0, 0] cent) == "out-of-domain"
#guard amounts ((e 5 0).allocate [] cent) == "out-of-domain"
#guard amounts ((e 1 (-3)).allocate [1] cent) == "out-of-domain"
-- largest remainders, ties to the first: 10 by 1:1:1:1 is 3, 3, 2, 2
#guard largestRemainder 10 [1, 1, 1, 1] == [3, 3, 2, 2]
#guard largestRemainder 7 [5, 3, 2] == [4, 2, 1]
-- tax bands at 10 000 and 25 000: 30 000 is 10 000, 15 000 and 5 000
#guard amounts ((e 30000 0).partition [e 10000 0, e 25000 0]) == "[1000000, 1500000, 500000]"
#guard amounts ((e 5000 0).partition [e 10000 0, e 25000 0]) == "[500000, 0, 0]"
#guard amounts ((e 5000 0).partition [e 25000 0, e 10000 0]) == "out-of-domain"
-- 100 € for 10 days of 31, to the cent
#guard ((e 100 0).prorate 10 31 cent .halfEven).toOption.map (·.value) == some (3226 / 100)
#guard ((e 100 0).prorate 10 0 cent .halfEven).toOption.isNone
-- totals
#guard (sumIn eur [e 1 0, e 2 0, e 3 (-1)]).value == 33 / 10
#guard (sumByDimension [⟨eurK, e 1 0⟩, ⟨mK, q 2 0 m⟩, ⟨eurK, e 3 0⟩]).map Some.value == [4, 2]
#guard (productAll [⟨mK, q 2 0 m⟩, ⟨sK, q 3 0 s⟩]).1 == mK.mul sK
-- the normal form: one per value; 5/9 K is 5 in K×1/9
def kK : Dimension := Dimension.base "K"
#guard (normalize (q 1 0 km)).amount.val == 1000
#guard (normalize (q 1 0 km)).unit == QUnit'.base mK
#guard (defineUnit (q 1609344 (-3) m)).toOption.map (·.1.factor) == some (1609344 / 1000)
#guard (defineUnit (q 0 0 m)).toOption.isNone

end Quantity.ShareTests
