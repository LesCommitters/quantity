import Quantity.Share
/-! Kinds in the type (VIM 1.2): what compiles, what does not, and the run-time gateway. -/

namespace Quantity.KindTests
open Quantity Quantity

def dose : Dimension := Dimension.base "dose"
def u : QUnit dose := ⟨QUnit'.base dose, rfl⟩
def gy : Quantity dose (some "absorbed dose") := (make 1 u).asKind "absorbed dose"
def sv : Quantity dose (some "dose equivalent") := (make 2 u).asKind "dose equivalent"
def plain : Quantity dose := make 5 u

-- one kind: adds, compares, rounds, allocates, keeps its kind
#guard (gy + gy).value == 2
#guard (gy + gy).kind == some "absorbed dose"
#guard gy < gy + gy
#guard (Quantity.min gy (gy + gy)).value == 1
-- no kind takes the other's, on either side
#guard (gy + plain).value == 6 && (gy + plain).kind == some "absorbed dose"
#guard (plain + gy).kind == some "absorbed dose"
#guard ((round gy (make 1 u) .halfEven).map (·.kind)).toOption == some (some "absorbed dose")
-- two kinds: no sum, difference, comparison, rounding or allocation compiles
#check_failure gy + sv
#check_failure gy - sv
#check_failure gy < sv
#check_failure gy == sv
#check_failure Quantity.min gy sv
#check_failure round gy sv .halfEven
#check_failure allocate gy [1, 1] sv
-- a product or a quotient has no kind; crossing kinds is explicit
#guard (mul gy sv).kind == none
#guard ((gy.forget.asKind "dose equivalent") + sv).value == 3
-- quantities of run-time kinds meet through the gateway: two kinds named, none
#guard (AnyKind.join [⟨_, gy⟩, ⟨_, gy⟩]).isSome
#guard (AnyKind.join [⟨_, plain⟩, ⟨_, gy⟩]).map (·.1) == some (some "absorbed dose")
#guard (AnyKind.join [⟨_, gy⟩, ⟨_, sv⟩]).isNone
#guard (AnyKind.join [⟨_, plain⟩, ⟨_, plain⟩]).map (·.1) == some none

end Quantity.KindTests
