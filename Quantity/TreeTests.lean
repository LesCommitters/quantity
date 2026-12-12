import Quantity.Tree
import Quantity.Text
/-! Tests of kind trees: children are markers, flowing into their parents, never destroying a dimension. -/

namespace Quantity.TreeTests
open Quantity

def cents := Dimension.base "Cents"
def fee := childKind cents "Fee"
def kp (t : String) : Dimension := (Dimension.parse t).getD Dimension.one
/-- The dimensions in use (a vocabulary's bases). -/
def dims : List String := ["m", "s", "kg", "EUR", "day"]

-- a valid tree: Fee under Cents
#guard (Tree.make? [("Fee", cents)] dims) matches .ok _
-- a fee flows into cents, a fee per day into cents per day, a product of fees into cents squared
#guard (match Tree.make? [("Fee", cents)] dims with
  | .ok t => (fee.root t == cents) && ((fee.mul (kp "day^-1")).root t == kp "Cents·day^-1") &&
      ((fee.mul fee).root t == kp "Cents^2") && ((kp "m·s").root t == kp "m·s")
  | .error _ => false)
-- abuses refused: a child named like its parent, like another parent's name, twice, not a name, or a dimension
#guard (Tree.make? [("Cents", cents)] dims) matches .error _
#guard (Tree.make? [("Fee", cents), ("Cents", kp "EUR")] dims) matches .error _
#guard (Tree.make? [("Fee", cents), ("Fee", cents)] dims) matches .error _
#guard (Tree.make? [("a·b", cents)] dims) matches .error _
#guard (Tree.make? [("m", cents)] dims) matches .error _
#guard (Tree.make? [("Fee", cents)] dims) matches .ok _

-- round 10: the dimensions in use are required; a marker of a plain number is refused
#guard (Tree.make? [("EUR", cents)] dims) matches .error _
#guard (Tree.make? [("Fee", Dimension.one)] dims) matches .error _
-- a child never flows into another child, nor a parent into its child
#guard (match Tree.make? [("Fee", cents), ("Price", cents)] dims with
  | .ok t => (fee.root t == (childKind cents "Price").root t) && !(fee == childKind cents "Price") &&
      (cents.root t == cents) && (fee.drop ["Price"] == fee)
  | .error _ => false)

end Quantity.TreeTests
