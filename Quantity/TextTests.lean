import Quantity.Text
/-! Tests of the kinds' text form (a plain leaf: the module system keeps `#guard` out of modules). -/

namespace Quantity

-- reading the print gives the kind back (tested; the proof is Open)
#guard let k := (Kind.base "Cents").div (Kind.base "Poste"); (Kind.parse k.print) == some k
#guard ((Kind.base "Cents").div (Kind.base "Poste")).print == "Cents·Poste^-1"
#guard Kind.one.print == "1" && Kind.parse "1" == some Kind.one
#guard let k := ((Kind.base "m").mul (Kind.base "m")).mul (Kind.base "l"); (Kind.parse k.print) == some k
-- cancellation, read from text: `Poste · Cents/Poste` is `Cents`
#guard ((Kind.parse "Poste").bind fun p => (Kind.parse "Cents·Poste^-1").map p.mul) == some (Kind.base "Cents")

end Quantity
