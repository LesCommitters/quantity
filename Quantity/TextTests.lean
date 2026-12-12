import Quantity.Text
/-! Tests of the dimensions' text form (a plain leaf: the module system keeps `#guard` out of modules). -/

namespace Quantity

-- reading the print gives the dimension back (tested; the proof is Open)
#guard let k := (Dimension.base "Cents").div (Dimension.base "Poste"); (Dimension.parse k.print) == some k
#guard ((Dimension.base "Cents").div (Dimension.base "Poste")).print == "Cents·Poste^-1"
#guard Dimension.one.print == "1" && Dimension.parse "1" == some Dimension.one
#guard let k := ((Dimension.base "m").mul (Dimension.base "m")).mul (Dimension.base "l"); (Dimension.parse k.print) == some k
-- cancellation, read from text: `Poste · Cents/Poste` is `Cents`
#guard ((Dimension.parse "Poste").bind fun p => (Dimension.parse "Cents·Poste^-1").map p.mul) == some (Dimension.base "Cents")

end Quantity
