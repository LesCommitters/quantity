import Quantity.Codec
import Quantity.SI
import Quantity.Share
/-! The README's examples, compiled and checked: change one, change it here. -/

namespace Quantity.ReadmeTests
open Quantity Quantity

def ft : QUnit SI.length := ⟨⟨SI.length, 3048 / 10000, by grind⟩, rfl⟩
def run : Quantity SI.length := make 100 ft
#guard ((run.convert SI.m).map (·.amount)).toOption.map toString == some "30.48"
#guard (((run + make 5 SI.m).convert SI.m).map (·.amount)).toOption.map toString == some "35.48"
#check_failure run + make 3 SI.s

def eur : Dimension := Dimension.base "EUR"
def EUR : QUnit eur := ⟨QUnit'.base eur, rfl⟩
def cent : QUnit eur := ⟨QUnit'.decimal eur (-2), rfl⟩
def net (a : Decimal) : Quantity eur (some "net") := (make a EUR).asKind "net"
def gross (a : Decimal) : Quantity eur (some "gross") := (make a EUR).asKind "gross"
#guard toString (net 1200 + net 300).amount == "1500"
#guard (net 1200 + make 50 EUR).kind == some "net"
#check_failure net 1200 + gross 1
#check_failure make 3 SI.m + make 2 SI.s
#check_failure make 3 SI.m + make 2 EUR
#guard ((allocate (make 100 EUR) [1, 1, 1] (make 1 cent)).map (·.map (toString ·.amount))).toOption
  == some ["33.34", "33.33", "33.33"]
example {x quantum : Quantity k κ} {ratios : List Nat} {ps} (h : allocate x ratios quantum = .ok ps) :
    (ps.map value).sum = x.value := allocate_sum h

def money : Except String Codec := do
  codec (← vocabulary [("EUR", [("€", 0), ("k€", 3)])])
    { Notation.en with precision := some { scale := some 2, mode := .halfEven } }

def reformat (t : String) : Except String String := do
  let c ← money
  let ⟨_, _, x⟩ ← (decode c t).mapError (·.name)
  (encode c x).mapError (·.name)

#guard (reformat "1,234.5 €").toOption == some "1,234.50 €"
#guard (reformat "1.5 k€").toOption == some "1,500.00 €"
#guard (match reformat "12 $" with | .error e => e == "unknownSymbol" | .ok _ => false)

end Quantity.ReadmeTests
