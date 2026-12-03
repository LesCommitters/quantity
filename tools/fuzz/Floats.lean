import Quantity
open Quantity
/-! Property: `decimalOfFloat` of a finite float reads back as the float, with at most 17 significant digits. -/
def sigDigits (d : Decimal) : Nat :=
  let n := d.val.num.natAbs * (10 ^ 400 / d.val.den)   -- d · 10^400, an integer
  let s := (toString n).toList.reverse.dropWhile (· == '0')
  s.length
def main (args : List String) : IO Unit := do
  let mut s : UInt64 := (args.headD "1").toNat!.toUInt64
  let mut fails := 0
  let mut n := 0
  for _ in [0:200000] do
    s := s * 6364136223846793005 + 1442695040888963407
    let f := Float.ofBits s
    if !f.isFinite then continue
    n := n + 1
    match Quantity.decimalOfFloat f with
    | .error _ => fails := fails + 1
    | .ok d =>
      let back := Float.ofScientific d.val.num.natAbs true 0 |> fun _ =>
        let q : Nat := 400
        let m := d.val.num.natAbs * (10 ^ q / d.val.den)
        let y := Float.ofScientific m true q
        if d.val.num < 0 then -y else y
      if back != f || sigDigits d > 17 then
        fails := fails + 1
        if fails ≤ 5 then IO.println s!"FAIL {f} -> {d} ({sigDigits d} digits) -> {back}"
  IO.println s!"floats={n} fails={fails}"
