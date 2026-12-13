import Quantity
open Quantity
instance : Inhabited QUnit' := ⟨QUnit'.one⟩
structure Rng where s : UInt64
def Rng.next (r : Rng) : Nat × Rng :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)
def bit (r : Rng) : Bool × Rng := let (n, r) := r.next; (n % 2 == 0, r)
def mkNotation (r : Rng) : Notation × Rng := Id.run do
  let mut r := r
  let (fr, r1) := bit r; r := r1
  let (rfr, r1) := bit r; r := r1
  let (prec, r1) := r.next; r := r1
  let (strict, r1) := bit r; r := r1
  let (uc, r1) := r.next; r := r1
  let (rpar, r1) := bit r; r := r1
  let (ex, r1) := r.next; r := r1
  let (pb, r1) := r.next; r := r1
  let rd : Reading := { (if strict then Reading.strict else Reading.lenient) with fractions := rfr, parentheses := rpar }
  let rd := { rd with excessDecimals := match ex % 3 with | 0 => .keep | 1 => .reject | _ => .round }
  let n : Notation := { ({} : Notation) with fractions := fr }
  let n := { n with precision := if prec % 3 == 0 then none else some { scale := some (prec % 4 : Nat), mode := .halfEven } }
  let n := { n with unit := match uc % 3 with | 0 => .preferred [("m", ["km", "m", "mm"])] | 1 => .base | _ => .compact }
  let n := { n with read := rd }
  let n := { n with precisionBy := match pb % 4 with | 0 => [] | 1 => [("m", { scale := some (1 : Nat), mode := .halfEven })] | 2 => [("m", { scale := some (5 : Nat), mode := .halfEven })] | _ => [("s", { scale := some (0 : Nat), mode := .halfEven })] }
  (n, r)
def main (args : List String) : IO Unit := do
  let mut r : Rng := ⟨(args.headD "1").toNat!.toUInt64⟩
  let si := SI.vocabulary
  let us : Array QUnit' := (si.jargon.map (·.2)).toArray
  let mut pairs := 0
  let mut fails := 0
  for _ in [0:3000] do
    let (ne, r1) := mkNotation r; r := r1
    let (nd, r1) := mkNotation r; r := r1
    let (some ce, some cd) := ((codec si ne).toOption, (codec si nd).toOption) | continue
    match pair ce.encoder cd.decoder with
    | .error _ => pure ()
    | .ok p =>
      pairs := pairs + 1
      for _ in [0:5] do
        let (i, r1) := r.next; r := r1
        let (m, r1) := r.next; r := r1
        let u : QUnit' := us[i % us.size]!
        let x : Quantity u.dimension := Quantity.make (Decimal.make ((m % 200000 : Nat) - 100000 : Int) (-3)) ⟨u, rfl⟩
        match p.encode x with
        | .error _ => pure ()
        | .ok t =>
          -- what the encoder means: the value it wrote (rounded by its precision)
          let wrote : Option Rat := (decode ce t).toOption.map fun (q : Quantity.Decoded) => q.2.2.value
          let read : Option Rat := (p.decode t).toOption.map fun (q : Quantity.Decoded) => q.2.2.value
          if read != wrote then
            fails := fails + 1
            if fails ≤ 6 then IO.println s!"FAIL text={repr t} encoder reads {wrote} decoder reads {read} enc.fractions={ne.fractions} dec.read.fractions={nd.read.fractions} dec.fractions={nd.fractions} dec.prec={nd.precision.bind (·.scale)} enc.prec={ne.precision.bind (·.scale)}"
  IO.println s!"pairs={pairs} fails={fails}"
