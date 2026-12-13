import Quantity
open Quantity
structure Rng where s : UInt64
def Rng.next (r : Rng) : Nat × Rng :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)
instance : Inhabited Position := ⟨.after⟩
instance : Inhabited Negative := ⟨.minus⟩
instance : Inhabited Grouping := ⟨.thousands⟩
instance : Inhabited UnitChoice := ⟨.base⟩
instance : Inhabited QUnit' := ⟨QUnit'.base Dimension.one⟩
instance : Inhabited Factor := ⟨.ten 0⟩
def pick {α} [Inhabited α] (xs : Array α) (r : Rng) : α × Rng := let (n, r) := r.next; (xs[n % xs.size]!, r)
def symChars : Array Char := #['a','b','e','E','k','K','m','M','x','X','y','Y','µ','°','€','$','%','‰','#','_','~',':','é','Ω','ℓ','"','i','n','f','I','N','F','h','s','S']
def factors : Array Factor := #[.ten 3, .ten (-3), .ten 0, .ten 6, .times "60", .times "0.3048", .times "3600", .times "1.5", .times "2"]

def main (args : List String) : IO Unit := do
  let mut r : Rng := ⟨(args.headD "1").toNat!.toUInt64⟩
  let mut fails := 0
  let mut checks := 0
  let mut written := 0
  for _ in [0:3000] do
    let mut decl : List (String × List (String × Factor)) := []
    for base in ["X", "Y"] do
      let mut syms : List (String × Factor) := []
      for _ in [0:2] do
        let (len, r1) := r.next; r := r1
        let mut sym := ""
        for _ in [0:(len % 3) + 1] do
          let (c, r2) := pick symChars r; r := r2; sym := sym.push c
        let (f, r1) := pick factors r; r := r1
        syms := syms ++ [(sym, f)]
      decl := decl ++ [(base, syms)]
    match vocabulary decl with
    | .error _ => pure ()
    | .ok v =>
      let (dec, r1) := pick #['.', ','] r; r := r1
      let (grp, r1) := pick #[none, some ' ', some '.', some ',', some '\'', some ' '] r; r := r1
      let (sp, r1) := pick #["", " ", " "] r; r := r1
      let (pos, r1) := pick #[Position.after, Position.before] r; r := r1
      let (uc, r1) := pick #[UnitChoice.base, .compact] r; r := r1
      let (fr, r1) := pick #[false, true] r; r := r1
      let (ac, r1) := pick #[false, true] r; r := r1
      let rd : Reading := { Reading.lenient with fractions := fr, anyCase := ac }
      let n : Notation := { ({} : Notation) with decimal := dec }
      let n := { n with group := grp }
      let n := { n with space := sp }
      let n := { n with position := pos }
      let n := { n with unit := uc }
      let n := { n with fractions := fr }
      let n := { n with read := rd }
      match codec v n with
      | .error _ => pure ()
      | .ok c =>
        let us := v.jargon.map (·.2)
        for _ in [0:12] do
          let (i, r1) := r.next; r := r1
          let (j, r1) := r.next; r := r1
          let (a, r1) := r.next; r := r1
          let (b, r1) := r.next; r := r1
          let u1 : QUnit' := us[i % us.length]!
          let u2 : QUnit' := us[j % us.length]!
          let ea : Int := (a % 3 : Nat) - 1
          let eb : Int := (b % 3 : Nat)
          let u := QUnit'.mul (QUnit'.pow u1 (if ea == 0 then 1 else ea)) (QUnit'.pow u2 eb)
          let (m, r1) := r.next; r := r1
          let (e, r1) := r.next; r := r1
          let (sg, r1) := r.next; r := r1
          let mant : Int := (if sg % 2 == 0 then 1 else -1) * ((m % 1000000 : Nat) : Int)
          let x : Quantity u.dimension := Quantity.make (Decimal.make mant (-((e % 4 : Nat) : Int))) ⟨u, rfl⟩
          checks := checks + 1
          match encode c x with
          | .error _ => pure ()
          | .ok t =>
            written := written + 1
            let back : Option (Dimension × Rat) := (decode c t).toOption.map fun (q : Quantity.Decoded) => (q.1, q.2.2.value)
            if back != some (u.dimension, x.value) then
              fails := fails + 1
              if fails ≤ 10 then
                IO.println s!"FAIL jargon={v.jargon.map (·.1)} dec={dec} grp={repr grp} sp={repr sp} uc={match uc with | .base => "base" | _ => "other"} fr={fr} ac={ac} kind={u.dimension.print} text={repr t} value={x.value} back={back.map (fun (p : Dimension × Rat) => (p.1.print, p.2))}"
  IO.println s!"checks={checks} written={written} fails={fails}"
