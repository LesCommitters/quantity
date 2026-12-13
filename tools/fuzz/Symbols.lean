import Quantity
open Quantity

structure Rng where s : UInt64
def Rng.next (r : Rng) : Nat × Rng :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)
def pick {α} [Inhabited α] (xs : Array α) (r : Rng) : α × Rng := let (n, r) := r.next; (xs[n % xs.size]!, r)

instance : Inhabited Position := ⟨.after⟩
instance : Inhabited Negative := ⟨.minus⟩
instance : Inhabited Grouping := ⟨.thousands⟩
def symChars : Array Char := #['a','b','e','E','k','m','x','µ','°','€','$','%','‰','\'','’','.',',','-','+','−','×','½','¹','0','1','5',' ','·','/','^','(',')','#','_','~',':','é','Ω','ℓ','"',' ',' ','i','n','f']

def main (args : List String) : IO Unit := do
  let mut r : Rng := ⟨(args.headD "1").toNat!.toUInt64⟩
  let mut fails := 0
  let mut vocabs := 0
  let mut checks := 0
  for _ in [0:4000] do
    -- one or two symbols for base X
    let mut syms : List (String × Factor) := []
    for i in [0:2] do
      let (len, r1) := r.next; r := r1
      let mut sym := ""
      for _ in [0:(len % 3) + 1] do
        let (c, r2) := pick symChars r; r := r2; sym := sym.push c
      syms := syms ++ [(sym, Factor.ten (i * 3 + 3))]
    match vocabulary [("X", syms)] with
    | .error _ => pure ()
    | .ok v =>
      vocabs := vocabs + 1
      let (dec, r1) := pick #['.', ','] r; r := r1
      let (grp, r1) := pick #[none, some ' ', some '.', some ',', some '\'', some '’', some ' ', some ' '] r; r := r1
      let (sp, r1) := pick #["", " ", " ", " "] r; r := r1
      let (pos, r1) := pick #[Position.after, Position.before] r; r := r1
      let (neg, r1) := pick #[Negative.minus, Negative.parentheses] r; r := r1
      let (gi, r1) := pick #[Grouping.thousands, Grouping.indian] r; r := r1
      let (fr, r1) := pick #[false, true] r; r := r1
      let paren : Bool := match neg with | Negative.parentheses => true | _ => false
      let rd : Reading := { Reading.lenient with parentheses := paren, fractions := fr }
      let n : Notation := { ({} : Notation) with decimal := dec }
      let n := { n with group := grp }
      let n := { n with space := sp }
      let n := { n with position := pos }
      let n := { n with negative := neg }
      let n := { n with grouping := gi }
      let n := { n with fractions := fr }
      let n := { n with read := rd }
      match codec v n with
      | .error _ => pure ()
      | .ok c =>
        for (sym, _) in v.jargon do
          let some u := v.unit? sym | pure ()
          for _ in [0:4] do
            let (m, r1) := r.next; r := r1
            let (e, r1) := r.next; r := r1
            let (sg, r1) := r.next; r := r1
            let mant : Int := (if sg % 2 == 0 then 1 else -1) * ((m % 10000000 : Nat) : Int)
            let x : Quantity u.dimension := Quantity.make (Decimal.make mant (-((e % 5 : Nat) : Int))) ⟨u, rfl⟩
            checks := checks + 1
            match encode c x with
            | .error _ => pure ()
            | .ok t =>
              let back : Option (Dimension × Rat) := (decode c t).toOption.map fun (q : Quantity.Decoded) => (q.1, q.2.2.value)
              if back != some (u.dimension, x.value) then
                fails := fails + 1
                if fails ≤ 12 then
                  IO.println s!"FAIL sym={repr sym} dec={dec} grp={repr grp} sp={repr sp} pos={repr pos} fr={fr} text={repr t} value={x.value} back={back.map (fun (p : Dimension × Rat) => p.2)}"
  IO.println s!"vocabs={vocabs} checks={checks} fails={fails}"
