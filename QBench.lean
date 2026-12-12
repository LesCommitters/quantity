import Quantity
/-! The quantity library's benchmark (native). Each line: an operation, its count, its time. -/
open Quantity

instance : Inhabited (Quantity SI.length) := ⟨Quantity.make 0 SI.m⟩

/-- A realistic kind of four entries with long names (cents·poste⁻¹·jour⁻¹·lot), varied by `i`. -/
def mk (i : Nat) : Dimension :=
  ((((Dimension.base! s!"copropriete_cents{i % 7}").mul ((Dimension.base "poste_budgetaire").inv)).mul
    ((Dimension.base "jour_calendaire").zpow (-1))).mul (Dimension.base "lot_numero"))

def oldEq (a b : Dimension) : Bool := decide (a.entries = b.entries)

/-- One timed loop: `n` iterations of `step i`, sequenced in IO between the two clock reads (a pure loop may be
hoisted or moved by the optimizer); the sum is printed so nothing is dead. -/
def time (only label : String) (n : Nat) (step : Nat → Nat) : IO Unit := do
  if !only.isEmpty && (label.splitOn only).length ≤ 1 then return
  let t0 ← IO.monoNanosNow
  let mut c := 0
  for i in [0:n] do
    c := c + step i
  let t1 ← IO.monoNanosNow
  IO.println s!"{label}\t{n}\t{(t1 - t0) / 1000000} ms\t(sum {c})"

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 1000000
  let only := (args.drop 1).headD ""
  let time := time only
  -- every name built at run time (no string literal shared between kinds)
  let salt := args.length
  let names : Array String := #[s!"poste_budgetaire{salt}", s!"jour_calendaire{salt}", s!"lot_numero{salt}"]
  let mkR (i : Nat) : Dimension :=
    ((((Dimension.base! s!"copropriete_cents{i % 7}{salt}").mul ((Dimension.base! names[0]!).inv)).mul
      ((Dimension.base! names[1]!).zpow (-1))).mul (Dimension.base! names[2]!))
  let ks : Array Dimension := (List.range 64).toArray.map mkR
  -- equal kinds, every object built separately (fresh strings too)
  let ks2 : Array Dimension := (List.range 64).toArray.map fun i =>
    ((((Dimension.base! s!"copropriete_cents{(i + 63) % 7}{salt}").mul ((Dimension.base! (names[0]! ++ "")).inv)).mul
      ((Dimension.base! (names[1]! ++ "")).zpow (-1))).mul (Dimension.base! (names[2]! ++ "")))
  let shared : Array Dimension := ((Interner.mk {} : Interner Dimension).internAll ks.toList).2.toArray
  let text := s!"Cents·Poste^-{salt + 1}·Jour^-1"
  let b (x : Bool) : Nat := if x then 1 else 0
  time "baseline: the loop alone (index, read, sum)" n fun i => (ks[i % 64]!).entries.length
  time "build a kind (3 products, names formatted)" n fun i => (mkR (i + salt)).entries.length
  time "equality, mostly unequal, structural" n fun i => b (oldEq ks[i % 64]! ks2[(i * 7 + 1) % 64]!)
  time "equality, mostly unequal, hash first" n fun i => b (ks[i % 64]! == ks2[(i * 7 + 1) % 64]!)
  time "equality, equal unshared, structural" n fun i => b (oldEq ks[i % 64]! ks2[i % 64]!)
  time "equality, equal unshared, hash first" n fun i => b (ks[i % 64]! == ks2[i % 64]!)
  -- two slots holding the same interned kind (i and i + 7: equal names, one object)
  time "equality, equal shared, structural" n fun i => b (oldEq shared[i % 57]! shared[i % 57 + 7]!)
  time "equality, equal shared, pointer" n fun i => b (shared[i % 57]! == shared[i % 57 + 7]!)
  time "parse a 3-entry kind" (n / 10) fun i => ((Dimension.parse (text ++ (if i == 0 then "" else ""))).map (·.entries.length)).getD 0
  time "intern 64 kinds (7 distinct)" (n / 64) fun i => ((Interner.mk {} : Interner Dimension).internAll (if i < 0 then [] else ks.toList)).1.size
  let bases : Array Dimension := (List.range 7).toArray.map fun i => Dimension.base! s!"copropriete_cents{i + salt}"
  let poste := (Dimension.base! names[0]!).inv
  let jour := (Dimension.base! names[1]!).zpow (-1)
  let lot := Dimension.base! names[2]!
  time "create: 3 products of prebuilt kinds" n fun i => (((bases[i % 7]!.mul poste).mul jour).mul lot).entries.length
  for (label, fresh) in [("create, cached: 3 products by lookup (shared operands)", false),
                         ("create, cached: 3 products by lookup (operands rebuilt, equal)", true)] do
    if only.isEmpty || (label.splitOn only).length > 1 then
      let t0 ← IO.monoNanosNow
      let mut cache : ProductCache := {}
      let mut c := 0
      for i in [0:n] do
        let a := if fresh then Dimension.base! s!"copropriete_cents{i % 7 + salt}" else bases[i % 7]!
        let (c1, ⟨k1, _⟩) := cache.mul a poste
        let (c2, ⟨k2, _⟩) := c1.mul k1 jour
        let (c3, ⟨k3, _⟩) := c2.mul k2 lot
        cache := c3
        c := c + k3.entries.length
      let t1 ← IO.monoNanosNow
      IO.println s!"{label}\t{n}\t{(t1 - t0) / 1000000} ms\t(sum {c})"
  -- codecs, levels, arithmetic (profile the paths people use)
  let si : Codec := match codec SI.vocabulary {} with | .ok c => c | .error e => panic! e
  let fr : Codec := match codec SI.vocabulary Notation.fr with | .ok c => c | .error e => panic! e
  let sic := si.compile
  let texts : Array String := #["1.5 kWh", "90 km/h", "3 N", "12 mmol", "7.25 kPa", "0.5 Ω", s!"{salt} m"]
  let km : QUnit SI.length := ⟨QUnit'.decimal SI.length 3, rfl⟩
  let qs : Array (Quantity SI.length) := (List.range 64).toArray.map fun (i : Nat) => Quantity.make (Decimal.make ((i : Int) * 12345 + salt) (-2)) km
  let ok {α ε} (e : Except ε α) : Nat := if e matches .ok _ then 1 else 0
  time "decode, plain codec" (n / 10) fun i => ok (decode si texts[i % 7]!)
  time "decode, compiled codec" (n / 10) fun i => ok (sic.decode texts[i % 7]!)
  let uniq (i : Nat) : String := match i % 4 with | 0 => s!"{i}.5 kWh" | 1 => s!"{i} km/h" | 2 => s!"{i}.25 kPa" | _ => s!"{i} mmol"
  time "decode, unique texts" (n / 10) fun i => ok (decode si (uniq i))
  time "decode, unique texts, compiled" (n / 10) fun i => ok (sic.decode (uniq i))
  time "decode, fr notation (groups, comma)" (n / 10) fun i => ok (decode fr s!"1 234,{i % 10} km")
  time "encode, plain codec" (n / 10) fun i => ok (encode si qs[i % 64]!)
  time "encode, compiled codec" (n / 10) fun i => ok (sic.encode qs[i % 64]!)
  time "encode, fr notation" (n / 10) fun i => ok (encode fr qs[i % 64]!)
  if let some kmh2 := SI.vocabulary.parseUnit "km/h^2" then
    time "encode km/h^2 (symbol search)" (n / 100) fun i => ok (encode si (Quantity.make (Decimal.make i 0) ⟨kmh2, rfl⟩))
    time "encode km/h^2, compiled" (n / 100) fun i => ok (sic.encode (Quantity.make (Decimal.make i 0) ⟨kmh2, rfl⟩))
  if let some odd := SI.vocabulary.parseUnit "km^3/h^3" then
    time "encode km^3/h^3 (search, nothing found)" (n / 1000) fun i => ok (encode si (Quantity.make (Decimal.make i 0) ⟨odd, rfl⟩))
  -- a large vocabulary (676 symbols per dimension): the symbol search stays linear
  let letters := ["a","b","c","d","e","f","g","h","i","j","k","l","m","n","o","p","q","r","s","t","u","v","w","x","y","z"]
  let ls := (letters.flatMap fun a => letters.map fun b => a ++ b ++ "q").take 676
  let big := vocabularyOrPanic [("m", ls.zipIdx.map fun (s, i) => (s, Factor.times s!"{i+2}")),
    ("s", (ls.map (· ++ "t")).zipIdx.map fun (s, i) => (s, Factor.times s!"{i+3}"))]
  let bigC : Codec := match codec big {} with | .ok c => c | .error e => panic! e
  if let some bu := big.parseUnit "abq^2/aaqt" then
    time "encode abq^2/aaqt, 1352 symbols (search)" (n / 1000) fun i => ok (encode bigC (Quantity.make (Decimal.make i 0) ⟨bu, rfl⟩))
    let bigK := bigC.compile
    time "encode abq^2/aaqt, 1352 symbols, compiled" (n / 100) fun i => ok (bigK.encode (Quantity.make (Decimal.make i 0) ⟨bu, rfl⟩))
  time "add (km + km)" n fun i => ((qs[i % 64]! + qs[(i + 1) % 64]!).amount.val.den)
  time "add (km + m)" n fun i => ((qs[i % 64]! + Quantity.make (Decimal.make i 0) SI.m).amount.val.den)
  time "convert km to m" n fun i => ok (qs[i % 64]!.convert SI.m)
  let pk := (Dimension.parse "kg·m^2·s^-3").getD Dimension.one
  let mW : QUnit pk := ⟨QUnit'.decimal pk (-3), rfl⟩
  if let some dBm := LogScale.make? (Quantity.make 1 mW) 10 10 1 false "dBm" then
    time "level, exact or none" (n / 10) fun i => ok (dBm.level (Quantity.make (Decimal.make (i % 97 + 1) 0) mW))
    time "levelNearest, 2 decimals" (n / 100) fun i => ok (dBm.levelNearest (Quantity.make (Decimal.make (i % 97 + 1) 0) mW) 2)

