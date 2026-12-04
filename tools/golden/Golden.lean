import Lean.Data.Json
import Quantity
/-! Checks the library against a golden dataset of unit texts (decode and encode cases over the SI vocabulary).
Run from the repository: `lake env lean --run tools/golden/Golden.lean [tools/golden/data]`; the data is the
`units-golden` dataset (https://github.com/sledorze/units-golden), vendored. -/

open Lean (Json)
open Quantity

def str? (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def bool? (j : Json) (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption
def nat? (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption

def modeOf : String → Option RoundingMode
  | "ceil" => some .ceil | "floor" => some .floor | "to-zero" => some .toZero | "from-zero" => some .fromZero
  | "half-ceil" => some .halfCeil | "half-floor" => some .halfFloor | "half-to-zero" => some .halfToZero
  | "half-from-zero" => some .halfFromZero | "half-even" => some .halfEven | "half-odd" => some .halfOdd
  | _ => none

def precisionOf (j : Json) : Option Precision := do
  let scale ← nat? j "scale"
  let mode ← (str? j "mode").bind modeOf
  pure { scale, mode, minimum := nat? j "minimum" }

def readingOf (base : Reading) (j : Json) : Reading :=
  let b (k : String) (d : Bool) := (bool? j k).getD d
  { excessDecimals := match str? j "excessDecimals" with
      | some "reject" => .reject | some "round" => .round | some "keep" => .keep | _ => base.excessDecimals
    scientific := b "scientific" base.scientific, timesTen := b "timesTen" base.timesTen, plus := b "plus" base.plus,
    unicodeMinus := b "unicodeMinus" base.unicodeMinus, bareFraction := b "bareFraction" base.bareFraction,
    trailingPoint := b "trailingPoint" base.trailingPoint, leadingZeros := b "leadingZeros" base.leadingZeros,
    extraSpace := b "extraSpace" base.extraSpace, attachedUnit := b "attachedUnit" base.attachedUnit,
    lookalikes := b "lookalikes" base.lookalikes, ungrouped := b "ungrouped" base.ungrouped,
    unitless := b "unitless" base.unitless, unitBefore := b "unitBefore" base.unitBefore,
    parentheses := b "parentheses" base.parentheses, anyCase := b "anyCase" base.anyCase,
    compound := b "compound" base.compound, fractions := b "fractions" base.fractions,
    spaceProduct := b "spaceProduct" base.spaceProduct,
    maximumExponent := (nat? j "maximumExponent").getD base.maximumExponent,
    maximumLength := (nat? j "maximumLength").getD base.maximumLength }

/-- A codec's notation from its options: the named reading (`lenient`, `strict`) or one over the lenient reading. -/
def notationOf (j : Json) : Except String Notation := do
  let n : Notation := {}
  let n := match str? j "decimal" with | some d => { n with decimal := d.front } | none => n
  let n := match str? j "group" with | some g => { n with group := if g.isEmpty then none else some g.front } | none => n
  let n := if str? j "grouping" == some "indian" then { n with grouping := .indian } else n
  let n := match str? j "space" with | some s => { n with space := s } | none => n
  let n := if str? j "position" == some "before" then { n with position := .before } else n
  let n := if str? j "negative" == some "parentheses" then { n with negative := .parentheses } else n
  let n := if bool? j "fractions" == some true then { n with fractions := true } else n
  -- a precision this implementation cannot express (a negative scale) is an error, never dropped
  let n ← match j.getObjVal? "precision" with
    | .ok p => match precisionOf p with
      | some q => pure { n with precision := some q }
      | none =>
        if (p.getObjVal? "scale").toOption.isSome then throw s!"precision {p.compress} cannot be expressed"
        else match p with
        | .obj kv => do
          let mut byKind : List (String × Precision) := []
          for (k, v) in kv.toList do
            match precisionOf v with
            | some q => byKind := byKind ++ [(k, q)]
            | none => throw s!"precision {v.compress} for {k} cannot be expressed"
          pure { n with precisionBy := byKind }
        | _ => throw s!"invalid precision {p.compress}"
    | .error _ => pure n
  let n := match j.getObjVal? "unit" with
    | .ok (.str "base") => { n with unit := .base }
    | .ok (.str "compact") => { n with unit := .compact }
    | .ok (.obj kv) => { n with unit := .preferred (kv.toList.filterMap fun (k, v) => (v.getStr?.toOption.map (k, ·))) }
    | _ => n
  let n := match j.getObjVal? "read" with
    | .ok (.str "strict") => { n with read := Reading.strict }
    | .ok r@(.obj _) => { n with read := readingOf Reading.lenient r }
    | _ => n
  pure n

/-- An exact value as the dataset writes it: an integer or a reduced fraction. -/
def ratText (q : Rat) : String := if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- A vocabulary as the dataset writes one: dimensions in order, each with its symbols and factors in order. -/
def vocabularyFrom (j : Json) : Except String Vocabulary := do
  let .arr ds := j | throw "a vocabulary is a list of dimensions"
  let defs ← ds.toList.mapM fun d => do
    let some dim := str? d "dimension" | throw "a dimension without a name"
    let .ok (.arr us) := d.getObjVal? "units" | throw s!"no units for {dim}"
    let units ← us.toList.mapM fun u => match u with
      | .arr #[.str sym, .num n] => if n.exponent == 0 then pure (sym, Factor.ten n.mantissa) else throw s!"{sym}: not an integer"
      | .arr #[.str sym, .str f] => pure (sym, Factor.times f)
      | _ => throw s!"a malformed unit of {dim}"
    pure (dim, units)
  vocabulary defs

/-- The vocabulary of `vocabulary/si.json`: dimensions in order, each with its symbols and factors in order. -/
def vocabularyOf (j : Json) : Except String Vocabulary := do
  let .ok ds := j.getObjVal? "vocabulary" | throw "no vocabulary"
  vocabularyFrom ds

/-- The cases of a directory: JSON lines, one case per line, file by file in name order. -/
def caseLines (dir : System.FilePath) : IO (Array Json) := do
  let files := ((← dir.readDir).map (·.path)).filter (·.extension == some "jsonl") |>.qsort (·.toString < ·.toString)
  let mut out := #[]
  for file in files do
    for line in (← IO.FS.readFile file).splitOn "\n" do
      if line.isEmpty then continue
      match Json.parse line with
      | .ok j => out := out.push j
      | .error e => throw (IO.userError s!"{file}: {e}")
  return out

/-- The least time of one call of `f`, in nanoseconds, over rounds of at least 2 ms. The input goes through an
`IO.Ref` and every result into a sink, so no call is hoisted out of the loop or shared with another. -/
def leastTime {α : Type} (input : α) (f : α → Nat) : IO Float := do
  let cell ← IO.mkRef input
  let sink ← IO.mkRef 0
  let mut best : Float := 1e30
  for _ in [0:7] do
    let start ← IO.monoNanosNow
    let mut k := 0
    let mut now := start
    while now - start < 2000000 do
      let x ← cell.get
      sink.modify (· + f x)
      k := k + 1
      now ← IO.monoNanosNow
    best := min best ((now - start).toFloat / k.toFloat)
  return best

def inputOf (i : Json) (n : Nat) : String :=
  match str? i "template" with
  | some t => t.replace "{n}" (toString n)
  | none =>
    let unit := (str? i "repeat").getD ""
    (str? i "prefix").getD "" ++ String.join (List.replicate n unit) ++ (str? i "suffix").getD ""

/-! ### Operation cases: arithmetic on quantities read with the plain codec -/

def reasonText : Undefined → String
  | .divisionByZero => "division-by-zero" | .nonTerminating => "non-terminating"
  | .outOfDomain => "out-of-domain" | .outOfRange => "out-of-range"

def valueJson {k : Kind} (x : Quantity k) : Json :=
  Json.mkObj [("dimension", x.unit.kind.print), ("value", ratText x.value)]

def outcomeJson {α : Type} (r : Outcome α) (f : α → Json) : Json :=
  match r with | .ok a => f a | .error e => Json.str (reasonText e)

def sharesJson {k : Kind} (r : Outcome (List (Quantity k))) : Json :=
  outcomeJson r fun l => Json.arr (l.map valueJson).toArray

/-- Every order of a list. -/
def orders {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

/-- An operation case's outcome: a value, a reason, a comparison's sign, or shares; `refused` across dimensions,
where the library's types refuse the operation. -/
def operate (plain : Codec) (c : Json) : Except String Json := do
  let .ok (.arr as) := c.getObjVal? "args" | throw "no args"
  let xs ← as.toList.mapM fun
    | .str t => match decode plain t with | .ok x => pure x | .error e => throw s!"{t}: {e}"
    | _ => throw "an argument is not a text"
  let unitOf : Except String Quantity.Some := do
    let some u := str? c "unit" | throw "no unit"
    match decode plain s!"1 {u}" with | .ok w => pure w | .error e => throw s!"{u}: {e}"
  let mode ← match (str? c "mode").map modeOf with | some (some m) => pure m | some none => throw "no such mode" | none => pure .halfEven
  let refused := Json.str "refused"
  -- a quotient or a power, then converted into `unit` when the case gives one
  let thenIn {k : Kind} (r : Outcome (Quantity k)) : Except String Json := do
    if (str? c "unit").isNone then return outcomeJson r valueJson
    let w ← unitOf
    pure (match r with
      | .error e => Json.str (reasonText e)
      | .ok x => match Quantity.Some.refine w k with
        | some u => outcomeJson (x.convert u.qunit) valueJson
        | none => refused)
  let same (f : {k : Kind} → Quantity k → Quantity k → Json) (a b : Quantity.Some) : Json :=
    match Quantity.Some.refine b a.1 with | some y => f a.2 y | none => refused
  match (str? c "op").getD "", xs with
  | "sum", [a, b] => pure (same (fun x y => valueJson (x + y)) a b)
  | "subtract", [a, b] => pure (same (fun x y => valueJson (x - y)) a b)
  | "multiply", [a, b] => pure (valueJson (a.2.mul b.2))
  | "divide", [a, b] => thenIn (a.2.divide b.2)
  | "convert", [a] => do
    let w ← unitOf
    pure (match Quantity.Some.refine a w.1 with | some x => outcomeJson (x.convert w.2.qunit) valueJson | none => refused)
  | "convertRounded", [a] => do
    let w ← unitOf
    let some scale := nat? c "scale" | throw "no scale"
    pure (match Quantity.Some.refine a w.1 with
      | some x => outcomeJson (x.convertRounded w.2.qunit scale mode) valueJson | none => refused)
  | "compare", [a, b] => pure (same (fun x y => Lean.toJson (match x.compareValue y with
      | .lt => (-1 : Int) | .eq => 0 | .gt => 1)) a b)
  | "min", [a, b] => pure (same (fun x y => valueJson (Quantity.min x y)) a b)
  | "max", [a, b] => pure (same (fun x y => valueJson (Quantity.max x y)) a b)
  | "ratio", [a, b] => pure (same (fun x y => outcomeJson (x.ratio y) fun d =>
      Json.mkObj [("dimension", "1"), ("value", ratText d.val)]) a b)
  | "pow", [a] => do
    let .ok n := c.getObjValAs? Int "n" | throw "no n"
    thenIn (a.2.pow n)
  | "round", [a, q] => pure (same (fun x y => outcomeJson (x.round y mode) valueJson) a q)
  | "allocate", [a, q] => do
    let .ok rs := c.getObjValAs? (List Nat) "ratios" | throw "no ratios"
    pure (same (fun x y => sharesJson (x.allocate rs y)) a q)
  | "split", [a, q] => do
    let some n := nat? c "parts" | throw "no parts"
    pure (same (fun x y => sharesJson (x.split n y)) a q)
  | "sumAll", a :: rest => do
    let some ys := rest.mapM (Quantity.Some.refine · a.1) | pure refused
    -- the total in every order of the terms: one value, or `order-dependent`
    let totals := (orders (a.2 :: ys)).filterMap fun
      | x :: zs => some (valueJson (x.sumAll zs))
      | [] => none
    pure (if totals.all (· == totals.headD .null) then totals.headD .null else "order-dependent")
  | op, _ => throw s!"{op}: unknown operation or wrong arguments"

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := args.headD "tools/golden/data"
  -- `--results <file>`: also writes what this implementation read and wrote, for the conformance checker
  let resultsPath := match args.dropWhile (· != "--results") with | _ :: p :: _ => some p | _ => none
  -- the results, as JSON lines (schema/result.schema.json)
  let mut results : Array Json := #[]
  let mut fails : Array String := #[]
  -- the named readings, as the data spells them, are the library's
  let opts ← readJson (root / "options.json")
  if let .ok rs := opts.getObjVal? "readings" then
    for (name, mine) in [("lenient", Reading.lenient), ("strict", Reading.strict)] do
      match rs.getObjVal? name with
      | .ok r => if readingOf {} r != mine then fails := fails.push s!"the {name} reading differs from the library's"
      | .error _ => fails := fails.push s!"no {name} reading"
  let v ← match vocabularyOf (← readJson (root / "vocabulary" / "si.json")) with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"vocabulary: {e}")
  if v.jargon != SI.vocabulary.jargon then fails := fails.push "the vocabulary differs from the library's SI vocabulary"
  let .obj cs := (← readJson (root / "codecs.json")) | throw (IO.userError "no codecs")
  let mut codecs : Std.HashMap String Codec := {}
  for (name, entry) in cs.toList do
    let refused := bool? entry "valid" == some false
    let spec := (entry.getObjVal? "options").toOption.getD (Json.mkObj [])
    match notationOf spec with
    -- options this implementation cannot express (a negative precision scale) make no codec: refused
    | .error e =>
      results := results.push (Json.mkObj [("codec", name), ("made", "refused")])
      if !refused then fails := fails.push s!"codec {name}: {e}"
    | .ok n => match codec v n with
      | .ok c =>
        results := results.push (Json.mkObj [("codec", name), ("made", "made")])
        if refused then fails := fails.push s!"codec {name}: made, expected refused" else codecs := codecs.insert name c
      | .error e =>
        results := results.push (Json.mkObj [("codec", name), ("made", "refused")])
        if !refused then fails := fails.push s!"codec {name}: refused ({e}), expected made"
  let plain := codecs.getD "plain" default
  let mut decodes := 0
  -- `--time`: how long reading and writing the cases take, the cases read from disk first
  let decodeCases ← caseLines (root / "cases" / "decode")
  let encodeCases ← caseLines (root / "cases" / "encode")
  let t0 ← IO.monoNanosNow
  for d in decodeCases do
    let text := (str? d "text").getD ""
    let name := (str? d "codec").getD ""
    let some c := codecs.get? name | fails := fails.push s!"decode {repr text}: unknown codec {name}"; continue
    decodes := decodes + 1
    let r := decode c text
    let got : String := match r with
      | .ok ⟨_, x⟩ => s!"{x.unit.kind.print} {ratText x.value}"
      | .error _ => "refused"
    let gotJ : Json := match r with
      | .ok ⟨_, x⟩ => Json.mkObj [("dimension", x.unit.kind.print), ("value", ratText x.value)]
      | .error _ => .null
    results := results.push (Json.mkObj [("text", text), ("codec", name), ("got", gotJ)])
    let want := match d.getObjValD "expect" with
      | .null => "refused"
      | w => s!"{(str? w "dimension").getD "?"} {(str? w "value").getD "?"}"
    if got != want then fails := fails.push s!"decode {name} {repr text}: got {got}, want {want}"
  let t1 ← IO.monoNanosNow
  let mut encodes := 0
  for e in encodeCases do
    let q := (str? e "quantity").getD ""
    let name := (str? e "codec").getD ""
    let .ok ⟨_, x⟩ := decode plain q | fails := fails.push s!"encode {repr q}: the plain codec does not read it"; continue
    let some c := codecs.get? name | fails := fails.push s!"encode {repr q}: unknown codec {name}"; continue
    encodes := encodes + 1
    let r := encode c x
    let got := match r with | .ok t => t | .error _ => "<refused>"
    results := results.push (Json.mkObj [("quantity", q), ("codec", name),
      ("got", match r with | .ok t => Json.str t | .error _ => .null)])
    let want := match e.getObjValD "expect" with | .str t => t | _ => "<refused>"
    if got != want then fails := fails.push s!"encode {name} {repr q}: got {repr got}, want {repr want}"
    -- every text written reads back and is written again the same: a fixed point
    if let .ok t := r then
      match decode c t with
      | .ok ⟨_, y⟩ =>
        if (encode c y).toOption != some t then fails := fails.push s!"encode {name} {repr q}: {repr t} is not a fixed point"
      | .error _ => fails := fails.push s!"encode {name} {repr q}: {repr t} does not read back"
  let t2 ← IO.monoNanosNow
  if args.contains "--time" then
    IO.println s!"time: decode {(t1 - t0) / 1000000} ms, encode with fixed points {(t2 - t1) / 1000000} ms"
  -- operations on quantities read with the plain codec, each outcome exactly
  let mut operations := 0
  let operationsPath := root / "cases" / "operations.jsonl"
  if ← operationsPath.pathExists then
    for line in (← IO.FS.readFile operationsPath).splitOn "\n" do
      if line.isEmpty then continue
      let .ok c := Json.parse line | fails := fails.push s!"operations: not JSON: {line}"; continue
      let about := (str? c "about").getD ""
      operations := operations + 1
      match operate plain c with
      | .ok got =>
        results := results.push (Json.mkObj [("operation", about), ("got", got)])
        let want := c.getObjValD "expect"
        if got != want then fails := fails.push s!"operation {about}: got {got.compress}, want {want.compress}"
      | .error e => fails := fails.push s!"operation {about}: {e}"
  IO.println s!"operations {operations}"
  -- vocabularies made, and merged in both orders, valid or refused
  let mut vocabularies := 0
  for c in ← caseLines (root / "cases") do
    let want := (str? c "expect").getD ""
    if let .ok j := c.getObjVal? "vocabulary" then
      vocabularies := vocabularies + 1
      let got := if (vocabularyFrom j).toOption.isSome then "valid" else "refused"
      results := results.push (Json.mkObj [("vocabulary", j), ("got", got)])
      if got != want then fails := fails.push s!"vocabulary {(str? c "about").getD ""}: got {got}, want {want}"
    else if let .ok (.arr #[a, b]) := c.getObjVal? "merge" then
      vocabularies := vocabularies + 1
      let merged (x y : Json) : String := match vocabularyFrom x, vocabularyFrom y with
        | .ok u, .ok v => if (u.merge v).toOption.isSome then "valid" else "refused"
        | _, _ => "invalid"
      let got := if merged a b == merged b a then merged a b else "order-dependent"
      results := results.push (Json.mkObj [("merge", .arr #[a, b]), ("got", got)])
      if got != want then fails := fails.push s!"merge {(str? c "about").getD ""}: got {got}, want {want}"
  IO.println s!"vocabularies {vocabularies}"
  -- `--complexity`: also measures the complexity families, in reference operations
  if args.contains "--complexity" then
    for f in ← caseLines (root / "cases") do
      let some family := str? f "family" | continue
      let some c := codecs.get? ((str? f "codec").getD "") | continue
      let decoding := str? f "direction" == some "decode"
      let cost (t : String) : Nat := match decode c t with | .ok ⟨_, x⟩ => x.value.num.natAbs % 7 | .error e => e.length
      let reference ← if decoding then leastTime "1 m" cost else
        match decode plain "1 m" with
        | .ok ⟨_, x⟩ => leastTime x fun y => match encode c y with | .ok t => t.length | .error e => e.length
        | .error _ => pure 1
      let .ok (.arr sizes) := f.getObjVal? "sizes" | continue
      for s in sizes do
        let .ok n := s.getNat? | continue
        let input := inputOf (f.getObjValD "input") n
        if decoding then
          let t ← leastTime input cost
          results := results.push (Json.mkObj [("family", family), ("n", Lean.toJson n), ("time", Lean.toJson (t / reference))])
        else
          let .ok ⟨_, x⟩ := decode plain input | continue
          let t ← leastTime x fun y => match encode c y with | .ok t => t.length | .error e => e.length
          let got : Json := match encode c x with | .ok t => Json.str t | .error _ => .null
          results := results.push (Json.mkObj [("family", family), ("n", Lean.toJson n), ("time", Lean.toJson (t / reference)),
            ("got", got)])
  if let some p := resultsPath then
    IO.FS.writeFile p (String.join (results.toList.map fun j => j.compress ++ "\n"))
  IO.println s!"decode {decodes}, encode {encodes}, codecs {cs.toList.length}: {fails.size} disagreements"
  for f in fails do IO.println f
  return if fails.isEmpty then 0 else 1
