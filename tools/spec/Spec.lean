import Lean.Data.Json
import Quantity.Codec
import Quantity.Share
import Quantity.Point
import Quantity.SI
import Quantity.Generate
import SpecProbes
/-! Runs the quantity-spec suite (https://github.com/LesCommitters/quantity-spec) against the library: every case of
the profile's operations, its outcome computed here and compared with the one the suite expects, or with one a level
the profile declares accepts. The release is vendored in `tools/spec/data` (`pin.json` names it); the profile is
`tools/spec/profile.json`. Run: `lake exe spec [--report <file>] [--op <op>]`. -/

open Lean (Json)
open Quantity

namespace Spec

def str? (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def bool? (j : Json) (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption
def nat? (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
def int? (j : Json) (k : String) : Option Int := (j.getObjValAs? Int k).toOption
def field? (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- An outcome that ends a case before its operation (`unsupported`, `malformed`, a reason), or a case this runner
cannot run yet (`.gap`), which is reported apart and fails the run. -/
inductive Stop where
  | early (outcome : Json)
  | gap (why : String)

abbrev Run := Except Stop

instance : Inhabited Stop := ⟨.gap ""⟩

def early {α : Type} (o : Json) : Run α := throw (.early o)
def gap {α : Type} (why : String) : Run α := throw (.gap why)

/-! ## Values as the specification writes them -/

def ratText (q : Rat) : String := if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"
def dimText (k : Dimension) : String := let p := k.print; if p.isEmpty then "1" else p

def valueJson {k : Dimension} {κ : Option String} (x : Quantity k κ) : Json :=
  Json.mkObj [("dimension", dimText k), ("value", ratText x.value)]

def reasonText : Undefined → String
  | .divisionByZero => "division-by-zero" | .nonTerminating => "non-terminating"
  | .outOfDomain => "out-of-domain" | .outOfRange => "out-of-range" | .inexact => "inexact"

def outcomeJson {α : Type} (r : Outcome α) (f : α → Json) : Json :=
  match r with | .ok a => f a | .error e => Json.str (reasonText e)

/-- Every order of a list. -/
def orders {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

/-! ## The vocabulary and the codecs -/

/-- The absolute temperature's dimension. -/
def kelvin : Dimension := (Dimension.parse "K").getD Dimension.one

/-- An exact positive rational as a quantity of `K`: its numerator in a unit of `1/den K`. -/
def kelvins (q : Rat) : Quantity kelvin :=
  have h : (0 : Rat) < (q.den : Rat)⁻¹ := Rat.inv_pos.2 (by exact_mod_cast q.den_pos)
  Quantity.make (Decimal.ofInt q.num) ⟨⟨kelvin, (q.den : Rat)⁻¹, h⟩, rfl⟩

structure Env where
  vocabulary : Vocabulary
  /-- Every symbol the specification names: one the library lacks is `unsupported`, any other `malformed`. -/
  known : Std.HashSet String
  codecs : Std.HashMap String Json
  /-- The codec arguments are read with: the plain amounts, lenient, products by a space, fractions. -/
  args : Codec
  levels : List String
  /-- The point units (points.json): scales of the absolute temperature. -/
  scales : List (String × Scale kelvin) := []

def factorOf : Json → Option Factor
  | .num n => if n.exponent == 0 then some (Factor.ten n.mantissa) else none
  | .str f => some (Factor.times f)
  | _ => none

/-- The vocabulary the cases are read with: the specification's SI (its products such as `N·m` left out), each
currency its own base dimension, the angles of rational factor, the defining constants of rational factor. -/
def vocabularyOf (root : System.FilePath) : IO Vocabulary := do
  let si ← readJson (root / "spec" / "vocabulary" / "si.json")
  let mut defs : Array (String × Array (String × Factor)) := #[]
  let add (defs : Array (String × Array (String × Factor))) (dim sym : String) (f : Factor) :=
    match defs.findIdx? (·.1 == dim) with
    | some i => defs.modify i fun (d, us) => (d, if us.any (·.1 == sym) then us else us.push (sym, f))
    | none => defs.push (dim, #[(sym, f)])
  let .ok (.arr ds) := si.getObjVal? "vocabulary" | throw (IO.userError "si.json: no vocabulary")
  for d in ds do
    let some dim := str? d "dimension" | continue
    let .ok (.arr us) := d.getObjVal? "units" | continue
    if !defs.any (·.1 == dim) then defs := defs.push (dim, #[])
    for u in us do
      let .arr #[.str sym, f] := u | continue
      if sym.contains '·' then continue
      if let some f := factorOf f then defs := add defs dim sym f
  let cur ← readJson (root / "spec" / "vocabulary" / "currencies.json")
  if let .ok (.obj cs) := cur.getObjVal? "currencies" then
    for (code, _) in cs.toList do
      if !defs.any (·.1 == code) then defs := defs.push (code, #[])
  defs := add defs "1" "rad" (Factor.ten 0)
  defs := add defs "1" "sr" (Factor.ten 0)
  let cons ← readJson (root / "spec" / "vocabulary" / "constants.json")
  if let .ok (.obj us) := cons.getObjVal? "units" then
    for (sym, e) in us.toList do
      let some dim := str? e "dimension" | continue
      let some f := str? e "factor" | continue
      if f.all (fun c => c.isDigit || c == '.' || c == '/') then defs := add defs dim sym (Factor.times f)
  let v ← match vocabulary (defs.toList.map fun (d, us) => (d, us.toList)) with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"vocabulary: {e}")
  -- the kinds the specification names (kinds.json), each text this vocabulary reads
  let kinds ← readJson (root / "spec" / "vocabulary" / "kinds.json")
  let mut ks : Array (String × String) := #[]
  if let .ok (.obj kv) := kinds.getObjVal? "kinds" then
    for (kind, syms) in kv.toList do
      if let .arr ss := syms then
        for sy in ss do
          if let .str t := sy then
            if (v.parseUnit t).isSome then ks := ks.push (t, kind)
  match v.withKinds ks.toList with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"kinds: {e}")

def ratOf (t : String) : Option Rat :=
  match t.splitOn "/" with
  | [a] => (Decimal.parse? a).map (·.val)
  | [a, b] => do
    let x ← Decimal.parse? a
    let n ← digitsValue b
    if n == 0 then none else some (x.val / n)
  | _ => none

/-- The specification's point units (points.json) as the library's scales. -/
def scalesOf (root : System.FilePath) : IO (List (String × Scale kelvin)) := do
  let j ← readJson (root / "spec" / "vocabulary" / "points.json")
  let .ok (.obj m) := j.getObjVal? "points" | return []
  let mut out := []
  for (sym, d) in m.toList do
    let rat (k : String) : Option Rat := (str? d k).bind ratOf
    let (some f, some o) := (rat "factor", rat "origin") | throw (IO.userError s!"point {sym}")
    if h : 0 < f then
      let sc : Scale kelvin := { unit := ⟨⟨kelvin, f, h⟩, rfl⟩, origin := kelvins o, symbol := sym, lowest := (rat "lowest").map kelvins }
      out := out ++ [(sym, sc)]
  return out

def knownOf (root : System.FilePath) : IO (Std.HashSet String) := do
  let mut known : Std.HashSet String := {}
  for f in ← (root / "spec" / "vocabulary").readDir do
    let j ← readJson f.path
    if let .ok (.arr ds) := j.getObjVal? "vocabulary" then
      for d in ds do
        if let .ok (.arr us) := d.getObjVal? "units" then
          for u in us do
            if let .arr #[.str s, _] := u then known := known.insert s
    for key in ["units", "currencies", "points", "levels", "differences", "symbols"] do
      if let .ok (.obj kv) := j.getObjVal? key then
        for (s, _) in kv.toList do known := known.insert s
  return known

def modeOf : String → Option RoundingMode
  | "ceil" => some .ceil | "floor" => some .floor | "to-zero" => some .toZero | "from-zero" => some .fromZero
  | "half-ceil" => some .halfCeil | "half-floor" => some .halfFloor | "half-to-zero" => some .halfToZero
  | "half-from-zero" => some .halfFromZero | "half-even" => some .halfEven | "half-odd" => some .halfOdd
  | "unnecessary" => some .unnecessary
  | _ => none

/-- A precision (D77): a scale or significant digits, a mode (half-even when none is given), a minimum of decimals. -/
def precisionOf (j : Json) : Option Precision := do
  let mode ← match str? j "mode" with | none => some .halfEven | some m => modeOf m
  let scale := int? j "scale"
  let significant := nat? j "significant"
  if scale.isNone && significant.isNone then none
  if (field? j "scale").isSome && scale.isNone then none
  if (field? j "significant").isSome && significant.isNone then none
  pure { scale, significant, mode, minimum := nat? j "minimum" }

/-- How a codec writes (D79): a precision for every dimension, `fraction`, or one per dimension with `*` for the
others. -/
def writeOf (n : Notation) (w : Json) : Except String Notation := do
  let isPrecision (j : Json) := (field? j "scale").isSome || (field? j "significant").isSome
  let one (n : Notation) (key : Option String) (j : Json) : Except String Notation :=
    match j, key with
    | .str "fraction", some k => pure { n with fractionsBy := n.fractionsBy ++ [k] }
    | .str "fraction", none => pure { n with fractions := true }
    | j, key => match precisionOf j, key with
      | some p, some k => pure { n with precisionBy := n.precisionBy ++ [(k, p)] }
      | some p, none => pure { n with precision := some p }
      | none, _ => throw s!"write {j.compress}"
  match w with
  | .null => pure n
  | .obj kv => if isPrecision w then one n none w else
    kv.toList.foldlM (fun n (k, j) => one n (if k == "*" then none else some k) j) n
  | j => one n none j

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

/-- A codec's notation from its options (`write`, and the earlier `precision` and `fractions`). -/
def notationOf (j : Json) : Except String Notation := do
  let n : Notation := {}
  let n := match str? j "decimal" with | some d => { n with decimal := d.front } | none => n
  let n := match str? j "group" with | some g => { n with group := if g.isEmpty then none else some g.front } | none => n
  let n := if str? j "grouping" == some "indian" then { n with grouping := .indian } else n
  let n := match str? j "space" with | some s => { n with space := s } | none => n
  let n := if str? j "position" == some "before" then { n with position := .before } else n
  let n := if str? j "negative" == some "parentheses" then { n with negative := .parentheses } else n
  let n ← writeOf n (j.getObjValD "write")
  -- the vendored codecs' form: a precision for every dimension, fractions
  let n ← match j.getObjValD "precision" with
    | .null => pure n
    | p => match precisionOf p with
      | some q => pure { n with precision := some q }
      | none => throw s!"precision {p.compress}"
  let n := if bool? j "fractions" == some true then { n with fractions := true } else n
  let n := match j.getObjVal? "unit" with
    | .ok (.str "base") => { n with unit := .base }
    | .ok (.str "compact") => { n with unit := .compact }
    | .ok (.obj kv) => { n with unit := .preferred (kv.toList.map fun (k, v) => (k, match v with
        | .str t => [t]
        | .arr ts => ts.toList.filterMap (·.getStr?.toOption)
        | _ => [])) }
    | _ => n
  let n := match j.getObjVal? "read" with
    | .ok (.str "strict") => { n with read := Reading.strict }
    | .ok r@(.obj _) => { n with read := readingOf Reading.lenient r }
    | _ => n
  pure n

/-- The specification's codecs (codecs.json, codec-rules.json), by name: their entries. -/
def codecsOf (root : System.FilePath) : IO (Std.HashMap String Json) := do
  let mut out : Std.HashMap String Json := {}
  for file in ["codecs.json", "codec-rules.json"] do
    let .obj cs := (← readJson (root / "spec" / file)) | throw (IO.userError s!"{file}: no codecs")
    for (name, entry) in cs.toList do
      if name != "about" then out := out.insert name entry
  return out

/-- A case's codec options: the codec's, and the case's own for what the codec does not state (D79). -/
def caseOptions (o c : Json) : Json :=
  match o.getObjValD "options", c.getObjValD "options" with
  | .obj a, .obj b => Json.obj (b.toList.foldl (fun m (k, v) => if (a.get? k).isSome then m else m.insert k v) a)
  | .null, b => b
  | a, _ => a

/-! ## Arguments -/

def isDate (t : String) : Bool :=
  t.length == 10 && (t.toList.zipIdx.all fun (c, i) => if i == 4 || i == 7 then c == '-' else c.isDigit)

/-- An argument as read: its dimension and its kind, known at run time. -/
abbrev Arg := Quantity.Decoded

/-- An argument's quantity, its kind dropped: for the operations whose result has none. -/
def plain (a : Arg) : Quantity.Some := ⟨a.1, a.2.2.forget⟩

/-- The kind the arguments of an operation of one kind share, through the library's gateway (`AnyKind.join`):
refused for two kinds named. An argument of another dimension is left to the operation's own refusal. -/
def joinedKind (xs : List Arg) : Run (Option String) := do
  let some k := xs.head?.map (·.1) | return none
  let same : List (Quantity.AnyKind k) := xs.filterMap fun a => if h : a.1 = k then some (h ▸ a.2) else none
  match Quantity.AnyKind.join same with
  | some ⟨κ, _⟩ => return κ
  | none => early "refused"

/-- A quantity of a run-time kind. -/
def tagged (kind : Option String) (x : Quantity.Some) : Arg :=
  match kind with
  | none => ⟨x.1, none, x.2⟩
  | some s => ⟨x.1, some s, x.2.asKind s⟩

/-- A text read by the argument codec: a symbol the specification names and the library lacks is `unsupported`, any
other text it cannot read `malformed`. -/
def readArg (env : Env) (t : String) : Run Quantity.Decoded :=
  match decode env.args t with
  | .ok x => pure x
  | .error m =>
    if t.contains 'π' || isDate t then early "unsupported" else
    -- a symbol of the specification this library's vocabulary lacks
    let unit := " ".intercalate ((t.splitOn " ").drop 1)
    let unknown := m == .unknownSymbol && (env.known.contains unit || (unit.splitOn "/").any env.known.contains)
    early (if unknown then "unsupported" else "malformed")

def unitArg (env : Env) (sym : String) : Run Quantity.Some :=
  if sym == "1" || sym.isEmpty then pure ⟨Dimension.one, Quantity.make 1 ⟨QUnit'.one, rfl⟩⟩ else plain <$> readArg env s!"1 {sym}"


/-- A positive rational from its text, `p` or `p/q` (`p` a decimal). -/
def modeArg (c : Json) : Run RoundingMode :=
  match str? c "mode" with
  | some m => match modeOf m with
    | some r => pure r
    | none => early "malformed"
  | none => early "malformed"

def value {α : Type} : Outcome α → Run α
  | .ok a => pure a
  | .error e => early (Json.str (reasonText e))

def one : Quantity.Some := ⟨Dimension.one, Quantity.make 1 ⟨QUnit'.one, rfl⟩⟩

/-- A rounding's scale: a natural number; a negative one or a text is not held yet. -/
def scaleArg (c : Json) : Run Nat :=
  match nat? c "scale" with
  | some n => pure n
  | none => match c.getObjValD "scale" with
    | .num n => if n.exponent > 0 && n.mantissa % 10 ^ n.exponent != 0 then early "out-of-domain"
      else gap "a negative scale"
    -- a scale past any JSON number, as a decimal text
    | .str t => match t.toNat? with | some n => pure n | none => early "malformed"
    | _ => early "malformed"

mutual
/-- An argument: a text; `{of, in}`, that quantity in the unit `in` × its base unit; `{digits, exponent, unit}`;
`{op, args, …}`, an expression; a complex value is unsupported. -/
partial def argAny (env : Env) : Json → Run Arg
  | .str t => readArg env t
  | j => do
    if (field? j "re").isSome then early "unsupported"
    if let some kind := str? j "kind" then
      let ⟨k, _, x⟩ ← argAny env ((field? j "value").getD .null)
      return ⟨k, some kind, x.forget.asKind kind⟩
    if let some op := str? j "op" then return ← exprOf env op j
    if let some t := str? j "of" then
      let ⟨k, _, x⟩ ← readArg env t
      let some f := ratOf ((str? j "in").getD "1") | gap s!"unit factor {j.compress}"
      if h : 0 < f then
        let u : QUnit k := ⟨⟨k, f, h⟩, rfl⟩
        match x.convert u with
        | .ok y => return ⟨k, _, y⟩
        | .error _ => gap s!"{t} has no decimal amount in {j.compress}"
      else gap s!"unit factor not positive {j.compress}"
    if let some d := str? j "digits" then
      let some e := int? j "exponent" | gap "exponent"
      let ⟨k, u⟩ ← unitArg env ((str? j "unit").getD "")
      let neg := d.startsWith "-"
      let some n := digitsValue (if neg then (d.drop 1).toString else d) | gap s!"digits {d}"
      let m : Int := if neg then -(n : Int) else n
      return ⟨k, none, ← value (Quantity.make? m e u.qunit)⟩
    gap s!"argument {j.compress}"

partial def argOf (env : Env) (j : Json) : Run Quantity.Some := plain <$> argAny env j

partial def exprOf (env : Env) (op : String) (j : Json) : Run Arg := do
  let .ok (.arr as) := j.getObjVal? "args" | gap "expression without args"
  let axs ← as.toList.mapM (argAny env)
  -- an operation of one kind keeps the kind its arguments share (refused for two); the others give none
  let kind ← if ["sum", "subtract", "round", "convertRounded"].contains op then joinedKind axs else pure none
  return tagged kind (← exprValue env op j (axs.map plain))

partial def exprValue (env : Env) (op : String) (j : Json) (xs : List Quantity.Some) : Run Quantity.Some := do
  let refined (a b : Quantity.Some) : Run (Quantity a.1) :=
    match Quantity.Some.refine b a.1 with | some y => pure y | none => early "refused"
  match op, xs with
  | "multiply", [a, b] => pure ⟨_, a.2.mul b.2⟩
  | "divide", [a, b] => return ⟨_, ← value (a.2.divide b.2)⟩
  | "sum", [a, b] => return ⟨_, a.2 + (← refined a b)⟩
  | "subtract", [a, b] => return ⟨_, a.2 - (← refined a b)⟩
  | "pow", [a] => do
    let some n := int? j "n" | early "unsupported"
    return ⟨_, ← value (a.2.pow n)⟩
  | "round", [a, q] => return ⟨_, ← value (a.2.round (← refined a q) (← modeArg j))⟩
  | "ratio", [a, b] => return ⟨Dimension.one, Quantity.make (← value (a.2.ratio (← refined a b))) ⟨QUnit'.one, rfl⟩⟩
  | "convertRounded", [a] => do
    let w ← unitArg env ((str? j "unit").getD "")
    let some x := Quantity.Some.refine a w.1 | early "refused"
    let mode ← modeArg j
    if let some qt := field? j "quantum" then
      let some q := Quantity.Some.refine (← argOf env qt) w.1 | early "refused"
      return ⟨_, ← value (x.convertRoundedTo q mode)⟩
    return ⟨_, ← value (x.convertRounded w.2.qunit (← scaleArg j) mode)⟩
  | "ratioRounded", [a, b] => do
    let y ← refined a b
    let mode ← modeArg j
    let d ← if let some qt := field? j "quantum" then do
        let some q := Quantity.Some.refine (← argOf env qt) Dimension.one | early "refused"
        value (a.2.ratioRoundedTo y q.amount mode)
      else value (a.2.ratioRounded y (← scaleArg j) mode)
    return ⟨Dimension.one, Quantity.make d ⟨QUnit'.one, rfl⟩⟩
  | "divideRounded", [a, b] => do
    let target ← match str? j "unit" with
      | none => pure none
      | some u => do
        let w ← unitArg env u
        match Quantity.Some.refine w (a.1.div b.1) with
        | some w => pure (some w.qunit)
        | none => early "refused"
    let mode ← modeArg j
    if let some qt := field? j "quantum" then
      let some q := Quantity.Some.refine (← argOf env qt) (a.1.div b.1) | early "refused"
      return ⟨_, ← value (a.2.divideRoundedTo b.2 q mode)⟩
    let scale ← scaleArg j
    match target with
    | none => return ⟨_, ← value (a.2.divideRounded b.2 ⟨QUnit'.base _, rfl⟩ scale mode)⟩
    | some u => return ⟨_, ← value (a.2.divideRounded b.2 u scale mode)⟩
  | op, _ => gap s!"expression {op}"
end

/-! ## Operations -/

/-- A scalar: a JSON number (its decimal), a decimal text; `none` for `NaN` and the infinities, which are no number. -/
def scalarArg : Json → Run (Option Decimal)
  | .num n => pure (some (Decimal.make n.mantissa (-(n.exponent : Int))))
  | .str t =>
    if ["NaN", "Infinity", "-Infinity"].contains t then pure none
    else match Decimal.parse? t with | some d => pure (some d) | none => early "malformed"
  | _ => early "malformed"

def conventionArg (c : Json) : Run Quantity.Quantity.Convention :=
  match str? c "convention" with
  | none | some "floored" => pure Quantity.Quantity.Convention.floored
  | some "truncated" => pure Quantity.Quantity.Convention.truncated
  | some "euclidean" => pure Quantity.Quantity.Convention.euclidean
  | some _ => early "malformed"

def same (a b : Quantity.Some) (f : {k : Dimension} → Quantity k → Quantity k → Json) : Json :=
  match Quantity.Some.refine b a.1 with | some y => f a.2 y | none => "refused"

/-! ## Dimensions and units, read as such -/

/-- A terminating rational as plain decimal digits (`1609.344`), else `none`. -/
def decimalText? (q : Rat) : Option String :=
  let rec strip (n p : Nat) (fuel : Nat) : Nat × Nat := match fuel with
    | 0 => (n, 0)
    | f + 1 => if n % p == 0 && n > 1 then let (m, k) := strip (n / p) p f; (m, k + 1) else (n, 0)
  let (r2, a) := strip q.den 2 q.den
  let (r5, b) := strip r2 5 q.den
  if r5 != 1 then none else
  let s := max a b
  let n := q.num.natAbs * 10 ^ s / q.den
  let digits := toString n
  let body := if s == 0 then digits else
    let padded := String.ofList (List.replicate (s + 1 - min (s + 1) digits.length) '0') ++ digits
    let k := padded.length - s
    s!"{(padded.take k).toString}.{(padded.drop k).toString}"
  some (if q.num < 0 then "-" ++ body else body)

/-- `k` when `q = 10^k`, `k ≠ 0`. -/
def tenPower? (q : Rat) : Option Int :=
  let pow10 (n : Nat) : Option Nat :=
    let t := toString n
    if t.length > 1 && t.startsWith "1" && (t.drop 1).all (· == '0') then some (t.length - 1) else none
  if q.den == 1 && q.num > 0 then (pow10 q.num.natAbs).map Int.ofNat
  else if q.num == 1 then (pow10 q.den).map fun k => -(k : Int) else none

def unitJson (u : QUnit') : Json := Json.mkObj [("dimension", dimText u.dimension), ("factor", ratText u.factor)]

/-- A unit's text: its dimension, then its factor (`m×10^3`, `m×1609.344`, `m·s^-1×5/18`). -/
def unitText (u : QUnit') : String :=
  let f := u.factor
  let tail := if f == 1 then "" else match tenPower? f with
    | some k => s!"×10^{k}"
    | none => s!"×{(decimalText? f).getD (ratText f)}"
  dimText u.dimension ++ tail

/-- A rational exponent (`m^3/2`): beyond integer exponents. -/
def rationalExponent (t : String) : Bool :=
  (t.splitOn "·").any fun e => match e.splitOn "^" with
    | [_, x] => match x.splitOn "/" with
      | [p, q] => !q.isEmpty && q.all Char.isDigit && !p.isEmpty && (p.dropWhile (· == '-')).all Char.isDigit
      | _ => false
    | _ => false

def dimensionArg (t : String) : Run Dimension := do
  if rationalExponent t then early "unsupported"
  let some k := Dimension.parse t | early "refused"
  pure k

partial def unitOfArg (env : Env) : Json → Run QUnit'
  | .str "1" => pure QUnit'.one
  | .str t => match env.vocabulary.parseUnit t with
    | some u => pure u
    | none => if env.known.contains t then early "unsupported" else early "malformed"
  | j => do
    let .ok (.arr as) := j.getObjVal? "args" | early "malformed"
    match (str? j "op").getD "", as.toList with
    | "unitOf", [q] => do
      let x ← argOf env q
      if h : 0 < x.2.value then pure ⟨x.1, x.2.value, h⟩ else early "out-of-domain"
    | "unitMultiply", [a, b] => return (← unitOfArg env a).mul (← unitOfArg env b)
    | "unitDivide", [a, b] => return (← unitOfArg env a).div (← unitOfArg env b)
    | "unitPow", [a] => do
      let some n := int? j "n" | early "unsupported"
      return (← unitOfArg env a).pow n
    | op, _ => gap s!"unit expression {op}"

/-- The operations on dimensions and units, their arguments read as such. -/
def unitOps : List String := ["dimension", "exponent", "scale", "dimensionProduct", "dimensionEquals", "unitText",
  "unitEquals", "unitPow", "unitOf", "unitMultiply", "unitDivide", "refineUnit", "hasDimension", "refine",
  "canonicalText", "isMultipleOf"]

def operateUnits (env : Env) (c : Json) : Run Json := do
  let op := (str? c "op").getD ""
  let .ok (.arr as) := c.getObjVal? "args" | gap "no args"
  let text := (str? c "text").getD ""
  match op, as.toList with
  | "dimension", [] => do
    if let .ok (.obj es) := c.getObjVal? "exponents" then
      let entries ← es.toList.mapM fun (n, e) => match e.getInt? with
        | .ok x => if validName n then pure (n, x) else early "refused"
        | .error _ => early "unsupported"
      return Json.mkObj [("dimension", dimText (Dimension.ofEntries entries))]
    return Json.mkObj [("dimension", dimText (← dimensionArg text))]
  | "exponent", [] => return Lean.toJson ((← dimensionArg text).exp ((str? c "base").getD ""))
  | "scale", [] => match text.toInt? with
    | some n => pure (Lean.toJson n)
    | none => early "out-of-domain"
  | "dimensionProduct", ds => do
    let ks ← ds.mapM fun d => match d with | .str t => dimensionArg t | _ => early "malformed"
    return Json.mkObj [("dimension", dimText (ks.foldl Dimension.mul Dimension.one))]
  | "dimensionEquals", [.str a, .str b] => return Lean.toJson ((← dimensionArg a) == (← dimensionArg b))
  | "unitText", [u] => return Json.mkObj [("text", unitText (← unitOfArg env u))]
  | "unitEquals", [a, b] =>
    -- a unit never equals what is not one (a typed host cannot even ask)
    if (field? b "foreign").isSome then pure (Lean.toJson false) else
    return Lean.toJson ((← unitOfArg env a) == (← unitOfArg env b))
  | "unitPow", [_] | "unitOf", [_] | "unitMultiply", [_, _] | "unitDivide", [_, _] => return unitJson (← unitOfArg env c)
  | "refineUnit", [u] => do
    let w ← unitOfArg env u
    let k ← dimensionArg ((str? c "dimension").getD "")
    if w.dimension == k then pure (unitJson w) else early "refused"
  | "hasDimension", [q] => do
    let x ← argOf env q
    return Lean.toJson (x.1 == (← dimensionArg ((str? c "dimension").getD "")))
  | "refine", [q] => do
    let x ← argOf env q
    let k ← dimensionArg ((str? c "dimension").getD "")
    if x.1 == k then pure (valueJson x.2) else early "refused"
  | "canonicalText", [q] => do
    let x ← argOf env q
    let v := x.2.value
    let amount := (decimalText? v).getD (ratText v)
    return Json.mkObj [("text", if x.1 == Dimension.one then amount else s!"{amount} {dimText x.1}")]
  | "isMultipleOf", [a, b] => do
    let ax ← argAny env a
    let ay ← argAny env b
    let (x, y) := (plain ax, plain ay)
    if x.1 != y.1 then early "refused"
    discard <| joinedKind [ax, ay]
    if y.2.value ≤ 0 then early "out-of-domain"
    return Lean.toJson ((x.2.value / y.2.value).den == 1)
  | op, _ => gap s!"{op} arguments"

/-- A vocabulary a codec declares, its symbols naming kinds (D89); none declared, the one given. -/
def declaredVocabulary (dflt : Vocabulary) (decl : Json) : Run Vocabulary := do
  -- a vocabulary of its own: its declaration, its symbols naming kinds (D89)
  match decl with
    | .null => pure dflt
    | .arr ds => do
      let mut defs : Array (String × List (String × Factor)) := #[]
      let mut kinds : Array (String × String) := #[]
      for d in ds do
        let .arr #[.str key, .arr us] := d | early "malformed"
        let mut syms : Array (String × Factor) := #[]
        for u in us do
          let .arr xs := u | early "malformed"
          let some (Json.str sym) := xs[0]? | early "malformed"
          let some f := xs[1]? | early "malformed"
          -- a definition the host fails to read: the host's own failure, as it is (D75)
          if (f.getObjValD "host") != .null then early (Json.mkObj [("propagates", "the host's own failure")])
          let some fac := factorOf f | early "malformed"
          syms := syms.push (sym, fac)
          if let some (Json.str k) := xs[2]? then kinds := kinds.push (sym, k)
        defs := defs.push (key, syms.toList)
      match vocabulary defs.toList >>= (·.withKinds kinds.toList) with
      | .ok v => pure v
      | .error _ => early "malformed"
    | _ => early "malformed"

/-- A vocabulary as the specification shows it: each symbol's unit as text, the symbol writing each unit a codec
chooses unnamed (the base unit, powers of ten: TV4, D78), the kinds its symbols name (D89). -/
def vocabularyJson (v : Vocabulary) : Json := Id.run do
  let mut writes : Array (String × Json) := #[]
  for (t, u) in Writer.names v do
    if (u.factor == 1 || (tenPower? u.factor).isSome) && !writes.any (·.1 == unitText u) then writes := writes.push (unitText u, Json.str t)
  -- each spelling of a micro sign reads (the micro sign, the Greek mu): both are the vocabulary's symbols
  let spellings := v.jargon.flatMap fun (t, u) =>
    let o := if t.contains 'µ' then t.replace "µ" "μ" else t.replace "μ" "µ"
    if o != t && (v.unit? o).isNone then [(t, u), (o, u)] else [(t, u)]
  Json.mkObj ([("units", Json.mkObj (spellings.map fun (t, u) => (t, Json.str (unitText u)))),
    ("writes", Json.mkObj writes.toList)] ++
    (if v.kinds.isEmpty then [] else [("kinds", Json.mkObj (v.kinds.map fun (t, k) => (t, Json.str k)))]))

/-- A codec of the runner: one codec, or an encoder and a decoder paired (D68, D74). -/
inductive Coder where
  | one (c : Codec)
  | two (p : Paired)

def Coder.encode : Coder → Quantity k κ → Except WriteReason String
  | .one c, x => Quantity.encode c x
  | .two p, x => p.encode x

def Coder.decode : Coder → String → Except ReadReason Quantity.Decoded
  | .one c, t => Quantity.decode c t
  | .two p, t => p.decode t

/-- The options a case's codec writes and reads with: its own over the codec's; a pair's, its writer's with its
reader's reading (D68). -/
def entryOptions (env : Env) (entry c : Json) : Json :=
  let entry := match (entry.getObjValD "pair").getArr? with
    | .ok #[.str w, .str r] =>
      let writing := match (env.codecs.getD w .null).getObjValD "options" with
        | .obj kv => Json.obj (kv.erase "read")
        | o => o
      let options := match ((env.codecs.getD r .null).getObjValD "options").getObjValD "read" with
        | .null => writing
        | read => writing.setObjVal! "read" read
      entry.setObjVal! "options" options
    | _ => entry
  caseOptions entry c

/-- The codec a case names, with the case's own options for what it does not state; a codec the specification
declares invalid must be refused by the library. -/
def coderNamed (env : Env) (name : String) (c : Json) : Run Coder := do
  let some entry := env.codecs.get? name | gap s!"codec {name}"
  let opts := entryOptions env entry c
  let v ← declaredVocabulary env.vocabulary (entry.getObjValD "vocabulary")
  let invalid := (entry.getObjValD "valid") == Json.bool false
  let n ← match notationOf opts with
    | .ok n => pure n
    | .error e => if invalid then early "malformed" else gap s!"options {e}"
  let k ← match codec v n with
    | .ok k => if invalid then gap s!"codec {name} accepted, invalid" else pure k
    | .error e => if invalid then early "malformed" else gap s!"codec {name}: {e}"
  if (field? entry "pair").isNone then return .one k
  -- a pair: the decoder reads with its own vocabulary where it has one, with the writer's marks
  let dv ← declaredVocabulary v (entry.getObjValD "decoderVocabulary")
  -- the decoder only reads: no unit of the writer's to choose among its symbols
  let some d := (codec dv { n with unit := .base }).toOption | early "malformed"
  match pair k.encoder d.decoder with
  | .ok p => pure (.two p)
  | .error _ => early "malformed"

def coderFor (env : Env) (c : Json) : Run Coder := do
  let some name := str? c "codec" | early "malformed"
  coderNamed env name c

def writeJson : Except WriteReason String → Json
  | .ok t => Json.mkObj [("text", t)]
  | .error e => Json.str e.name

/-! ## Points: temperatures on the specification's scales -/

/-- A term of an operation: a quantity, or a point on a scale. -/
inductive Term where
  | q (x : Quantity.Some)
  | p (x : Point kelvin)

def pointJson (p : Point kelvin) : Json :=
  Json.mkObj [("dimension", "K"), ("point", true), ("value", ratText p.absolute.value)]

def pointSymbol (env : Env) (t : String) : Option (Scale kelvin) := do
  let u ← (t.splitOn " ").getLast?
  env.scales.lookup u

/-- A point read: its amount in the scale's degrees (`-160/9 °C`); below the scale's lowest, `out-of-domain`. -/
def pointOf (env : Env) (sc : Scale kelvin) (t : String) : Run (Point kelvin) := do
  let amount := " ".intercalate (t.splitOn " ").dropLast
  let ⟨k, _, x⟩ ← readArg env s!"{amount} K"
  if k != kelvin then early "malformed"
  have h := Rat.mul_pos sc.unit.1.pos x.unit.pos
  value (Point.ofOffset? sc (Quantity.make x.amount ⟨⟨kelvin, sc.unit.1.factor * x.unit.factor, h⟩, rfl⟩))

def termOf (env : Env) : Json → Run Term
  | .str t => match pointSymbol env t with
    | some sc => return .p (← pointOf env sc t)
    | none => return .q (plain (← readArg env t))
  | j => return .q (← argOf env j)

/-- A point's amount on its scale as text: decimal digits, or `p/q`. -/
def pointText (p : Point kelvin) (sc : Scale kelvin := p.scale) : String :=
  let a := (p.absolute.value - sc.origin.value) / sc.unit.1.factor
  s!"{(decimalText? a).getD (ratText a)} {sc.symbol}"

/-- An operation with a point, or into a point unit: `none` when none is involved. The affine rules: a point plus
or minus a temperature difference is a point, a point minus a point a difference; points compare with points;
nothing else combines a point. A quantity converted into a point unit is a difference in its degrees. -/
def operatePoints (env : Env) (c : Json) (as : List Json) : Option (Run Json) :=
  let unitP := (str? c "unit").bind (env.scales.lookup ·)
  let hasPoint := as.any fun a => match a with | .str t => (pointSymbol env t).isSome | _ => false
  if !hasPoint && unitP.isNone then
    if (str? c "op") == some "pointText" then some (early "refused") else none
  else some do
  let ts ← as.mapM (termOf env)
  let temp (x : Quantity.Some) : Run (Quantity kelvin) :=
    match Quantity.Some.refine x kelvin with | some d => pure d | none => early "refused"
  let sign (o : Ordering) : Json := Lean.toJson (match o with | .lt => (-1 : Int) | .eq => 0 | .gt => 1)
  let abs (p : Point kelvin) : Rat := p.absolute.value
  match (str? c "op").getD "", ts with
  | "sum", [.p p, .q d] | "sum", [.q d, .p p] => return outcomeJson (p.translate (← temp d)) pointJson
  | "subtract", [.p p, .q d] => return outcomeJson (p.translate (-(← temp d))) pointJson
  | "subtract", [.p p, .p q] => pure (valueJson (Point.difference p q))
  | "compare", [.p p, .p q] => pure (sign (p.absolute.compareValue q.absolute))
  | "min", [.p p, .p q] => pure (pointJson (if abs q < abs p then q else p))
  | "max", [.p p, .p q] => pure (pointJson (if abs p < abs q then q else p))
  | "isLessThan", [.p p, .p q] => pure (Lean.toJson (decide (abs p < abs q)))
  | "isLessThanOrEqualTo", [.p p, .p q] => pure (Lean.toJson (decide (abs p ≤ abs q)))
  | "isGreaterThan", [.p p, .p q] => pure (Lean.toJson (decide (abs q < abs p)))
  | "isGreaterThanOrEqualTo", [.p p, .p q] => pure (Lean.toJson (decide (abs q ≤ abs p)))
  | "clamp", [.p p, .p lo, .p hi] =>
    if abs hi < abs lo then early "out-of-domain"
    pure (pointJson (if abs p < abs lo then lo else if abs hi < abs p then hi else p))
  | "between", [.p p, .p lo, .p hi] =>
    pure (Lean.toJson (decide (abs lo ≤ abs p ∧ abs p ≤ abs hi)))
  | "write", ts => do
    let text (p : Point kelvin) (sc : Scale kelvin) : Json :=
      let a := (p.absolute.value - sc.origin.value) / sc.unit.1.factor
      match decimalText? a with
      | some d => Json.str s!"{d} {sc.symbol}"
      | none => "non-terminating"
    match str? c "policy", unitP with
    | some "as-given", _ => match ts with
      | [.p p] => let t := text p p.scale; pure (if let .str _ := t then (if t == "non-terminating" then t else Json.mkObj [("text", t)]) else t)
      | _ => early "refused"
    | some "one-unit", some sc => do
      let mut texts : Array Json := #[]
      for t in ts do
        let .p p := t | early "refused"
        let x := text p sc
        if x == "non-terminating" then return x
        texts := texts.push x
      pure (Json.mkObj [("texts", Json.arr texts)])
    | _, _ => early "refused"
  | "pointText", [.p p] => match unitP with
    | some sc => pure (Json.mkObj [("text", pointText p sc)])
    | none => if (str? c "unit").isSome then early "refused" else pure (Json.mkObj [("text", pointText p)])
  | "convert", [.p p] => match unitP with
    | some sc => pure (outcomeJson (p.convert sc) pointJson)
    | none => early "refused"
  | "convert", [.q x] => match unitP with
    | some sc => return outcomeJson ((← temp x).convert sc.unit) valueJson
    | none => early "refused"
  | "convertRounded", [.p p] => do
    let some sc := unitP | early "refused"
    let mode ← modeArg c
    let n ← scaleArg c
    pure (outcomeJson (p.convertRounded sc n mode) pointJson)
  | "convertRounded", [.q x] => do
    let some sc := unitP | early "refused"
    let x ← temp x
    let mode ← modeArg c
    let n ← scaleArg c
    pure (outcomeJson (x.convertRounded sc.unit n mode) valueJson)
  | _, _ => early "refused"

/-- The host capabilities a case may require (D91) that Lean lacks: `Std.Time.Duration` is always finite. -/
def hostLacks : List String := ["unbounded-duration"]

/-- The operations of one kind (VIM 1.2): two kinds named among the operands are refused. -/
def kindKeepingOps : List String := ["sum", "subtract", "compare", "min", "max", "ratio", "round", "allocate",
  "sumAll", "ratioRounded", "remainder", "divideAndRemainder", "isLessThan", "isLessThanOrEqualTo", "isGreaterThan",
  "isGreaterThanOrEqualTo", "clamp", "between", "equalsWithin", "isMultipleOf"]

partial def operate (env : Env) (c : Json) : Run Json := do
  let op := (str? c "op").getD ""
  let .ok (.arr as) := c.getObjVal? "args" | gap "no args"
  if (field? c "scale").isSome && (field? c "quantum").isSome then early "malformed"
  -- a result written under the case's policy: in the left operand's unit, or in the unit the case names
  if let some policy := str? c "write" then
    -- the exact result, written in the unit after (a unit with no finite decimal of it is written as a fraction)
    let out ← operate env (match c with | .obj kv => .obj ((kv.erase "write").erase "unit") | j => j)
    let (some dt, some vt) := (str? out "dimension", str? out "value") | return out
    let some v := ratOf vt | return out
    let d ← dimensionArg dt
    let sym := match policy, as[0]? with
      | "left-operand", some (Json.str t) => " ".intercalate ((t.splitOn " ").drop 1)
      | _, _ => (str? c "unit").getD ""
    -- its kind (D88): the one its operands share where the operation keeps it, else none
    let kind ← if kindKeepingOps.contains op then
        joinedKind (← as.toList.mapM (argAny env))
      else pure none
    let some u := env.vocabulary.parseUnit sym | early "refused"
    if u.dimension != d then early "refused"
    if let some kd := env.vocabulary.kindOf? sym then if kind != some kd then early "refused"
    return writeJson (amountIn (v / u.factor) sym (policy == "fractions"))
  if op == "declare" then
    let [d] := as.toList | early "malformed"
    return vocabularyJson (← declaredVocabulary env.vocabulary d)
  if op == "merge" then
    let [a, b] := as.toList | early "malformed"
    let va ← declaredVocabulary env.vocabulary a
    let vb ← declaredVocabulary env.vocabulary b
    match (c.getObjValD "codecs").getArr? with
    | .ok #[.str k1, .str k2] =>
      -- each declaration with its codec, merged when their notations are alike or one is plain (D68)
      let codecOn (v : Vocabulary) (k : String) : Run Codec := do
        let some entry := env.codecs.get? k | gap s!"codec {k}"
        let .ok n := notationOf (entryOptions env entry (Json.mkObj [])) | early "malformed"
        match codec v n with
        | .ok x => pure x
        | .error _ => early "malformed"
      let some m := (Codec.merge (← codecOn va k1) (← codecOn vb k2)).toOption | early "malformed"
      let first := m.vocabulary.bases.foldl (fun f n => if f == "" || n < f then n else f) ""
      let d := (Dimension.base? first).getD Dimension.one
      let probe := match encode m (Quantity.make (Decimal.make (-12345) (-1)) ⟨QUnit'.base d, rfl⟩) with
        | .ok t => t
        | .error e => e.name
      let reads := match decode m (if first == "" then "1e3" else s!"1e3 {first}") with
        | .ok ⟨_, _, x⟩ => valueJson x
        | .error e => Json.str e.name
      return ((vocabularyJson m.vocabulary).setObjVal! "probe" probe).setObjVal! "reads" reads
    | _ => match va.merge vb with
      | .ok v => return vocabularyJson v
      | .error _ => early "malformed"
  if op == "generate" then
    let [g] := as.toList | early "malformed"
    let bound (k : String) : Run (Option Quantity.Some) := match g.getObjValD k with
      | .str t => do pure (some (plain (← readArg env t)))
      | _ => pure none
    let lo ← bound "minimum"
    let hi ← bound "maximum"
    let unit ← match str? g "unit" with
      | some t => do pure (some (← unitArg env t))
      | none => pure none
    let codec ← match str? g "codec" with
      | some k => do
        match ← coderNamed env k (Json.mkObj [("options", g.getObjValD "options")]) with
        | .one x => pure (some x)
        | .two _ => gap "generate with a pair"
      | none => pure none
    -- the dimension the range names, else several: any quantity
    let named := (lo.map (·.1)).or ((hi.map (·.1)).or (unit.map (·.1)))
    let dims : List Dimension := match named, codec with
      | some d, _ => [d]
      | none, some x => (x.vocabulary.dimensions.take 3) ++ [Dimension.one]
      | none, none => [Dimension.one, SI.length, SI.time, (Dimension.parse "kg·m·s^-2").getD Dimension.one]
    let exMin := (g.getObjValD "exclusiveMinimum") == Json.bool true
    let exMax := (g.getObjValD "exclusiveMaximum") == Json.bool true
    for d in dims do
      let r : Within := ⟨d, lo.map (·.2.value), hi.map (·.2.value), exMin, exMax, unit.map (·.2.unit), codec⟩
      let xs := generate r
      if xs.isEmpty then early s!"nothing generated in {d.print}"
      for x in xs do
        if !r.holds x.value then early s!"generated {x.value}, outside the range"
        if let some u := unit then if x.unit != u.2.unit then early s!"generated {x.value}, in another unit"
        if let some c := codec then if !Within.writtenBy c x then early s!"generated {x.value}, not written"
    let mut range : List (String × Json) := []
    if let some k := str? g "codec" then range := range ++ [("codec", Json.str k)]
    if g.getObjValD "options" != .null then range := range ++ [("options", g.getObjValD "options")]
    if let some x := hi then range := range ++ [("exclusiveMaximum", Json.bool exMax), ("maximum", valueJson x.2)]
    if let some x := lo then range := range ++ [("exclusiveMinimum", Json.bool exMin), ("minimum", valueJson x.2)]
    if let some t := str? g "unit" then range := range ++ [("unit", Json.str t)]
    return Json.mkObj [("within", Json.mkObj range)]
  if op == "toDuration" || op == "fromDuration" then
    let [a] := as.toList | early "malformed"
    let x ← argOf env a
    let some t := x.refine SI.time | early "refused"
    if op == "toDuration" then
      return match SI.toDuration t with
        | .ok d => valueJson (SI.fromDuration d)
        | .error e => Json.str (toString e)
    -- a host's duration: its nanoseconds, as Std.Time holds them
    let ns := t.value * 1000000000
    if ns.den != 1 then early "malformed"
    return valueJson (SI.fromDuration (Std.Time.Duration.ofNanoseconds (Std.Time.Nanosecond.Offset.ofInt ns.num)))
  if op == "read" then
    let codec ← coderFor env c
    let [.str t] := as.toList | early "malformed"
    return match codec.decode t with
      | .ok ⟨_, _, x⟩ => valueJson x
      | .error m => Json.str m.name
  if let some r := operatePoints env c as.toList then return ← r
  if unitOps.contains op then return ← operateUnits env c
  -- a view of an operation's outcome: an option, or a result
  if op == "view" then
    let [inner] := as.toList | early "malformed"
    let got : Json ← try operate env inner catch
      | .early o => pure o
      | .gap why => throw (.gap why)
    let failed := match got with | .str r => r != "unsupported" | _ => false
    if got == "unsupported" then early "unsupported"
    return match str? c "view", failed with
      | some "option", true => Json.mkObj [("option", Json.null)]
      | some "option", false => Json.mkObj [("option", got)]
      | _, true => Json.mkObj [("failure", got)]
      | _, false => Json.mkObj [("success", got)]
  let axs ← as.toList.mapM (argAny env)
  -- the operations of one kind (VIM 1.2): two kinds named among the operands are refused, by the library's gateway
  if kindKeepingOps.contains op then discard <| joinedKind axs
  let xs := axs.map plain
  -- an argument with its kind, for the operations that write it (a value is written in a text of its kind, D88)
  let kindedAt (i : Nat) : Arg := axs.getD i ⟨Dimension.one, none, one.2⟩
  -- a result, then converted into the unit asked when the case gives one; refused first, before any other reason
  let thenIn {k : Dimension} (r : Outcome (Quantity k)) : Run Json := do
    let some sym := str? c "unit" | pure (outcomeJson r valueJson)
    let w ← unitArg env sym
    if h : w.1 = k then
      match r with
      | .error e => pure (Json.str (reasonText e))
      | .ok x => pure (outcomeJson (x.convert (h ▸ w.2.qunit)) valueJson)
    else pure "refused"
  match op, xs with
  | "sum", [a, b] => pure (same a b fun x y => valueJson (x + y))
  | "subtract", [a, b] => pure (same a b fun x y => valueJson (x - y))
  | "multiply", [a, b] => thenIn (.ok (a.2.mul b.2))
  | "divide", [a, b] => thenIn (a.2.divide b.2)
  | "pow", [a] => do
    let some n := int? c "n" | early "unsupported"
    thenIn (a.2.pow n)
  | "convert", [a] => do
    let w ← unitArg env ((str? c "unit").getD "")
    pure (match Quantity.Some.refine a w.1 with
      | some x => outcomeJson (x.convert w.2.qunit) valueJson | none => "refused")
  | "convertRounded", [a] => do
    let w ← unitArg env ((str? c "unit").getD "")
    let some x := Quantity.Some.refine a w.1 | pure "refused"
    let mode ← modeArg c
    if let some qt := field? c "quantum" then
      let q ← argOf env qt
      let some q := Quantity.Some.refine q w.1 | return "refused"
      return outcomeJson (x.convertRoundedTo q mode) valueJson
    let scale ← scaleArg c
    pure (outcomeJson (x.convertRounded w.2.qunit scale mode) valueJson)
  | "compare", [a, b] => pure (same a b fun x y => Lean.toJson (match x.compareValue y with
      | .lt => (-1 : Int) | .eq => 0 | .gt => 1))
  | "min", [a, b] => pure (same a b fun x y => valueJson (Quantity.min x y))
  | "max", [a, b] => pure (same a b fun x y => valueJson (Quantity.max x y))
  | "ratio", [a, b] => pure (same a b fun x y => outcomeJson (x.ratio y) fun d =>
      Json.mkObj [("dimension", "1"), ("value", ratText d.val)])
  | "round", [a, q] => do
    let mode ← modeArg c
    pure (same a q fun x y => outcomeJson (x.round y mode) valueJson)
  | "allocate", [a, q] => do
    -- ratios are naturals (a natural type, in this library): another number has no allocation
    let .ok (.arr rj) := c.getObjVal? "ratios" | early "malformed"
    let some y := Quantity.Some.refine q a.1 | pure "refused"
    let nat (j : Json) : Option Nat := match j with
      | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
      | .str t => t.toNat?
      | _ => none
    let some rs := rj.toList.mapM nat | pure "out-of-domain"
    return outcomeJson (a.2.allocate rs y) fun l => Json.arr (l.map valueJson).toArray
  | "split", [a, q] => do
    let some n := nat? c "parts" | gap "parts"
    pure (same a q fun x y => outcomeJson (x.split n y) fun l => Json.arr (l.map valueJson).toArray)
  | "sumAll", [] => do
    -- the sum of nothing: zero in the unit given, none without one
    let some sym := str? c "unit" | early "out-of-domain"
    let ⟨_, u⟩ ← unitArg env sym
    pure (valueJson (Quantity.sumIn u.qunit ([] : List (Quantity _))))
  | "sumAll", a :: rest => do
    let some ys := rest.mapM (Quantity.Some.refine · a.1) | pure "refused"
    let totals := (orders (a.2 :: ys)).filterMap fun
      | x :: zs => some (valueJson (x.sumAll zs))
      | [] => none
    pure (if totals.all (· == totals.headD .null) then totals.headD .null else "order-dependent")
  | "encode", [x] => do
    let codec ← coderFor env c
    -- a codec states how it writes (D79), or the case does
    let name := (str? c "codec").getD ""
    let some entry := env.codecs.get? name | early "malformed"
    let opts := entryOptions env entry c
    if [opts.getObjValD "write", opts.getObjValD "precision", opts.getObjValD "fractions"].all (· == .null) then
      early "malformed"
    -- the quantity read by the codec `from` names: its own options, the case's when it is the codec written with
    let x ← match str? c "from", as[0]? with
      | some k, some (Json.str t) => do
        let reader ← coderNamed env k (if k == name then c else Json.mkObj [])
        match reader.decode t with
        | .ok y => pure y
        | .error _ => early "malformed"
      | _, _ => pure (kindedAt 0)
    return match codec.encode x.2.2 with
      | .ok t => Json.mkObj [("text", t)]
      | .error m => Json.str m.name
  | "compact", [_] => pure (writeJson (compactText env.vocabulary (kindedAt 0).2.2))
  | "write", xs => do
    let written (j : Json) : String := match j with
      | .str t => " ".intercalate ((t.splitOn " ").drop 1)
      | _ => ""
    match str? c "policy", xs with
    | some "compact", [_] => pure (writeJson (compactText env.vocabulary (kindedAt 0).2.2))
    | some "as-given", [_] => pure (writeJson (textIn env.vocabulary (written as[0]!) (kindedAt 0).2.2))
    | some "one-unit", _ => do
      let some sym := str? c "unit" | early "malformed"
      let mut texts : Array Json := #[]
      for x in axs do
        match textIn env.vocabulary sym x.2.2 with
        | .ok t => texts := texts.push (Json.str t)
        | .error e => return Json.str e.name
      pure (Json.mkObj [("texts", Json.arr texts)])
    | p, _ => gap s!"write policy {p}"
  | "roundTrip", [a] => do
    let codec ← coderFor env c
    let some entry := env.codecs.get? ((str? c "codec").getD "") | early "malformed"
    let opts := entryOptions env entry c
    if [opts.getObjValD "write", opts.getObjValD "precision", opts.getObjValD "fractions"].all (· == .null) then
      early "malformed"
    pure (match codec.encode (kindedAt 0).2.2 with
      | .ok t => match codec.decode t with
        | .ok ⟨k, _, y⟩ => if k == a.1 && y.value == a.2.value then valueJson y else "refused"
        | .error _ => "refused"
      | .error _ => "refused")
  | "sign", [a] => pure (Lean.toJson a.2.sign)
  | "isZero", [a] => pure (Lean.toJson a.2.isZero)
  | "isPositive", [a] => pure (Lean.toJson a.2.isPositive)
  | "isNegative", [a] => pure (Lean.toJson a.2.isNegative)
  | "abs", [a] => pure (valueJson a.2.abs)
  | "isLessThan", [a, b] => pure (same a b fun x y => Lean.toJson (decide (x < y)))
  | "isLessThanOrEqualTo", [a, b] => pure (same a b fun x y => Lean.toJson (decide (x ≤ y)))
  | "isGreaterThan", [a, b] => pure (same a b fun x y => Lean.toJson (decide (y < x)))
  | "isGreaterThanOrEqualTo", [a, b] => pure (same a b fun x y => Lean.toJson (decide (y ≤ x)))
  | "times", [a] => do
    match ← scalarArg (c.getObjValD "factor") with
    | none => pure "out-of-domain"
    | some d => pure (valueJson (a.2.timesDecimal d))
  | "ratioRounded", [a, b] => do
    let some y := Quantity.Some.refine b a.1 | pure "refused"
    let mode ← modeArg c
    if let some qt := field? c "quantum" then
      let q ← argOf env qt
      let some q := Quantity.Some.refine q Dimension.one | return "refused"
      return outcomeJson (a.2.ratioRoundedTo y q.amount mode) fun d => Json.mkObj [("dimension", "1"), ("value", ratText d.val)]
    let scale ← scaleArg c
    pure (outcomeJson (a.2.ratioRounded y scale mode) fun d =>
      Json.mkObj [("dimension", "1"), ("value", ratText d.val)])
  | "divideRounded", [a, b] => do
    -- to decimals of the unit given, the dimensionless one when empty, the base unit when none (D55); another
    -- dimension refuses first
    let target ← match str? c "unit" with
      | none => pure none
      | some u => do
        let w ← unitArg env u
        match Quantity.Some.refine w (a.1.div b.1) with
        | some w => pure (some w.qunit)
        | none => early "refused"
    let mode ← modeArg c
    if let some qt := field? c "quantum" then
      let q ← argOf env qt
      let some q := Quantity.Some.refine q (a.1.div b.1) | return "refused"
      return outcomeJson (a.2.divideRoundedTo b.2 q mode) valueJson
    let scale ← scaleArg c
    match target with
    | none => pure (outcomeJson (a.2.divideRounded b.2 ⟨QUnit'.base _, rfl⟩ scale mode) valueJson)
    | some u => pure (outcomeJson (a.2.divideRounded b.2 u scale mode) valueJson)
  | "remainder", [a, b] => do
    let cv ← conventionArg c
    pure (same a b fun x y => outcomeJson (x.remainder y cv) valueJson)
  | "divideAndRemainder", [a, b] => do
    let cv ← conventionArg c
    pure (same a b fun x y => outcomeJson (x.divideAndRemainder y cv) fun (q, r) =>
      Json.mkObj [("quotient", toString q), ("remainder", valueJson r)])
  | "decompose", [a] => do
    let .ok syms := c.getObjValAs? (List String) "units" | gap "units"
    let us ← syms.mapM (unitArg env)
    let some us := us.mapM (fun u => (Quantity.Some.refine u a.1).map (·.qunit)) | pure "refused"
    pure (outcomeJson (a.2.decompose us) fun l => Json.arr (l.map valueJson).toArray)
  | "partition", a :: bs => do
    let some ys := bs.mapM (Quantity.Some.refine · a.1) | pure "refused"
    pure (outcomeJson (a.2.partition ys) fun l => Json.arr (l.map valueJson).toArray)
  | "prorate", [a, q] => do
    let some y := Quantity.Some.refine q a.1 | pure "refused"
    let mode ← modeArg c
    let (some part, some whole) := (← scalarArg (c.getObjValD "part"), ← scalarArg (c.getObjValD "whole"))
      | pure "out-of-domain"
    pure (outcomeJson (a.2.prorate part whole y mode) valueJson)
  | "clamp", [a, lo, hi] => do
    let some l := Quantity.Some.refine lo a.1 | pure "refused"
    let some h := Quantity.Some.refine hi a.1 | pure "refused"
    pure (outcomeJson (a.2.clamp l h) valueJson)
  | "between", [a, lo, hi] => do
    let some l := Quantity.Some.refine lo a.1 | pure "refused"
    let some h := Quantity.Some.refine hi a.1 | pure "refused"
    pure (Lean.toJson (a.2.between l h))
  | "equalsWithin", [a, b, t] => do
    let some y := Quantity.Some.refine b a.1 | pure "refused"
    let some z := Quantity.Some.refine t a.1 | pure "refused"
    pure (outcomeJson (a.2.equalsWithin y z) Lean.toJson)
  | "equalsWithinRelative", [a, b, r] => do
    let relation ← match str? c "relation" with
      | none | some "approximately" => pure Quantity.Quantity.Relation.approximately
      | some "essentially" => pure .essentially
      | some _ => early "malformed"
    let some y := Quantity.Some.refine b a.1 | pure "refused"
    let some rate := Quantity.Some.refine r Dimension.one | pure "refused"
    let some rate := (Decimal.ofRat rate.value).toOption | gap "a rate with no decimal"
    pure (outcomeJson (a.2.equalsWithinRelative y rate relation) Lean.toJson)
  | "sumByDimension", xs => pure (Json.arr ((Quantity.sumByDimension xs).map fun s => valueJson s.2).toArray)
  | "product", xs => pure (valueJson (Quantity.productAll xs).2)
  | "canonical", [a] => pure (valueJson a.2.normalize)
  | op, _ => gap s!"{op}"

/-! ## Limit values: far forms and probes -/

/-- The normal form `q · 10^e` of a value: zero `0 · 10^0`; else `q`'s denominator coprime to 10, its numerator
not a multiple of 10 (quantity-spec `Limits.Far.norm`). -/
def farOf (v : Rat) : Rat × Int := Id.run do
  if v == 0 then return (0, 0)
  let c := max (Probes.val 2 v.den) (Probes.val 5 v.den)
  let q := v * ((10 ^ c : Nat) : Rat)
  let mut n := q.num.natAbs
  let mut z : Nat := 0
  while n % 10 == 0 do
    n := n / 10
    z := z + 1
  return (q / ((10 ^ z : Nat) : Rat), (z : Int) - (c : Int))

def probesJson (p : Probes.Probes) : Json :=
  let t (i : Int) : Json := Json.str (toString i)
  Json.mkObj [("sign", t p.sign), ("order", t p.order), ("leading", Json.str p.leading), ("nu2", t p.nu2),
    ("nu5", t p.nu5), ("unit2", t p.unit2), ("unit5", t p.unit5), ("lengthNum", t p.lengthNum),
    ("lengthDen", t p.lengthDen), ("residues", Json.arr (p.residues.map fun (q, r) => Json.mkObj [("prime", t q),
      ("residue", Json.str (match r with | some v => toString v | none => "∞"))]).toArray)]

/-- Whether a value answers a limit stated by its far form or its probes. -/
def answersLimit (limit got : Json) : Bool := Id.run do
  let some d := str? got "dimension" | return false
  let some v := (str? got "value").bind ratOf | return false
  if str? limit "dimension" != some d then return false
  if let some far := field? limit "far" then
    let (q, e) := farOf v
    let sign : Int := if q > 0 then 1 else if q < 0 then -1 else 0
    return str? far "sign" == some (toString sign) && str? far "num" == some (toString q.num.natAbs) &&
      str? far "den" == some (toString q.den) && str? far "exponent" == some (toString e)
  if let some probes := field? limit "probes" then
    if v == 0 then return false
    let .ok (.arr rs) := probes.getObjVal? "residues" | return false
    let primes := rs.toList.filterMap fun r => (str? r "prime").bind String.toNat?
    return (probesJson (Probes.ofRat v primes)).compress == probes.compress
  return false

/-! ## The run -/

def gunzip (path : System.FilePath) : IO String := do
  let out ← IO.Process.output { cmd := "gunzip", args := #["-c", path.toString] }
  if out.exitCode != 0 then throw (IO.userError s!"gunzip {path}: {out.stderr}")
  return out.stdout

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := "tools/spec/data"
  let reportPath := match args.dropWhile (· != "--report") with | _ :: p :: _ => some p | _ => none
  let trace := args.contains "--trace"
  let only := match args.dropWhile (· != "--op") with | _ :: p :: _ => some p | _ => none
  let profile ← readJson "tools/spec/profile.json"
  let .ok ops := profile.getObjValAs? (List String) "operations" | throw (IO.userError "profile: no operations")
  let .ok levels := profile.getObjValAs? (List String) "levels" | throw (IO.userError "profile: no levels")
  let pin ← readJson (root / "pin.json")
  -- the vendored probes agree with the specification's vectors
  let pv ← readJson (root / "spec" / "probes.json")
  if let .ok (.arr vs) := (pv.getObjValD "vectors").getObjVal? "values" then
    let .ok primes := (pv.getObjValD "vectors").getObjValAs? (List String) "primes" | throw (IO.userError "probes: primes")
    for x in vs do
      let some v := (str? x "value").bind ratOf | throw (IO.userError "probes: value")
      if (probesJson (Probes.ofRat v (primes.filterMap String.toNat?))).compress != (x.getObjValD "probes").compress then
        throw (IO.userError s!"the vendored probes disagree with the specification on {v}")
  let v ← vocabularyOf root
  let known ← knownOf root
  let codecs ← codecsOf root
  let argReading : Reading :=
    { Reading.lenient with spaceProduct := true, fractions := true, maximumLength := 1000000, maximumExponent := 100000 }
  let args ← match codec v { read := argReading } with
    | .ok a => pure a
    | .error e => throw (IO.userError s!"argument codec: {e}")
  let scales ← scalesOf root
  let env : Env := { vocabulary := v, known, codecs, args, levels, scales }
  let suite := root / s!"{(str? pin "profile").getD "quantity-lean"}.jsonl.gz"
  -- the vendored suite is the pinned release's
  let sum ← IO.Process.output { cmd := "sh", args := #["-c", "gunzip -c \"$0\" | shasum -a 256", suite.toString] }
  if (sum.stdout.splitOn " ").head? != str? pin "sha256" then
    throw (IO.userError s!"{suite}: not the pinned suite (pin.json)")
  let text ← gunzip suite
  -- per operation: agreed, disagreed, not run yet
  let mut tally : Std.HashMap String (Nat × Nat × Nat) := {}
  let mut gaps : Std.HashMap String Nat := {}
  let mut report : Array String := #[]
  let mut cases := 0
  let mut skipped : Std.HashMap String Nat := {}
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let .ok c := Json.parse line | throw (IO.userError s!"not JSON: {line}")
    let op := (str? c "op").getD ""
    if !ops.contains op then continue
    if only.any (· != op) then continue
    -- a case whose input needs a capability this host lacks (D91): skipped by name, and no other
    if let .ok needs := c.getObjValAs? (List String) "requires" then
      if let some cap := needs.find? hostLacks.contains then
        skipped := skipped.insert cap (skipped.getD cap 0 + 1)
        continue
    cases := cases + 1
    if trace then IO.eprintln (str? c "about").get!
    let (a, d, g) := tally.getD op (0, 0, 0)
    let got : Except String Json := match operate env c with
      | .ok j => .ok j
      | .error (.early o) => .ok o
      | .error (.gap why) => .error why
    match got with
    | .error why =>
      tally := tally.insert op (a, d, g + 1)
      gaps := gaps.insert why (gaps.getD why 0 + 1)
    | .ok got =>
      let want := c.getObjValD "expect"
      let accepted := want :: levels.filterMap fun l => ((c.getObjValD "levels").getObjVal? l).toOption
      let refusable := bool? c "refusable" == some true && got == "refused"
      let limit := want == "value-or-out-of-range" &&
        (got == "out-of-range" || ((c.getObjVal? "limit").toOption.any fun l =>
          l.compress == got.compress || l == Json.str got.compress || answersLimit l got))
      if accepted.any (·.compress == got.compress) || refusable || limit then
        tally := tally.insert op (a + 1, d, g)
      else
        tally := tally.insert op (a, d + 1, g)
        report := report.push s!"{(str? c "about").getD ""}: got {got.compress}, want {want.compress}"
  let rows := tally.toList.toArray.qsort (fun x y => x.2.2.1 + x.2.2.2 > y.2.2.1 + y.2.2.2)
  let (ta, td, tg) := rows.foldl (fun (a, d, g) (_, (x, y, z)) => (a + x, d + y, g + z)) (0, 0, 0)
  IO.println s!"{cases} cases: {ta} agree, {td} disagree, {tg} not run"
  for (op, (a, d, g)) in rows do
    if d + g > 0 then IO.println s!"  {op}: {a} agree, {d} disagree, {g} not run"
  let gapRows := gaps.toList.toArray.qsort (fun x y => x.2 > y.2)
  IO.println "not run, by cause:"
  for (why, n) in gapRows.toList.take 40 do IO.println s!"  {n} {why.take 120}"
  if let some p := reportPath then IO.FS.writeFile p (String.join (report.toList.map (· ++ "\n")))
  for (cap, n) in skipped.toList do IO.println s!"skipped, the host lacking {cap} (D91): {n}"
  return if td == 0 && tg == 0 then 0 else 1

end Spec

def main (args : List String) : IO UInt32 := Spec.main args
