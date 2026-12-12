module

public import Quantity.Point

@[expose] public section
/-!
# Vocabularies: symbols for units, declared by dimension

A vocabulary is declared as in TypeScript, by dimension: `[("m", [("km", 3), ("ft", "0.3048")]), ("s", [("min",
"60")])]`. A key that is a name declares a base dimension, its own symbol its base unit; any other key is a dimension
in the normal form (`kg·m·s^-2`, `1`). A factor is a power of ten (`3`, `-2`) or an exact decimal (`"0.3048"`).
Refused, with a message: an invalid or duplicated symbol, a symbol that is all digits, a factor that is not a
positive decimal, a key that is not a dimension.
-/

namespace Quantity

/-! ## Decimals read from text -/

/-- The digits of a non-empty all-digit string. -/
def digitsValue (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then s.toNat? else none

/-- **A plain decimal** read from text: `-12.5`, `0.05`, `3` (a sign, digits, optionally a point and digits). -/
def Decimal.parse? (t : String) : Option Decimal :=
  let (neg, body) := if t.startsWith "-" then (true, (t.drop 1).toString) else (false, t)
  match body.splitOn "." with
  | [w] => (digitsValue w).map fun n => Decimal.make (if neg then -(n : Int) else n) 0
  | [w, f] => do
    let a ← digitsValue w
    let b ← digitsValue f
    let m : Int := a * 10 ^ f.length + b
    pure (Decimal.make (if neg then -m else m) (-(f.length : Int)))
  | _ => none

/-! ## Declarations -/

/-- **A unit's factor** in a declaration: a power of ten (`3` for `k`) or an exact decimal (`"0.3048"`). -/
inductive Factor where
  | ten (e : Int)
  | times (d : String)

instance : OfNat Factor n := ⟨.ten n⟩
instance : Neg Factor := ⟨fun | .ten e => .ten (-e) | f => f⟩
instance : Coe String Factor := ⟨.times⟩

/-- A factor as a positive rational, when it is one within `maxFactorBits`, as every unit's factor is: a power of
ten is bounded before it is computed (`10^(10^12)` would not finish), a decimal once read. -/
def Factor.value? : Factor → Option {r : Rat // 0 < r}
  | .ten e => if 4 * e.natAbs > maxFactorBits then none else some ⟨(10 : Rat) ^ e, Rat.zpow_pos (by decide)⟩
  | .times d =>
    if d.length > maxFactorBits then none
    else
      -- a decimal, or a decimal over a whole number (`1/3`)
      let r : Option Rat := match d.splitOn "/" with
        | [a] => (Decimal.parse? a).map (·.val)
        | [a, b] => do
          let x ← Decimal.parse? a
          let n ← digitsValue b
          if n == 0 then none else some (x.val / n)
        | _ => none
      match r with
      | some x =>
        if h : 0 < x then
          if x.num.natAbs.log2 + x.den.log2 + 2 > maxFactorBits then none else some ⟨x, h⟩
        else none
      | none => none

/-- **The characters of numbers and layout**: digits, decimal and group marks, signs, `×`, parentheses, vulgar
fractions, and every Unicode space (no-break, thin, narrow, figure, ideographic...). -/
def numberChar (c : Char) : Bool :=
  c.isDigit || c.isWhitespace || invisibleChar c ||
    ['.', ',', '\'', '’', '+', '-', '−', '–', '×', '(', ')', '¼', '½', '¾', '⅓', '⅔', '⅛', '⅜', '⅝', '⅞', '⅕', '⅖', '⅗',
      '⅘', '⅙', '⅚', '⅐', '⅑', '⅒', '\u00a0', '\u1680', '\u2000', '\u2001', '\u2002', '\u2003', '\u2004', '\u2005',
      '\u2006', '\u2007', '\u2008', '\u2009', '\u200a', '\u200b', '\u202f', '\u205f', '\u3000', '\ufeff'].contains c

/-- **A symbol that could be read as part of a number**: one holding a character of numbers or layout
(`numberChar`). Next to an amount such a symbol is read as the amount's end or its space (`5 1h` with spaces as
group marks, `€0b 280'279` with the unit before, a no-break space as a symbol). -/
def numberLike (sym : String) : Bool := sym.toList.any numberChar

/-- Symbols a vocabulary may hold: valid names, each once, none read as part of a number. -/
def Jargon.checked (j : Jargon) : Bool := j.valid && j.all fun e => !numberLike e.1

/-- Base names a vocabulary may declare: valid names, none read as part of a number (a hand-built
vocabulary of base `5` read `3 5` as 3 of a dimension named `5`). -/
def basesValid (bases : List String) : Bool := bases.all fun b => validName b && !numberLike b

/-- **A vocabulary**: its symbols (the jargon table) and its base dimensions, with the proof that its symbols are
checked (`Jargon.checked`): a vocabulary built by hand cannot hold `1h` or `e3` or a symbol twice. -/
structure Vocabulary where
  jargon : Jargon
  bases : List String
  checked : jargon.checked = true := by decide
  /-- its base names are checked too (`basesValid`) -/
  basesChecked : basesValid bases = true := by decide
  /-- **Kinds of quantity** its texts name (VIM 1.2, quantity-spec D89): a value read in `Gy` is an absorbed dose, in
  `Sv` a dose equivalent, both `J/kg`; a text not listed names no kind. -/
  kinds : List (String × String) := []

/-- A declaration's key as a dimension: a base name, `1`, or a dimension's normal form. -/
def keyDimension (key : String) : Option Dimension :=
  if h : validName key = true then some (Dimension.base key h) else Dimension.parse key

/-- **A vocabulary from its declaration**, or why it is refused. -/
def vocabulary (defs : List (String × List (String × Factor))) : Except String Vocabulary := do
  let bases := (defs.map (·.1)).filter validName
  let mut table : Jargon := []
  for (key, units) in defs do
    let some k := keyDimension key | throw s!"invalid dimension {key}"
    -- a derived dimension in its normal form, over the base names declared
    if !validName key && key != "1" then
      if k.print != key then throw s!"dimension {key} is not in its normal form {k.print}"
      if !k.entries.all (fun (b, _) => bases.contains b) then throw s!"dimension {key} names an undeclared base"
    if validName key then table := table ++ [(key, QUnit'.base k)]
    for (sym, f) in units do
      if !validName sym then throw s!"invalid symbol {sym}"
      if numberLike sym then throw s!"symbol {sym} reads as part of a number, or holds an invisible character"
      if bases.contains sym then throw s!"symbol {sym} names a dimension"
      let some r := f.value? | throw s!"factor of {sym} is not a positive decimal within {maxFactorBits} bits"
      table := table ++ [(sym, ⟨k, r.1, r.2⟩)]
  if hb : basesValid bases = true then
    if h : table.checked = true then return ⟨table, bases, h, hb, []⟩ else throw "a symbol is declared twice"
  else throw "a dimension name reads as part of a number, or holds an invisible character"

instance : Inhabited Vocabulary := ⟨⟨[], [], rfl, rfl, []⟩⟩

/-- The empty vocabulary. -/
def Vocabulary.empty : Vocabulary := ⟨[], [], rfl, rfl, []⟩

/-- **A vocabulary known valid**, for constants: an invalid declaration panics with its reason (it is a bug in the
program, not an input to handle), never becomes an empty vocabulary in silence. -/
def vocabularyOrPanic (defs : List (String × List (String × Factor))) : Vocabulary :=
  match vocabulary defs with
  | .ok v => v
  | .error e => panic! s!"invalid vocabulary: {e}"

namespace Vocabulary

/-- **The unit of a symbol.** -/
def unit? (v : Vocabulary) (sym : String) : Option QUnit' := v.jargon.lookup sym


/-- The unit of a symbol, in a dimension. -/
def unitOf? (v : Vocabulary) (sym : String) (k : Dimension) : Option (QUnit k) :=
  match v.unit? sym with
  | some u => if h : u.dimension = k then some ⟨u, h⟩ else none
  | none => none

/-- **Reads a unit** written with the vocabulary's symbols (`km/h`, `m·s^-2`). -/
def parseUnit (v : Vocabulary) (text : String) : Option QUnit' := QUnit'.parseIn v.jargon v.bases text

/-- The kind of quantity a text names, if any: one the vocabulary names, or a ratio of two units of one dimension
(`m/m`, a ratio of lengths, is not a plane angle in `rad`). -/
def kindOf? (v : Vocabulary) (text : String) : Option String :=
  match v.kinds.lookup text with
  | some k => some k
  | none => match text.splitOn "/" with
    | [n, d] => match v.parseUnit n, v.parseUnit d with
      | some a, some b => if a.dimension == b.dimension && a.dimension != Dimension.one then
          some s!"ratio of {a.dimension.print}" else none
      | _, _ => none
    | _ => none

/-- The dimensions the vocabulary names units of. -/
def dimensions (v : Vocabulary) : List Dimension := (v.jargon.map (·.2.dimension)).eraseDups

/-- The symbols of `b` added to the table `t`: refused when one names another unit there. -/
def mergeJargon (t : Jargon) : Jargon → Except String Jargon
  | [] => .ok t
  | (sym, u) :: rest =>
    match t.lookup sym with
    | some u' => if u' = u then mergeJargon t rest else .error s!"symbol {sym} names two units"
    | none => mergeJargon (t ++ [(sym, u)]) rest

theorem basesValid_iff {l : List String} : basesValid l = true ↔ ∀ x ∈ l, validName x && !numberLike x := by
  simp [basesValid, List.all_eq_true]

/-- Merged base names are checked: each is a base name of one of the two vocabularies. -/
theorem basesValid_merge {a b : List String} (ha : basesValid a = true) (hb : basesValid b = true) :
    basesValid (a ++ b).eraseDups = true := by
  rw [basesValid_iff] at *
  intro x hx
  rcases List.mem_append.1 (List.mem_eraseDups.1 hx) with h | h
  · exact ha x h
  · exact hb x h

/-- **No base name of a vocabulary reads as part of a number**, however the vocabulary was built. -/
theorem Vocabulary.base_not_numberLike (v : Vocabulary) {x : String} (h : x ∈ v.bases) : numberLike x = false := by
  have := basesValid_iff.1 v.basesChecked x h
  simp_all

/-- The symbol a vocabulary writes a unit with: its first symbol that is no base name, else its first (as
`tokenOf` writes). -/
def writtenSymbol (v : Vocabulary) (u : QUnit') : Option String :=
  let syms := (v.jargon.filter (·.2 == u)).map (·.1)
  (syms.find? (!v.bases.contains ·)).or syms.head?

/-- A unit a codec chooses without naming it (quantity-spec TV4, D78): the base unit, or a power of ten of it. -/
def unnamedChoice (f : Rat) : Bool :=
  let tenPow (n : Nat) : Bool := match (toString n).toList with
    | '1' :: zs => zs.all (· == '0')
    | _ => false
  (f.den == 1 && f.num > 0 && tenPow f.num.toNat) || (f.num == 1 && tenPow f.den)

/-- Both vocabularies write every unit they share, among those a codec chooses unnamed, with the same symbol: else a merge would write in the order of
the merge (`€` merged with `EUR$` wrote `5 €` or `5 EUR$`). -/
def writesAgree (a b : Vocabulary) : Bool :=
  b.jargon.all fun e => !unnamedChoice e.2.factor || match a.writtenSymbol e.2, b.writtenSymbol e.2 with
    | some x, some y => x == y
    | _, _ => true

theorem writesAgree_self (a : Vocabulary) : writesAgree a a = true := by
  simp only [writesAgree, List.all_eq_true]
  intro e _
  split <;> simp_all

/-- Whether two lists of kinds agree: no text named by both with two kinds (quantity-spec D89). -/
def kindsAgree (a b : List (String × String)) : Bool :=
  b.all fun (t, k) => match a.lookup t with | some k' => k' == k | none => true

/-- **Merges two vocabularies**: refused when a symbol names two different units, when both write a unit they
share with different symbols, or when a text names two kinds, so a merge reads and writes alike in either order. -/
def merge (a b : Vocabulary) : Except String Vocabulary := do
  let t ← mergeJargon a.jargon b.jargon
  if h : t.checked = true ∧ writesAgree a b = true ∧ kindsAgree a.kinds b.kinds = true then
    return ⟨t, (a.bases ++ b.bases).eraseDups, h.1, basesValid_merge a.basesChecked b.basesChecked,
      a.kinds ++ b.kinds.filter fun (t, _) => (a.kinds.lookup t).isNone⟩
  else throw "the merged symbols clash, both write a unit with different symbols, or a text names two kinds"

/-- **The vocabulary with kinds named** by text (quantity-spec D89): each text must read as a unit of it; a text
naming a kind already named otherwise is refused. -/
def withKinds (v : Vocabulary) (ks : List (String × String)) : Except String Vocabulary := do
  for (t, k) in ks do
    if (v.parseUnit t).isNone then throw s!"the text {t} names no unit of the vocabulary"
    if k.isEmpty then throw s!"the text {t} names a kind with no name"
  if !kindsAgree v.kinds ks || !kindsAgree ks ks then throw "a text names two kinds"
  return { v with kinds := v.kinds ++ ks.filter fun (t, _) => (v.kinds.lookup t).isNone }

theorem mergeJargon_lookup {t b c : Jargon} (h : mergeJargon t b = .ok c) (s : String) :
    c.lookup s = (t.lookup s).or (b.lookup s) := by
  induction b generalizing t with
  | nil => simp only [mergeJargon, Except.ok.injEq] at h; subst h; simp
  | cons e rest ih =>
    obtain ⟨s0, u⟩ := e
    unfold mergeJargon at h
    split at h
    · rename_i u' hl
      split at h
      · rename_i he
        rw [ih h, List.lookup_cons]
        by_cases hs : s = s0
        · subst hs; simp [hl]
        · have : (s == s0) = false := by simp [hs]
          simp [this]
      · simp at h
    · rename_i hl
      rw [ih h, List.lookup_append, Option.or_assoc]
      by_cases hs : s = s0
      · subst hs; simp [hl, List.lookup_cons]
      · have : (s == s0) = false := by simp [hs]
        simp [this, List.lookup_cons]

theorem mergeJargon_agree {t b c : Jargon} (h : mergeJargon t b = .ok c) {s : String} {u v : QUnit'}
    (ht : t.lookup s = some u) (hb : b.lookup s = some v) : u = v := by
  induction b generalizing t with
  | nil => simp at hb
  | cons e rest ih =>
    obtain ⟨s0, w⟩ := e
    unfold mergeJargon at h
    rw [List.lookup_cons] at hb
    by_cases hs : s = s0
    · subst hs
      simp only [beq_self_eq_true, Option.some.injEq] at hb; subst hb
      split at h
      · rename_i u' hl
        rw [ht] at hl; simp only [Option.some.injEq] at hl; subst hl
        split at h
        · assumption
        · simp at h
      · rename_i hl; rw [ht] at hl; cases hl
    · simp only [show (s == s0) = false by simp [hs]] at hb
      split at h
      · split at h
        · exact ih h ht hb
        · simp at h
      · exact ih h (by rw [List.lookup_append, ht]; rfl) hb

theorem mergeJargon_all {t b : Jargon} (h : ∀ e ∈ b, t.lookup e.1 = some e.2) : mergeJargon t b = .ok t := by
  induction b with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨s0, w⟩ := e
    unfold mergeJargon
    rw [h (s0, w) (by simp)]
    simp only [↓reduceIte]
    exact ih fun e he => h e (by simp [he])

theorem lookup_of_mem {t : Jargon} (hn : (t.map (·.1)).Nodup) {e : String × QUnit'} (he : e ∈ t) :
    t.lookup e.1 = some e.2 := by
  induction t with
  | nil => simp at he
  | cons x rest ih =>
    obtain ⟨s0, w⟩ := x
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rw [List.lookup_cons]
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have : e.1 ≠ s0 := fun h => hn.1 ⟨e, he, h⟩
      simp only [show (e.1 == s0) = false by simp [this]]
      exact ih hn.2 he

/-- **The symbols of a merge** are those of either side, the first's first. -/
theorem merge_unit {a b c : Vocabulary} (h : a.merge b = .ok c) (s : String) :
    c.unit? s = (a.unit? s).or (b.unit? s) := by
  unfold merge at h
  cases e : mergeJargon a.jargon b.jargon with
  | error _ => rw [e] at h; cases h
  | ok t =>
    rw [e] at h; dsimp only [bind, Except.bind] at h
    split at h
    · cases h; exact mergeJargon_lookup e s
    · cases h

/-- **A merge refuses conflicts**: where both name a symbol, they name the same unit. -/
theorem merge_agree {a b c : Vocabulary} (h : a.merge b = .ok c) {s : String} {u v : QUnit'}
    (ha : a.unit? s = some u) (hb : b.unit? s = some v) : u = v := by
  unfold merge at h
  cases e : mergeJargon a.jargon b.jargon with
  | error _ => rw [e] at h; cases h
  | ok t => exact mergeJargon_agree e ha hb

/-- **Merging is commutative** on what symbols mean. -/
theorem merge_comm {a b c d : Vocabulary} (h1 : a.merge b = .ok c) (h2 : b.merge a = .ok d) (s : String) :
    c.unit? s = d.unit? s := by
  rw [merge_unit h1, merge_unit h2]
  cases ha : a.unit? s <;> cases hb : b.unit? s <;> simp
  exact merge_agree h1 ha hb

/-- **Merging is associative** on what symbols mean. -/
theorem merge_assoc {a b c ab bc l r : Vocabulary} (hab : a.merge b = .ok ab) (hl : ab.merge c = .ok l)
    (hbc : b.merge c = .ok bc) (hr : a.merge bc = .ok r) (s : String) : l.unit? s = r.unit? s := by
  rw [merge_unit hl, merge_unit hab, merge_unit hr, merge_unit hbc, Option.or_assoc]

/-- **Merging is idempotent**: a vocabulary merged with itself is itself (its symbols are distinct, being checked). -/
theorem merge_self (a : Vocabulary) (hk : kindsAgree a.kinds a.kinds = true) :
    (a.merge a).map (fun c => (c.jargon, c.bases)) = .ok (a.jargon, (a.bases ++ a.bases).eraseDups) := by
  have hc := a.checked
  have hn : (a.jargon.map (·.1)).Nodup := by
    simp only [Jargon.checked, Jargon.valid, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
  unfold merge
  rw [mergeJargon_all fun e he => lookup_of_mem hn he]
  simp [bind, Except.bind, hc, hk, writesAgree_self, Except.map, pure, Except.pure]

/-- The symbols naming a unit, in declaration order (the first is written). -/
def symbolsOf (v : Vocabulary) (u : QUnit') : List String := (v.jargon.filter (·.2 == u)).map (·.1)

end Vocabulary

end Quantity
