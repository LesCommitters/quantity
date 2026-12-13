module

public import Quantity.Level
public import Quantity.Tree
public import Std.Data.HashMap

@[expose] public section
/-!
# Codecs: writing and reading quantities as text

The digit layer is proved (`digitsVal_natDigits`, `ungroup_group`, `readPlain_writePlain`): every notation reads back
the amount it writes. The full texts (units, layouts, reading options) are checked by `#guard` tables.
-/

namespace Quantity

/-! ## Digits -/

def digitChar (d : Nat) : Char := Char.ofNat (48 + d)
def charDigit (c : Char) : Nat := c.toNat - 48

/-- The decimal digits of a natural, most significant first (`0` is `"0"`). -/
def natDigits (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else natDigits (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

/-- The value of a list of digits. -/
def digitsVal (cs : List Char) : Nat := cs.foldl (fun acc c => acc * 10 + charDigit c) 0

theorem digitsVal_append (a b : List Char) : digitsVal (a ++ b) = digitsVal a * 10 ^ b.length + digitsVal b := by
  unfold digitsVal
  suffices ∀ (acc : Nat) (b : List Char), b.foldl (fun acc c => acc * 10 + charDigit c) acc =
      acc * 10 ^ b.length + b.foldl (fun acc c => acc * 10 + charDigit c) 0 by
    rw [List.foldl_append, this]
  intro acc b
  induction b generalizing acc with
  | nil => simp
  | cons c b ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 10 + charDigit c), Nat.pow_succ]
    grind

theorem digitChar_spec : ∀ d, d < 10 → charDigit (digitChar d) = d ∧ (digitChar d).isDigit := by decide

theorem charDigit_digitChar {d : Nat} (h : d < 10) : charDigit (digitChar d) = d := (digitChar_spec d h).1
theorem isDigit_digitChar {d : Nat} (h : d < 10) : (digitChar d).isDigit := (digitChar_spec d h).2

/-- **Digits read back**: `natDigits` writes, `digitsVal` reads. -/
theorem digitsVal_natDigits (n : Nat) : digitsVal (natDigits n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natDigits]; split
    · rename_i h; simp [digitsVal, charDigit_digitChar h]
    · rename_i h
      rw [digitsVal_append, ih (n / 10) (by omega)]
      simp [digitsVal, charDigit_digitChar (show n % 10 < 10 by omega)] <;> omega

theorem natDigits_digits (n : Nat) : ∀ c ∈ natDigits n, c.isDigit := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natDigits]; split
    · rename_i h; simp [isDigit_digitChar h]
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · subst hc; exact isDigit_digitChar (by omega)

theorem natDigits_length {n k : Nat} (hk : 1 ≤ k) (h : n < 10 ^ k) : (natDigits n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [natDigits]; split
    · simp
    · rename_i hn
      simp only [List.length_append, List.length_singleton]
      have hk' : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp at h; omega
        · omega
      have := ih hk' (show n / 10 < 10 ^ k by rw [Nat.pow_succ] at h; omega)
      omega

/-- Digits padded with zeros on the left to `k`. -/
def padDigits (k : Nat) (cs : List Char) : List Char := List.replicate (k - cs.length) '0' ++ cs

theorem digitsVal_zeros (k : Nat) : digitsVal (List.replicate k '0') = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', digitsVal_append, ih]; simp [digitsVal, charDigit]

theorem digitsVal_pad (k : Nat) (cs : List Char) : digitsVal (padDigits k cs) = digitsVal cs := by
  unfold padDigits; rw [digitsVal_append, digitsVal_zeros]; simp

theorem pad_length {k : Nat} {cs : List Char} (h : cs.length ≤ k) : (padDigits k cs).length = k := by
  simp [padDigits]; omega

/-! ## Grouping marks -/

/-- The grouping of integer digits: by three (`1,234,567`) or Indian (`12,34,567`: three, then two). -/
inductive Grouping where
  | thousands
  | indian
  deriving DecidableEq, Repr

/-- Marks inserted into reversed digits: `size` digits, then `next` at a time. -/
def markRev (g : Char) (size next : Nat) (_hs : 0 < size) (hn : 0 < next) (xs : List Char) : List Char :=
  if xs.length ≤ size then xs else xs.take size ++ g :: markRev g next next hn hn (xs.drop size)
termination_by xs.length
decreasing_by simp; omega

/-- **Digits in groups** separated by `g`. -/
def group (g : Char) (grouping : Grouping) (ds : List Char) : List Char :=
  (markRev g 3 (match grouping with | .thousands => 3 | .indian => 2) (by decide)
    (by cases grouping <;> decide) ds.reverse).reverse

theorem markRev_filter (g : Char) (size next : Nat) (hs : 0 < size) (hn : 0 < next) (xs : List Char)
    (hg : g ∉ xs) : (markRev g size next hs hn xs).filter (· != g) = xs := by
  fun_induction markRev g size next hs hn xs
  · exact List.filter_eq_self.2 (fun c hc => by simp; rintro rfl; exact hg hc)
  · rename_i sz _ xs _ ih
    have hd : g ∉ List.drop sz xs := fun h => hg (List.mem_of_mem_drop h)
    have ht : ∀ c ∈ List.take sz xs, (c != g) = true := fun c hc => by
      simp; rintro rfl; exact hg (List.mem_of_mem_take hc)
    simp only [List.filter_append, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_eq_self.2 ht, ih hd, List.take_append_drop]


theorem markRev_mem {g : Char} {size next : Nat} {hs : 0 < size} {hn : 0 < next} {xs : List Char} {c : Char}
    (h : c ∈ markRev g size next hs hn xs) : c ∈ xs ∨ c = g := by
  fun_induction markRev g size next hs hn xs
  · exact .inl h
  · rename_i sz _ xs _ ih
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inl (List.mem_of_mem_take h)
    · exact .inr h
    · rcases ih h with h | h
      · exact .inl (List.mem_of_mem_drop h)
      · exact .inr h

/-- **Group marks taken out give the digits back.** -/
theorem ungroup_group (g : Char) (grouping : Grouping) (ds : List Char) (hg : g ∉ ds) :
    (group g grouping ds).filter (· != g) = ds := by
  unfold group
  rw [List.filter_reverse, markRev_filter _ _ _ _ _ _ (by simpa using hg), List.reverse_reverse]

theorem group_mem {g : Char} {grouping : Grouping} {ds : List Char} {c : Char} (h : c ∈ group g grouping ds) :
    c ∈ ds ∨ c = g := by
  unfold group at h
  rcases markRev_mem (List.mem_reverse.1 h) with h | h
  · exact .inl (List.mem_reverse.1 h)
  · exact .inr h

/-! ## Amounts -/

/-- The integer digits of an amount, grouped when the notation groups. -/
def intText (grp : Option Char) (grouping : Grouping) (q : Nat) : List Char :=
  match grp with
  | none => natDigits q
  | some g => group g grouping (natDigits q)

/-- **An amount `m / 10^e` as text**: a minus, the integer digits (grouped), the decimal mark and `e` decimals. -/
def writePlain (dec : Char) (grp : Option Char) (grouping : Grouping) (m : Int) (e : Nat) : List Char :=
  let a := m.natAbs
  (if m < 0 then ['-'] else []) ++ intText grp grouping (a / 10 ^ e) ++
    (if e = 0 then [] else dec :: padDigits e (natDigits (a % 10 ^ e)))

/-- Text cut at the first `c`: before it, and after it if it is there. -/
def cutAt (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | x :: xs => if x = c then ([], some xs) else ((x :: (cutAt c xs).1), (cutAt c xs).2)

theorem cutAt_found {c : Char} {A B : List Char} (h : c ∉ A) : cutAt c (A ++ c :: B) = (A, some B) := by
  induction A with
  | nil => simp [cutAt]
  | cons a A ih =>
    simp only [List.mem_cons, not_or] at h
    simp [cutAt, Ne.symm h.1, ih h.2]

theorem cutAt_none {c : Char} {A : List Char} (h : c ∉ A) : cutAt c A = (A, none) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.mem_cons, not_or] at h
    simp [cutAt, Ne.symm h.1, ih h.2]

/-- Group marks taken out, when the notation has them. -/
def ungroupBy (grp : Option Char) (cs : List Char) : List Char :=
  match grp with
  | none => cs
  | some g => cs.filter (· != g)

/-- **An amount read**: a minus, digits with group marks, the decimal mark and digits. -/
def readBody (dec : Char) (grp : Option Char) (neg : Bool) (body : List Char) : Option Rat :=
  let cut := cutAt dec body
  let ip := ungroupBy grp cut.1
  let sign : Rat := if neg then -1 else 1
  if ip.isEmpty || !ip.all Char.isDigit then none else
  match cut.2 with
  | none => some (sign * digitsVal ip)
  | some fp =>
    if fp.isEmpty || !fp.all Char.isDigit then none
    else some (sign * ((digitsVal ip : Rat) + (digitsVal fp : Rat) / (10 : Rat) ^ fp.length))

def readPlain (dec : Char) (grp : Option Char) : List Char → Option Rat
  | '-' :: r => readBody dec grp true r
  | r => readBody dec grp false r

/-- A notation's marks are fit to read back: the decimal mark and the group mark are not digits, not the minus, and
differ. -/
def marksFit (dec : Char) (grp : Option Char) : Prop :=
  dec.isDigit = false ∧ dec ≠ '-' ∧ ∀ g, grp = some g → g.isDigit = false ∧ g ≠ '-' ∧ g ≠ dec

theorem intText_mem {grp : Option Char} {grouping : Grouping} {q : Nat} {c : Char} (h : c ∈ intText grp grouping q) :
    c.isDigit ∨ grp = some c := by
  unfold intText at h
  split at h
  · exact .inl (natDigits_digits q c h)
  · rcases group_mem h with h | h
    · exact .inl (natDigits_digits q c h)
    · subst h; exact .inr rfl

theorem intText_ungroup (grp : Option Char) (grouping : Grouping) (q : Nat) (hg : ∀ g, grp = some g → g.isDigit = false) :
    ungroupBy grp (intText grp grouping q) = natDigits q := by
  cases grp with
  | none => rfl
  | some g =>
    simp only [intText, ungroupBy]
    exact ungroup_group g grouping _ (fun h => by have := natDigits_digits q g h; simp [hg g rfl] at this)

/-- **Every notation reads back the amount it writes**: `readPlain ∘ writePlain` is the value `m / 10^e`. -/
theorem readPlain_writePlain {dec : Char} {grp : Option Char} (grouping : Grouping) (hf : marksFit dec grp) (m : Int)
    (e : Nat) : readPlain dec grp (writePlain dec grp grouping m e) = some ((m : Rat) / (10 : Rat) ^ e) := by
  obtain ⟨hd, hdm, hg⟩ := hf
  have hdI : dec ∉ intText grp grouping (m.natAbs / 10 ^ e) := fun h => by
    rcases intText_mem h with h | h
    · simp [hd] at h
    · exact (hg dec h).2.2 rfl
  have hmI : '-' ∉ intText grp grouping (m.natAbs / 10 ^ e) := fun h => by
    rcases intText_mem h with h | h
    · simp at h
    · exact (hg _ h).2.1 rfl
  generalize hT : intText grp grouping (m.natAbs / 10 ^ e) = T at hdI hmI
  have hT' := intText_ungroup grp grouping (m.natAbs / 10 ^ e) (fun g h => (hg g h).1)
  rw [hT] at hT'
  have hq : 0 < (natDigits (m.natAbs / 10 ^ e)).length := by
    rw [natDigits]; split <;> simp
  have hdig : ∀ c ∈ natDigits (m.natAbs / 10 ^ e), c.isDigit := natDigits_digits _
  have hr : m.natAbs % 10 ^ e < 10 ^ e := Nat.mod_lt _ (Nat.pow_pos (by decide))
  -- the body: integer digits, then the decimals
  have hbody : ∀ neg : Bool, readBody dec grp neg
      (T ++ (if e = 0 then [] else dec :: padDigits e (natDigits (m.natAbs % 10 ^ e)))) =
      some ((if neg then -1 else 1) * (((m.natAbs / 10 ^ e : Nat) : Rat) +
        ((m.natAbs % 10 ^ e : Nat) : Rat) / (10 : Rat) ^ e)) := by
    intro neg
    unfold readBody
    split
    · rename_i he
      subst he
      simp only [Nat.pow_zero, Nat.div_one, Nat.mod_one] at *
      simp only [List.append_nil, cutAt_none hdI, hT']
      have : ¬ ((natDigits m.natAbs).isEmpty || !(natDigits m.natAbs).all Char.isDigit) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_false]
        intro h; rcases h with h | ⟨c, hc, h⟩
        · simp [h] at hq
        · simp [hdig c hc] at h
      simp only [this]
      simp [digitsVal_natDigits, Rat.div_def, Rat.add_zero]
    · rename_i he
      simp only [cutAt_found hdI, hT']
      have hlen := pad_length (natDigits_length (show 1 ≤ e by omega) hr)
      have hpd : ∀ c ∈ padDigits e (natDigits (m.natAbs % 10 ^ e)), c.isDigit := by
        intro c hc; unfold padDigits at hc
        simp only [List.mem_append, List.mem_replicate] at hc
        rcases hc with ⟨-, rfl⟩ | hc
        · decide
        · exact natDigits_digits _ c hc
      have h1 : ¬ ((natDigits (m.natAbs / 10 ^ e)).isEmpty || !(natDigits (m.natAbs / 10 ^ e)).all Char.isDigit) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_false]
        intro h; rcases h with h | ⟨c, hc, h⟩
        · simp [h] at hq
        · simp [hdig c hc] at h
      have h2 : ¬ ((padDigits e (natDigits (m.natAbs % 10 ^ e))).isEmpty ||
          !(padDigits e (natDigits (m.natAbs % 10 ^ e))).all Char.isDigit) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_false]
        intro h; rcases h with h | ⟨c, hc, h⟩
        · have := congrArg List.length h; rw [hlen] at this; simp at this; omega
        · simp [hpd c hc] at h
      simp only [h1, h2, hlen, digitsVal_pad, digitsVal_natDigits]
      simp
  have ha : ((m.natAbs / 10 ^ e : Nat) : Rat) + ((m.natAbs % 10 ^ e : Nat) : Rat) / (10 : Rat) ^ e =
      (m.natAbs : Rat) / (10 : Rat) ^ e := by
    have e1 : ((m.natAbs : Nat) : Rat) = ((10 ^ e * (m.natAbs / 10 ^ e) + m.natAbs % 10 ^ e : Nat) : Rat) := by
      rw [Nat.div_add_mod]
    rw [e1]; push_cast
    have := ten_pow_ne e; grind
  unfold writePlain; dsimp only; rw [hT]
  split
  · rename_i hm
    simp only [List.cons_append, List.nil_append]
    rw [readPlain, hbody true, ha]
    have : ((m.natAbs : Int) : Rat) = -(m : Rat) := by
      have : (m.natAbs : Int) = -m := by omega
      rw [this]; push_cast; rfl
    simp only [Option.some.injEq, ↓reduceIte]
    rw [show ((m.natAbs : Nat) : Rat) = ((m.natAbs : Int) : Rat) from rfl, this]; grind
  · rename_i hm
    simp only [List.nil_append]
    have hne : ∀ r, T ++ (if e = 0 then [] else dec :: padDigits e (natDigits (m.natAbs % 10 ^ e))) ≠ '-' :: r := by
      intro r h
      cases T with
      | nil =>
        split at h
        · simp at h
        · simp only [List.nil_append, List.cons.injEq] at h; exact hdm h.1
      | cons c T => simp only [List.cons_append, List.cons.injEq] at h; exact hmI (by simp [h.1])
    have : readPlain dec grp (T ++ (if e = 0 then [] else dec :: padDigits e (natDigits (m.natAbs % 10 ^ e)))) =
        readBody dec grp false (T ++ (if e = 0 then [] else dec :: padDigits e (natDigits (m.natAbs % 10 ^ e)))) := by
      unfold readPlain; split
      · rename_i r h; exact absurd h (hne r)
      · rfl
    rw [this, hbody false, ha]
    have : ((m.natAbs : Int) : Rat) = (m : Rat) := by
      have : (m.natAbs : Int) = m := by omega
      rw [this]
    simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
    rw [show ((m.natAbs : Nat) : Rat) = ((m.natAbs : Int) : Rat) from rfl, this]; grind


/-! ## Notations and readings -/

inductive Position where
  | after
  | before
  deriving DecidableEq, Repr

inductive Negative where
  | minus
  | parentheses
  deriving DecidableEq, Repr

/-- The unit a codec writes: as given, the base unit of the dimension, the compact one, or a chosen symbol per
dimension (keyed by the dimension's normal form). -/
inductive UnitChoice where
  | base
  | compact
  /-- per dimension (its normal form), the units it is written in: one, or a ladder chosen by magnitude (D73) -/
  | preferred (symbols : List (String × List String))
  deriving DecidableEq

/-- Decimals beyond the precision, on reading: kept, refused or rounded. -/
inductive Excess where
  | keep
  | reject
  | round
  deriving DecidableEq, Repr

/-- **How many decimals are written**: rounded to `scale` by `mode`, trailing zeros dropped down to `minimum`. -/
structure Precision where
  /-- decimals (negative: tens, hundreds); none with significant digits -/
  scale : Option Int := none
  /-- significant digits instead of a scale (quantity-spec D77): each amount's scale is its own -/
  significant : Option Nat := none
  mode : RoundingMode
  minimum : Option Nat := none
  deriving DecidableEq

/-- **What a codec reads** beyond what it writes. -/
structure Reading where
  excessDecimals : Excess := .keep
  scientific : Bool := true
  timesTen : Bool := true
  plus : Bool := true
  unicodeMinus : Bool := true
  bareFraction : Bool := true
  trailingPoint : Bool := false
  leadingZeros : Bool := true
  extraSpace : Bool := true
  attachedUnit : Bool := true
  lookalikes : Bool := true
  ungrouped : Bool := true
  unitless : Bool := true
  unitBefore : Bool := true
  parentheses : Bool := false
  anyCase : Bool := false
  compound : Bool := false
  fractions : Bool := false
  spaceProduct : Bool := false
  maximumExponent : Nat := 10000
  maximumLength : Nat := 16384
  deriving DecidableEq

/-- Reads what people type. -/
def Reading.lenient : Reading := {}
/-- Reads only what the codec writes, refusing excess decimals. -/
def Reading.strict : Reading :=
  { excessDecimals := .reject, scientific := false, timesTen := false, plus := false, unicodeMinus := false,
    bareFraction := false, leadingZeros := false, extraSpace := false, attachedUnit := false, lookalikes := false,
    ungrouped := false, unitBefore := false }

def nbsp : Char := Char.ofNat 0xA0
def nnbsp : Char := Char.ofNat 0x202F
def thinSpace : Char := Char.ofNat 0x2009
def spaceMarks : List Char := [' ', nbsp, nnbsp, thinSpace]
def groupMarks : List Char := spaceMarks ++ ['.', ',', '\'', '’']
def unitSpaces : List String := ["", " ", String.singleton nbsp, String.singleton nnbsp]
def isSpaceC (c : Char) : Bool := c == '\t' || c == '\n' || c == '\r' || spaceMarks.contains c

/-- **A notation**: marks, grouping, layout, precision, unit choice, reading. -/
structure Notation where
  decimal : Char := '.'
  group : Option Char := none
  grouping : Grouping := .thousands
  space : String := " "
  position : Position := .after
  negative : Negative := .minus
  precision : Option Precision := none
  precisionBy : List (String × Precision) := []
  unit : UnitChoice := .base
  /-- amounts with no finite decimal written as fractions, where no precision rounds them (TW24) -/
  fractions : Bool := false
  /-- the dimensions (normal forms) whose amounts are written as fractions, whatever the notation's precision -/
  fractionsBy : List String := []
  read : Reading := Reading.lenient
  deriving DecidableEq

namespace Notation
/-- `1,234,567.5` -/
def en : Notation := { group := some ',' }
/-- `1 234 567,5`, grouped with a narrow no-break space -/
def fr : Notation := { decimal := ',', group := some nnbsp }
/-- `1.234.567,5` -/
def de : Notation := { decimal := ',', group := some '.' }
/-- `1'234'567.5` -/
def ch : Notation := { group := some '\'' }
/-- `1 234 567.5`, grouped with a thin space, as the SI recommends -/
def si : Notation := { group := some thinSpace }
/-- `12,34,567.5`, Indian grouping -/
def india : Notation := { group := some ',', grouping := .indian }

/-- The precision a notation writes a dimension with. -/
def precisionFor (n : Notation) (k : Dimension) : Option Precision :=
  match n.precisionBy.lookup k.print with
  | some p => some p
  | none => if n.fractionsBy.contains k.print then none else n.precision

/-- Whether amounts of a dimension with no finite decimal are written as fractions (D79). -/
def fractionsFor (n : Notation) (k : Dimension) : Bool :=
  (n.precisionBy.lookup k.print).isNone && (n.fractionsBy.contains k.print || (n.precision.isNone && n.fractions))

/-- Whether the notation writes fractions for some dimension: then it reads them. -/
def writesFractions (n : Notation) : Bool := n.fractions || !n.fractionsBy.isEmpty

/-- The marks are fit to read back (`readPlain_writePlain`). -/
theorem marksFit_of_check {n : Notation} (hd : n.decimal = '.' ∨ n.decimal = ',')
    (hg : ∀ g, n.group = some g → g ∈ groupMarks ∧ g ≠ n.decimal) : marksFit n.decimal n.group := by
  refine ⟨by rcases hd with h | h <;> rw [h] <;> decide, by rcases hd with h | h <;> rw [h] <;> decide, ?_⟩
  intro g h
  obtain ⟨h1, h2⟩ := hg g h
  have : ∀ c ∈ groupMarks, c.isDigit = false ∧ c ≠ '-' := by decide
  exact ⟨(this g h1).1, (this g h1).2, h2⟩
end Notation

def caseCollision (v : Vocabulary) : Option String :=
  let syms := v.jargon.map (·.1)
  syms.find? fun a => syms.any fun b => a != b && a.toLower == b.toLower

/-- **Preferred units that start plainly**: none starts with a character of numbers (`numberChar`). Written next to
the amount, `1/s` would read as more of it (`5 1/s` with spaces as group marks, `51/s` with no space):
write `s^-1`. -/
def preferredPlain (n : Notation) : Bool :=
  match n.unit with
  | .preferred syms => syms.all fun x => x.2.all fun t => match t.toList.head? with | some c => !numberChar c | none => false
  | _ => true

/-- **The checks of a codec**: preferred units starting plainly first, then marks, spaces, precisions, preferred
units, case collisions. -/
def Codec.check (v : Vocabulary) (n : Notation) : Except String Unit := do
  if !preferredPlain n then throw "Invalid Codec: a preferred unit starts like a number; write `s^-1`, not `1/s`"
  let fail (m : String) : Except String Unit := throw s!"Invalid Codec: {m}"
  if n.decimal != '.' && n.decimal != ',' then fail s!"invalid decimal separator {n.decimal}"
  if let some g := n.group then
    if !groupMarks.contains g then fail s!"invalid group separator {g}"
    if g == n.decimal then fail s!"the group and decimal separators are both {g}"
  if !unitSpaces.contains n.space then fail s!"invalid space {n.space}"
  let checkPrecision (p : Precision) : Except String Unit := do
    match p.scale, p.significant with
    | some _, some _ => fail "a precision of both a scale and significant digits"
    | none, none => fail "a precision of neither a scale nor significant digits"
    | none, some 0 => fail "a precision of zero significant digits"
    | none, some _ => if p.minimum.isSome then fail "a minimum of decimals with significant digits"
    | some s, none => match p.minimum with
      | some m => if (m : Int) > s then fail s!"the minimum number of decimals {m} must be at most {s}" else pure ()
      | none => pure ()
  if let some p := n.precision then checkPrecision p
  for (key, p) in n.precisionBy do
    if key != "1" && (Dimension.parse key).map Dimension.print != some key then fail s!"invalid dimension {key} in precision"
    checkPrecision p
  if let .preferred syms := n.unit then
    for (key, ts) in syms do
      if ts.isEmpty then fail s!"no unit for {key}"
      if ts.eraseDups.length != ts.length then fail s!"a unit listed twice for {key}"
      for sym in ts do
        match v.parseUnit sym with
        | none => fail s!"unknown unit {sym}"
        | some u => if u.dimension.print != key then fail s!"{sym} is not a unit of {key}"
  for key in n.fractionsBy do
    if key != "1" && (Dimension.parse key).map Dimension.print != some key then fail s!"invalid dimension {key} in fractions"
  if n.read.anyCase then
    if let some c := caseCollision v then fail s!"units are read in any case, but {c} differs from another only by case"
  pure ()

/-- **A codec**: a vocabulary and a notation, with the proof that they pass the checks (`Codec.check`), so a codec
built by hand cannot write `1.5 m` as `155 m` (a digit for a decimal mark) or use one mark for two things. -/
structure Codec where
  vocabulary : Vocabulary
  style : Notation
  checked : (Codec.check vocabulary style).toBool = true

/-- **Every codec's preferred units start plainly**, however it was built: the proof it carries says so. -/
theorem Codec.check_preferredPlain {v : Vocabulary} {n : Notation} (h : (Codec.check v n).toBool = true) :
    preferredPlain n = true := by
  unfold Codec.check at h
  cases hp : preferredPlain n
  · simp [hp] at h; cases h
  · rfl

/-- The plain codec of no symbol: the default notation passes the checks. -/
def Codec.empty : Codec := ⟨Vocabulary.empty, {}, by decide⟩
instance : Inhabited Codec := ⟨Codec.empty⟩

/-- **A codec, checked**: marks, spaces, precisions, preferred units, case collisions. -/
def codec (v : Vocabulary) (n : Notation) : Except String Codec :=
  match h : Codec.check v n with
  | .ok _ => .ok ⟨v, n, by simp [h, Except.toBool]⟩
  | .error m => .error m

/-! ## Writing -/

/-- The text of a unit: its first symbol, symbols before dimension names. -/
def tokenOf (v : Vocabulary) (u : QUnit') : Option String :=
  let syms := v.symbolsOf u
  (syms.find? (!v.bases.contains ·)).or syms.head?

/-- The largest power of ten of a vocabulary's units. -/
def largestPower (v : Vocabulary) : Nat := v.jargon.foldl (fun a e => max a (floorLog 10 (by decide) e.2.factor).natAbs) 0

def qerr (text m : String) : String := s!"Invalid Quantity: {m} in \"{text}\""

/-! ## Reading: every parse, each with the flags it uses

A text is read with every production of the grammar, each parse keeping the reading flags it uses; the parses the
codec's reading allows decide the value. A text no parse admits, or admits only with flags the codec does not set,
is refused, and the refusal names why: the first flag that the closest parse needs, or a structural reason. Every
parse is kept, so a text with two readings of different values is refused as ambiguous rather than read by a guess
(quantity-spec D66, text.md 5). -/

/-- **A reading flag**: what a text uses beyond what the codec writes, in the order a refusal names the first. -/
inductive ReadFlag where
  | scientific | timesTen | plus | unicodeMinus | bareFraction | trailingPoint | leadingZeros | extraSpace
  | attachedUnit | lookalikes | ungrouped | unitless | unitBefore | parentheses | anyCase | compound | fractions
  | spaceProduct
  deriving DecidableEq, Repr, Inhabited

namespace ReadFlag
/-- Every flag, in the order a refusal names the first one a text needs. -/
def all : List ReadFlag :=
  [scientific, timesTen, plus, unicodeMinus, bareFraction, trailingPoint, leadingZeros, extraSpace, attachedUnit,
   lookalikes, ungrouped, unitless, unitBefore, parentheses, anyCase, compound, fractions, spaceProduct]

/-- The flag's name, as the reading options spell it. -/
def name : ReadFlag → String
  | scientific => "scientific" | timesTen => "timesTen" | plus => "plus" | unicodeMinus => "unicodeMinus"
  | bareFraction => "bareFraction" | trailingPoint => "trailingPoint" | leadingZeros => "leadingZeros"
  | extraSpace => "extraSpace" | attachedUnit => "attachedUnit" | lookalikes => "lookalikes"
  | ungrouped => "ungrouped" | unitless => "unitless" | unitBefore => "unitBefore" | parentheses => "parentheses"
  | anyCase => "anyCase" | compound => "compound" | fractions => "fractions" | spaceProduct => "spaceProduct"

/-- Whether a reading sets the flag. -/
def setIn (r : Reading) : ReadFlag → Bool
  | scientific => r.scientific | timesTen => r.timesTen | plus => r.plus | unicodeMinus => r.unicodeMinus
  | bareFraction => r.bareFraction | trailingPoint => r.trailingPoint | leadingZeros => r.leadingZeros
  | extraSpace => r.extraSpace | attachedUnit => r.attachedUnit | lookalikes => r.lookalikes
  | ungrouped => r.ungrouped | unitless => r.unitless | unitBefore => r.unitBefore | parentheses => r.parentheses
  | anyCase => r.anyCase | compound => r.compound | fractions => r.fractions | spaceProduct => r.spaceProduct
end ReadFlag

/-- **Why a text is refused**: a flag the codec's reading does not set (the first the closest parse needs), or a
reason of the text itself. -/
inductive ReadReason where
  /-- the text needs a flag the codec does not set -/
  | needs (flag : ReadFlag)
  /-- longer than the reading's maximum, or an exponent or a unit's power past its bounds -/
  | range
  | zeroDenominator
  /-- a whole part before a fraction of one or more, or of zero -/
  | improperFraction
  /-- a compound whose parts are of two dimensions, or not decreasing, or a part of one unit before or more -/
  | compoundOrder
  /-- more decimals than the codec's precision, which it rejects -/
  | excessDecimals
  | syntax
  | unknownSymbol
  /-- a unit alone -/
  | noAmount
  /-- digits of another script -/
  | digits
  /-- two parses of different values -/
  | ambiguous
  deriving DecidableEq, Repr, Inhabited

/-- The reason's name, as the specification names it (`syntax`, `unknownSymbol`, a flag's name). -/
def ReadReason.name : ReadReason → String
  | .needs f => f.name | .range => "range" | .zeroDenominator => "zeroDenominator"
  | .improperFraction => "improperFraction" | .compoundOrder => "compoundOrder" | .excessDecimals => "excessDecimals"
  | .syntax => "syntax" | .unknownSymbol => "unknownSymbol" | .noAmount => "noAmount" | .digits => "digits"
  | .ambiguous => "ambiguous"

instance : ToString ReadReason := ⟨ReadReason.name⟩

namespace Reader

/-- White space: the space separators and the tab. -/
def ws (c : Char) : Bool :=
  c.val == 0x20 || c.val == 0xA0 || c.val == 0x1680 || (0x2000 ≤ c.val && c.val ≤ 0x200A) || c.val == 0x202F ||
    c.val == 0x205F || c.val == 0x3000 || c.val == 9

def inRange (c : Char) (lo hi : Nat) : Bool := lo ≤ c.val.toNat && c.val.toNat ≤ hi

/-- The decimal digits (Nd) of every script, the ASCII ones included. -/
def ndRanges : List (Nat × Nat) :=
  [(0x30, 0x39), (0x660, 0x669), (0x6F0, 0x6F9), (0x7C0, 0x7C9), (0x966, 0x96F), (0x9E6, 0x9EF), (0xA66, 0xA6F),
   (0xAE6, 0xAEF), (0xB66, 0xB6F), (0xBE6, 0xBEF), (0xC66, 0xC6F), (0xCE6, 0xCEF), (0xD66, 0xD6F), (0xDE6, 0xDEF),
   (0xE50, 0xE59), (0xED0, 0xED9), (0xF20, 0xF29), (0x1040, 0x1049), (0x1090, 0x1099), (0x17E0, 0x17E9),
   (0x1810, 0x1819), (0x1946, 0x194F), (0x19D0, 0x19D9), (0x1A80, 0x1A89), (0x1A90, 0x1A99), (0x1B50, 0x1B59),
   (0x1BB0, 0x1BB9), (0x1C40, 0x1C49), (0x1C50, 0x1C59), (0xA620, 0xA629), (0xA8D0, 0xA8D9), (0xA900, 0xA909),
   (0xA9D0, 0xA9D9), (0xA9F0, 0xA9F9), (0xAA50, 0xAA59), (0xABF0, 0xABF9), (0xFF10, 0xFF19), (0x104A0, 0x104A9),
   (0x10D30, 0x10D39), (0x10D40, 0x10D49), (0x11066, 0x1106F), (0x110F0, 0x110F9), (0x11136, 0x1113F),
   (0x111D0, 0x111D9), (0x112F0, 0x112F9), (0x11450, 0x11459), (0x114D0, 0x114D9), (0x11650, 0x11659),
   (0x116C0, 0x116C9), (0x116D0, 0x116E3), (0x11730, 0x11739), (0x118E0, 0x118E9), (0x11950, 0x11959),
   (0x11BF0, 0x11BF9), (0x11C50, 0x11C59), (0x11D50, 0x11D59), (0x11DA0, 0x11DA9), (0x11DE0, 0x11DE9),
   (0x11F50, 0x11F59), (0x16130, 0x16139), (0x16A60, 0x16A69), (0x16AC0, 0x16AC9), (0x16B50, 0x16B59),
   (0x16D70, 0x16D79), (0x1CCF0, 0x1CCF9), (0x1D7CE, 0x1D7FF), (0x1E140, 0x1E149), (0x1E2F0, 0x1E2F9),
   (0x1E4F0, 0x1E4F9), (0x1E5F1, 0x1E5FA), (0x1E950, 0x1E959), (0x1FBF0, 0x1FBF9)]

/-- A digit of another script than ASCII. -/
def otherDigit (c : Char) : Bool := !c.isDigit && ndRanges.any fun (a, b) => inRange c a b

def superDigit (c : Char) : Option Nat :=
  if c.val == 0x2070 then some 0 else if c.val == 0xB9 then some 1 else if c.val == 0xB2 then some 2
  else if c.val == 0xB3 then some 3 else if inRange c 0x2074 0x2079 then some (c.val.toNat - 0x2070) else none

def superMinus (c : Char) : Bool := c.val == 0x207B

/-- A vulgar fraction: its numerator and denominator. -/
def vulgar (c : Char) : Option (Nat × Nat) :=
  match c.val.toNat with
  | 0xBC => some (1, 4) | 0xBD => some (1, 2) | 0xBE => some (3, 4) | 0x2150 => some (1, 7) | 0x2151 => some (1, 9)
  | 0x2152 => some (1, 10) | 0x2153 => some (1, 3) | 0x2154 => some (2, 3) | 0x2155 => some (1, 5)
  | 0x2156 => some (2, 5) | 0x2157 => some (3, 5) | 0x2158 => some (4, 5) | 0x2159 => some (1, 6)
  | 0x215A => some (5, 6) | 0x215B => some (1, 8) | 0x215C => some (3, 8) | 0x215D => some (5, 8)
  | 0x215E => some (7, 8) | 0x2189 => some (0, 3) | _ => none

/-- A character a symbol may hold: none of a number's, a product's or a power's. -/
def symbolChar (c : Char) : Bool :=
  !(ws c || c.isDigit || otherDigit c || (superDigit c).isSome || superMinus c || (vulgar c).isSome ||
    "+-−–.,'’()·*/^×".contains c)

/-- A letter or mark of the scripts a symbol uses: after one, digits read as a power (`m2`), never as an amount. -/
def letterChar (c : Char) : Bool :=
  c.isAlpha || c.val == 0xAA || c.val == 0xB5 || c.val == 0xBA || (inRange c 0xC0 0x24F && c.val != 0xD7 && c.val != 0xF7) ||
    inRange c 0x300 0x3FF || c.val == 0x2126 || c.val == 0x212A || c.val == 0x212B

/-- The micro sign and the Greek mu alike. -/
def micro (t : String) : String := t.map fun c => if c.val == 0xB5 then Char.ofNat 0x3BC else c

/-- A character folded for reading in any case. -/
def foldCase (c : Char) : Char :=
  if c.isUpper then c.toLower
  else if inRange c 0x391 0x3A9 then Char.ofNat (c.val.toNat + 0x20)
  else if c.val == 0xB5 then Char.ofNat 0x3BC
  else if c.val == 0x2126 then Char.ofNat 0x3C9
  else if c.val == 0x212A then 'k'
  else if c.val == 0x212B then Char.ofNat 0xE5
  else c

def pow10 (e : Int) : Rat := if e ≥ 0 then ((10 ^ e.toNat : Nat) : Rat) else 1 / ((10 ^ e.natAbs : Nat) : Rat)

/-- The power of ten in a factor: tens in its numerator less tens in its denominator. -/
def tenPart (f : Rat) : Int := Id.run do
  let mut n := f.num.natAbs
  let mut d := f.den
  let mut k : Int := 0
  for _ in [0:100000] do
    if n == 0 || n % 10 != 0 then break
    n := n / 10
    k := k + 1
  for _ in [0:100000] do
    if d % 10 != 0 then break
    d := d / 10
    k := k - 1
  k

/-- The parses from a position: where each ends, the flags it used, and what it read. -/
abbrev Alt (α : Type) := List (Nat × List ReadFlag × α)

/-- A unit read: its symbols with their powers; a symbol the vocabulary lacks is kept, its parse flagged. -/
abbrev UnitRead := List (String × Int)

/-- A quantity read: a sign, a magnitude (or why it has none), a unit (none: unitless), and the unit's text. -/
structure Part where
  neg : Bool
  mag : Except ReadReason Rat
  unit : Option (UnitRead × String)
  /-- `5 1/m` where spaces group digits: `5 1` reads as digits too. -/
  ambiguous : Bool := false

/-- What a parse knows of its codec. -/
structure Marks where
  decimal : Char
  group : Option Char
  indian : Bool
  space : Option Char
  before : Bool
  maxExp : Nat

structure Reader where
  s : Array Char
  c : Marks
  exact : Std.HashMap String String
  folded : Std.HashMap String String
  /-- whether the symbol, flagged `unknownSymbol` otherwise -/
  unknown : String → Bool := fun _ => false

namespace Reader

def n (r : Reader) : Nat := r.s.size
def at? (r : Reader) (i : Nat) : Option Char := r.s[i]?
def is (r : Reader) (i : Nat) (ch : Char) : Bool := r.at? i == some ch

/-- The end of the run of ASCII digits from `i`. -/
def run (r : Reader) (i : Nat) : Nat := Id.run do
  let mut j := i
  while (r.at? j).any Char.isDigit do j := j + 1
  j

def natOf (r : Reader) (i j : Nat) : Nat := Id.run do
  let mut v := 0
  for k in [i:j] do v := v * 10 + (r.s[k]!.val.toNat - 48)
  v

def text (r : Reader) (i j : Nat) : String := String.ofList (r.s.extract i j).toList

/-- A group mark at `i`: the codec's (no flag), or a look-alike of it. -/
def groupAt (r : Reader) (i : Nat) : Option (List ReadFlag) := do
  let g ← r.c.group
  let ch ← r.at? i
  if ch == g then return []
  let spaceMark := g == ' ' || g.val == 0xA0 || g.val == 0x202F || g.val == 0x2009
  if (spaceMark && ws ch && ch.val != 9) || (g == '\'' && ch == '’') || (g == '’' && ch == '\'') then
    return [.lookalikes]
  none

/-- Integer digits, grouped or not: every end, with the flags used. -/
def integer (r : Reader) (i : Nat) : Alt Nat := Id.run do
  let j := r.run i
  if j == i then return []
  let len := j - i
  let lead := r.is i '0'
  let mut out : Alt Nat := [(j, (if lead && len > 1 then [.leadingZeros] else []) ++
    (if r.c.group.isSome && len > 3 then [.ungrouped] else []), r.natOf i j)]
  -- a group mark never follows a leading zero: `0,500` is no grouping of 500
  if r.c.group.isSome && len ≤ (if r.c.indian then 2 else 3) && !lead then
    -- groups of three (thousands), or of two then a last of three (indian)
    let rec go (p : Nat) (v : Nat) (fl : List ReadFlag) (fuel : Nat) : Alt Nat :=
      match fuel with
      | 0 => []
      | fuel + 1 =>
        match r.groupAt p with
        | none => []
        | some gf =>
          let q := r.run (p + 1)
          let size := q - (p + 1)
          let v' := v * 10 ^ size + r.natOf (p + 1) q
          if size == 3 then
            let here := (q, fl ++ gf, v')
            if r.c.indian then [here] else here :: go q v' (fl ++ gf) fuel
          else if size == 2 && r.c.indian then go q v' (fl ++ gf) fuel
          else []
    out := out ++ go j (r.natOf i j) [] r.n
  out

/-- Digits after the decimal mark, as a fraction. -/
def decimals (r : Reader) (i j : Nat) : Rat := (r.natOf i j : Rat) / pow10 (j - i : Nat)

/-- An exponent's digits: `-`? DIGIT+, its value and flags. -/
def exponentDigits (r : Reader) (i : Nat) (signs : Bool) : Option (Nat × List ReadFlag × Int) := do
  let (neg, k) := if signs && r.is i '-' then (true, i + 1) else if signs && r.is i '+' then (false, i + 1) else (false, i)
  let e := r.run k
  if e == k then none
  let v : Int := r.natOf k e
  some (e, if r.is k '0' && e - k > 1 then [.leadingZeros] else [], if neg then -v else v)

/-- Superscript digits, `⁻`? first. -/
def superExp (r : Reader) (i : Nat) : Option (Nat × Int) := Id.run do
  let (neg, k) := if (r.at? i).any superMinus then (true, i + 1) else (false, i)
  let mut j := k
  let mut v : Int := 0
  while (r.at? j).any (fun c => (superDigit c).isSome) do
    v := v * 10 + ((superDigit r.s[j]!).getD 0 : Nat)
    j := j + 1
  if j == k then return none
  some (j, if neg then -v else v)

/-- A value times ten to a power, the power bounded before it is computed. -/
def scaled (r : Reader) (v : Rat) (e : Int) : Except ReadReason Rat :=
  if e.natAbs > r.c.maxExp then .error .range else .ok (v * pow10 e)

/-- A decimal number, with its exponent if any. -/
def number (r : Reader) (i : Nat) : Alt (Except ReadReason Rat) := Id.run do
  let mut base : Alt Rat := []
  for (p, f, v) in r.integer i do
    base := (p, f, (v : Rat)) :: base
    if r.is p r.c.decimal then
      let q := r.run (p + 1)
      if q > p + 1 then base := (q, f, (v : Rat) + r.decimals (p + 1) q) :: base
      else base := (p + 1, f ++ [.trailingPoint], (v : Rat)) :: base
  if r.is i r.c.decimal then
    let q := r.run (i + 1)
    if q > i + 1 then base := (q, [.bareFraction], r.decimals (i + 1) q) :: base
  let mut out : Alt (Except ReadReason Rat) := []
  for (p, f, v) in base do
    out := (p, f, .ok v) :: out
    if r.is p 'e' || r.is p 'E' then
      if let some (q, g, e) := r.exponentDigits (p + 1) true then out := (q, f ++ [.scientific] ++ g, r.scaled v e) :: out
    -- `×` or `*`, then `10` and a power; white space around the sign with extraSpace (`25 × 60.5`)
    let mut x := p
    while (r.at? x).any ws do x := x + 1
    if (r.is x '×' || r.is x '*') then
      let mut t := x + 1
      while (r.at? t).any ws do t := t + 1
      let f := f ++ [.timesTen] ++ (if x > p || t > x + 1 then [.extraSpace] else [])
      if r.is t '1' && r.is (t + 1) '0' then
        if r.is (t + 2) '^' then
          if let some (q, g, e) := r.exponentDigits (t + 3) false then
            out := (q, f ++ g, r.scaled v e) :: out
          else if r.is (t + 3) '-' then
            if let some (q, g, e) := r.exponentDigits (t + 4) false then
              out := (q, f ++ g, r.scaled v (-e)) :: out
        else if let some (q, e) := r.superExp (t + 2) then out := (q, f, r.scaled v e) :: out
  out

/-- A fraction: `n/d`, a vulgar fraction, a whole part before either; zero denominators and a whole part before an
improper fraction refused. -/
def fraction (r : Reader) (i : Nat) : Alt (Except ReadReason Rat) := Id.run do
  let simple (k : Nat) : Option (Nat × Nat × Nat) := do
    let a := r.run k
    if a == k || !r.is a '/' then none
    let b := r.run (a + 1)
    if b == a + 1 then none
    some (b, r.natOf k a, r.natOf (a + 1) b)
  let fracAt (k : Nat) : Option (Nat × Nat × Nat) :=
    match simple k with
    | some x => some x
    | none => (r.at? k).bind vulgar |>.map fun (p, q) => (k + 1, p, q)
  let value (whole : Option Nat) (p q : Nat) : Except ReadReason Rat :=
    if q == 0 then .error .zeroDenominator
    else if whole.isSome && (p ≥ q || p == 0) then .error .improperFraction
    else .ok ((whole.getD 0 : Rat) + (p : Rat) / (q : Rat))
  let mut out : Alt (Except ReadReason Rat) := []
  if let some (e, p, q) := fracAt i then out := (e, [.fractions], value none p q) :: out
  let j := r.run i
  if j > i then
    let w := r.natOf i j
    for k in [j, j + 1] do
      if k == j + 1 && !(r.at? j).any ws then continue
      -- a whole part, then `n/d` or a vulgar fraction; `1 1/2` and `1½`
      if let some (e, p, q) := fracAt k then
        if k == j && (simple k).isSome then continue
        out := (e, [.fractions], value (some w) p q) :: out
  out

def magnitude (r : Reader) (i : Nat) : Alt (Except ReadReason Rat) := r.number i ++ r.fraction i

/-- An amount: a sign and a magnitude, or a magnitude in parentheses; unsigned in a compound's later parts. -/
def amount (r : Reader) (i : Nat) (signed : Bool) : Alt (Bool × Except ReadReason Rat) := Id.run do
  let plain := (r.magnitude i).map fun (p, f, v) => (p, f, (false, v))
  if !signed then return plain
  let sign : Option (List ReadFlag) := match r.at? i with
    | some '-' => some [] | some '+' => some [.plus] | some '−' => some [.unicodeMinus]
    | some '–' => some [.lookalikes] | _ => none
  let mut out := plain
  if let some sf := sign then
    out := out ++ (r.magnitude (i + 1)).map fun (p, f, v) => (p, sf ++ f, (r.at? i != some '+', v))
  if r.is i '(' then
    for (p, f, v) in r.magnitude (i + 1) do
      if r.is p ')' then out := out ++ [(p + 1, [.parentheses] ++ f, (true, v))]
  out

/-- What separates an amount and its unit. -/
def gap (r : Reader) (i : Nat) : Alt Unit := Id.run do
  let mut out : Alt Unit := []
  let own := (r.c.space.bind fun sp => if r.is i sp then some () else none).isSome
  if own then out := (i + 1, [], ()) :: out
  let mut j := i
  while (r.at? j).any ws do j := j + 1
  if j > i && !(own && j == i + 1) then out := (j, [.extraSpace], ()) :: out
  out := (i, if r.c.space.isNone then [] else [.attachedUnit], ()) :: out
  out

/-- A symbol and its power; an unknown symbol is kept, its parse marked by `none` among the flags' owner. -/
def factor (r : Reader) (i : Nat) : List (Nat × List ReadFlag × Bool × (String × Int)) := Id.run do
  let mut j := i
  while (r.at? j).any symbolChar do j := j + 1
  if j == i then return []
  let tok := micro (r.text i j)
  let (sym, f, known) := match r.exact.get? tok with
    | some s => (s, [], true)
    | none => match r.folded.get? (tok.map foldCase) with
      | some s => (s, [ReadFlag.anyCase], true)
      | none => (tok, [], false)
  if r.is j '^' then
    let k := if r.is (j + 1) '-' then j + 2 else j + 1
    let e := r.run k
    if e == k then return []
    let v : Int := r.natOf k e
    return [(e, f ++ (if r.is k '0' && e - k > 1 then [.leadingZeros] else []), known, (sym, if k == j + 2 then -v else v))]
  if let some (e, v) := r.superExp j then return [(e, f, known, (sym, v))]
  [(j, f, known, (sym, 1))]

/-- Parses of units: where each ends, the flags, whether every symbol is known, the unit. -/
abbrev UAlt := List (Nat × List ReadFlag × Bool × UnitRead)

/-- Symbols times symbols: `·`, `*`, or a space. -/
partial def product (r : Reader) (i : Nat) : UAlt :=
  (r.factor i).flatMap fun (p, f, k, x) =>
    let here : UAlt := [(p, f, k, [x])]
    let sep : Option (List ReadFlag) :=
      if r.is p '·' || r.is p '*' then some [] else if r.is p ' ' then some [.spaceProduct] else none
    match sep with
    | none => here
    | some sf => here ++ (r.product (p + 1)).map fun (q, g, k', xs) => (q, f ++ sf ++ g, k && k', x :: xs)

/-- A unit: a product, over at most one solidus a symbol or a product in parentheses. -/
def unit (r : Reader) (i : Nat) : UAlt :=
  -- `1/s`: one over a unit
  let one : UAlt := if r.is i '1' && r.is (i + 1) '/' then [(i + 1, [], true, [])] else []
  (one ++ r.product i).flatMap fun (p, f, k, xs) =>
    let inv (ys : UnitRead) := ys.map fun (s, e) => (s, -e)
    let after : UAlt :=
      if !r.is p '/' then []
      else if r.is (p + 1) '(' then
        (r.product (p + 2)).filterMap fun (q, g, k', ys) =>
          if r.is q ')' then some (q + 1, f ++ g, k && k', xs ++ inv ys) else none
      else (r.factor (p + 1)).map fun (q, g, k', y) => (q, f ++ g, k && k', xs ++ inv [y])
    if xs.isEmpty then after else (p, f, k, xs) :: after

/-- Parses of parts: where each ends, the flags, whether every symbol is known, what it read. -/
abbrev PAlt (α : Type) := List (Nat × List ReadFlag × Bool × α)

/-- A quantity: an amount and its unit after, or before, or none. -/
def quantity (r : Reader) (i : Nat) (signed : Bool) : PAlt Part := Id.run do
  let mut out : PAlt Part := []
  let spaceGroups := r.c.group.any fun g => ws g
  for (p, f, (neg, v)) in r.amount i signed do
    out := (p, f ++ [.unitless], true, ⟨neg, v, none, false⟩) :: out
    for (q, g, ()) in r.gap p do
      for (e, h, k, u) in r.unit q do
        let oneOver := r.is q '1' && q > p
        out := (e, f ++ g ++ h, k, ⟨neg, v, some (u, r.text q e), oneOver && spaceGroups⟩) :: out
  -- a unit before the amount, a sign before both; attached to the amount (`€12`) but after a letter only where the
  -- codec writes no space: `m2` and `cm3` are never 2 m and 3 cm
  let sign : Option (List ReadFlag × Bool) := if !signed then none else match r.at? i with
    | some '-' => some ([], true) | some '+' => some ([.plus], false) | some '−' => some ([.unicodeMinus], true)
    | some '–' => some ([.lookalikes], true) | _ => none
  let starts : List (Nat × List ReadFlag × Bool) := [(i, [], false)] ++ (match sign with
    | some (sf, neg) => [(i + 1, sf, neg)] | none => [])
  for (k, sf, sneg) in starts do
    for (p, f, kn, u) in r.unit k do
      for (q, g, ()) in r.gap p do
        if q == p && r.c.space.isSome && p > 0 && (r.at? (p - 1)).any letterChar then continue
        for (e, h, (neg, v)) in r.amount q (signed && k == i) do
          out := (e, sf ++ f ++ g ++ h ++ (if r.c.before then [] else [.unitBefore]), kn,
            ⟨neg || sneg, v, some (u, r.text k p), false⟩) :: out
  out

/-- A compound: an amount and its unit, then magnitudes and units after white space. -/
partial def compoundRest (r : Reader) (i : Nat) : PAlt (List Part) := Id.run do
  let mut j := i
  while (r.at? j).any ws do j := j + 1
  if j == i then return []
  let mut out : PAlt (List Part) := []
  for (p, f, (_, v)) in r.amount j false do
    for (q, g, ()) in r.gap p do
      for (e, h, k, u) in r.unit q do
        let part : Part := ⟨false, v, some (u, r.text q e), false⟩
        out := (e, f ++ g ++ h, k, [part]) :: out
        out := out ++ (r.compoundRest e).map fun (e', fl, k', ps) => (e', f ++ g ++ h ++ fl, k && k', part :: ps)
  out

def compound (r : Reader) (i : Nat) : PAlt (List Part) :=
  ((r.quantity i true).filter fun (_, _, _, x) => x.unit.isSome).flatMap fun (p, f, k, first) =>
    (r.compoundRest p).map fun (e, g, k', rest) => (e, [.compound] ++ f ++ g, k && k', first :: rest)

/-- The whole text: white space around, a quantity, a compound, or a quantity in parentheses. -/
def whole (r : Reader) : PAlt (List Part) := Id.run do
  let mut i := 0
  while (r.at? i).any ws do i := i + 1
  let lead := if i > 0 then [ReadFlag.extraSpace] else []
  let mut bodies : PAlt (List Part) := (r.quantity i true).map fun (p, f, k, x) => (p, f, k, [x])
  bodies := bodies ++ r.compound i
  if r.is i '(' then
    for (p, f, k, x) in r.quantity (i + 1) false do
      if r.is p ')' then bodies := bodies ++ [(p + 1, [.parentheses] ++ f, k, [{ x with neg := true }])]
  bodies.filterMap fun (p, f, k, x) => Id.run do
    let mut e := p
    while (r.at? e).any ws do e := e + 1
    if e != r.n then return none
    some (e, lead ++ f ++ (if e > p then [.extraSpace] else []), k, x)

end Reader
end Reader

/-- A unit read, resolved in a vocabulary: past 1000 in any power, or once combined, out of range; a power of ten
past the reading's maximum and past the vocabulary's largest out of range too. -/
def readUnitOf (v : Vocabulary) (maxExp : Nat) (u : Reader.UnitRead) : Except ReadReason QUnit' := do
  let mut w := QUnit'.one
  for (s, k) in u do
    if k.natAbs > 1000 then throw .range
    let some x := v.unit? s | throw .unknownSymbol
    w := w.mul (x.pow k)
  if w.dimension.entries.any (fun (_, e) => e > 1000 || e < -1000) then throw .range
  let t := (Reader.tenPart w.factor).natAbs
  if t > maxExp && t > v.jargon.foldl (fun m (_, x) => max m (Reader.tenPart x.factor).natAbs) maxExp then throw .range
  pure w

namespace Writer

/-- An amount rounded to `s` decimals by a mode. -/
def roundTo (a : Rat) (s : Int) (mode : RoundingMode) : Rat := (roundRat (a * Reader.pow10 s) mode : Rat) / Reader.pow10 s

/-- The power of ten of a nonzero amount's leading digit. -/
def leadingPlace (a : Rat) : Int := Id.run do
  let x := if a < 0 then -a else a
  let mut e : Int := (toString x.num.natAbs).length - (toString x.den).length
  for _ in [0:4] do
    if x < Reader.pow10 e then e := e - 1
    else if x ≥ Reader.pow10 (e + 1) then e := e + 1
  e

/-- The scale `n` significant digits of an amount are written at (D77): one less after a carry (`9.996` to three
digits is `10.0`); zero at `n − 1` decimals. -/
def significantScale (a : Rat) (n : Nat) (mode : RoundingMode) : Int :=
  if a == 0 then (n : Int) - 1 else
  let s := (n : Int) - 1 - leadingPlace a
  let r := roundTo a s mode
  if (if r < 0 then -r else r) ≥ Reader.pow10 (leadingPlace a + 1) then s - 1 else s

end Writer

/-- The amount in the unit read, after the codec's precision: kept, rejected, or rounded. -/
def excessOf (n : Notation) (k : Dimension) (a : Rat) : Except ReadReason Rat := do
  let some p := n.precisionFor k | return a
  let s : Int := match p.significant with
    | some m => Writer.significantScale a m p.mode
    | none => p.scale.getD 0
  let x := a * Reader.pow10 s
  if x.den == 1 || n.read.excessDecimals == .keep then return a
  if n.read.excessDecimals == .reject || p.mode == .unnecessary then throw .excessDecimals
  pure ((roundRat x p.mode : Rat) / Reader.pow10 s)

/-- A quantity read from a text: its dimension and its kind are known once read. -/
abbrev Decoded := Σ k, Quantity.AnyKind k

/-- A quantity read in a unit naming no kind. -/
def Decoded.ofNoKind : (Σ k, Quantity k) → Decoded | ⟨k, q⟩ => ⟨k, none, q⟩

/-- A quantity of an exact amount in a unit: the amount as it is when it has a decimal, else its numerator in the
unit divided by its denominator (`1/3 h` is one twenty minutes). -/
def quantityOf (u : QUnit') (a : Rat) : Σ k, Quantity k :=
  if h : IsDecimal a then ⟨u.dimension, Quantity.make ⟨a, h⟩ ⟨u, rfl⟩⟩ else
  have hd : (0 : Rat) < (a.den : Rat) := by exact_mod_cast a.den_pos
  let w : QUnit' := ⟨u.dimension, u.factor / a.den, by rw [Rat.div_def]; exact Rat.mul_pos u.pos (Rat.inv_pos.2 hd)⟩
  ⟨w.dimension, Quantity.make (Decimal.ofInt a.num) ⟨w, rfl⟩⟩

/-- A parse's quantity: a quantity's, or a compound's sum (one dimension, units decreasing, each part less than one
of the unit before), written in its last unit. -/
def partsValue (v : Vocabulary) (n : Notation) (ps : List Reader.Part) : Except ReadReason Decoded := do
  match ps with
  | [p] =>
    if p.ambiguous then throw .ambiguous
    let m ← p.mag
    let a := if p.neg then -m else m
    match p.unit with
    | none => let a ← excessOf n Dimension.one a; pure (.ofNoKind (quantityOf QUnit'.one a))
    | some (u, t) =>
      let w ← readUnitOf v n.read.maximumExponent u
      let a ← excessOf n w.dimension a
      let ⟨k, q⟩ := quantityOf w a
      pure ⟨k, v.kindOf? t, q.adopt⟩
  | first :: _ =>
    let mut parts : List (QUnit' × Rat) := []
    for p in ps do
      let m ← p.mag
      let some (u, _) := p.unit | throw .compoundOrder
      parts := parts ++ [(← readUnitOf v n.read.maximumExponent u, m)]
    let some (w0, _) := parts.head? | throw .syntax
    let mut prev : Option Rat := none
    let mut sum : Rat := 0
    for (w, m) in parts do
      if w.dimension != w0.dimension then throw .compoundOrder
      if let some pf := prev then
        if w.factor ≥ pf || m * w.factor ≥ pf then throw .compoundOrder
      prev := some w.factor
      sum := sum + m * w.factor
    let some (last, _) := parts.getLast? | throw .syntax
    let a ← excessOf n w0.dimension (sum / last.factor)
    pure (.ofNoKind (quantityOf last (if first.neg then -a else a)))
  | [] => throw .syntax

/-- **Reads a text** with a vocabulary and a notation: its quantity, or why it is refused (quantity-spec D66). -/
def readText (v : Vocabulary) (n : Notation) (t : String) : Except ReadReason Decoded := do
  let s := t.toList.toArray
  if s.size > n.read.maximumLength then throw .range
  if s.any Reader.otherDigit then throw .digits
  let syms := v.jargon.map (·.1)
  let exact : Std.HashMap String String := syms.foldl (fun m x => m.insert (Reader.micro x) x) {}
  let folded : Std.HashMap String String :=
    syms.foldl (fun m x => if m.contains (x.map Reader.foldCase) then m else m.insert (x.map Reader.foldCase) x) {}
  let marks : Reader.Marks :=
    ⟨n.decimal, n.group, n.grouping == .indian, n.space.toList.head?, n.position == .before, n.read.maximumExponent⟩
  let r : Reader.Reader := { s, c := marks, exact, folded }
  let parses := r.whole
  if parses.isEmpty then
    -- a unit alone, else a text the grammar does not admit
    let mut i := 0
    while (r.at? i).any Reader.ws do i := i + 1
    let alone := (r.unit i).filter fun (p, _, _, _) => Id.run do
      let mut e := p
      while (r.at? e).any Reader.ws do e := e + 1
      e == r.n
    if alone.any (fun (_, _, k, _) => k) then throw .noAmount
    if !alone.isEmpty then throw .unknownSymbol
    throw .syntax
  let known := parses.filter fun (_, _, k, _) => k
  if known.isEmpty then throw .unknownSymbol
  -- what the codec reads without its reading saying so: what it writes
  let free (g : ReadFlag) : Bool :=
    (g == .parentheses && n.negative == .parentheses) || (g == .unitBefore && n.position == .before) ||
      (g == .fractions && n.writesFractions)
  let missing (f : List ReadFlag) : List ReadFlag := ReadFlag.all.filter fun g => f.contains g && !g.setIn n.read && !free g
  let allowed := known.filter fun (_, f, _, _) => (missing f).isEmpty
  if allowed.isEmpty then
    let fewest := (known.map fun (_, f, _, _) => (missing f).length).foldl min ReadFlag.all.length
    let closest := known.filter fun (_, f, _, _) => (missing f).length == fewest
    let some flag := ReadFlag.all.find? (fun g => closest.any fun (_, f, _, _) => (missing f).contains g) | throw .syntax
    throw (.needs flag)
  let outcomes := allowed.map fun (_, _, _, ps) => partsValue v n ps
  let values := outcomes.filterMap fun o => o.toOption
  match values with
  | x :: rest => if rest.any (fun y => y.2.2.value != x.2.2.value || y.1 != x.1) then throw .ambiguous else pure x
  | [] =>
    let reasons := outcomes.filterMap fun o => match o with | .error e => some e | .ok _ => none
    let semantic : List ReadReason := [.range, .zeroDenominator, .improperFraction, .compoundOrder, .excessDecimals]
    throw ((semantic.find? reasons.contains).getD (reasons.headD .syntax))

/-- Reads a quantity with a codec (`look` is kept for compiled codecs; the reader builds its own tables). -/
def decodeWith (_look : String → Option QUnit') (c : Codec) (text : String) : Except ReadReason Decoded :=
  readText c.vocabulary c.style text

/-! ## Writing: a function of the value alone

A quantity is written from its value alone, never from how it was written or computed (quantity-spec D78): its
unit chosen (the base unit, the compact one, or one a codec prefers, a ladder's by magnitude), named by the symbol
that writes it or its plainest composition, its amount rounded only by the precision or written as a fraction, its
digits grouped, laid out, and read back by the codec's own reader to the value written (TW1 to TW25). Only texts of
the value's kind, or of none, write it (D88). -/

/-- **Why a quantity has no text** under a codec. -/
inductive WriteReason where
  /-- the precision's mode is `unnecessary` and the amount needs rounding -/
  | inexact
  /-- past the codec's range: longer than it reads, or a unit's power past its bound -/
  | outOfRange
  /-- no finite decimal, and the codec writes the dimension exactly -/
  | nonTerminating
  /-- a text its own reader would not read back to the value written -/
  | unreadable
  /-- a unit of another dimension, or naming another kind than the value's (D88) -/
  | refused
  deriving DecidableEq, Repr, Inhabited

def WriteReason.name : WriteReason → String
  | .inexact => "inexact" | .outOfRange => "out-of-range" | .nonTerminating => "non-terminating"
  | .unreadable => "unreadable" | .refused => "refused"

instance : ToString WriteReason := ⟨WriteReason.name⟩

namespace Writer

/-- The symbols that write units: each unit's first symbol, in declaration order (D62), a symbol before a dimension's
name (`€` before `EUR`). -/
def names (v : Vocabulary) : List (String × QUnit') :=
  let first := v.jargon.foldl (fun acc (s, u) => if acc.any (·.2 == u) then acc else acc ++ [(s, u)]) []
  first.map fun (s, u) =>
    if v.bases.contains s then match v.jargon.find? (fun (t, w) => w == u && !v.bases.contains t) with
      | some (t, _) => (t, u)
      | none => (s, u)
    else (s, u)

/-- A rational to an integer power. -/
def ratPow (x : Rat) (n : Int) : Rat := if n ≥ 0 then x ^ n.toNat else 1 / x ^ n.natAbs

/-- Whether a factor is a power of ten. -/
def isPow10 (x : Rat) : Bool := Id.run do
  if x ≤ 0 then return false
  let y := if x.num == 1 then (x.den : Rat) else x
  if y.den != 1 then return false
  let mut n := y.num.natAbs
  while n % 10 == 0 && n > 1 do n := n / 10
  n == 1

/-- The units of a dimension composed of symbols that write units, each factor with its plainest writing: `a^i`
(`2 ≤ i ≤ 3`) of a symbol of one base dimension, `a^i/b^k` or `a^i·b^j` (`V/m`, `J/kg`, `kW·m^3`). The plainest: the
fewest symbols not coherent, then the smallest `i + |j|`, then no prefix in the denominator (`MV/m`, not `V/µm`), then
the most base units, then the first declared. Only writings `admit` admits compete (D88). -/
def compositions (ns : List (String × QUnit')) (d : Dimension) (admit : String → Bool) :
    List (Rat × (String × Int) × String) := Id.run do
  let isBase (s : String) (u : QUnit') : Bool := u.factor == 1 && u.dimension.entries == [(s, 1)]
  let pure (e : Dimension) : Bool := match e.entries with | [(_, k)] => decide (k > 0) | _ => false
  let pw (k : Nat) := if k == 1 then "" else s!"^{k}"
  let less (x y : List Nat) : Bool := Id.run do
    for (p, q) in x.zip y do
      if p < q then return true
      if p > q then return false
    false
  let mut best : List (Rat × List Nat × (String × Int) × String) := []
  let mut cands : Array (Rat × List Nat × (String × Int) × String) := #[]
  let indexed := ns.zipIdx
  for ((a, ua), ia) in indexed do
    let da := ua.dimension
    let fa := ua.factor
    if da.entries.isEmpty then continue
    let coA := if fa == 1 then 0 else 1
    let baseA := if isBase a ua then 1 else 0
    for i in ((if pure da then [1, 2, 3] else [1]) : List Int) do
      if i ≥ 2 && pure da && da.zpow i == d then
        cands := cands.push (ratPow fa i, [coA, i.toNat, 0, 2 - baseA, ia, 0], (a, i), s!"{a}^{i}")
      -- a symbol is one symbol whatever its dimension's sign: `GHz^2`, `Hz^3`
      if i == 1 then
        if let [(_, k)] := da.entries then
          if k < 0 then
            for i2 in ([2, 3] : List Int) do
              if da.zpow i2 == d then
                cands := cands.push (ratPow fa i2, [coA, i2.toNat, 0, 2 - baseA, ia, 0], (a, i2), s!"{a}^{i2}")
      -- a negative power of a symbol of one base dimension whose factor is no power of ten (`h^-1`, `min^-2`)
      if pure da && !isPow10 fa && da.zpow (-i) == d then
        cands := cands.push (ratPow fa (-i), [coA, i.toNat, 0, 2 - baseA, ia, 0], (a, -i), s!"{a}^-{i}")
      -- what `a^i` leaves of `d` is one base dimension `x^e`, written by a symbol of `x` alone
      let rest := d.mul (da.zpow (-i))
      let some (x, e) := (match rest.entries with | [(x, e)] => some (x, e) | _ => none) | continue
      for ((b, ub), ib) in indexed do
        let db := ub.dimension
        let fb := ub.factor
        let [(y, k)] := db.entries | continue
        if y != x then continue
        -- two symbols of one base dimension say nothing one alone could not (`m/mL`)
        if db == da || !pure db || (pure da && da.entries.map (·.1) == db.entries.map (·.1)) then continue
        for j in ([-3, -2, -1, 1, 2, 3] : List Int) do
          if k * j != e then continue
          let coB := if fb == 1 then 0 else 1
          let score := [coA + coB, i.toNat + j.natAbs, (if j < 0 then coB else 0),
            2 - baseA - (if isBase b ub then 1 else 0), ia, ib + 1]
          let text := s!"{a}{pw i.toNat}" ++ (if j < 0 then s!"/{b}{pw j.natAbs}" else s!"·{b}{pw j.natAbs}")
          cands := cands.push (ratPow fa i * ratPow fb j, score, (a, i), text)
  for (f, score, num, text) in cands do
    if !admit text then continue
    match best.find? (·.1 == f) with
    | some (_, s', _) => if less score s' then best := best.map fun e => if e.1 == f then (f, score, num, text) else e
    | none => best := best ++ [(f, score, num, text)]
  best.map fun (f, _, num, t) => (f, num, t)

/-- The texts a writer chooses among for a value of a dimension, by its kind (D88): those naming its kind where the
vocabulary writes the dimension in one (then `true`), else those naming no kind. -/
def admitFor (v : Vocabulary) (ns : List (String × QUnit')) (d : Dimension) (kind : Option String) :
    (String → Bool) × Bool :=
  let ofKind (t : String) : Bool := kind.isSome && v.kindOf? t == kind
  if kind.isSome && (v.jargon.any (fun (s, u) => u.dimension == d && ofKind s) || !(compositions ns d ofKind).isEmpty) then
    (ofKind, true)
  else (fun t => (v.kindOf? t).isNone, false)

/-- The symbols a writer chooses among (D88): those that write units, and, of a kind, every symbol of it, by text. -/
def namesFor (v : Vocabulary) (ns : List (String × QUnit')) (admit : String → Bool) (ofKind : Bool) :
    List (String × QUnit') :=
  let own := ns.filter fun (s, _) => admit s
  if !ofKind then own else
  let more := (v.jargon.filter fun (s, _) => admit s && !own.any (·.1 == s)).toArray.qsort (·.1 < ·.1)
  own ++ more.toList

/-- A unit's writing: the symbol that writes it, else its plainest composition, else, coherent, the dimension's
normal form; none for a unit nothing writes. Only texts of the value's kind, or of none (D88). -/
def unitName (v : Vocabulary) (ns : List (String × QUnit')) (d : Dimension) (kind : Option String) (f : Rat) :
    Option String := Id.run do
  let (admit, ofKind) := admitFor v ns d kind
  let cands := namesFor v ns admit ofKind
  if d.entries.isEmpty && f == 1 then
    if let some (s, _) := cands.find? (fun (_, u) => u.dimension.entries.isEmpty && u.factor == 1) then return some s
    return some ""
  if let some (s, _) := cands.find? (fun (_, u) => u.dimension == d && u.factor == f) then return some s
  let comps := compositions ns d admit
  if f == 1 && ofKind then if let some (_, _, t) := comps.find? (·.1 == 1) then return some t
  if f == 1 then return some d.print
  if let some (_, _, t) := comps.find? (·.1 == f) then return some t
  none

/-- The largest power of ten a codec reads in a unit: its maximum, or its vocabulary's own largest. -/
def unitBound (v : Vocabulary) (maxExp : Nat) : Nat :=
  v.jargon.foldl (fun m (_, u) => max m (Reader.tenPart u.factor).natAbs) maxExp

/-- The compact unit of a value (TW22): among the units of its dimension whose factor is a power of ten, the largest
keeping the amount at least one, else the base unit, and for zero; a dimension with none, the base unit's plainest
composition with one prefix in its numerator (`10 MV/m`). Only units the codec reads, of the value's kind or of none. -/
def compactUnit (v : Vocabulary) (ns : List (String × QUnit')) (d : Dimension) (kind : Option String) (val : Rat)
    (bound : Nat) : Rat × String := Id.run do
  let (admit, ofKind) := admitFor v ns d kind
  let own : List (Rat × String) := (namesFor v ns admit ofKind).filterMap fun (sym, u) =>
    if u.dimension == d && isPow10 u.factor then some (u.factor, sym) else none
  let comps := compositions ns d admit
  let base := match own.find? (·.1 == 1) with
    | some (_, sym) => sym
    | none => match (if ofKind then comps.find? (·.1 == 1) else none) with
      | some (_, _, t) => t
      | none => if d.entries.isEmpty then "" else d.print
  let cands : List (Rat × String) := Id.run do
    if !own.isEmpty || d.entries.isEmpty then return own
    let some (_, (num, i), _) := comps.find? (·.1 == 1) | return []
    let some (_, un) := ns.find? (·.1 == num) | return []
    ns.filterMap fun (_, u) =>
      if u.dimension != un.dimension || !isPow10 (u.factor / un.factor) then none else
      let F := ratPow (u.factor / un.factor) i
      (comps.find? (·.1 == F)).map fun (_, _, t) => (F, t)
  if val == 0 then return (1, base)
  let a := if val < 0 then -val else val
  let m := unitBound v bound
  let cands := cands.filter fun p => (Reader.tenPart p.1).natAbs ≤ m
  let mut best : Option (Rat × String) := none
  for (f, sym) in cands do
    if a ≥ f && (best.all fun b => decide (b.1 < f)) then best := some (f, sym)
  match best with
  | some (f, sym) => if f > 1 || (a < 1 && f < 1) then return (f, sym) else return (1, base)
  | none => return (1, base)

/-- A ladder's unit (D73): the largest listed keeping the amount at least one, the smallest when none does; zero in
the base unit when listed, else in the smallest. -/
def ladderUnit (cands : List (Rat × String)) (val : Rat) : Rat × String := Id.run do
  let a := if val < 0 then -val else val
  let some first := cands.head? | return (1, "")
  if val == 0 then if let some b := cands.find? (·.1 == 1) then return b
  let mut smallest := first
  let mut best : Option (Rat × String) := none
  for c in cands do
    if c.1 < smallest.1 then smallest := c
    if a ≥ c.1 && (best.all fun b => decide (b.1 < c.1)) then best := some c
  return best.getD smallest

/-- The scale, mode and minimum decimals an amount of a dimension is written with, if rounded. -/
def precisionOf (n : Notation) (d : Dimension) (a : Rat) : Option (Int × RoundingMode × Option Nat) := do
  let p ← n.precisionFor d
  match p.significant with
  | some k => some (significantScale a k p.mode, p.mode, none)
  | none => some (p.scale.getD 0, p.mode, p.minimum)

/-- Integer digits grouped by the codec's mark. -/
def grouped (n : Notation) (ds : String) : String := Id.run do
  let some g := n.group | return ds
  let cs := ds.toList
  if cs.length ≤ 3 then return ds
  let len := cs.length
  let indian := n.grouping == .indian
  let mut out : List Char := []
  let mut i := 0
  for ch in cs do
    let boundary := if indian then i == len - 3 || (i < len - 3 && (len - 3 - i) % 2 == 0) else (len - i) % 3 == 0
    if i > 0 && boundary then out := out ++ [g]
    out := out ++ [ch]
    i := i + 1
  String.ofList out

/-- A non-negative decimal amount's digits: grouped integer, the decimal mark, `atLeast` decimals at least. -/
def decimalDigits (n : Notation) (a : Rat) (atLeast : Nat) : Option String := Id.run do
  let mut places := 0
  let mut x := a
  if atLeast > n.read.maximumLength then return none
  while x.den != 1 do
    if places > n.read.maximumLength then return none
    x := x * 10
    places := places + 1
  let k := max places atLeast
  let m := (a * Reader.pow10 k).num.natAbs
  let digits := toString m
  let digits := String.ofList (List.replicate (k + 1 - min (k + 1) digits.length) '0') ++ digits
  let cut := digits.length - k
  let intPart := String.ofList (digits.toList.take cut)
  let decPart := String.ofList (digits.toList.drop cut)
  return some (grouped n intPart ++ (if k == 0 then "" else String.singleton n.decimal ++ decPart))

/-- Whether a rational has a finite decimal. -/
def finite (a : Rat) : Bool := Id.run do
  let mut q := a.den
  while q % 2 == 0 do q := q / 2
  while q % 5 == 0 do q := q / 5
  q == 1

/-- The amount's text, unsigned: rounded by the precision, exact, or a reduced fraction; or why it has none. -/
def amountText (n : Notation) (d : Dimension) (a : Rat) : Except WriteReason String := do
  let a := if a < 0 then -a else a
  match precisionOf n d a with
  | some (s, mode, minimum) =>
    let r := roundTo a s mode
    if mode == .unnecessary && r != a then throw .inexact
    let keep : Nat := match minimum with
      | some m => m
      | none => if s < 0 then 0 else s.toNat
    let some t := decimalDigits n r keep | throw .outOfRange
    pure t
  | none =>
    if finite a then
      let some t := decimalDigits n a 0 | throw .outOfRange
      pure t
    else if n.fractionsFor d then pure s!"{a.num.natAbs}/{a.den}"
    else throw .nonTerminating

/-- A unit chosen by magnitude, judged on the amount as written: rounded, then chosen again until it holds
(`999.6 m` to no decimals is `1 km`). -/
def settle (n : Notation) (d : Dimension) (pick : Rat → Rat × String) (val : Rat) : Rat × String := Id.run do
  let mut chosen := pick val
  for _ in [0:4] do
    let a := val / chosen.1
    let next := pick ((match precisionOf n d a with | some (s, m, _) => roundTo a s m | none => a) * chosen.1)
    if next.1 == chosen.1 then break
    chosen := next
  return chosen

end Writer

/-- **Writes a value** of a dimension and a kind with a vocabulary and a notation, read back by `reader` (the same
vocabulary, or a pair's decoder's): its text, or why it has none (TW1 to TW25, D78, D88). -/
def writeText (v : Vocabulary) (n : Notation) (d : Dimension) (val : Rat) (kind : Option String := none)
    (reader : Vocabulary := v) (paired : Bool := false) (readerStyle : Notation := n) :
    Except WriteReason String := do
  -- a pair writes only the symbols its decoder reads as the very unit (D74)
  let ns := if paired then (Writer.names v).filter (fun (t, u) => reader.unit? t == some u) else Writer.names v
  let readsAlike (t : String) (u : QUnit') : Bool := !paired || match reader.parseUnit t with
    | some w => w.dimension == u.dimension && w.factor == u.factor
    | none => false
  let admits (t : String) : Bool := match v.kindOf? t with | some k => kind == some k | none => true
  let baseName := Writer.unitName v ns d kind 1
  let (f, name) : Rat × Option String := match n.unit with
    | .base => (1, baseName)
    | .compact =>
      let (f, u) := Writer.settle n d (Writer.compactUnit v ns d kind · n.read.maximumExponent) val
      (f, some u)
    | .preferred syms => match syms.lookup d.print with
      | some ts =>
        let cands := ts.filterMap fun t => match v.parseUnit t with
          | some u => if u.dimension == d && admits t && readsAlike t u then some (u.factor, t) else none
          | none => none
        if cands.isEmpty then (1, baseName) else
        let (f, u) := Writer.settle n d (Writer.ladderUnit cands) val
        (f, some u)
      | none => (1, baseName)
  -- a unit nothing writes: the value in the base unit, written in its normal form
  let (f, unit) := match name with
    | some u => (f, u)
    | none => (1, baseName.getD d.print)
  let a := val / f
  -- past the range before any digit is worked out (a million digits cost seconds): a power its reader refuses, or
  -- more integer digits than the text may hold (log₁₀ 2 > 0.3)
  if d.entries.any (fun (_, e) => e.natAbs > 1000) then throw .outOfRange
  let bits := a.num.natAbs.log2
  if bits > a.den.log2 + 1 && (bits - a.den.log2 - 1) * 3 / 10 > n.read.maximumLength then throw .outOfRange
  -- written exactly, an amount's decimals (or its fraction's denominator) are at least log₁₀ of its denominator
  if (Writer.precisionOf n d a).isNone && a.den.log2 * 3 / 10 > n.read.maximumLength then
    let finite := (10 ^ (a.den.log2 + 1)) % a.den == 0
    throw (if finite || n.fractionsFor d then .outOfRange else .nonTerminating)
  let amount ← Writer.amountText n d a
  -- a value rounded to zero has no sign
  let negative := a < 0 && amount.any (fun ch => ch.isDigit && ch != '0')
  let before := n.position == .before
  let core := if unit.isEmpty then amount else if before then unit ++ n.space ++ amount else amount ++ n.space ++ unit
  let text := if !negative then core else if n.negative == .parentheses then "(" ++ core ++ ")" else "-" ++ core
  if text.length > n.read.maximumLength then throw .outOfRange
  -- a text its own reader would not read back to the value written is no writing (TW21)
  let written := (match Writer.precisionOf n d a with | some (s, m, _) => Writer.roundTo a s m | none => a) * f
  match readText reader readerStyle text with
  | .ok ⟨d', _, y⟩ => if d' != d || y.value != written then throw .unreadable
  | .error e => throw (if e == .range then .outOfRange else .unreadable)
  pure text

/-- An amount in a unit, as text: its decimal, or with `fractions` its reduced fraction; the unit after a space. -/
def amountIn (amount : Rat) (unit : String) (fractions : Bool) : Except WriteReason String := do
  let t ← if Writer.finite amount then
      let a := if amount < 0 then -amount else amount
      match Writer.decimalDigits {} a 0 with
      | some d => pure ((if amount < 0 then "-" else "") ++ d)
      | none => throw .outOfRange
    else if fractions then pure s!"{amount.num}/{amount.den}"
    else throw .nonTerminating
  pure (if unit.isEmpty then t else s!"{t} {unit}")

/-- **A quantity in its compact unit** (TW22): the largest unit of a power of ten keeping the amount at least one
(`1500 m` is `1.5 km`, `10 kV/mm` is `10 MV/m`), of its kind or of none (D88). -/
def compactText (v : Vocabulary) (x : Quantity k κ) : Except WriteReason String :=
  let (f, u) := Writer.compactUnit v (Writer.names v) x.unit.dimension x.kind x.value 1000000
  amountIn (x.value / f) u false

/-- **A quantity in a unit** a symbol names: refused for a unit of another dimension or naming another kind (D88). -/
def textIn (v : Vocabulary) (sym : String) (x : Quantity k κ) (fractions : Bool := false) : Except WriteReason String := do
  let some u := v.parseUnit sym | throw .refused
  if u.dimension != x.unit.dimension then throw .refused
  if let some kd := v.kindOf? sym then if x.kind != some kd then throw .refused
  amountIn (x.value / u.factor) sym fractions

/-- **Writes a quantity** with a codec: the round-trip tables show it reads back. -/
def encode (c : Codec) (x : Quantity k κ) : Except WriteReason String :=
  writeText c.vocabulary c.style x.unit.dimension x.value x.kind

/-- **Reads a quantity**: its dimension is known once read (`Σ k, Quantity k`). -/
def decode (c : Codec) (text : String) : Except ReadReason Decoded := decodeWith (fun _ => none) c text

/-- **A round trip**: the quantity written with a codec and read back, the same value; refused when the codec's
precision would change it (writing rounded is `encode`). -/
def roundTrip (c : Codec) (x : Quantity k κ) : Except String (Quantity k κ) := do
  let t ← (encode c x).mapError toString
  let ⟨k', κ', y⟩ ← (decode c t).mapError toString
  if h : k' = k then
    if hκ : κ' = κ then
      let y : Quantity k κ := hκ ▸ h ▸ y
      if y.value == x.value then pure y
      else throw s!"{t} reads back as another value: the precision would change it"
    else throw s!"{t} reads back as another kind"
  else throw s!"{t} reads back in another dimension"

/-- A codec's symbols indexed for reading (in any case when it reads so): the first declared wins. -/
def Codec.unitIndex (c : Codec) : Std.HashMap String QUnit' :=
  let key (s : String) := if c.style.read.anyCase then s.toLower else s
  c.vocabulary.jargon.foldl (fun m (s, u) => if m.contains (key s) then m else m.insert (key s) u) {}

/-- **A codec compiled once**: its symbols indexed for reading, its units' symbols for writing. The indexes are
proved to be the codec's own (`units_eq`), so a compiled codec cannot be forged to read `km` as a time. -/
structure Compiled where
  codec : Codec
  units : Std.HashMap String QUnit'
  units_eq : units = codec.unitIndex

/-- Compiles a codec: each symbol read by a hash lookup (in any case when the codec reads so), each unit's symbol
written by one. -/
def Codec.compile (c : Codec) : Compiled := ⟨c, c.unitIndex, rfl⟩

def Compiled.encode (c : Compiled) (x : Quantity k κ) : Except WriteReason String := Quantity.encode c.codec x

def Compiled.decode (c : Compiled) (text : String) : Except ReadReason Decoded :=
  decodeWith (fun t => c.units.get? (if c.codec.style.read.anyCase then t.toLower else t)) c.codec text

/-- **Reads a quantity of a dimension**: refused when the text is of another. -/
def decodeAs (c : Codec) (k : Dimension) (text : String) : Except String (Quantity.AnyKind k) := do
  let ⟨k', q⟩ ← (decode c text).mapError toString
  if h : k' = k then return h ▸ q else throw (qerr text s!"a {k'.print}, not a {k.print}")


/-! ## Encoders, decoders, pairs, merges -/

/-- **An encoder**: how quantities are written (checked as a codec). -/
structure Encoder where
  vocabulary : Vocabulary
  style : Notation
  checked : (Codec.check vocabulary style).toBool = true

/-- **A decoder**: how text is read (checked as a codec). -/
structure Decoder where
  vocabulary : Vocabulary
  style : Notation
  checked : (Codec.check vocabulary style).toBool = true

/-- The encoder of a codec. -/
def Codec.encoder (c : Codec) : Encoder := ⟨c.vocabulary, c.style, c.checked⟩
/-- The decoder of a codec. -/
def Codec.decoder (c : Codec) : Decoder := ⟨c.vocabulary, c.style, c.checked⟩

/-- The written marks and layout of a notation: what the reader must share with the writer. -/
def Notation.marks (n : Notation) : Char × Option Char × Grouping × String × Position × Negative :=
  (n.decimal, n.group, n.grouping, n.space, n.position, n.negative)

/-- The check of `pair`: the same marks, so a text the encoder writes is laid out as the decoder reads. -/
def pairChecks (e : Encoder) (d : Decoder) : Bool := e.style.marks == d.style.marks

/-- **A codec of an encoder and a decoder** (quantity-spec D68, D74): written with the encoder's notation and the
decoder's reading, in the symbols the decoder reads as the very unit; read by the decoder. -/
structure Paired where
  encoder : Encoder
  decoder : Decoder
  /-- the check of `pair`: a pair is only made by it -/
  checked : pairChecks encoder decoder = true

/-- **Pairs an encoder with a decoder**: refused unless they share marks and layout (`pair_marks`). What the
encoder writes, the decoder reads back to the value written, or the writing is refused (`unreadable`,
`out-of-range`): a symbol the decoder lacks or reads otherwise is never written. -/
def pair (e : Encoder) (d : Decoder) : Except String Paired :=
  if h : pairChecks e d = true then .ok ⟨e, d, h⟩
  else .error "Invalid Codec: the encoder and decoder write different marks"

theorem pair_marks {e : Encoder} {d : Decoder} {p : Paired} (h : pair e d = .ok p) :
    e.style.marks = d.style.marks := by
  unfold pair at h
  split at h
  · rename_i hc
    simpa [pairChecks] using hc
  · cases h

/-- **Writes with a pair**: the encoder's notation, the decoder's reading and symbols; read back by the decoder. -/
def Paired.encode (p : Paired) (x : Quantity k κ) : Except WriteReason String :=
  writeText p.encoder.vocabulary { p.encoder.style with read := p.decoder.style.read } x.unit.dimension x.value x.kind
    p.decoder.vocabulary (paired := true) (readerStyle := p.decoder.style)
/-- **Reads with a pair**: its decoder. -/
def Paired.decode (p : Paired) (text : String) : Except ReadReason Decoded :=
  Quantity.decode ⟨p.decoder.vocabulary, p.decoder.style, p.decoder.checked⟩ text

/-- How a notation writes amounts (D79): its precisions and fractions. -/
def Notation.write (n : Notation) : Option Precision × List (String × Precision) × Bool × List String :=
  (n.precision, n.precisionBy, n.fractions, n.fractionsBy)

/-- A notation without its `write`: what two codecs must share to be merged. -/
def Notation.withoutWrite (n : Notation) : Notation :=
  { n with precision := none, precisionBy := [], fractions := false, fractionsBy := [] }

/-- The notation of two codecs merged (D68): a plain one (the default, its `write` aside) yields to the other, else
the two must be equal without their `write`; the `write` stated by one only, or by both alike, is the merge's. -/
def mergeNotations (a b : Notation) : Except String Notation := do
  let plain : Notation := {}
  let chosen ← if a.withoutWrite == plain then pure b
    else if b.withoutWrite == plain || a.withoutWrite == b.withoutWrite then pure a
    else throw "Invalid Codec: the two codecs write numbers differently"
  let none := plain.write
  let w ← if a.write == none then pure b.write else if b.write == none || a.write == b.write then pure a.write
    else throw "Invalid Codec: the two codecs write amounts differently"
  pure { chosen with precision := w.1, precisionBy := w.2.1, fractions := w.2.2.1, fractionsBy := w.2.2.2 }

/-- **Merges two codecs**: the union of their vocabularies (a symbol naming two units refused), their notations
merged (`mergeNotations`), checked as any codec. -/
def Codec.merge (a b : Codec) : Except String Codec := do
  let n ← mergeNotations a.style b.style
  let v ← a.vocabulary.merge b.vocabulary
  match h : Codec.check v n with
  | .ok _ => return ⟨v, n, by simp [h, Except.toBool]⟩
  | .error m => throw m

theorem Codec.merge_unit {a b c : Codec} (h : a.merge b = .ok c) (s : String) :
    c.vocabulary.unit? s = (a.vocabulary.unit? s).or (b.vocabulary.unit? s) := by
  unfold Codec.merge at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases en : mergeNotations a.style b.style with
  | error _ => rw [en] at h; cases h
  | ok n =>
    rw [en] at h; dsimp only at h
    cases e : a.vocabulary.merge b.vocabulary with
    | error _ => rw [e] at h; cases h
    | ok v =>
      rw [e] at h; dsimp only at h
      split at h
      · cases h; exact Vocabulary.merge_unit e s
      · cases h

/-! ## Dimensions: a total order, errors with messages -/

def entryCompare (a b : String × Int) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

/-- **Dimensions in order**: lexicographic on their normal form's entries. -/
def Dimension.compare (a b : Dimension) : Ordering := List.compareLex entryCompare a.entries b.entries

instance : Ord Dimension := ⟨Dimension.compare⟩

theorem entryCompare_eq (a b : String × Int) : entryCompare a b = .eq ↔ a = b := by
  unfold entryCompare
  rw [Ordering.then_eq_eq, Std.compare_eq_iff_eq, Int.compare_eq_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem compareLex_eq (l m : List (String × Int)) : List.compareLex entryCompare l m = .eq ↔ l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp [List.compareLex]
  | cons a l ih =>
    cases m with
    | nil => simp [List.compareLex]
    | cons b m =>
      simp only [List.compareLex, List.cons.injEq]
      have := entryCompare_eq a b
      cases h : entryCompare a b with
      | lt => simp only [reduceCtorEq, false_iff, not_and]; intro e; rw [this.2 e] at h; cases h
      | eq => simp only [this.1 h, true_and, ih]
      | gt => simp only [reduceCtorEq, false_iff, not_and]; intro e; rw [this.2 e] at h; cases h

/-- **The order is an order on dimensions**: equal only when the dimensions are. -/
theorem Dimension.compare_eq_iff (a b : Dimension) : compare a b = .eq ↔ a = b := by
  show List.compareLex entryCompare a.entries b.entries = .eq ↔ a = b
  rw [compareLex_eq]
  exact ⟨Dimension.eq_of_entries, fun h => h ▸ rfl⟩

/-- **A dimension read**, or why not. -/
def Dimension.parseE (t : String) : Except String Dimension :=
  match Dimension.parse t with
  | some k => .ok k
  | none => .error s!"Invalid Dimension: {t} is not a dimension's normal form"

/-- **A unit read** with a vocabulary, or why not. -/
def Vocabulary.parseUnitE (v : Vocabulary) (t : String) : Except String QUnit' :=
  match v.parseUnit t with
  | some u => .ok u
  | none => .error s!"Invalid Unit: {t} is not a unit of the vocabulary"


/-- **Two notations are the same** when every option is (field by field, so the order options were given in does not
matter). -/
def sameNotation (a b : Notation) : Bool := decide (a = b)

/-! ## Names, branded -/

/-- **A valid name**: a dimension or symbol name known valid. -/
abbrev Name := {n : String // validName n = true}

/-- A name, when it is valid. -/
def Name.make? (n : String) : Option Name := if h : validName n = true then some ⟨n, h⟩ else none

/-- **The base dimension of a valid name**: well named by construction. -/
def Dimension.ofName (n : Name) : Dimension := Dimension.base n.1 n.2

theorem Dimension.ofName_wellNamed (n : Name) : (Dimension.ofName n).wellNamed = true := by
  simp [Dimension.ofName, Dimension.wellNamed, Dimension.base, Dimension.ofCanon, n.2]

/-- **A dimension from exponents**, refusing invalid names: the caller proves every name valid. -/
def Dimension.ofValidEntries (es : List (String × Int)) (_h : es.all (fun e => validName e.1) = true) : Dimension :=
  Dimension.ofEntries es

/-- A dimension from exponents, checked at run time. -/
def Dimension.ofEntries? (es : List (String × Int)) : Option Dimension :=
  if h : es.all (fun e => validName e.1) = true then some (Dimension.ofValidEntries es h) else none

end Quantity
