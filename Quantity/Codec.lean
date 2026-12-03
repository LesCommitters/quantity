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
  | asIs
  | base
  | compact
  | preferred (symbols : List (String × String))
  deriving DecidableEq

/-- Decimals beyond the precision, on reading: kept, refused or rounded. -/
inductive Excess where
  | keep
  | reject
  | round
  deriving DecidableEq, Repr

/-- **How many decimals are written**: rounded to `scale` by `mode`, trailing zeros dropped down to `minimum`. -/
structure Precision where
  scale : Nat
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
  maximumExponent : Nat := 1000
  maximumLength : Nat := 1000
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
  unit : UnitChoice := .asIs
  fractions : Bool := false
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

/-- The precision a notation writes a kind with. -/
def precisionFor (n : Notation) (k : Kind) : Option Precision := (n.precisionBy.lookup k.print).or n.precision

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
  | .preferred syms => syms.all fun x => match x.2.toList.head? with | some c => !numberChar c | none => false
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
  let checkPrecision (p : Precision) : Except String Unit :=
    match p.minimum with
    | some m => if m > p.scale then fail s!"the minimum number of decimals {m} must be at most {p.scale}" else pure ()
    | none => pure ()
  if let some p := n.precision then checkPrecision p
  for (key, p) in n.precisionBy do
    if key != "1" && (Kind.parse key).map Kind.print != some key then fail s!"invalid dimension {key} in precision"
    checkPrecision p
  if let .preferred syms := n.unit then
    for (key, sym) in syms do
      match v.parseUnit sym with
      | none => fail s!"unknown unit {sym}"
      | some u => if u.kind.print != key then fail s!"{sym} is not a unit of {key}"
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

/-- **A unit's power of ten is read**: at most the reading's maximum, or the vocabulary's largest (its own units
always read). By bit lengths first: |log₂ f| ≥ |bits(num) - bits(den)| - 1, and past `4·limit + 8` that is more than
`limit·log₂ 10`, so the factor is certainly out; the exact logarithm only for one that may pass, and the vocabulary's
largest power only when the reading's maximum is passed. -/
def readsPower (v : Vocabulary) (r : Reading) (u : QUnit') : Bool :=
  let a := u.factor.num.natAbs.log2
  let b := u.factor.den.log2
  let within (limit : Nat) : Bool :=
    !(a - b > 4 * limit + 8 || b - a > 4 * limit + 8) && (floorLog 10 (by decide) u.factor).natAbs ≤ limit
  within r.maximumExponent || within (max r.maximumExponent (largestPower v))

/-- The one dimension of a symbol of one dimension at a positive power (`km`, `h`, `L`, `ha`, `mol`): composed units
are written of these only, so that each dimension is named by one symbol (`km/h^2`, never `kV^3/J`). -/
def pureName (u : QUnit') : Option String :=
  match u.kind.entries with
  | [(n, e)] => if e > 0 then some n else none
  | _ => none

/-- **The powers of a vocabulary's symbols of one dimension** (`pureName`), indexed by unit: each `a^j` (`j` in
`±1, ±2, ±3`) to its symbols and exponents, in declaration order. Built once by a compiled codec; a plain codec indexes,
per text, only the symbols that can take part (compile a codec with a large vocabulary). -/
def powerIndexOf (j : Jargon) : Std.HashMap QUnit' (List (String × Int)) :=
  j.foldl (fun m (sb, b) => if (pureName b).isNone then m else
    ([1, -1, 2, -2, 3, -3] : List Int).foldl (fun m j => m.alter (b.pow j) fun l => some ((l.getD []) ++ [(sb, j)])) m) {}

/-- The unit written and its text: its symbol, else the base unit's symbol, else the dimension's normal form when
every name in it is a declared base; `none` for a plain number. -/
def resolveUnit (v : Vocabulary) (u : QUnit') (tok : QUnit' → Option String := tokenOf v)
    (powers : Option (Std.HashMap QUnit' (List (String × Int))) := none) (reads : QUnit' → Bool := fun _ => true) :
    Except String (QUnit' × Option String) :=
  match tok u with
  | some t => .ok (u, some t)
  | none =>
  -- a unit read as a power of a symbol, or a quotient or product of two (`km^2`, `km/h`, `km/h^2`, `mol/L`), is
  -- written so, in its own unit (a coherent unit keeps its normal form, `m·s^-1`): symbols of one dimension each
  -- (`pureName`), two of different dimensions; looked up in the powers of the symbols (`powerIndexOf`), each `a^i`
  -- with the `b^j` it needs, linear in the vocabulary; the plainest pair (smallest exponents, then coherent symbols)
  let pw (s : String) (e : Int) : String := if e == 1 then s else s!"{s}^{e}"
  let names := u.kind.entries.map (·.1)
  let syms : Std.HashMap String QUnit' := v.jargon.foldl (fun m (s, w) => if m.contains s then m else m.insert s w) {}
  let ofSym (s : String) : QUnit' := (syms.get? s).getD QUnit'.one
  -- a factor that is a power of ten is always written exactly in the base unit: never as a negative power (`mm^-2`
  -- for `km/L`)
  let decimal := (powerOfTen? u.factor).isSome
  let coherent (w : QUnit') : Nat := if w.factor = 1 then 0 else 1
  -- a unit whose power of ten the reader refuses (`Ym^2` past the maximum) is not written composed
  let two : Option String := if u = QUnit'.base u.kind || !reads u then none else
    -- the compiled index, else the powers of the symbols that can take part
    let idx := powers.getD (powerIndexOf (v.jargon.filter fun (_, w) => match pureName w with
      | some n => names.contains n | none => false))
    let one := ((idx.get? u).getD []).findSome? fun (sa, i) => if i != 1 && (i > 0 || !decimal) then some (pw sa i) else none
    -- two symbols of one dimension each, of the unit's two dimensions: the first carries all of its own (`a^i` is
    -- `na^e`, so `i` is `e / k`), the other is looked up as the unit with that dimension dropped
    if names.length != 2 then one else
    let rests : List (String × Kind) := names.map fun n => (n, u.kind.drop [n])
    one.or <| (v.jargon.foldl (fun (best : Option (Nat × String)) (sa, a) =>
      match a.kind.entries with
      | [(na, k)] =>
        let e := u.kind.exp na
        if k ≤ 0 || e ≤ 0 || e % k != 0 || e / k > 3 then best else
        let i := e / k
        let rest : QUnit' := ⟨((rests.lookup na).getD Kind.one), u.factor * (a.factor ^ i)⁻¹,
          Rat.mul_pos u.pos (Rat.inv_pos.2 (Rat.zpow_pos a.pos))⟩
        [i].foldl (fun best i =>
          ((idx.get? rest).getD []).foldl (fun best (sb, j) =>
            -- the other dimension: two symbols of one say nothing one alone could not (`m^2/µm`, `J/N`)
            if pureName (ofSym sb) == some na then best else
            let score := (i + j.natAbs).toNat * 100 + coherent a + coherent (ofSym sb)
            match best with
            | some (s, _) => if score < s then some (score, if j < 0 then s!"{pw sa i}/{pw sb (-j)}" else s!"{pw sa i}·{pw sb j}") else best
            | none => some (score, if j < 0 then s!"{pw sa i}/{pw sb (-j)}" else s!"{pw sa i}·{pw sb j}")) best) best
      | _ => best) none).map (·.2)
  match two with
  | some t => .ok (u, some t)
  | none =>
    let b := QUnit'.base u.kind
    match tok b with
    | some t => .ok (b, some t)
    | none =>
      if u.kind = Kind.one then .ok (b, none)
      else if u.kind.entries.any (fun e => e.2.natAbs > maxUnitExponent) then
        .error s!"the unit {u.print} has an exponent past {maxUnitExponent}, more than a unit is read with"
      else if u.kind.entries.all (fun e => (if h : validName e.1 = true then v.unit? e.1 == some (QUnit'.base (Kind.base e.1 h)) else false)) then
        .ok (b, some u.kind.print)
      else .error s!"the vocabulary cannot write the unit {u.print}"

/-- **The compact unit**: among the vocabulary's units differing from the quantity's by a power of ten, the largest
that keeps the amount at least one, else the smallest. -/
def compactFor (v : Vocabulary) (unit : QUnit') (value : Rat) : Option QUnit' :=
  -- zero has no magnitude to fit: written in its base unit (`0 m`, not `0 nm`)
  if value = 0 then none else
  let mag := Rat.abs value
  -- the base unit is of its own family, written in its kind's normal form when no symbol names it (`m^3`)
  let units := (v.jargon.map (·.2) ++ [QUnit'.base unit.kind]) |>.filter fun u =>
    u.kind == unit.kind && (exactLog 10 (by decide) (u.factor / unit.factor)).isSome
  let best := units.foldl (fun acc u => if u.factor ≤ mag then
    (match acc with | some b => if b.factor < u.factor then some u else acc | none => some u) else acc) none
  let smallest := units.foldl (fun acc u =>
    match acc with | some b => if u.factor < b.factor then some u else acc | none => some u) none
  best.or smallest

/-- The compact unit of a value in a unit's family, else in its base unit's: a unit with no family in the
vocabulary (`kWh/km`) is written in its base unit, read back in that unit, whose family (`N`, `kN`) is where
the compact unit is then chosen (`12 kWh/km` was `43200 N`, then `43.2 kN`). -/
def compactOf (v : Vocabulary) (unit : QUnit') (value : Rat) : Option QUnit' :=
  (compactFor v unit value).or (compactFor v (QUnit'.base unit.kind) value)

/-- The compact unit of a quantity: `compactOf` its unit and value. -/
def compactUnit (v : Vocabulary) (x : Quantity k) : Option QUnit' := compactOf v x.unit x.value

/-- **Zero is written compact in its base unit**: no compact unit is chosen for it. -/
theorem compactUnit_zero (v : Vocabulary) (x : Quantity k) (h : x.value = 0) : compactUnit v x = none := by
  simp [compactUnit, compactOf, compactFor, h]

/-- **The compact unit of the amount written**: a precision counts decimals of the unit written, so the amount
rounded in the compact unit may have another (`999.6 m` to no decimals is `1000 m`, whose compact unit is `km`).
Chosen again from the rounded amount until it settles, at most three times: a compact amount is at
least one and stays so when rounded, so it settles in two. -/
def settledCompact (v : Vocabulary) (x : Quantity k) (p : Option Precision) : QUnit' :=
  let base := QUnit'.base x.unit.kind
  let first := (compactUnit v x).getD base
  match p with
  | none => first
  | some p =>
    let again (u : QUnit') : QUnit' :=
      let rounded : Rat := (roundRat (x.value / u.factor * (10 : Rat) ^ p.scale) p.mode : Rat) / (10 : Rat) ^ p.scale * u.factor
      (compactOf v u rounded).getD base
    let step (u : QUnit') : QUnit' := let w := again u; if w.factor == u.factor then u else w
    step (step (step first))

theorem div_mul_ten (a X : Rat) (h : X ≠ 0) : a / X = a * 10 / (X * 10) := by grind

/-- Trailing zeros dropped from `m / 10^e` while more than `minimum` decimals remain. -/
def dropZeros (minimum : Nat) : Int → Nat → Int × Nat
  | m, 0 => (m, 0)
  | m, e + 1 => if e + 1 > minimum && m % 10 == 0 then dropZeros minimum (m / 10) e else (m, e + 1)

theorem dropZeros_value (minimum : Nat) (m : Int) (e : Nat) :
    ((dropZeros minimum m e).1 : Rat) / (10 : Rat) ^ (dropZeros minimum m e).2 = (m : Rat) / (10 : Rat) ^ e := by
  induction e generalizing m with
  | zero => rfl
  | succ e ih =>
    unfold dropZeros
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [ih]
      have hm : (m : Rat) = ((m / 10 : Int) : Rat) * 10 := by
        have : m = (m / 10) * 10 := by omega
        conv => lhs; rw [this]
        push_cast; rfl
      rw [hm, Rat.pow_succ]
      exact div_mul_ten _ _ (ten_pow_ne e)
    · rfl

/-- The amount of `x` in the unit `u`, as digits and decimals: exact, or rounded by the precision. -/
def amountForm (x : Quantity k) (u : QUnit') (p : Option Precision) : Except String (Int × Nat) :=
  let q := x.value / u.factor
  match p with
  | none => match decimalForm? q with
    | some f => .ok f
    | none => .error s!"{x.amount} {x.unit.print} has no finite decimal in {u.print}: give a precision to round it"
  | some p =>
    let m := roundRat (q * (10 : Rat) ^ p.scale) p.mode
    .ok (dropZeros (p.minimum.getD p.scale) m p.scale)

/-- Writes a quantity, symbols found by `tok`. -/
def encodeWith (tok : QUnit' → Option String) (c : Codec) (x : Quantity k)
    (powers : Option (Std.HashMap QUnit' (List (String × Int))) := none) :
    Except String String := do
  let v := c.vocabulary
  let n := c.style
  -- a unit past what any text holds is refused from its size, before any unit is worked out or printed
  -- (`m^65536` built by squaring took seconds to refuse)
  if x.unit.factorBits > maxFactorBits then throw s!"the unit's factor has more than {maxFactorBits} bits"
  if x.unit.kind.entries.any (fun e => e.2.natAbs > n.read.maximumExponent) then
    throw s!"the unit has an exponent past the maximum of {n.read.maximumExponent}"
  let chosen : QUnit' × Option String ← match n.unit with
    | .asIs => resolveUnit v x.unit tok powers (readsPower v n.read)
    | .base => resolveUnit v (QUnit'.base x.unit.kind) tok powers (readsPower v n.read)
    | .compact => resolveUnit v (settledCompact v x (n.precisionFor x.unit.kind)) tok powers (readsPower v n.read)
    | .preferred syms =>
      match (syms.lookup x.unit.kind.print).bind fun s => (v.parseUnit s).map (s, ·) with
      | some (s, u) => if u.kind = x.unit.kind && readsPower v n.read u then pure (u, some s) else resolveUnit v x.unit tok powers (readsPower v n.read)
      | none => resolveUnit v x.unit tok powers (readsPower v n.read)
  let (u, token) := chosen
  -- an amount alone only when the codec's own reader reads one (`5` written, then refused)
  if token.isNone && !n.read.unitless then
    throw "the codec reads no amount without a unit, and the vocabulary has no symbol for one"
  let q := x.value / u.factor
  -- A lower bound of the digits written, from bit lengths alone (log₁₀ 2 > 0.3): a text past the length the codec
  -- reads is refused before its digits are worked out, which costs the square of their number
  let numBits := q.num.natAbs.log2
  let denBits := q.den.log2
  let gap := if denBits ≤ numBits then numBits - denBits
    else if (n.precisionFor u.kind).isNone then denBits - numBits else 0
  if (gap - 1) * 3 / 10 > n.read.maximumLength then
    throw s!"the text would be over {(gap - 1) * 3 / 10} characters long, more than the {n.read.maximumLength} the codec reads"
  let (neg, mag) ← match n.precisionFor u.kind, decimalForm? q with
    | none, none =>
      if n.fractions then pure (decide (q.num < 0), s!"{q.num.natAbs}/{q.den}")
      else throw s!"{x.amount} {x.unit.print} has no finite decimal in {u.print}: give a precision to round it, or write fractions"
    | p, _ => do
      let (m, e) ← amountForm x u p
      pure (decide (m < 0), String.ofList (writePlain n.decimal n.group n.grouping (m.natAbs : Int) e))
  let before := n.position == .before
  if let some t := token then
    if before && n.space.isEmpty && (t.back.isDigit) then
      throw s!"the unit {t} ends with a digit: it cannot be written before the amount without a space"
  let text := match token with
    | none => mag
    | some t => if before then t ++ n.space ++ mag else mag ++ n.space ++ t
  let out := if neg then (if n.negative == .parentheses then "(" ++ text ++ ")" else "-" ++ text) else text
  -- never a text the codec's own reader refuses for its length
  if out.length > n.read.maximumLength then
    throw s!"the text is {out.length} characters long, more than the {n.read.maximumLength} the codec reads"
  return out


/-! ## Reading -/

def trimSpaces (cs : List Char) : List Char := ((cs.dropWhile isSpaceC).reverse.dropWhile isSpaceC).reverse

/-- A letter or combining mark, as far as a unit's last character goes: ASCII letters, `µ`, `ª`, `º`, and the
characters from U+00C0 on outside the punctuation, currency and symbol blocks (U+2000 to U+2BFF) and `×`, `÷`. -/
def letterLike (c : Char) : Bool :=
  c.isAlpha || c == 'µ' || c == 'ª' || c == 'º' ||
    (c.val ≥ 0xC0 && !(c.val ≥ 0x2000 && c.val < 0x2C00) && c != '×' && c != '÷')

/-- The number's characters: digits, decimal marks, and group marks followed by a digit. -/
def scanNumber (dec : Char) (isGroup : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if c.isDigit || c == dec || (isGroup c && (rest.head?.map Char.isDigit).getD false) then
      (c :: (scanNumber dec isGroup rest).1, (scanNumber dec isGroup rest).2)
    else ([], c :: rest)

def superDigits : List (Char × Nat) :=
  [('⁰', 0), ('¹', 1), ('²', 2), ('³', 3), ('⁴', 4), ('⁵', 5), ('⁶', 6), ('⁷', 7), ('⁸', 8), ('⁹', 9)]

/-- An optional sign and digits: their value and the rest. -/
def signedDigits (plus : Bool) (cs : List Char) : Option (Int × List Char) :=
  let (neg, cs) : Bool × List Char := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => if plus then (false, r) else (false, '+' :: r)
    | r => (false, r)
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then none else some (if neg then -(digitsVal ds : Int) else digitsVal ds, cs.dropWhile Char.isDigit)

/-- Superscript digits, optionally after `⁻`. -/
def superscript (cs : List Char) : Option (Int × List Char) :=
  let (neg, cs) : Bool × List Char := match cs with | '⁻' :: r => (true, r) | r => (false, r)
  let ds := cs.takeWhile fun c => (superDigits.lookup c).isSome
  if ds.isEmpty then none else
  let n := ds.foldl (fun a c => a * 10 + (superDigits.lookup c).getD 0) 0
  some (if neg then -(n : Int) else n, cs.drop ds.length)

/-- An exponent after the digits: `e3`, `E-2`, `×10^3`, `·10³`. -/
def scanExponent (r : Reading) (cs : List Char) : Option Int × List Char :=
  let sci : Option (Int × List Char) := match cs with
    | 'e' :: rest | 'E' :: rest => if r.scientific then signedDigits r.plus rest else none
    | _ => none
  match sci with
  | some (x, rest) => (some x, rest)
  | none =>
    if !r.timesTen then (none, cs) else
    let sp (l : List Char) := if r.extraSpace then l.dropWhile isSpaceC else l
    match sp cs with
    | c :: rest =>
      if c == '×' || c == '·' || c == '*' then
        match sp rest with
        | '1' :: '0' :: '^' :: more => match signedDigits r.plus more with
          | some (x, rest) => (some x, rest)
          | none => (none, cs)
        | '1' :: '0' :: more => match superscript more with
          | some (x, rest) => (some x, rest)
          | none => (none, cs)
        | _ => (none, cs)
      else (none, cs)
    | [] => (none, cs)

/-- Text split at each `g`. -/
def splitChar (g : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => if c == g then [] :: splitChar g cs else
    match splitChar g cs with
    | w :: ws => (c :: w) :: ws
    | [] => [[c]]

/-- Grouped integer digits are in the notation's groups. -/
def groupsOk (grouping : Grouping) : List (List Char) → Bool
  | [] | [_] => true
  | first :: rest =>
    match grouping with
    | .thousands => 1 ≤ first.length && first.length ≤ 3 && rest.all (·.length == 3)
    | .indian => 1 ≤ first.length && first.length ≤ 2 && (rest.dropLast.all (·.length == 2)) &&
        (rest.getLast?.map (·.length == 3)).getD false

def vulgarFractions : List (Char × Nat × Nat) :=
  [('½', 1, 2), ('⅓', 1, 3), ('⅔', 2, 3), ('¼', 1, 4), ('¾', 3, 4), ('⅕', 1, 5), ('⅖', 2, 5), ('⅗', 3, 5),
   ('⅘', 4, 5), ('⅙', 1, 6), ('⅚', 5, 6), ('⅐', 1, 7), ('⅛', 1, 8), ('⅜', 3, 8), ('⅝', 5, 8), ('⅞', 7, 8),
   ('⅑', 1, 9), ('⅒', 1, 10)]

/-- A fraction of integers: `n/d`, a whole part and `n/d` (`1 1/2`), or a fraction character (`½`, `1½`); the
numerator of the whole, the positive denominator, the rest. -/
def readFraction (cs : List Char) : Option (Nat × {d : Nat // 0 < d} × List Char) :=
  let w := cs.takeWhile Char.isDigit
  let after := cs.drop w.length
  let whole := digitsVal w
  match after with
  | c :: rest =>
    match vulgarFractions.lookup c with
    | some (a, b) =>
      if h : 0 < b then
        if rest.head?.map (fun x => x.isDigit || x == '/') == some true then none
        else some (whole * b + a, ⟨b, h⟩, rest)
      else none
    | none =>
      -- a whole part, a space and a fraction character (`1 ½`)
      match (if isSpaceC c && !w.isEmpty then rest.head?.bind fun x => List.lookup x vulgarFractions else none) with
      | some (a, b) =>
        if h : 0 < b then
          let more := rest.drop 1
          if more.head?.map (fun x => x.isDigit || x == '/') == some true then none
          else some (whole * b + a, ⟨b, h⟩, more)
        else none
      | none =>
      -- `n/d`, or a whole part, a space and `n/d`
      let (num, after) : List Char × List Char :=
        if c == '/' then (w, after) else
        if isSpaceC c && !w.isEmpty then (rest.takeWhile Char.isDigit, rest.drop (rest.takeWhile Char.isDigit).length)
        else ([], [])
      match after with
      | '/' :: more =>
        let dd := more.takeWhile Char.isDigit
        let tail := more.drop dd.length
        if num.isEmpty || dd.isEmpty || tail.head?.map (fun x => x.isDigit || x == '/') == some true then none else
        if h : 0 < digitsVal dd then
          let wholePart := if c == '/' then 0 else whole
          -- after a whole part, a proper fraction only: `10 000/3` in a notation grouping by spaces is no `10 0/3`
          if c != '/' && (digitsVal num ≥ digitsVal dd || num.head? == some '0') then none else
          some (wholePart * digitsVal dd + digitsVal num, ⟨digitsVal dd, h⟩, tail)
        else none
      | _ => none
  | [] => none

def qerr (text m : String) : String := s!"Invalid Quantity: {m} in \"{text}\""

/-- A number read in a notation, its group marks as written or lookalikes: its value, or why not. -/
def readNumber (n : Notation) (isGroup : Char → Bool) (num : List Char) : Except String Rat := do
  let r := n.read
  let cut := cutAt n.decimal num
  let mut ip := cut.1
  let mut fp := cut.2
  let hasGroup := ip.any isGroup
  if hasGroup then
    let g := n.group.getD ','
    let ip' := ip.map fun c => if isGroup c then g else c
    if !groupsOk n.grouping (splitChar g ip') then throw "digits not in groups"
    -- a grouped integer starts with 1 to 9 whatever the reading: `0,500` is a decimal in another notation, refused
    -- rather than read 1000 times too large
    if ip'.head? == some '0' then throw "a grouped integer starting with 0"
    ip := ip'
  else if n.group.isSome && !r.ungrouped && ip.length > 3 then
    throw "digits not in groups"
  if ip.isEmpty then
    if fp.isSome && r.bareFraction then ip := ['0'] else throw "no amount"
  if fp == some [] then
    if r.trailingPoint then fp := none else throw "a decimal point with no decimals"
  let ds := ip.filter Char.isDigit
  if !r.leadingZeros && ds.length > 1 && ds.head? == some '0' then throw "leading zeros"
  match readPlain n.decimal n.group (ip ++ (match fp with | some f => n.decimal :: f | none => [])) with
  | some v => return v
  | none => throw "an invalid amount"

/-- A unit read with the vocabulary, in any letter case when the reading says so. -/
def readUnit (v : Vocabulary) (anyCase spaceProduct : Bool) (t : String) : Option QUnit' :=
  let t := if spaceProduct then
      String.intercalate "·" ((splitChar ' ' (t.toList.map fun c => if isSpaceC c then ' ' else c)).filter
        (!·.isEmpty) |>.map String.ofList)
    else t
  if anyCase then QUnit'.parseIn (v.jargon.map fun (s, u) => (s.toLower, u)) v.bases t.toLower
  else v.parseUnit t

def withDecimals (val : Rat) (u : QUnit') (n : Notation) : Except String Rat :=
  match n.precisionFor u.kind with
  | none => .ok val
  | some p =>
    match decimalForm? val with
    | some (_, e) =>
      if e ≤ p.scale then .ok val else
      match n.read.excessDecimals with
      | .keep => .ok val
      | .reject => .error s!"more than {p.scale} decimals"
      | .round => .ok ((roundRat (val * (10 : Rat) ^ p.scale) p.mode : Rat) / (10 : Rat) ^ p.scale)
    | none => .ok val

/-- The unit written before an amount: up to a space, or to a digit or the decimal mark that does not belong to an
exponent (`m^2 5`, `m^-1 5`, `km5`). -/
def unitPrefix (decimal : Char) : List Char → List Char
  | [] => []
  | '^' :: '-' :: rest => '^' :: '-' :: expDigits decimal rest
  | '^' :: rest => '^' :: expDigits decimal rest
  | c :: rest => if isSpaceC c || c.isDigit || c == decimal then [] else c :: unitPrefix decimal rest
where
  expDigits (decimal : Char) : List Char → List Char
    | c :: rest => if c.isDigit then c :: expDigits decimal rest else unitPrefix decimal (c :: rest)
    | [] => []

/-- Reads a quantity, symbols found first by `look`. -/
def decodeWith (look : String → Option QUnit') (c : Codec) (text : String) : Except String (Σ k, Quantity k) :=
  (go).mapError (qerr text)
where
  go : Except String (Σ k, Quantity k) := do
    let n := c.style
    let r := n.read
    let v := c.vocabulary
    if text.length > r.maximumLength then throw s!"longer than {r.maximumLength} characters"
    let isGroup (ch : Char) : Bool := match n.group with
      | some g => g == ch || (r.lookalikes &&
          ((spaceMarks.contains g && spaceMarks.contains ch) || ((g == '\'' || g == '’') && (ch == '\'' || ch == '’'))))
      | none => false
    let norm (ch : Char) : Char := if r.unicodeMinus && ch == '−' then '-' else if r.lookalikes && ch == '–' then '-' else ch
    let mut cs := text.toList.map norm
    if r.extraSpace then cs := trimSpaces cs
    let mut neg := false
    if (r.parentheses || n.negative == .parentheses) && cs.head? == some '(' && cs.getLast? == some ')' then
      neg := true
      cs := (cs.drop 1).dropLast
      if r.extraSpace then cs := trimSpaces cs
    else if (r.parentheses || n.negative == .parentheses) && cs.count '(' == 1 && cs.count ')' == 1 then
      -- around the amount alone, as accountants write it (`(1,234) €`, `€ (1,234)`): its first character starts an
      -- amount, its last is a digit
      let o := cs.idxOf '('
      let e := cs.idxOf ')'
      let inner := (cs.drop (o + 1)).take (e - o - 1)
      let starts := match inner.head? with | some ch => ch.isDigit || ch == n.decimal | none => false
      let ends := match inner.getLast? with | some ch => ch.isDigit || (superChars.lookup ch).isSome | none => false
      if o < e && starts && ends then
        neg := true
        cs := cs.take o ++ inner ++ cs.drop (e + 1)
    match cs with
    | '-' :: rest =>
      if neg then throw "a sign inside parentheses"
      neg := true
      cs := rest
    | '+' :: rest =>
      if neg || !r.plus then throw "a plus sign"
      cs := rest
    | _ => pure ()
    -- the unit's power of ten, bounded (the vocabulary's own units always read)
    let bounded (u : QUnit') : Except String QUnit' :=
      if readsPower v r u then pure u
      else throw s!"the unit's power of ten exceeds the maximum of {max r.maximumExponent (largestPower v)}"
    -- fractions: `1/60 h`, `1 1/2 h`, `½ h`: the numerator of the unit divided by the denominator, exactly
    if r.fractions || n.fractions then
      -- the unit after (`1/60 h`) or before (`h 1/60`)
      let ut0 := unitPrefix n.decimal cs
      let afterUnit := trimSpaces (cs.drop ut0.length)
      let found : Option (Nat × {d : Nat // 0 < d} × List Char) :=
        match readFraction cs with
        | some (num, den, rest) => some (num, den, trimSpaces rest)
        | none =>
          if (r.unitBefore || n.position == .before) && !ut0.isEmpty then
            match readFraction afterUnit with
            | some (num, den, rest) => if (trimSpaces rest).isEmpty then some (num, den, ut0) else none
            | none => none
          else none
      if let some (num, den, ut) := found then
        let u ← if ut.isEmpty then (if r.unitless then pure QUnit'.one else throw "no unit")
          else match (look (String.ofList ut)).or (readUnit v r.anyCase r.spaceProduct (String.ofList ut)) with
            | some u => bounded u
            | none => throw s!"unknown unit {String.ofList ut}"
        have hd : (0 : Rat) < den := by exact_mod_cast den.2
        let w : QUnit' := ⟨u.kind, u.factor / den.1, by rw [Rat.div_def]; exact Rat.mul_pos u.pos (Rat.inv_pos.2 hd)⟩
        let amount : Int := if neg then -(num : Int) else num
        return ⟨w.kind, Quantity.make (Decimal.ofInt amount) ⟨w, rfl⟩⟩
    let gapOk (gap : List Char) : Bool :=
      r.extraSpace || gap == n.space.toList || (gap.isEmpty && r.attachedUnit)
    let mut unitText : List Char := []
    let before := (r.unitBefore || n.position == .before) &&
      (match cs.head? with | some ch => !ch.isDigit && ch != n.decimal | none => false)
    if before then
      let tok := unitPrefix n.decimal cs
      cs := cs.drop tok.length
      let gap := cs.takeWhile isSpaceC
      cs := cs.drop gap.length
      if !gapOk gap then throw "a space that is not the codec's"
      -- attached, a unit ending in a letter reads as a power unless the codec writes it so: `cm3` is a cube, not
      -- 3 cm; `€12` is twelve euros
      if gap.isEmpty && !n.space.isEmpty && (tok.getLast?.map letterLike).getD false then
        throw "a unit ending in a letter attached before the amount"
      unitText := tok
    let (num, rest) := scanNumber n.decimal isGroup cs
    let (expo, rest) := scanExponent r rest
    if before then
      if !(if r.extraSpace then trimSpaces rest else rest).isEmpty then throw "text after the amount"
    else
      let gap := rest.takeWhile isSpaceC
      let rest := rest.drop gap.length
      if !rest.isEmpty && !gapOk gap then throw "a space that is not the codec's"
      if !rest.isEmpty && gap.isEmpty && !r.attachedUnit && !n.space.isEmpty then throw "a unit attached to the amount"
      unitText := if r.extraSpace then trimSpaces rest else rest
    let mut val ← readNumber n isGroup num
    if let some x := expo then
      if x.natAbs > r.maximumExponent then throw s!"the exponent {x} exceeds the maximum of {r.maximumExponent}"
      val := val * (10 : Rat) ^ x
    -- compound amounts: `1 km 200 m`, `1 h 59 min`: units decreasing, each part but the last whole, each later
    -- part unsigned and less than one of the unit before (normalised: `1 h 90 min` refused), the sign of the whole
    -- in front; summed exactly and written in the last (smallest) unit
    let words := (unitText.splitBy fun a b => isSpaceC a == isSpaceC b).filter fun w => !w.all isSpaceC
    -- a compound part starts with a number, so `5 N m` stays a product of units (`spaceProduct`), `5 h 30 min` not
    let compound := r.compound && match words with
      | _ :: w :: _ => (w.head?.map Char.isDigit).getD false
      | _ => false
    if r.compound then
      if let _ :: (c :: d :: _) :: _ := words then
        if (c == '-' || c == '+' || c == '−') && d.isDigit then throw "a signed part in a compound amount"
    let (firstUnit, more) : List Char × List (List Char) := if compound then
      (words.headD [], words.drop 1) else (unitText, [])
    -- with spaces as group marks, a digit after the space may be more of the amount: `5 1/m` is refused
    if (firstUnit.head?.map Char.isDigit).getD false && (n.group.map isSpaceC).getD false then
      throw "a unit starting with a digit after an amount grouped by spaces"
    let u ← if firstUnit.isEmpty then
        (if r.unitless then pure QUnit'.one else throw "no unit")
      else match (look (String.ofList firstUnit)).or (readUnit v r.anyCase r.spaceProduct (String.ofList firstUnit)) with
        | some u => bounded u
        | none => throw s!"unknown unit {String.ofList firstUnit}"
    if !more.isEmpty && (val.den != 1 || expo.isSome) then throw "a compound amount whose first part is not whole"
    let mut total := val * u.factor
    let mut last := u
    let mut pairs := more
    while !pairs.isEmpty do
      match pairs with
      | a :: b :: tail =>
        if !(a.head?.map Char.isDigit |>.getD false) then throw "a signed or empty part in a compound amount"
        let x ← readNumber n isGroup a
        let some w := (look (String.ofList b)).or (readUnit v r.anyCase r.spaceProduct (String.ofList b)) | throw s!"unknown unit {String.ofList b}"
        if w.kind != u.kind then throw "compound units of different dimensions"
        if !(w.factor < last.factor) then throw "compound units not decreasing"
        if !(x * w.factor < last.factor) then throw "a compound part of one unit or more of the unit before"
        if !tail.isEmpty && x.den != 1 then throw "a compound part that is not whole before the last"
        total := total + x * w.factor
        last := w
        pairs := tail
      | _ => throw "a compound amount without its unit"
    let amount := total / last.factor
    let amount := if neg then -amount else amount
    let amount ← withDecimals amount last n
    if h : IsDecimal amount then
      return ⟨last.kind, Quantity.make ⟨amount, h⟩ ⟨last, rfl⟩⟩
    else throw "an amount with no finite decimal"

/-- **Writes a quantity** with a codec: the round-trip tables show it reads back. -/
def encode (c : Codec) (x : Quantity k) : Except String String := encodeWith (tokenOf c.vocabulary) c x

/-- **Reads a quantity**: its kind is known once read (`Σ k, Quantity k`). -/
def decode (c : Codec) (text : String) : Except String (Σ k, Quantity k) := decodeWith (fun _ => none) c text

/-- A codec's symbols indexed for reading (in any case when it reads so): the first declared wins. -/
def Codec.unitIndex (c : Codec) : Std.HashMap String QUnit' :=
  let key (s : String) := if c.style.read.anyCase then s.toLower else s
  c.vocabulary.jargon.foldl (fun m (s, u) => if m.contains (key s) then m else m.insert (key s) u) {}

/-- A codec's units indexed for writing: each to the symbol `tokenOf` writes. -/
def Codec.tokenIndex (c : Codec) : Std.HashMap QUnit' String :=
  c.vocabulary.jargon.foldl (fun m (_, u) => if m.contains u then m else
    match tokenOf c.vocabulary u with | some t => m.insert u t | none => m) {}

/-- **A codec compiled once**: its symbols indexed for reading, its units' symbols for writing. The indexes are
proved to be the codec's own (`units_eq`, `tokens_eq`), so a compiled codec cannot be forged to read `km` as a time. -/
structure Compiled where
  codec : Codec
  units : Std.HashMap String QUnit'
  tokens : Std.HashMap QUnit' String
  powers : Std.HashMap QUnit' (List (String × Int))
  units_eq : units = codec.unitIndex
  tokens_eq : tokens = codec.tokenIndex
  powers_eq : powers = powerIndexOf codec.vocabulary.jargon

/-- Compiles a codec: each symbol read by a hash lookup (in any case when the codec reads so), each unit's symbol
written by one. -/
def Codec.compile (c : Codec) : Compiled := ⟨c, c.unitIndex, c.tokenIndex, powerIndexOf c.vocabulary.jargon, rfl, rfl, rfl⟩

def Compiled.encode (c : Compiled) (x : Quantity k) : Except String String :=
  encodeWith (fun u => c.tokens.get? u |>.or (tokenOf c.codec.vocabulary u)) c.codec x (some c.powers)

def Compiled.decode (c : Compiled) (text : String) : Except String (Σ k, Quantity k) :=
  decodeWith (fun t => c.units.get? (if c.codec.style.read.anyCase then t.toLower else t)) c.codec text

/-- **Reads a quantity of a kind**: refused when the text is of another. -/
def decodeAs (c : Codec) (k : Kind) (text : String) : Except String (Quantity k) := do
  let ⟨k', q⟩ ← decode c text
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

/-- The precision for a dimension written as text (`kg·m`), else the notation's own. -/
def precisionAt (n : Notation) (key : String) : Option Precision := (n.precisionBy.lookup key).or n.precision

/-- **A reader takes what a writer writes, unchanged**: fractions read when written, and when the reader refuses or
rounds excess decimals, the writer rounds to at most as many, for every dimension either names; texts as long
as the writer may write (`maximumLength`). -/
def readsAllOf (e d : Notation) : Bool :=
  let fits (pe pd : Option Precision) : Bool :=
    match pd with
    | none => true
    | some q => match pe with | some p => p.scale ≤ q.scale | none => false
  let keys := (e.precisionBy.map (·.1)) ++ (d.precisionBy.map (·.1))
  (!e.fractions || d.fractions || d.read.fractions) &&
    -- the encoder writes at most its own reader's length: the decoder reads as long
    e.read.maximumLength ≤ d.read.maximumLength &&
    -- a unit's power of ten up to the encoder's own bound, an amount alone if its reader reads one
    e.read.maximumExponent ≤ d.read.maximumExponent && (!e.read.unitless || d.read.unitless) &&
    (d.read.excessDecimals == .keep ||
      (fits e.precision d.precision && keys.all fun key => fits (precisionAt e key) (precisionAt d key)))

/-- The checks of `pair`: the same marks, every text read in full (`readsAllOf`), every unit the encoder writes read
as the same unit by the decoder. -/
def pairChecks (e : Encoder) (d : Decoder) : Bool :=
  e.style.marks == d.style.marks && readsAllOf e.style d.style &&
    e.vocabulary.jargon.all (fun x => d.vocabulary.unit? x.1 == some x.2)

/-- **A codec of an encoder and a decoder**: writes with one, reads with the other. -/
structure Paired where
  encoder : Encoder
  decoder : Decoder
  /-- the checks of `pair`: a pair is only made by it -/
  checked : pairChecks encoder decoder = true

/-- **Pairs an encoder with a decoder**: refused unless they share marks and layout, the decoder takes what the
encoder writes unchanged (`readsAllOf`: fractions, decimals) and reads every symbol the encoder writes as the same
unit (`pair_reads`). -/
def pair (e : Encoder) (d : Decoder) : Except String Paired :=
  if h : pairChecks e d = true then .ok ⟨e, d, h⟩
  else if e.style.marks != d.style.marks then .error "Invalid Codec: the encoder and decoder write different marks"
  else if !readsAllOf e.style d.style then
    .error "Invalid Codec: the decoder refuses or rounds what the encoder writes (fractions, decimals, length, unit bounds, amounts without a unit)"
  else .error "Invalid Codec: the decoder does not read every unit the encoder writes"

theorem pair_reads {e : Encoder} {d : Decoder} {p : Paired} (h : pair e d = .ok p) :
    e.style.marks = d.style.marks ∧ readsAllOf e.style d.style = true ∧
      ∀ x ∈ e.vocabulary.jargon, d.vocabulary.unit? x.1 = some x.2 := by
  unfold pair at h
  split at h
  · rename_i hc
    simp only [pairChecks, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hm, hr⟩, ha⟩ := hc
    exact ⟨hm, hr, fun x hx => by simpa using List.all_eq_true.1 ha x hx⟩
  · split at h
    · cases h
    · split at h <;> cases h

/-- **A pair's decoder reads what its encoder may write**: as long a text, units of as large a power of ten, an amount
alone whenever the encoder's own reader takes one. -/
theorem pair_bounds {e : Encoder} {d : Decoder} {p : Paired} (h : pair e d = .ok p) :
    e.style.read.maximumLength ≤ d.style.read.maximumLength ∧
      e.style.read.maximumExponent ≤ d.style.read.maximumExponent ∧
      (e.style.read.unitless = true → d.style.read.unitless = true) := by
  have hr := (pair_reads h).2.1
  simp only [readsAllOf, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hr
  refine ⟨by grind, by grind, fun h' => by grind⟩

def Paired.encode (p : Paired) (x : Quantity k) : Except String String :=
  Quantity.encode ⟨p.encoder.vocabulary, p.encoder.style, p.encoder.checked⟩ x
def Paired.decode (p : Paired) (text : String) : Except String (Σ k, Quantity k) :=
  Quantity.decode ⟨p.decoder.vocabulary, p.decoder.style, p.decoder.checked⟩ text

/-- **Merges two codecs**: refused when their notations differ or a symbol names two units. -/
def Codec.merge (a b : Codec) : Except String Codec := do
  if a.style ≠ b.style then throw "Invalid Codec: merging codecs with different notations"
  let v ← a.vocabulary.merge b.vocabulary
  match h : Codec.check v a.style with
  | .ok _ => return ⟨v, a.style, by simp [h, Except.toBool]⟩
  | .error m => throw m

theorem Codec.merge_unit {a b c : Codec} (h : a.merge b = .ok c) (s : String) :
    c.vocabulary.unit? s = (a.vocabulary.unit? s).or (b.vocabulary.unit? s) := by
  unfold Codec.merge at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i hs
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
def Kind.compare (a b : Kind) : Ordering := List.compareLex entryCompare a.entries b.entries

instance : Ord Kind := ⟨Kind.compare⟩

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
theorem Kind.compare_eq_iff (a b : Kind) : compare a b = .eq ↔ a = b := by
  show List.compareLex entryCompare a.entries b.entries = .eq ↔ a = b
  rw [compareLex_eq]
  exact ⟨Kind.eq_of_entries, fun h => h ▸ rfl⟩

/-- **A dimension read**, or why not. -/
def Kind.parseE (t : String) : Except String Kind :=
  match Kind.parse t with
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
def Kind.ofName (n : Name) : Kind := Kind.base n.1 n.2

theorem Kind.ofName_wellNamed (n : Name) : (Kind.ofName n).wellNamed = true := by
  simp [Kind.ofName, Kind.wellNamed, Kind.base, Kind.ofCanon, n.2]

/-- **A dimension from exponents**, refusing invalid names: the caller proves every name valid. -/
def Kind.ofValidEntries (es : List (String × Int)) (_h : es.all (fun e => validName e.1) = true) : Kind :=
  Kind.ofEntries es

/-- A dimension from exponents, checked at run time. -/
def Kind.ofEntries? (es : List (String × Int)) : Option Kind :=
  if h : es.all (fun e => validName e.1) = true then some (Kind.ofValidEntries es h) else none

end Quantity
