module

public import Quantity.Dimension

@[expose] public section
/-!
# Dimensions as text: one normal form, printed and read back (parsing and encoding)

The normal form prints a dimension's entries in order, `Cents·Poste^-1` (`1` for the dimensionless dimension). Reading builds
each entry as a power of its base and multiplies them. Proved: a dimension's entries rebuild it (`ofEntries_entries`,
through `Dimension.ext'`). Tested, proof Open: reading the print gives the dimension back (needs names free of `·` and `^`, and
the string splitting lemmas). Jargon (`k€`, `%`, `bp`, `m²`) is a declared table on top.
-/

namespace Quantity

/-- A base raised to an integer power (`b^e`; the dimensionless dimension when `e = 0`). -/
def Dimension.pow (n : String) (e : Int) : Dimension :=
  if h : e = 0 then Dimension.one else Dimension.ofCanon [(n, e)] (by simp [Canon, h])

theorem Dimension.exp_pow (n : String) (e : Int) (x : String) :
    (Dimension.pow n e).exp x = if n = x then e else 0 := by
  unfold Dimension.pow; split
  · subst_vars; simp [Dimension.exp_one]
  · simp [Dimension.exp, Dimension.ofCanon, expOf]

/-- One pass of a bottom-up merge: neighbours multiplied. -/
def pairUp : List Dimension → List Dimension
  | [] => []
  | [k] => [k]
  | a :: b :: rest => a.mul b :: pairUp rest

/-- The product of a list of dimensions by passes of `pairUp` (`fuel` passes, then a plain fold; structural). -/
def mulAll : Nat → List Dimension → Dimension
  | 0, ks => ks.foldr Dimension.mul Dimension.one
  | _ + 1, [] => Dimension.one
  | _ + 1, [k] => k
  | n + 1, a :: b :: rest => mulAll n (pairUp (a :: b :: rest))

/-- The dimension of an entry list: the product of its entries' powers (any list, canonical or not), merged bottom-up
(`n log n` merges' work; one entry at a time was quadratic, 16000 entries in 12 s). Structural, so the
kernel's meaning unfolds no well-founded recursion. -/
def Dimension.ofEntries (l : List (String × Int)) : Dimension := mulAll l.length (l.map fun p => Dimension.pow p.1 p.2)

theorem sum_pairUp (x : String) : ∀ ks : List Dimension, ((pairUp ks).map (·.exp x)).sum = (ks.map (·.exp x)).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by simp only [pairUp, List.map_cons, List.sum_cons, Dimension.exp_mul, sum_pairUp x rest]; omega

theorem exp_foldr (x : String) : ∀ ks : List Dimension, (ks.foldr Dimension.mul Dimension.one).exp x = (ks.map (·.exp x)).sum
  | [] => Dimension.exp_one x
  | k :: ks => by simp only [List.foldr_cons, Dimension.exp_mul, exp_foldr x ks, List.map_cons, List.sum_cons]

theorem exp_mulAll (x : String) : ∀ (n : Nat) (ks : List Dimension), (mulAll n ks).exp x = (ks.map (·.exp x)).sum
  | 0, ks => exp_foldr x ks
  | _ + 1, [] => Dimension.exp_one x
  | _ + 1, [k] => by simp [mulAll]
  | n + 1, a :: b :: rest => by rw [mulAll, exp_mulAll x n, sum_pairUp]

theorem Dimension.exp_ofEntries (l : List (String × Int)) (x : String) : (Dimension.ofEntries l).exp x = expOf l x := by
  rw [Dimension.ofEntries, exp_mulAll]
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨n, e⟩ := p
    simp only [List.map_cons, List.sum_cons, ih, Dimension.exp_pow, expOf]

/-- A dimension's entries rebuild it. -/
theorem Dimension.ofEntries_entries (k : Dimension) : Dimension.ofEntries k.entries = k :=
  Dimension.ext' fun x => Dimension.exp_ofEntries k.entries x

/-- One entry as text: `n`, or `n^e`. -/
def entryText (p : String × Int) : String := if p.2 = 1 then p.1 else s!"{p.1}^{p.2}"

/-- **The normal form as text**: `Cents·Poste^-1`, `1` for the dimensionless dimension. -/
def Dimension.print (k : Dimension) : String :=
  match k.entries with
  | [] => "1"
  | es => "·".intercalate (es.map entryText)

/-- An exponent as written: digits with an optional leading `-` (`1_0` read as 10, `+2` refused). -/
def readExp (e : String) : Option Int :=
  let body := if e.startsWith "-" then (e.drop 1).toString else e
  if !body.isEmpty && body.all Char.isDigit then e.toInt? else none

/-- One entry read back: `n` or `n^e`, the name valid. -/
def readEntry (t : String) : Option (String × Int) :=
  match t.splitOn "^" with
  | [n] => if validName n then some (n, 1) else none
  | [n, e] => if validName n then (readExp e).map (n, ·) else none
  | _ => none

/-- **Reading a dimension** from its text: `1`, or entries joined by `·`. -/
def Dimension.parse (t : String) : Option Dimension :=
  if t == "1" then some Dimension.one else ((t.splitOn "·").mapM readEntry).map Dimension.ofEntries

/-- A dimension is well named: every name valid (a printed one reads back as itself). -/
def Dimension.wellNamed (k : Dimension) : Bool := k.entries.all fun p => validName p.1

/-- A dimension shows as its normal form (`Cents·Poste^-1`), never its internals. -/
instance : ToString Dimension := ⟨Dimension.print⟩
instance : Repr Dimension := ⟨fun k _ => .text s!"Dimension.parse \"{k.print}\""⟩

end Quantity
