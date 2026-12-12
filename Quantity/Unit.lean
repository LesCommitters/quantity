module

public import Quantity.Text
public import Quantity.Decimal

@[expose] public section
/-!
# Units: a dimension and an exact positive factor, read from formal or jargon text

A unit is a dimension and an exact positive factor of the dimension's base unit: a power of ten (`k€` is `€` at 10³, `%` the
dimensionless dimension at 10⁻², `bp` at 10⁻⁴), a decimal (`ft` is `0.3048 m`), or any rational (the degree Fahrenheit is
`5/9 K`). Units multiply as their dimensions do, factors multiplying. Factors are rationals, so equal factors are equal
fields: two units are equal exactly when they are the same unit. Jargon is a declared table (no implicit SI prefixes): a token the table
names reads as its entry, any other as a base name. The text is `·`, `*` or `/` between factors, each `t`, `t^n` or
`t²`/`t³` (superscripts).
-/

namespace Quantity

/-- A unit: a dimension and an exact positive factor (an amount `v` in it is `v × factor` of the dimension's base unit). -/
structure QUnit' where
  dimension : Dimension
  factor : Rat
  pos : 0 < factor

@[ext] theorem QUnit'.ext {a b : QUnit'} (hk : a.dimension = b.dimension) (hf : a.factor = b.factor) : a = b := by
  cases a; cases b; simp at hk hf; subst hk hf; rfl

instance : DecidableEq QUnit' := fun a b =>
  if h : a.dimension = b.dimension ∧ a.factor = b.factor then isTrue (QUnit'.ext h.1 h.2)
  else isFalse fun e => h ⟨e ▸ rfl, e ▸ rfl⟩

instance : Hashable QUnit' := ⟨fun u => mixHash (hash u.dimension) (mixHash (hash u.factor.num) (hash u.factor.den))⟩

/-- The power of ten `10^s` of a dimension's base unit (`k€` is `decimal EUR 3`). -/
def QUnit'.decimal (k : Dimension) (s : Int) : QUnit' := ⟨k, (10 : Rat) ^ s, Rat.zpow_pos (by decide)⟩
/-- A dimension's base unit (factor `1`). -/
def QUnit'.base (k : Dimension) : QUnit' := ⟨k, 1, by decide⟩
def QUnit'.mul (a b : QUnit') : QUnit' := ⟨a.dimension.mul b.dimension, a.factor * b.factor, Rat.mul_pos a.pos b.pos⟩
def QUnit'.inv (a : QUnit') : QUnit' := ⟨a.dimension.inv, a.factor⁻¹, Rat.inv_pos.2 a.pos⟩
def QUnit'.div (a b : QUnit') : QUnit' := a.mul b.inv
def QUnit'.one : QUnit' := QUnit'.base Dimension.one
instance : Mul QUnit' := ⟨QUnit'.mul⟩
instance : Div QUnit' := ⟨QUnit'.div⟩

/-- A unit raised to an integer power: its dimension's exponents and its factor raised. -/
def QUnit'.pow (u : QUnit') (n : Int) : QUnit' := ⟨u.dimension.zpow n, u.factor ^ n, Rat.zpow_pos u.pos⟩

/-- **A unit of a dimension**: the dimension in its type (`QUnit k`), so mismatched dimensions do not compile. -/
abbrev QUnit (k : Dimension) := {u : QUnit' // u.dimension = k}

/-- **The jargon table**: each token's unit (declared by a program or a library: `k€`, `%`, `bp`). -/
abbrev Jargon := List (String × QUnit')

/-- **A jargon table is valid**: each token a valid name (no separator, whitespace or superscript), none twice (blind
round 31: duplicates and tokens ending in `²` were silently shadowed). -/
def Jargon.valid (j : Jargon) : Bool :=
  (j.map (·.1)).all validName && (j.map (·.1)).Nodup

/-- A token's unit: the table's entry, or a declared base name; any other token is refused (a typo
became a new dimension). -/
def readToken (j : Jargon) (bases : List String) (t : String) : Option QUnit' :=
  -- the micro sign (U+00B5) and the Greek mu (U+03BC) are one prefix to readers: each spelling reads a symbol
  -- declared with the other; the declared one is written
  let other := if t.contains 'µ' then t.replace "µ" "μ" else t.replace "μ" "µ"
  match j.lookup t |>.or (if other == t then none else j.lookup other) with
  | some u => some u
  | none => if h : validName t = true then (if bases.contains t then some (QUnit'.base (Dimension.base t h)) else none) else none

/-- A trailing run of superscripts as an exponent (`m²`, `m⁻¹`, `m¹⁰`), and the token before it. -/
def splitSuper (f : String) : String × Option Int :=
  let cs := f.toList
  let sup := (cs.reverse.takeWhile fun c => (superChars.lookup c).isSome).reverse
  if sup.isEmpty then (f, none) else
  (String.ofList (cs.take (cs.length - sup.length)), readExp (String.ofList (sup.filterMap (fun c => List.lookup c superChars))))

/-- **The largest exponent a unit is read with**: `1000`. A unit's power is computed (`km^-999999` is a
three-million-digit factor) before any bound on its size can be checked, so a larger exponent is refused first. -/
def maxUnitExponent : Nat := 1000

/-- About the bits of a unit's factor, numerator and denominator together. -/
def QUnit'.factorBits (u : QUnit') : Nat := u.factor.num.natAbs.log2 + u.factor.den.log2 + 2

/-- **The most bits a unit's factor is computed with** (about 20,000 digits): a unit is a physical scale, and a
larger factor (`eV⁹⁹⁹·eV⁹⁹⁹·…`: seconds for 842 characters) is refused before it is computed. -/
def maxFactorBits : Nat := 65536

/-- A unit raised to `n`, unless its factor would pass `maxFactorBits`: bounded before the power is computed. -/
def QUnit'.boundedPow (u : QUnit') (n : Int) : Option QUnit' :=
  if u.factorBits * n.natAbs > maxFactorBits then none else some (u.pow n)

/-- Two units multiplied, unless their factor would pass `maxFactorBits`: bounded before the product. -/
def QUnit'.boundedMul (a b : QUnit') : Option QUnit' :=
  if a.factorBits + b.factorBits > maxFactorBits then none else some (a.mul b)

/-- One factor: `t`, `t^n` or `t` with superscripts, its exponent at most `maxUnitExponent`. -/
def readFactor (j : Jargon) (bases : List String) (f : String) : Option QUnit' :=
  match f.splitOn "^" with
  | [_] => match splitSuper f with
    -- superscripts that are no exponent (`s⁻`, `m²⁻`) are refused, never dropped
    | (t, none) => if t == f then readToken j bases t else none
    | (t, some e) => if e.natAbs > maxUnitExponent then none else (readToken j bases t).bind (·.boundedPow e)
  | [t, e] => do
    let u ← readToken j bases t; let n ← readExp e
    if n.natAbs > maxUnitExponent then none else u.boundedPow n
  | _ => none

/-- **Reading a unit**: factors joined by `·` or `*`, then at most one `/` followed by one factor, or by factors in
parentheses (`a/(b·c)`, NIST SP 811 6.1.6); `a/b·c` and `a/b/c` are ambiguous, refused (ISO 80000-1); `1` only as the
whole numerator. The table must be valid and every name declared (`bases`). -/
def QUnit'.parseIn (j : Jargon) (bases : List String) (t : String) : Option QUnit' :=
  let prod (s : String) : Option QUnit' :=
    ((s.replace "*" "·").splitOn "·").foldlM (fun acc f => (readFactor j bases f).bind acc.boundedMul) QUnit'.one
  match t.splitOn "/" with
  | [num] => prod num
  | [num, den] => do
    let n ← if num == "1" then some QUnit'.one else prod num
    let d ← if den.startsWith "(" && den.endsWith ")" && den.length > 2 then
        let inner := ((den.drop 1).dropEnd 1).toString
        if inner.contains '(' || inner.contains ')' then none else prod inner
      else if (den.replace "*" "·").contains '·' then none
      else readFactor j bases den
    n.boundedMul d.inv
  | _ => none

/-- **Reads a unit** with a jargon table, refused when the table is not valid (`Jargon.valid`); a vocabulary,
whose table is proved valid, reads with `QUnit'.parseIn` and does not check it again on every text. -/
def QUnit'.parse (j : Jargon) (bases : List String) (t : String) : Option QUnit' :=
  if !j.valid then none else QUnit'.parseIn j bases t

/-- The exponent `s` of a factor that is `10^s`. -/
def powerOfTen? (r : Rat) : Option Int :=
  let rec ofNat (n : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | f + 1 => if n = 1 then some 0 else if n % 10 = 0 then (ofNat (n / 10) f).map (· + 1) else none
  if r.den = 1 ∧ 0 < r.num then (ofNat r.num.toNat (r.num.toNat + 1)).map Int.ofNat
  else if r.num = 1 then (ofNat r.den (r.den + 1)).map fun e => -(e : Int) else none

/-- A unit as text: its dimension and its factor (`EUR×10^3`, `m×0.3048`, `K×5/9`). -/
def QUnit'.print (u : QUnit') : String :=
  match powerOfTen? u.factor with
  | some 0 => u.dimension.print
  | some s => s!"{u.dimension.print}×10^{s}"
  | none =>
    if h : IsDecimal u.factor then s!"{u.dimension.print}×{Decimal.toText ⟨u.factor, h⟩}"
    else s!"{u.dimension.print}×{u.factor.num}/{u.factor.den}"

instance : ToString QUnit' := ⟨QUnit'.print⟩
instance : Repr QUnit' := ⟨fun u _ => .text (toString u)⟩

end Quantity
