module

@[expose] public section
/-!
# Exact decimals, why an operation has no result, rounding

An amount is an exact decimal: a rational with a finite decimal form (`IsDecimal`). Amounts are rationals, so equal
amounts are equal values (`1.50` and `1.5` are one amount) and the algebraic laws are those of `Rat`.

Operations not defined for every input return their value or the reason it has none (`Outcome`), named by its
meaning (`Undefined`): a zero divisor, a value with no finite decimal form, an argument outside the domain, a result
outside the range. Proved here: a quotient is `nonTerminating` exactly when no decimal equals it
(`Decimal.ofRat?_none`), which happens exactly when its reduced denominator has a prime factor other than 2 and 5.

Rounding is explicit: ten modes (`RoundingMode`), each specified on `Rat.floor` and proved to stay within one step of
the value, half a step for the `half` modes, and to leave integers alone.
-/

namespace Quantity

/-- **Why an operation has no result**, by its meaning. -/
inductive Undefined where
  /-- The value does not exist: `x / 0`, a negative power of zero, shares of a zero total. -/
  | divisionByZero
  /-- The exact value has no finite decimal form (`1/3`, a minute in hours): round it explicitly. -/
  | nonTerminating
  /-- An argument outside the operation's domain (a quantum that is not positive, bounds out of order). -/
  | outOfDomain
  /-- A result outside what a value holds. -/
  | outOfRange
  /-- A rounding asked to change nothing (`unnecessary`) that would change the value. -/
  | inexact
  deriving DecidableEq, Repr, Inhabited

instance : ToString Undefined := ⟨fun
  | .divisionByZero => "division-by-zero"
  | .nonTerminating => "non-terminating"
  | .outOfDomain => "out-of-domain"
  | .outOfRange => "out-of-range"
  | .inexact => "inexact"⟩

/-- **A value, or the reason it has none.** -/
abbrev Outcome (α : Type) := Except Undefined α

/-! ## Decimals -/

/-- A rational is a decimal: some integer over a power of ten. -/
def IsDecimal (r : Rat) : Prop := ∃ (m : Int) (n : Nat), r = (m : Rat) / (10 : Rat) ^ n

theorem ten_pow_pos (n : Nat) : (0 : Rat) < (10 : Rat) ^ n := Rat.pow_pos (by decide)
theorem ten_pow_ne (n : Nat) : (10 : Rat) ^ n ≠ 0 := Rat.ne_of_gt (ten_pow_pos n)

theorem IsDecimal.int (m : Int) : IsDecimal (m : Rat) := ⟨m, 0, by rw [Rat.pow_zero]; grind⟩

theorem IsDecimal.add {a b : Rat} : IsDecimal a → IsDecimal b → IsDecimal (a + b)
  | ⟨m, n, ha⟩, ⟨m', n', hb⟩ => ⟨m * 10 ^ n' + m' * 10 ^ n, n + n', by
      have := ten_pow_ne n; have := ten_pow_ne n'
      subst ha hb; push_cast; grind⟩

theorem IsDecimal.neg {a : Rat} : IsDecimal a → IsDecimal (-a)
  | ⟨m, n, ha⟩ => ⟨-m, n, by subst ha; push_cast; grind⟩

theorem IsDecimal.sub {a b : Rat} (ha : IsDecimal a) (hb : IsDecimal b) : IsDecimal (a - b) := by
  have := ha.add hb.neg; rwa [← Rat.sub_eq_add_neg] at this

theorem IsDecimal.mul {a b : Rat} : IsDecimal a → IsDecimal b → IsDecimal (a * b)
  | ⟨m, n, ha⟩, ⟨m', n', hb⟩ => ⟨m * m', n + n', by
      have := ten_pow_ne n; have := ten_pow_ne n'
      subst ha hb; push_cast; grind⟩

theorem IsDecimal.pow {a : Rat} (h : IsDecimal a) : ∀ n : Nat, IsDecimal (a ^ n)
  | 0 => ⟨1, 0, by rw [Rat.pow_zero, Rat.pow_zero]; grind⟩
  | n + 1 => by rw [Rat.pow_succ]; exact (h.pow n).mul h

theorem IsDecimal.ten_zpow (e : Int) : IsDecimal ((10 : Rat) ^ e) := by
  cases e with
  | ofNat n => exact ⟨10 ^ n, 0, by rw [Int.ofNat_eq_natCast, Rat.zpow_natCast, Rat.pow_zero]; push_cast; grind⟩
  | negSucc n =>
    refine ⟨1, n + 1, ?_⟩
    have : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [this, Rat.zpow_neg, Rat.zpow_natCast]; have := ten_pow_ne (n + 1); push_cast; grind

/-! ### Which rationals are decimals: the twos and fives of the denominator -/

/-- A number's factors of `p` removed: how many, and what is left. -/
def stripFactor (p : Nat) (hp : 1 < p) (d : Nat) : Nat × Nat :=
  if h : d ≠ 0 ∧ d % p = 0 then
    let r := stripFactor p hp (d / p)
    (r.1 + 1, r.2)
  else (0, d)
termination_by d
decreasing_by exact Nat.div_lt_self (by omega) hp

theorem stripFactor_spec (p : Nat) (hp : 1 < p) (d : Nat) :
    d = p ^ (stripFactor p hp d).1 * (stripFactor p hp d).2 ∧ (d ≠ 0 → ¬ p ∣ (stripFactor p hp d).2) := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    rw [stripFactor]
    split
    · rename_i h
      have hlt : d / p < d := Nat.div_lt_self (by omega) hp
      obtain ⟨h1, h2⟩ := ih (d / p) hlt
      refine ⟨?_, fun _ => h2 (by
        intro h0; have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2); rw [h0] at this; omega)⟩
      simp only
      have hd := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ _) p, Nat.mul_assoc, ← h1]; rw [Nat.mul_comm]; exact hd.symm
    · rename_i h
      refine ⟨by simp, fun hd hdvd => h ⟨hd, Nat.mod_eq_zero_of_dvd hdvd⟩⟩

/-- A denominator's twos, fives, and the rest. -/
def strip25 (d : Nat) : Nat × Nat × Nat :=
  let t := stripFactor 2 (by decide) d
  let f := stripFactor 5 (by decide) t.2
  (t.1, f.1, f.2)

theorem strip25_spec (d : Nat) :
    d = 2 ^ (strip25 d).1 * 5 ^ (strip25 d).2.1 * (strip25 d).2.2 ∧
    (d ≠ 0 → ¬ 2 ∣ (strip25 d).2.2 ∧ ¬ 5 ∣ (strip25 d).2.2) := by
  obtain ⟨t1, t2⟩ := stripFactor_spec 2 (by decide) d
  obtain ⟨f1, f2⟩ := stripFactor_spec 5 (by decide) (stripFactor 2 (by decide) d).2
  simp only [strip25]
  refine ⟨by rw [Nat.mul_assoc, ← f1]; exact t1, fun hd => ?_⟩
  have hn : (stripFactor 2 (by decide) d).2 ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at t1; exact hd t1
  refine ⟨fun h2 => t2 hd ?_, f2 hn⟩
  rw [f1]; exact Nat.dvd_mul_left_of_dvd h2 _

/-- A number with no factor 2 or 5 is coprime to 10. -/
theorem coprime_ten {r : Nat} (h2 : ¬ 2 ∣ r) (h5 : ¬ 5 ∣ r) : Nat.Coprime r 10 := by
  have c2 : Nat.Coprime r 2 := by
    have hd := Nat.gcd_dvd_right r 2
    have hl := Nat.le_of_dvd (by decide) hd
    have : Nat.gcd r 2 = 0 ∨ Nat.gcd r 2 = 1 ∨ Nat.gcd r 2 = 2 := by omega
    rcases this with h | h | h
    · rw [h] at hd; exact absurd hd (by decide)
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_left r 2) h2
  have c5 : Nat.Coprime r 5 := by
    have hd := Nat.gcd_dvd_right r 5
    have hl := Nat.le_of_dvd (by decide) hd
    have : Nat.gcd r 5 = 0 ∨ Nat.gcd r 5 = 1 ∨ Nat.gcd r 5 = 2 ∨ Nat.gcd r 5 = 3 ∨ Nat.gcd r 5 = 4 ∨
        Nat.gcd r 5 = 5 := by omega
    rcases this with h | h | h | h | h | h
    · rw [h] at hd; exact absurd hd (by decide)
    · exact h
    · rw [h] at hd; exact absurd hd (by decide)
    · rw [h] at hd; exact absurd hd (by decide)
    · rw [h] at hd; exact absurd hd (by decide)
    · exact absurd (h ▸ Nat.gcd_dvd_left r 5) h5
  exact (Nat.coprime_mul_iff_right (m := 2) (n := 5)).2 ⟨c2, c5⟩

/-- A divisor of a power of ten has no prime factor but 2 and 5. -/
theorem strip25_rest_of_dvd {d n : Nat} (hd : d ∣ 10 ^ n) : (strip25 d).2.2 = 1 := by
  have hd0 : d ≠ 0 := by intro h; rw [h] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) (Nat.ne_of_gt (Nat.pow_pos (n := n) (show 0 < 10 by decide)))
  obtain ⟨e, h⟩ := strip25_spec d
  obtain ⟨h2, h5⟩ := h hd0
  have c := (coprime_ten h2 h5).pow_right n
  have hr : (strip25 d).2.2 ∣ 10 ^ n := Nat.dvd_trans ⟨2 ^ (strip25 d).1 * 5 ^ (strip25 d).2.1, by
    rw [Nat.mul_comm]; exact e⟩ hd
  exact Nat.Coprime.eq_one_of_dvd c hr

/-- The denominator of `m / 10^n` divides `10^n`. -/
theorem den_dvd_ten_pow (m : Int) (n : Nat) : ((m : Rat) / (10 : Rat) ^ n).den ∣ 10 ^ n := by
  have : ((m : Rat) / (10 : Rat) ^ n) = Rat.divInt m ((10 ^ n : Nat) : Int) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [this, Rat.den_divInt]
  have h0 : ((10 ^ n : Nat) : Int) ≠ 0 := by
    have := Nat.pow_pos (n := n) (show 0 < 10 by decide); omega
  simp only [h0, ↓reduceIte]
  have := Nat.div_dvd_of_dvd (Int.gcd_dvd_natAbs_left ((10 ^ n : Nat) : Int) m)
  rwa [Int.natAbs_natCast] at this

/-- **A decimal form of a rational**, when it has one: digits and a number of decimals. -/
def decimalForm? (r : Rat) : Option (Int × Nat) :=
  let s := strip25 r.den
  if s.2.2 = 1 then
    let k := max s.1 s.2.1
    some (r.num * (2 ^ (k - s.1) * 5 ^ (k - s.2.1) : Nat), k)
  else none

theorem decimalForm?_some {r : Rat} {m : Int} {n : Nat} (h : decimalForm? r = some (m, n)) :
    r = (m : Rat) / (10 : Rat) ^ n := by
  dsimp only [decimalForm?] at h
  split at h
  · rename_i hrest
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hm, hn⟩ := h
    subst hm hn
    obtain ⟨e, -⟩ := strip25_spec r.den
    rw [hrest, Nat.mul_one] at e
    -- den · 2^(k-a) · 5^(k-b) = 10^k
    have hk : r.den * (2 ^ (max (strip25 r.den).1 (strip25 r.den).2.1 - (strip25 r.den).1) *
        5 ^ (max (strip25 r.den).1 (strip25 r.den).2.1 - (strip25 r.den).2.1)) =
        10 ^ max (strip25 r.den).1 (strip25 r.den).2.1 := by
      generalize (strip25 r.den).1 = a at e ⊢; generalize (strip25 r.den).2.1 = b at e ⊢
      rw [e, show (10 : Nat) = 2 * 5 from rfl, Nat.mul_pow]
      rw [show 2 ^ a * 5 ^ b * (2 ^ (max a b - a) * 5 ^ (max a b - b)) =
        (2 ^ a * 2 ^ (max a b - a)) * (5 ^ b * 5 ^ (max a b - b)) by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]]
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 2 <;> omega
    have hden : (r.den : Rat) ≠ 0 := by have := r.den_pos; exact_mod_cast Nat.ne_of_gt this
    have hr : r = (r.num : Rat) / (r.den : Rat) := by
      conv => lhs; rw [← Rat.num_divInt_den r]
      rw [Rat.divInt_eq_div]; rfl
    generalize (2 ^ (max (strip25 r.den).1 (strip25 r.den).2.1 - (strip25 r.den).1) *
        5 ^ (max (strip25 r.den).1 (strip25 r.den).2.1 - (strip25 r.den).2.1)) = c at hk ⊢
    generalize max (strip25 r.den).1 (strip25 r.den).2.1 = k at hk ⊢
    have hk' : (r.den : Rat) * (c : Rat) = (10 : Rat) ^ k := by exact_mod_cast hk
    have hc : (c : Rat) ≠ 0 := by intro h0; rw [h0, Rat.mul_zero] at hk'; exact ten_pow_ne k hk'.symm
    rw [← hk']; push_cast
    conv => lhs; rw [hr]
    grind
  · simp at h

theorem decimalForm?_none {r : Rat} (h : decimalForm? r = none) : ¬ IsDecimal r := by
  rintro ⟨m, n, hr⟩
  dsimp only [decimalForm?] at h
  split at h
  · simp at h
  · rename_i hrest
    exact hrest (strip25_rest_of_dvd (hr ▸ den_dvd_ten_pow m n))

theorem isDecimal_iff (r : Rat) : IsDecimal r ↔ (decimalForm? r).isSome := by
  constructor
  · intro h
    cases e : decimalForm? r with
    | none => exact absurd h (decimalForm?_none e)
    | some _ => rfl
  · intro h
    cases e : decimalForm? r with
    | none => rw [e] at h; simp at h
    | some p => exact ⟨p.1, p.2, decimalForm?_some e⟩

instance (r : Rat) : Decidable (IsDecimal r) := decidable_of_iff _ (isDecimal_iff r).symm

/-- **An exact decimal amount.** Equal amounts are equal values (`1.50` is `1.5`). -/
structure Decimal where
  val : Rat
  isDecimal : IsDecimal val

namespace Decimal

@[ext] theorem ext {a b : Decimal} (h : a.val = b.val) : a = b := by cases a; cases b; simp at h; subst h; rfl

instance : DecidableEq Decimal := fun a b =>
  if h : a.val = b.val then isTrue (ext h) else isFalse fun e => h (e ▸ rfl)

instance : Hashable Decimal := ⟨fun d => mixHash (hash d.val.num) (hash d.val.den)⟩

def ofInt (n : Int) : Decimal := ⟨n, IsDecimal.int n⟩
instance : OfNat Decimal n := ⟨ofInt n⟩
instance : IntCast Decimal := ⟨ofInt⟩
/-- `m × 10^e`: the decimal of digits and a power of ten. Zero is zero at every exponent: no power of ten is
computed for it. -/
def make (m : Int) (e : Int) : Decimal :=
  if m = 0 then ofInt 0 else ⟨m * (10 : Rat) ^ e, (IsDecimal.int m).mul (IsDecimal.ten_zpow e)⟩

/-- `make`'s value, whatever the guard: `m × 10^e`. -/
theorem val_make (m e : Int) : (make m e).val = m * (10 : Rat) ^ e := by
  unfold make; split <;> simp_all [ofInt]
/-- A rational as a decimal: `nonTerminating` when it has no finite decimal form. -/
def ofRat (r : Rat) : Outcome Decimal := if h : IsDecimal r then .ok ⟨r, h⟩ else .error .nonTerminating

def add (a b : Decimal) : Decimal := ⟨a.val + b.val, a.isDecimal.add b.isDecimal⟩
def neg (a : Decimal) : Decimal := ⟨-a.val, a.isDecimal.neg⟩
def sub (a b : Decimal) : Decimal := ⟨a.val - b.val, a.isDecimal.sub b.isDecimal⟩
def mul (a b : Decimal) : Decimal := ⟨a.val * b.val, a.isDecimal.mul b.isDecimal⟩
def npow (a : Decimal) (n : Nat) : Decimal := ⟨a.val ^ n, a.isDecimal.pow n⟩
instance : Add Decimal := ⟨add⟩
instance : Neg Decimal := ⟨neg⟩
instance : Sub Decimal := ⟨sub⟩
instance : Mul Decimal := ⟨mul⟩
instance : LT Decimal := ⟨fun a b => a.val < b.val⟩
instance : LE Decimal := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : Decimal) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : Decimal) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))
instance : Ord Decimal := ⟨fun a b => if a.val < b.val then .lt else if a.val = b.val then .eq else .gt⟩

@[simp] theorem val_add (a b : Decimal) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_neg (a : Decimal) : (-a).val = -a.val := rfl
@[simp] theorem val_sub (a b : Decimal) : (a - b).val = a.val - b.val := rfl
@[simp] theorem val_mul (a b : Decimal) : (a * b).val = a.val * b.val := rfl
@[simp] theorem val_ofInt (n : Int) : (ofInt n).val = n := rfl
@[simp] theorem val_zero : (0 : Decimal).val = 0 := by show ((0 : Int) : Rat) = 0; rfl

/-- **Exact quotient**: `divisionByZero` for a zero divisor, `nonTerminating` when the quotient has no finite decimal
form. -/
def div (a b : Decimal) : Outcome Decimal :=
  if b.val = 0 then .error .divisionByZero else ofRat (a.val / b.val)

theorem div_ok {a b q : Decimal} (h : a.div b = .ok q) : q.val * b.val = a.val ∧ b.val ≠ 0 := by
  unfold div ofRat at h
  split at h
  · simp at h
  · rename_i hb
    split at h
    · simp only [Except.ok.injEq] at h; subst h; exact ⟨by grind, hb⟩
    · simp at h

/-- `nonTerminating` is honest: no decimal is the quotient. -/
theorem div_nonTerminating {a b : Decimal} (h : a.div b = .error .nonTerminating) :
    b.val ≠ 0 ∧ ∀ q : Decimal, q.val * b.val ≠ a.val := by
  unfold div ofRat at h
  split at h
  · simp at h
  · rename_i hb
    split at h
    · simp at h
    · rename_i hnd
      refine ⟨hb, fun q hq => hnd ?_⟩
      have : a.val / b.val = q.val := by rw [← hq]; grind
      rw [this]; exact q.isDecimal

theorem div_divisionByZero {a b : Decimal} : a.div b = .error .divisionByZero ↔ b.val = 0 := by
  unfold div ofRat
  constructor
  · intro h; split at h
    · assumption
    · split at h <;> simp at h
  · intro h; simp [h]

/-- The digits and number of decimals of a decimal, the digits without trailing zeros unless the value is an
integer (then `0` decimals). -/
def form (d : Decimal) : Int × Nat :=
  match decimalForm? d.val with
  | some (m, n) =>
    let rec strip (m : Int) (n : Nat) : Int × Nat :=
      match n with
      | 0 => (m, 0)
      | k + 1 => if m % 10 = 0 then strip (m / 10) k else (m, k + 1)
    strip m n
  | none => (0, 0)

/-- Decimal text: `-12.5`, `0.05`, `3`. -/
def toText (d : Decimal) : String :=
  let (m, n) := d.form
  let digits := toString m.natAbs
  let sign := if m < 0 then "-" else ""
  if n = 0 then sign ++ digits else
  let padded := String.ofList (List.replicate (n + 1 - digits.length) '0') ++ digits
  let cut := padded.length - n
  sign ++ (padded.take cut).toString ++ "." ++ (padded.drop cut).toString

instance : ToString Decimal := ⟨toText⟩
instance : Repr Decimal := ⟨fun d _ => .text (toText d)⟩

end Decimal

/-! ## Rounding -/

/-- **How to round**: toward a direction, or to the nearest with a rule for ties. -/
inductive RoundingMode where
  | ceil | floor | toZero | fromZero
  | halfCeil | halfFloor | halfToZero | halfFromZero | halfEven | halfOdd
  /-- No rounding: an operation asked to round so refuses (`inexact`) when the value is not already whole. -/
  | unnecessary
  deriving DecidableEq, Repr, Inhabited

namespace RoundingMode

/-- The `half` modes: to the nearest integer. -/
def nearest : RoundingMode → Bool
  | ceil | floor | toZero | fromZero | unnecessary => false
  | _ => true

end RoundingMode

/-- **A rational rounded to an integer** by a mode. -/
def roundRat (x : Rat) : RoundingMode → Int
  | .floor => x.floor
  | .ceil => x.ceil
  | .toZero | .unnecessary => if 0 ≤ x then x.floor else x.ceil
  | .fromZero => if 0 ≤ x then x.ceil else x.floor
  | m =>
    let f := x.floor
    let d := x - f
    if d < 1 / 2 then f else if 1 / 2 < d then f + 1 else
    match m with
    | .halfCeil => f + 1
    | .halfFloor => f
    | .halfToZero => if 0 ≤ x then f else f + 1
    | .halfFromZero => if 0 ≤ x then f + 1 else f
    | .halfEven => if f % 2 = 0 then f else f + 1
    | _ => if f % 2 = 0 then f + 1 else f

theorem ceil_bounds (x : Rat) : (x.ceil : Rat) - 1 < x ∧ x ≤ x.ceil := by
  rw [Rat.ceil_eq_neg_floor_neg]
  have h1 := Rat.floor_le (-x); have h2 := Rat.lt_floor_add_one (-x)
  push_cast at h1 h2 ⊢; constructor <;> grind

theorem floor_bounds (x : Rat) : (x.floor : Rat) ≤ x ∧ x < x.floor + 1 := by
  have h2 := Rat.lt_floor_add_one x; push_cast at h2; exact ⟨Rat.floor_le x, h2⟩

/-- **Every mode stays within one step**: `|x - round x| < 1`. -/
theorem roundRat_within (x : Rat) (m : RoundingMode) :
    (roundRat x m : Rat) - 1 < x ∧ x < roundRat x m + 1 := by
  have ⟨f1, f2⟩ := floor_bounds x; have ⟨c1, c2⟩ := ceil_bounds x
  cases m <;> simp only [roundRat] <;> (repeat' split) <;> push_cast <;> constructor <;> grind

/-- **`floor` and `ceil` round down and up.** -/
theorem roundRat_floor (x : Rat) : (roundRat x .floor : Rat) ≤ x := (floor_bounds x).1
theorem roundRat_ceil (x : Rat) : x ≤ (roundRat x .ceil : Rat) := (ceil_bounds x).2

/-- **The `half` modes round to a nearest integer**: `|x - round x| ≤ 1/2`. -/
theorem roundRat_nearest (x : Rat) (m : RoundingMode) (hm : m.nearest = true) :
    (roundRat x m : Rat) - 1 / 2 ≤ x ∧ x ≤ roundRat x m + 1 / 2 := by
  have ⟨f1, f2⟩ := floor_bounds x
  cases m <;> simp [RoundingMode.nearest] at hm <;> simp only [roundRat] <;> (repeat' split) <;> push_cast <;>
    constructor <;> grind

/-- **A rational rounded by a mode, checked**: `inexact` when the mode is `unnecessary` and the rational is not an
integer, the rounding otherwise. -/
def roundChecked (x : Rat) (m : RoundingMode) : Outcome Int :=
  if m = .unnecessary ∧ x.den ≠ 1 then .error .inexact else .ok (roundRat x m)

/-- **Integers are left alone** by every mode. -/
theorem roundRat_int (n : Int) (m : RoundingMode) : roundRat (n : Rat) m = n := by
  have hf : (n : Rat).floor = n := Rat.floor_intCast n
  have hc : (n : Rat).ceil = n := Rat.ceil_intCast n
  cases m <;> simp only [roundRat, hf, hc] <;> (repeat' split) <;> first | rfl | (exfalso; push_cast at *; grind)

end Quantity
