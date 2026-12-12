module

public import Quantity.SI

@[expose] public section
/-!
# Logarithmic levels: decibels, octaves, pH

A level counts factors of a base between a quantity and a reference: `10·log10(P/1 mW)` dBm, `20·log10(p/20 µPa)`
dB SPL, `log2(f/440 Hz)` octaves, `-log10(a/1 mol/L)` pH. Logarithms are rarely decimal, so nothing here rounds
silently:

- **exact**: `level` is a decimal only when the ratio is a whole power of the base (`level_finite`), and in base 2 or
  10 that is the only way: otherwise the logarithm is irrational (`level_irrational`, by the 2-adic valuation), so
  `nonTerminating` is the honest answer;
- **rounded, certified**: `levelFloor` and `levelNearest` decide the digits by exact comparisons of powers
  (`b^N ≤ ratio^M < b^(N+1)`), no floating point (`levelFloor_certified`, `levelNearest_certified`);
- **levels are points, gains displacements**: `Level.add`, `Level.gainTo` and their torsor laws; a product of
  quantities is a sum of levels (`level_timesDecimal`, from `exactLog_mul`: the logarithm is a monoid morphism);
- **back to quantities**: `toQuantity` inverts `level` (`toQuantity_level`), exactly or `nonTerminating` (in base 2
  or 10 a fractional power is irrational: `bpow_irrational`);
- **sums of powers** (incoherent sources) add the powers exactly (amplitudes squared on an amplitude scale) and
  round once (`sumPowers`, `sumPowers_certified`).

Silence is `Level.nothing` (`−∞ dB`), not a number. The neper needs the base `e`, which is not rational: no neper
level is exact, so there is no neper scale.
-/

namespace Quantity

/-! ## Integer logarithms -/

/-- The largest `k` with `b^k ≤ n` (for `n ≥ 1`). -/
def ilogNat (b : Nat) (hb : 1 < b) (n : Nat) : Nat :=
  if h : b ≤ n then ilogNat b hb (n / b) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hb

theorem ilogNat_spec (b : Nat) (hb : 1 < b) (n : Nat) (hn : 1 ≤ n) :
    b ^ ilogNat b hb n ≤ n ∧ n < b ^ (ilogNat b hb n + 1) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [ilogNat]
    split
    · rename_i h
      have hb0 : 0 < b := by omega
      obtain ⟨h1, h2⟩ := ih (n / b) (Nat.div_lt_self (by omega) hb) ((Nat.le_div_iff_mul_le hb0).2 (by omega))
      refine ⟨?_, ?_⟩
      · rw [Nat.pow_succ]; exact (Nat.le_div_iff_mul_le hb0).1 h1
      · rw [Nat.pow_succ]; exact (Nat.div_lt_iff_lt_mul hb0).1 h2
    · simp; omega

/-- **The integer logarithm is unique**: the exponent bracketing `n`. -/
theorem ilogNat_unique (b : Nat) (hb : 1 < b) {n k : Nat} (h1 : b ^ k ≤ n) (h2 : n < b ^ (k + 1)) :
    ilogNat b hb n = k := by
  have hn : 1 ≤ n := Nat.le_trans (Nat.pow_pos (show 0 < b by omega)) h1
  obtain ⟨f1, f2⟩ := ilogNat_spec b hb n hn
  rcases Nat.lt_trichotomy (ilogNat b hb n) k with h | h | h
  · have := Nat.pow_le_pow_right (show 0 < b by omega) (show ilogNat b hb n + 1 ≤ k by omega); omega
  · exact h
  · have := Nat.pow_le_pow_right (show 0 < b by omega) (show k + 1 ≤ ilogNat b hb n by omega); omega

/-- The largest `g` in `[lo, hi)` with `b^g ≤ n`, by bisection (`b^lo ≤ n` assumed): at most `fuel` halvings. -/
def ilogBisect (b n : Nat) (lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if hi ≤ lo + 1 then lo else
    let mid := (lo + hi) / 2
    if b ^ mid ≤ n then ilogBisect b n mid hi fuel else ilogBisect b n lo mid fuel

/-- **The integer logarithm, fast**: bounds from bit lengths (`log₂ b⁶⁴` brackets `64·log₂ b`), bisected with
exact powers, then verified; the plain division loop only when the verification fails. `ilogNat_fast` proves it
equal, so the compiler uses it for `ilogNat`: a million-digit number takes a few dozen powers. -/
def ilogNatFast (b : Nat) (hb : 1 < b) (n : Nat) : Nat :=
  let lb := (b ^ 64).log2
  let lo := n.log2 * 64 / (lb + 1)
  let hi := (n.log2 + 1) * 64 / lb + 2
  let g := ilogBisect b n lo hi 128
  if b ^ g ≤ n ∧ n < b ^ (g + 1) then g else ilogNat b hb n

@[csimp] theorem ilogNat_fast : @ilogNat = @ilogNatFast := by
  funext b hb n
  unfold ilogNatFast
  dsimp only
  split
  · rename_i h; exact ilogNat_unique b hb h.1 h.2
  · rfl

theorem rat_le_div {x a c : Rat} (hc : 0 < c) : x ≤ a / c ↔ x * c ≤ a := by
  constructor
  · intro h; exact Rat.not_lt.1 fun h' => Rat.not_lt.2 h ((Rat.div_lt_iff hc).2 h')
  · intro h; exact Rat.not_lt.1 fun h' => Rat.not_lt.2 h ((Rat.div_lt_iff hc).1 h')

theorem rat_div_lt {x a c : Rat} (hc : 0 < c) : a / c < x ↔ a < x * c := Rat.div_lt_iff hc

/-- **The floor of the logarithm** of a positive rational in base `b`: the `N` with `b^N ≤ r < b^(N+1)`. -/
def floorLog (b : Nat) (hb : 1 < b) (r : Rat) : Int :=
  let a := r.num.toNat
  let c := r.den
  if c ≤ a then ilogNat b hb (a / c) else -((ilogNat b hb ((c - 1) / a) : Int) + 1)

theorem bpow_pos (b : Nat) (hb : 1 < b) (n : Int) : 0 < (b : Rat) ^ n :=
  Rat.zpow_pos (by exact_mod_cast (show 0 < b by omega))

theorem bpow_ne (b : Nat) (hb : 1 < b) : (b : Rat) ≠ 0 := by
  have : (0 : Rat) < b := by exact_mod_cast (show 0 < b by omega)
  exact Rat.ne_of_gt this

theorem floorLog_spec (b : Nat) (hb : 1 < b) {r : Rat} (hr : 0 < r) :
    (b : Rat) ^ floorLog b hb r ≤ r ∧ r < (b : Rat) ^ (floorLog b hb r + 1) := by
  have hnum : 0 < r.num := Quantity.rat_num_pos hr
  have hr' : r = (r.num.toNat : Rat) / (r.den : Rat) := by
    have h := Int.toNat_of_nonneg (Int.le_of_lt hnum)
    have : ((r.num.toNat : Nat) : Rat) = ((r.num : Int) : Rat) := by
      conv => rhs; rw [← h]
      rfl
    rw [this]; exact Quantity.rat_eq_num_div_den r
  have hc : (0 : Rat) < r.den := by exact_mod_cast r.den_pos
  have hb0 := bpow_ne b hb
  unfold floorLog; dsimp only
  generalize r.num.toNat = a at hr'
  generalize r.den = c at hr' hc
  split
  · rename_i hca
    have hc0 : 0 < c := by exact_mod_cast hc
    obtain ⟨h1, h2⟩ := ilogNat_spec b hb (a / c) ((Nat.le_div_iff_mul_le hc0).2 (by omega))
    have h1' := (Nat.le_div_iff_mul_le hc0).1 h1
    have h2' := (Nat.div_lt_iff_lt_mul hc0).1 h2
    generalize ilogNat b hb (a / c) = k at h1' h2'
    rw [hr', show ((k : Int) + 1) = ((k + 1 : Nat) : Int) by omega, Rat.zpow_natCast, Rat.zpow_natCast,
      rat_le_div hc, rat_div_lt hc]
    constructor
    · have : ((b ^ k * c : Nat) : Rat) ≤ (a : Rat) := by exact_mod_cast h1'
      simpa [Rat.natCast_pow] using this
    · have : (a : Rat) < ((b ^ (k + 1) * c : Nat) : Rat) := by exact_mod_cast h2'
      simpa [Rat.natCast_pow] using this
  · rename_i hca
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; rw [hr'] at hr; simp [Rat.div_def] at hr
      · exact h
    obtain ⟨h1, h2⟩ := ilogNat_spec b hb ((c - 1) / a) ((Nat.le_div_iff_mul_le ha0).2 (by omega))
    have h1' := (Nat.le_div_iff_mul_le ha0).1 h1
    have h2' := (Nat.div_lt_iff_lt_mul ha0).1 h2
    generalize ilogNat b hb ((c - 1) / a) = k at h1' h2'
    have ha : (0 : Rat) < a := by exact_mod_cast ha0
    rw [show -((k : Int) + 1) + 1 = -((k : Nat) : Int) by omega, show -((k : Int) + 1) = -((k + 1 : Nat) : Int) by omega,
      Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast, hr']
    have hp1 : (0 : Rat) < (b : Rat) ^ (k + 1) := Rat.pow_pos (by exact_mod_cast (show 0 < b by omega))
    have hp0 : (0 : Rat) < (b : Rat) ^ k := Rat.pow_pos (by exact_mod_cast (show 0 < b by omega))
    have e1 : (c : Rat) ≤ (b : Rat) ^ (k + 1) * a := by
      have : ((c : Nat) : Rat) ≤ ((b ^ (k + 1) * a : Nat) : Rat) := by exact_mod_cast (show c ≤ b ^ (k+1) * a by omega)
      simpa [Rat.natCast_pow] using this
    have e2 : (b : Rat) ^ k * a < c := by
      have : ((b ^ k * a : Nat) : Rat) < ((c : Nat) : Rat) := by exact_mod_cast (show b ^ k * a < c by omega)
      simpa [Rat.natCast_pow] using this
    rw [rat_le_div hc, rat_div_lt hc]
    have i1 : 0 < ((b : Rat) ^ (k + 1))⁻¹ := Rat.inv_pos.2 hp1
    have i0 : 0 < ((b : Rat) ^ k)⁻¹ := Rat.inv_pos.2 hp0
    have n1 := Rat.ne_of_gt hp1
    have n0 := Rat.ne_of_gt hp0
    constructor
    · have := Rat.mul_le_mul_of_nonneg_left e1 (Rat.le_of_lt i1)
      have q : ((b : Rat) ^ (k + 1))⁻¹ * ((b : Rat) ^ (k + 1) * a) = a := by grind
      grind
    · have := Rat.mul_lt_mul_of_pos_right e2 i0
      have q : (b : Rat) ^ k * a * ((b : Rat) ^ k)⁻¹ = a := by grind
      grind

theorem bpow_le (b : Nat) (hb : 1 < b) {n m : Int} (h : n ≤ m) : (b : Rat) ^ n ≤ (b : Rat) ^ m := by
  obtain ⟨j, hj⟩ : ∃ j : Nat, m = n + j := ⟨(m - n).toNat, by omega⟩
  subst hj
  rw [Rat.zpow_add (bpow_ne b hb), Rat.zpow_natCast]
  have h1 : (1 : Rat) ≤ (b : Rat) ^ j := by
    have : ((1 : Nat) : Rat) ≤ ((b ^ j : Nat) : Rat) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    simpa [Rat.natCast_pow] using this
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (bpow_pos b hb n))
  grind

theorem bpow_lt_succ (b : Nat) (hb : 1 < b) (n : Int) : (b : Rat) ^ n < (b : Rat) ^ (n + 1) := by
  rw [Rat.zpow_add_one (bpow_ne b hb)]
  have hb' : (1 : Rat) < b := by exact_mod_cast hb
  have := Rat.mul_lt_mul_of_pos_left hb' (bpow_pos b hb n)
  grind

/-- **The floor logarithm is unique**: any `n` with `b^n ≤ r < b^(n+1)` is it. -/
theorem floorLog_unique (b : Nat) (hb : 1 < b) {r : Rat} {n : Int}
    (h1 : (b : Rat) ^ n ≤ r) (h2 : r < (b : Rat) ^ (n + 1)) : floorLog b hb r = n := by
  have hr : 0 < r := by have := bpow_pos b hb n; grind
  obtain ⟨f1, f2⟩ := floorLog_spec b hb hr
  rcases Int.lt_trichotomy (floorLog b hb r) n with h | h | h
  · have := bpow_le b hb (show floorLog b hb r + 1 ≤ n by omega); grind
  · exact h
  · have := bpow_le b hb (show n + 1 ≤ floorLog b hb r by omega); grind

/-- **The exact logarithm**: the `n` with `b^n = r`, when there is one. -/
def exactLog (b : Nat) (hb : 1 < b) (r : Rat) : Option Int :=
  if 0 < r then (if (b : Rat) ^ floorLog b hb r = r then some (floorLog b hb r) else none) else none

theorem exactLog_some {b : Nat} {hb : 1 < b} {r : Rat} {n : Int} (h : exactLog b hb r = some n) : (b : Rat) ^ n = r := by
  unfold exactLog at h; split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; assumption
    · simp at h
  · simp at h

theorem exactLog_pow (b : Nat) (hb : 1 < b) (n : Int) : exactLog b hb ((b : Rat) ^ n) = some n := by
  have hu := floorLog_unique b hb (Rat.le_refl) (bpow_lt_succ b hb n)
  unfold exactLog; simp [bpow_pos b hb n, hu]

/-- **No exact logarithm**: `none` only when no integer power of the base is `r`. -/
theorem exactLog_none {b : Nat} {hb : 1 < b} {r : Rat} (h : exactLog b hb r = none) : ∀ n : Int, (b : Rat) ^ n ≠ r := by
  intro n e; subst e; rw [exactLog_pow] at h; simp at h

/-- **The logarithm of a product is the sum of the logarithms** (a monoid morphism from products to sums). -/
theorem exactLog_mul {b : Nat} {hb : 1 < b} {r s : Rat} {m n : Int} (hr : exactLog b hb r = some m)
    (hs : exactLog b hb s = some n) : exactLog b hb (r * s) = some (m + n) := by
  rw [← exactLog_some hr, ← exactLog_some hs, ← Rat.zpow_add (bpow_ne b hb), exactLog_pow]

/-! ## Irrational logarithms -/

theorem rat_mul_pow' (x y : Rat) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem rat_pow_lt_pow {x y : Rat} (hx : 0 < x) (h : x < y) (q : Nat) (hq : 0 < q) : x ^ q < y ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0; simpa using h
    · rw [Rat.pow_succ, Rat.pow_succ]
      have a := Rat.mul_lt_mul_of_pos_right (ih h0) hx
      have b := Rat.mul_lt_mul_of_pos_left h (Rat.pow_pos (show 0 < y by grind) (n := q))
      grind

/-- **Roots are unique** among positive rationals. -/
theorem rat_pow_inj {x y : Rat} (hx : 0 < x) (hy : 0 < y) {q : Nat} (hq : 0 < q) (h : x ^ q = y ^ q) : x = y := by
  by_cases l : x < y
  · exact absurd h (Rat.ne_of_lt (rat_pow_lt_pow hx l q hq))
  by_cases l' : y < x
  · exact absurd h (Rat.ne_of_gt (rat_pow_lt_pow hy l' q hq))
  grind

theorem odd_pow {u : Nat} (h : u % 2 = 1) (q : Nat) : u ^ q % 2 = 1 := by
  rw [Nat.pow_mod, h]; simp

/-- **The exponent of 2 is unique**: `2^i·u = 2^j·w` with `u`, `w` odd forces `i = j`. -/
theorem two_exp_unique {i j u w : Nat} (hu : u % 2 = 1) (hw : w % 2 = 1) (h : 2 ^ i * u = 2 ^ j * w) : i = j := by
  have key : ∀ {i j u w : Nat}, u % 2 = 1 → 2 ^ i * u = 2 ^ j * w → i < j → False := by
    intro i j u w hu h hlt
    have : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mul_assoc] at h
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h
    rw [this, Nat.mul_assoc, Nat.mul_mod_right] at hu
    omega
  rcases Nat.lt_trichotomy i j with l | e | l
  · exact (key hu h l).elim
  · exact e
  · exact (key hw h.symm l).elim

theorem two_split {x : Nat} (hx : 0 < x) : ∃ i u, x = 2 ^ i * u ∧ u % 2 = 1 := by
  obtain ⟨h1, h2⟩ := stripFactor_spec 2 (by decide) x
  exact ⟨_, _, h1, by have := h2 (by omega); omega⟩

/-- In a base with a single factor 2 (2, 10), `a^q = b^P·c^q` forces `q ∣ P`. -/
theorem dvd_of_pow_eq {b a c q P : Nat} (hb : b % 2 = 0 ∧ b / 2 % 2 = 1) (ha : 0 < a) (hc : 0 < c)
    (h : a ^ q = b ^ P * c ^ q) : q ∣ P := by
  obtain ⟨i, u, rfl, hu⟩ := two_split ha
  obtain ⟨k, w, rfl, hw⟩ := two_split hc
  have hb' : b = 2 * (b / 2) := by omega
  rw [hb', Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  have h' : 2 ^ (i * q) * u ^ q = 2 ^ (P + k * q) * ((b / 2) ^ P * w ^ q) := by
    rw [h, Nat.pow_add]; ac_rfl
  have e := two_exp_unique (odd_pow hu q) (by rw [Nat.mul_mod, odd_pow hb.2, odd_pow hw]) h'
  exact ⟨i - k, by rw [Nat.mul_sub]; have : k * q ≤ i * q := by omega
                   rw [Nat.mul_comm q i, Nat.mul_comm q k]; omega⟩

theorem zpow_natMul {x : Rat} (hx : x ≠ 0) (t : Int) (q : Nat) : (x ^ t) ^ q = x ^ ((q : Int) * t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Rat.pow_succ, ih, ← Rat.zpow_add hx]; congr 1; push_cast; grind

/-- In base 2 or 10, `r^q = b^p` for a positive rational `r` forces `q ∣ p`. -/
theorem rat_pow_eq_dvd {b : Nat} (hb : 1 < b) (h2 : b % 2 = 0 ∧ b / 2 % 2 = 1) {r : Rat} (hr : 0 < r)
    {p : Int} {q : Nat} (e : r ^ q = (b : Rat) ^ p) : (q : Int) ∣ p := by
  have hnum := Quantity.rat_num_pos hr
  obtain ⟨a, ha⟩ : ∃ a : Nat, r.num = a := ⟨r.num.toNat, by omega⟩
  have hr' : r * r.den = a := by
    have e0 := Quantity.rat_eq_num_div_den r
    have hd : (r.den : Rat) ≠ 0 := by have := r.den_pos; exact_mod_cast (show r.den ≠ 0 by omega)
    conv => lhs; arg 1; rw [e0]
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd, Rat.mul_one, ha]; rfl
  have ha0 : 0 < a := by omega
  have hc0 := r.den_pos
  have hrq : r ^ q * (r.den : Rat) ^ q = (a : Rat) ^ q := by rw [← rat_mul_pow', hr']
  have dv : (q : Int) ∣ p := by
    rcases Int.le_total 0 p with hp | hp
    · obtain ⟨P, rfl⟩ : ∃ P : Nat, p = P := ⟨p.toNat, by omega⟩
      rw [e, Rat.zpow_natCast] at hrq
      have : a ^ q = b ^ P * r.den ^ q := by
        have : ((a ^ q : Nat) : Rat) = ((b ^ P * r.den ^ q : Nat) : Rat) := by
          simp only [Rat.natCast_mul, Rat.natCast_pow]; exact hrq.symm
        exact_mod_cast this
      exact Int.ofNat_dvd.2 (dvd_of_pow_eq h2 ha0 hc0 this)
    · obtain ⟨P, hP⟩ : ∃ P : Nat, p = -(P : Int) := ⟨(-p).toNat, by omega⟩
      subst hP
      rw [e, Rat.zpow_neg, Rat.zpow_natCast] at hrq
      have hbP : (b : Rat) ^ P ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by exact_mod_cast (show 0 < b by omega)))
      have hrq' : (r.den : Rat) ^ q = (a : Rat) ^ q * (b : Rat) ^ P := by
        rw [← hrq]; grind
      have : r.den ^ q = b ^ P * a ^ q := by
        have : ((r.den ^ q : Nat) : Rat) = ((b ^ P * a ^ q : Nat) : Rat) := by
          simp only [Rat.natCast_mul, Rat.natCast_pow]; rw [hrq']; grind
        exact_mod_cast this
      exact (Int.dvd_neg).2 (Int.ofNat_dvd.2 (dvd_of_pow_eq h2 hc0 ha0 this))
  exact dv

/-- **The logarithm is irrational** in base 2 or 10 (a base with a single factor 2) unless it is an integer: no rational
`p/q` has `r^q = b^p` when no integer `n` has `b^n = r`. -/
theorem log_irrational {b : Nat} (hb : 1 < b) (h2 : b % 2 = 0 ∧ b / 2 % 2 = 1) {r : Rat} (hr : 0 < r)
    (hn : ∀ n : Int, (b : Rat) ^ n ≠ r) (p : Int) (q : Nat) (hq : 0 < q) : r ^ q ≠ (b : Rat) ^ p := by
  intro e
  obtain ⟨t, rfl⟩ := rat_pow_eq_dvd hb h2 hr e
  apply hn t
  apply rat_pow_inj (bpow_pos b hb t) hr hq
  rw [e]; exact zpow_natMul (bpow_ne b hb) t q

/-- **A power with a fractional exponent is irrational** in base 2 or 10: `b^t` for `t` not an integer is no rational. -/
theorem bpow_irrational {b : Nat} (hb : 1 < b) (h2 : b % 2 = 0 ∧ b / 2 % 2 = 1) {t : Rat} (ht : t.den ≠ 1)
    {y : Rat} (hy : 0 < y) : y ^ t.den ≠ (b : Rat) ^ t.num := by
  intro e
  have d := rat_pow_eq_dvd hb h2 hy e
  have d' : t.den ∣ t.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.2 d; simpa using this
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm t.reduced) d'
  exact ht this


/-! ## Scales, levels and gains -/

/-- **A logarithmic scale** of a kind: levels of quantities against a positive reference. A level counts `perBase`
steps for each factor `base` of a power quantity; a field quantity (an amplitude: a pressure, a voltage) has
`exponent` 2, its power being its square. `negated` counts down (pH is minus the logarithm of an activity).

- decibels of power (`dBm`: from `1 mW`): base 10, 10 per base, exponent 1;
- decibels of amplitude (`dB SPL`: from `20 µPa`): base 10, 10 per base, exponent 2;
- octaves (from `440 Hz`): base 2, 1 per base, exponent 1;
- pH (from `1 mol/L`): base 10, 1 per base, exponent 1, negated.

The neper (base `e`) is no scale here: `e` is not rational, so no neper level is exact. -/
structure LogScale (k : Dimension) where
  reference : Quantity k
  refPos : 0 < reference.value
  base : Nat
  baseGt : 1 < base
  perBase : Nat
  exponent : Nat
  stepsPos : 0 < perBase * exponent
  negated : Bool
  symbol : String

/-- **A level**: the level of a zero quantity (`−∞ dB`, silence) or a decimal number of steps. -/
inductive Level where
  | nothing
  | finite (steps : Decimal)
  deriving DecidableEq

/-- A gain (a difference of levels) is a decimal number of steps: levels are points, gains their displacements. -/
abbrev Gain := Decimal

namespace LogScale

variable {k : Dimension}

/-- **A scale**, checked: `none` unless the reference is positive, the base above 1 and steps positive. -/
def make? (reference : Quantity k) (base perBase exponent : Nat) (negated : Bool) (symbol : String) :
    Option (LogScale k) :=
  if h : 0 < reference.value ∧ 1 < base ∧ 0 < perBase * exponent then
    some ⟨reference, h.1, base, h.2.1, perBase, exponent, h.2.2, negated, symbol⟩
  else none

/-- Steps for each factor of the base: `perBase × exponent`, minus that when the scale counts down. -/
def steps (s : LogScale k) : Int := (if s.negated then -1 else 1) * ((s.perBase * s.exponent : Nat) : Int)

theorem steps_ne (s : LogScale k) : s.steps ≠ 0 := by
  have := s.stepsPos; unfold steps; split <;> omega

/-- The ratio of a quantity to the reference. -/
def ratio (s : LogScale k) (x : Quantity k) : Rat := x.value / s.reference.value

/-- **The gain of a positive ratio**, exactly: `nonTerminating` unless the ratio is a power of the base. -/
def gain (s : LogScale k) (r : Rat) : Outcome Gain :=
  if 0 < r then
    match exactLog s.base s.baseGt r with
    | some n => .ok (Decimal.ofInt (s.steps * n))
    | none => .error .nonTerminating
  else .error .outOfDomain

/-- **The level of a quantity**, exactly: `nothing` for zero, `outOfDomain` below zero, `nonTerminating` unless its
ratio to the reference is a power of the base (in base 2 or 10 the level is then irrational: `level_irrational`). -/
def level (s : LogScale k) (x : Quantity k) : Outcome Level :=
  if x.value = 0 then .ok .nothing else (s.gain (s.ratio x)).map .finite

theorem ratio_pos {s : LogScale k} {x : Quantity k} (h : 0 < x.value) : 0 < s.ratio x := by
  unfold ratio; have := s.refPos
  rw [Rat.div_def]; exact Rat.mul_pos h (Rat.inv_pos.2 this)

theorem gain_ok {s : LogScale k} {r : Rat} {g : Gain} (h : s.gain r = .ok g) :
    ∃ n : Int, (s.base : Rat) ^ n = r ∧ g.val = s.steps * n := by
  unfold gain at h; split at h
  · split at h
    · rename_i n hn
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨n, exactLog_some hn, by simp⟩
    · simp at h
  · simp at h

/-- **The level of a quantity is the steps of the power of the base its ratio is.** -/
theorem level_finite {s : LogScale k} {x : Quantity k} {d : Decimal} (h : s.level x = .ok (.finite d)) :
    ∃ n : Int, (s.base : Rat) ^ n = x.value / s.reference.value ∧ d.val = s.steps * n := by
  unfold level at h; split at h
  · simp at h
  · cases e : s.gain (s.ratio x) with
    | error _ => rw [e] at h; simp [Except.map] at h
    | ok g =>
      rw [e] at h; simp only [Except.map, Except.ok.injEq, Level.finite.injEq] at h; subst h
      exact gain_ok e

theorem level_nothing {s : LogScale k} {x : Quantity k} : s.level x = .ok .nothing ↔ x.value = 0 := by
  unfold level; constructor
  · intro h; split at h
    · assumption
    · cases e : s.gain (s.ratio x) <;> rw [e] at h <;> simp [Except.map] at h
  · intro h; simp [h]

/-- **A level that is not exact is irrational** in base 2 or 10: no rational `p/q` is the logarithm of the ratio, so
no decimal number of steps, however long, is the level. -/
theorem level_irrational {s : LogScale k} (h2 : s.base % 2 = 0 ∧ s.base / 2 % 2 = 1) {x : Quantity k}
    (h : s.level x = .error .nonTerminating) (p : Int) (q : Nat) (hq : 0 < q) :
    (s.ratio x) ^ q ≠ (s.base : Rat) ^ p := by
  unfold level at h; split at h
  · simp at h
  · rename_i hx
    unfold gain at h; split at h
    · rename_i hr
      cases e : exactLog s.base s.baseGt (s.ratio x) with
      | some n => rw [e] at h; simp [Except.map] at h
      | none => exact log_irrational s.baseGt h2 hr (exactLog_none e) p q hq
    · simp [Except.map] at h

/-- **Scaling a quantity adds the gain of the factor**: `level (x·c) = level x + gain c` (logarithms turn products into
sums). -/
theorem level_timesDecimal {s : LogScale k} {x : Quantity k} {c : Decimal} {d g : Decimal} (hx : 0 < x.value)
    (hl : s.level x = .ok (.finite d)) (hg : s.gain c.val = .ok g) :
    s.level (x.timesDecimal c) = .ok (.finite (d + g)) := by
  obtain ⟨m, hm, hd⟩ := level_finite hl
  obtain ⟨n, hn, hgv⟩ := gain_ok hg
  have hc : 0 < c.val := by
    unfold gain at hg; split at hg
    · assumption
    · simp at hg
  have hpos : 0 < (x.timesDecimal c).value := by rw [Quantity.value_timesDecimal]; exact Rat.mul_pos hx hc
  have hne : (x.timesDecimal c).value ≠ 0 := Rat.ne_of_gt hpos
  have hr : s.ratio (x.timesDecimal c) = (s.base : Rat) ^ (m + n) := by
    unfold ratio; rw [Quantity.value_timesDecimal, Rat.zpow_add (bpow_ne _ s.baseGt), hm, hn]
    have := Rat.ne_of_gt s.refPos; grind
  unfold level gain
  simp only [hne, ↓reduceIte, hr, bpow_pos _ s.baseGt, exactLog_pow, Except.map, Except.ok.injEq, Level.finite.injEq]
  apply Decimal.ext; simp [hd, hgv]; grind

/-! ## From levels back to quantities -/

/-- **The work budget of a level**, in bits of the power compared: `2^20`. A level to `d` decimals compares
a `10^d`-th power, whose size grows tenfold with each decimal; past the budget the level is refused (`outOfRange`)
rather than computed for seconds or hours. A level made a quantity raises the base to it: past the budget
that is refused too (`Level.finite 1e12` on a dB scale panicked). -/
def maxPowerBits : Nat := 2 ^ 20

/-- A power of the base as a decimal, with no bound on its size: see `basePow`. -/
def basePowWithin (s : LogScale k) (n : Int) : Outcome Decimal :=
  if 0 ≤ n then .ok (Decimal.ofInt ((s.base : Int) ^ n.toNat))
  else (1 : Decimal).div (Decimal.ofInt ((s.base : Int) ^ (-n).toNat))

theorem basePowWithin_ok {s : LogScale k} {n : Int} {c : Decimal} (h : s.basePowWithin n = .ok c) :
    c.val = (s.base : Rat) ^ n := by
  unfold basePowWithin at h; split at h
  · rename_i hn
    simp only [Except.ok.injEq] at h; subst h
    obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
    simp [Rat.zpow_natCast]; norm_cast
  · rename_i hn
    obtain ⟨hq, hb⟩ := Decimal.div_ok h
    obtain ⟨m, hm⟩ : ∃ m : Nat, n = -(m : Int) := ⟨(-n).toNat, by omega⟩
    subst hm
    rw [Rat.zpow_neg, Rat.zpow_natCast]
    simp only [Decimal.val_ofInt] at hq hb ⊢
    simp only [show (-(-(m : Int))).toNat = m by omega] at hq hb
    have : (((s.base : Int) ^ m : Int) : Rat) = (s.base : Rat) ^ m := by push_cast; rfl
    rw [this] at hq hb
    have h1 : (1 : Decimal).val = 1 := rfl
    rw [h1] at hq; grind

/-- A power of the base as a decimal: exact for a base of 2s and 5s, `nonTerminating` otherwise for a negative power;
`outOfRange` when it would pass the work budget (`maxPowerBits`) in bits. -/
def basePow (s : LogScale k) (n : Int) : Outcome Decimal :=
  if (s.base.log2 + 1) * n.natAbs > maxPowerBits then .error .outOfRange else s.basePowWithin n

theorem basePow_ok {s : LogScale k} {n : Int} {c : Decimal} (h : s.basePow n = .ok c) :
    c.val = (s.base : Rat) ^ n := by
  unfold basePow at h; split at h
  · cases h
  · exact basePowWithin_ok h

/-- **The quantity at a level**, exactly: `nonTerminating` when the steps are not a whole number of factors of the base
(in base 2 or 10 that quantity is irrational: `bpow_irrational`), or a negative power of a base with factors other
than 2 and 5. -/
def toQuantity (s : LogScale k) : Level → Outcome (Quantity k)
  | .nothing => .ok (s.reference.timesInt 0)
  | .finite d =>
    let t := d.val / s.steps
    if t.den = 1 then (s.basePow t.num).map s.reference.timesDecimal else .error .nonTerminating

theorem toQuantity_value {s : LogScale k} {d : Decimal} {y : Quantity k} (h : s.toQuantity (.finite d) = .ok y) :
    ∃ n : Int, y.value = s.reference.value * (s.base : Rat) ^ n ∧ d.val = s.steps * n := by
  unfold toQuantity at h; dsimp only at h; split at h
  · rename_i hd
    cases e : s.basePow (d.val / s.steps).num with
    | error _ => rw [e] at h; simp [Except.map] at h
    | ok c =>
      rw [e] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      refine ⟨(d.val / s.steps).num, by rw [Quantity.value_timesDecimal, basePow_ok e], ?_⟩
      have := Quantity.rat_num_of_den_one hd
      have hs : (s.steps : Rat) ≠ 0 := by exact_mod_cast s.steps_ne
      rw [this]; grind
  · simp at h

/-- **A level read back is the quantity**: the quantity at the level of `x` is `x`. -/
theorem toQuantity_level {s : LogScale k} {x y : Quantity k} {d : Decimal} (hl : s.level x = .ok (.finite d))
    (hq : s.toQuantity (.finite d) = .ok y) : y.value = x.value := by
  obtain ⟨m, hm, hd⟩ := level_finite hl
  obtain ⟨n, hy, hd'⟩ := toQuantity_value hq
  have : m = n := by
    have := s.steps_ne
    have e : (s.steps : Rat) * m = s.steps * n := by rw [← hd, hd']
    have hs : (s.steps : Rat) ≠ 0 := by exact_mod_cast this
    have : (m : Rat) = n := by grind
    exact_mod_cast this
  subst this
  rw [hy, hm]; have := Rat.ne_of_gt s.refPos; grind

/-! ## Rounded levels, certified -/

/-- **The ratio a level counts**: the ratio to the reference, inverted on a scale counting down, so a level is
`|steps|` times its logarithm whatever the scale's direction, and rounding down is toward −∞ on the scale itself
(pH 6.699 rounds down to 6.69, not up to 6.70). -/
def oriented (s : LogScale k) (x : Quantity k) : Rat := if s.negated then (s.ratio x)⁻¹ else s.ratio x

theorem oriented_pos {s : LogScale k} {x : Quantity k} (hx : 0 < x.value) : 0 < s.oriented x := by
  unfold oriented; have := ratio_pos (s := s) hx; split
  · exact Rat.inv_pos.2 this
  · exact this

/-- The bits of `r^p`, bounded above (numerator and denominator). -/
def powerBits (r : Rat) (p : Nat) : Nat :=
  let bits (n : Nat) : Nat := if n ≤ 1 then 0 else n.log2 + 1
  (bits r.num.natAbs + bits r.den) * p

/-- **The floor logarithm of a power**, `⌊log_b (o^p)⌋`, from the mantissa: `o = b^k · s` with `k = ⌊log_b o⌋`,
so `⌊log_b (o^p)⌋ = k·p + ⌊log_b (s^p)⌋` and only `s^p` is computed (`s` in `[1, b)`: `1` for a power of the
base, so `1 MW` is `90 dBm` at any precision); `outOfRange` when `s^p` passes the work budget (`maxPowerBits`). -/
def floorLogPow (b : Nat) (hb : 1 < b) (o : Rat) (p : Nat) : Outcome Int :=
  let k := floorLog b hb o
  let s := o / (b : Rat) ^ k
  if powerBits s p > maxPowerBits then .error .outOfRange
  else .ok (k * p + floorLog b hb (s ^ p))

theorem floorLogPow_spec {b : Nat} {hb : 1 < b} {o : Rat} {p : Nat} {N : Int} (ho : 0 < o)
    (h : floorLogPow b hb o p = .ok N) : (b : Rat) ^ N ≤ o ^ p ∧ o ^ p < (b : Rat) ^ (N + 1) := by
  unfold floorLogPow at h
  dsimp only at h
  split at h
  · cases h
  simp only [Except.ok.injEq] at h; subst h
  generalize hk : floorLog b hb o = k
  have hbk := bpow_pos b hb k
  have hbne := bpow_ne b hb
  have hs : 0 < o / (b : Rat) ^ k := by rw [Rat.div_def]; exact Rat.mul_pos ho (Rat.inv_pos.2 hbk)
  have hsp := Rat.pow_pos (n := p) hs
  obtain ⟨f1, f2⟩ := floorLog_spec b hb hsp
  generalize floorLog b hb ((o / (b : Rat) ^ k) ^ p) = M at f1 f2
  have ho' : o = (b : Rat) ^ k * (o / (b : Rat) ^ k) := by
    have := Rat.ne_of_gt hbk; rw [Rat.div_def]; grind
  have hop : o ^ p = (b : Rat) ^ (k * p) * (o / (b : Rat) ^ k) ^ p := by
    conv => lhs; rw [ho']
    rw [rat_mul_pow', zpow_natMul hbne, Int.mul_comm]
  have hc := bpow_pos b hb (k * p)
  rw [hop, Rat.zpow_add hbne, show k * p + M + 1 = k * p + (M + 1) by omega, Rat.zpow_add hbne]
  exact ⟨Rat.mul_le_mul_of_nonneg_left f1 (Rat.le_of_lt hc), Rat.mul_lt_mul_of_pos_left f2 hc⟩

/-- **The level of a quantity, rounded down** (toward −∞ on the scale) to `decimals` decimals of a step: `N`, the
floor logarithm of `oriented^(|steps|·10^decimals)` (`floorLogPow`), from exact integer comparisons
(`levelFloor_certified`), no floating point; `outOfRange` past the work budget. -/
def levelFloor (s : LogScale k) (x : Quantity k) (decimals : Nat) : Outcome Level :=
  if decimals > Quantity.maxScale then .error .outOfRange
  else if x.value < 0 then .error .outOfDomain
  else if x.value = 0 then .ok .nothing
  else (floorLogPow s.base s.baseGt (s.oriented x) (s.steps.natAbs * 10 ^ decimals)).map fun N =>
    .finite (Decimal.make N (-(decimals : Int)))

theorem decimal_val_shift (N : Int) (decimals : Nat) :
    (Decimal.make N (-(decimals : Int))).val = N / (10 : Rat) ^ decimals := by
  rw [Decimal.val_make, Rat.zpow_neg, Rat.zpow_natCast, Rat.div_def]

/-- The rounded level `d` has a certificate: the level is in `[N, N+1)` steps of `10^-decimals`, which is
`b^N ≤ oriented^(|steps|·10^decimals) < b^(N+1)`, and `d` is `N` of them. -/
theorem levelFloor_certified {s : LogScale k} {x : Quantity k} {decimals : Nat} {d : Decimal}
    (h : s.levelFloor x decimals = .ok (.finite d)) :
    ∃ N : Int, d.val = N / (10 : Rat) ^ decimals ∧
      (s.base : Rat) ^ N ≤ s.oriented x ^ (s.steps.natAbs * 10 ^ decimals) ∧
      s.oriented x ^ (s.steps.natAbs * 10 ^ decimals) < (s.base : Rat) ^ (N + 1) := by
  unfold levelFloor at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  have hx : 0 < x.value := by grind
  cases e : floorLogPow s.base s.baseGt (s.oriented x) (s.steps.natAbs * 10 ^ decimals) with
  | error _ => rw [e] at h; cases h
  | ok N =>
    rw [e] at h; simp only [Except.map, Except.ok.injEq, Level.finite.injEq] at h; subst h
    exact ⟨N, decimal_val_shift N decimals, floorLogPow_spec (oriented_pos hx) e⟩

/-- **The level of a quantity, rounded to the nearest** `10^-decimals` of a step (half up on the scale): `N` from the
floor logarithm of `oriented^(2·|steps|·10^decimals)` (`floorLogPow`), certified by exact comparisons
(`levelNearest_certified`); `outOfRange` past the work budget. -/
def levelNearest (s : LogScale k) (x : Quantity k) (decimals : Nat) : Outcome Level :=
  if decimals > Quantity.maxScale then .error .outOfRange
  else if x.value < 0 then .error .outOfDomain
  else if x.value = 0 then .ok .nothing
  else (floorLogPow s.base s.baseGt (s.oriented x) (2 * (s.steps.natAbs * 10 ^ decimals))).map fun N2 =>
    .finite (Decimal.make ((N2 + 1) / 2) (-(decimals : Int)))

theorem nearest_bounds {b : Nat} (hb : 1 < b) {y : Rat} {N2 : Int} (f1 : (b : Rat) ^ N2 ≤ y)
    (f2 : y < (b : Rat) ^ (N2 + 1)) :
    (b : Rat) ^ (2 * ((N2 + 1) / 2) - 1) ≤ y ∧ y < (b : Rat) ^ (2 * ((N2 + 1) / 2) + 1) :=
  ⟨Rat.le_trans (bpow_le _ hb (by omega)) f1,
    by have := bpow_le _ hb (show N2 + 1 ≤ 2 * ((N2 + 1) / 2) + 1 by omega); grind⟩

/-- The nearest level `d` is `N` steps of `10^-decimals` with the level within half a step of `N`:
`b^(2N-1) ≤ oriented^(2·|steps|·10^decimals) < b^(2N+1)`. -/
theorem levelNearest_certified {s : LogScale k} {x : Quantity k} {decimals : Nat} {d : Decimal}
    (h : s.levelNearest x decimals = .ok (.finite d)) :
    ∃ N : Int, d.val = N / (10 : Rat) ^ decimals ∧
      (s.base : Rat) ^ (2 * N - 1) ≤ s.oriented x ^ (2 * (s.steps.natAbs * 10 ^ decimals)) ∧
      s.oriented x ^ (2 * (s.steps.natAbs * 10 ^ decimals)) < (s.base : Rat) ^ (2 * N + 1) := by
  unfold levelNearest at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  have hx : 0 < x.value := by grind
  cases e : floorLogPow s.base s.baseGt (s.oriented x) (2 * (s.steps.natAbs * 10 ^ decimals)) with
  | error _ => rw [e] at h; cases h
  | ok N2 =>
    rw [e] at h; simp only [Except.map, Except.ok.injEq, Level.finite.injEq] at h; subst h
    obtain ⟨f1, f2⟩ := floorLogPow_spec (oriented_pos hx) e
    exact ⟨_, decimal_val_shift _ decimals, nearest_bounds s.baseGt f1 f2⟩

/-- **The power ratio of incoherent sources**: each source's ratio raised to the scale's exponent (its power: a
pressure squared on dB SPL), summed exactly. -/
def powerSum (s : LogScale k) (xs : List (Quantity k)) : Rat := (xs.map fun x => s.ratio x ^ s.exponent).sum

/-- The power sum oriented as the scale counts (inverted when it counts down). -/
def orientedPower (s : LogScale k) (xs : List (Quantity k)) : Rat :=
  if s.negated then (s.powerSum xs)⁻¹ else s.powerSum xs

/-- **The total level of incoherent sources**: their powers (`powerSum`: amplitudes squared on an amplitude scale)
summed exactly, the level rounded once to the nearest `10^-decimals` (`sumPowers_certified`): two equal sources are
`+3.01 dB` on dBm and on dB SPL alike. Negative quantities are `outOfDomain`, no source or silent ones `nothing`. -/
def sumPowers (s : LogScale k) (xs : List (Quantity k)) (decimals : Nat) : Outcome Level :=
  -- the decimals and the powers summed within the work budget, before any power is computed
  if decimals > Quantity.maxScale || xs.any (fun x => powerBits (s.ratio x) s.exponent > maxPowerBits) then
    .error .outOfRange
  else if xs.any (·.value < 0) then .error .outOfDomain
  else if s.powerSum xs < 0 then .error .outOfDomain
  else if s.powerSum xs = 0 then .ok .nothing
  else (floorLogPow s.base s.baseGt (s.orientedPower xs) (2 * (s.perBase * 10 ^ decimals))).map fun N2 =>
    .finite (Decimal.make ((N2 + 1) / 2) (-(decimals : Int)))

/-- The total level `d` is `N` steps of `10^-decimals` with `perBase · log_b` of the power sum within half a step of
`N`: `b^(2N-1) ≤ P^(2·perBase·10^decimals) < b^(2N+1)`, `P` the oriented power sum. -/
theorem sumPowers_certified {s : LogScale k} {xs : List (Quantity k)} {decimals : Nat} {d : Decimal}
    (h : s.sumPowers xs decimals = .ok (.finite d)) :
    ∃ N : Int, d.val = N / (10 : Rat) ^ decimals ∧
      (s.base : Rat) ^ (2 * N - 1) ≤ s.orientedPower xs ^ (2 * (s.perBase * 10 ^ decimals)) ∧
      s.orientedPower xs ^ (2 * (s.perBase * 10 ^ decimals)) < (s.base : Rat) ^ (2 * N + 1) := by
  unfold sumPowers at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i _ h1 h2
  have hP : 0 < s.powerSum xs := by grind
  have ho : 0 < s.orientedPower xs := by
    unfold orientedPower; split
    · exact Rat.inv_pos.2 hP
    · exact hP
  cases e : floorLogPow s.base s.baseGt (s.orientedPower xs) (2 * (s.perBase * 10 ^ decimals)) with
  | error _ => rw [e] at h; cases h
  | ok N2 =>
    rw [e] at h; simp only [Except.map, Except.ok.injEq, Level.finite.injEq] at h; subst h
    obtain ⟨f1, f2⟩ := floorLogPow_spec ho e
    exact ⟨_, decimal_val_shift _ decimals, nearest_bounds s.baseGt f1 f2⟩

end LogScale

/-- The level plus a gain: a level moved (`nothing` stays). -/
def Level.add : Level → Gain → Level
  | .nothing, _ => .nothing
  | .finite d, g => .finite (d + g)

/-- The gain from one level to another: `outOfDomain` when either is `nothing` (an infinite gain). -/
def Level.gainTo (a b : Level) : Outcome Gain :=
  match a, b with
  | .finite x, .finite y => .ok (y - x)
  | _, _ => .error .outOfDomain

theorem Level.add_gainTo (x : Decimal) (g : Gain) : (Level.finite x).gainTo ((Level.finite x).add g) = .ok g := by
  simp only [gainTo, add, Except.ok.injEq]; apply Decimal.ext; simp; grind

theorem Level.gainTo_add {x y : Decimal} {g : Gain} (h : (Level.finite x).gainTo (.finite y) = .ok g) :
    (Level.finite x).add g = .finite y := by
  simp only [gainTo, Except.ok.injEq] at h; subst h
  simp only [add, Level.finite.injEq]; apply Decimal.ext; simp; grind

theorem Level.add_add (l : Level) (g h : Gain) : (l.add g).add h = l.add (g + h) := by
  cases l with
  | nothing => rfl
  | finite d => simp only [add, Level.finite.injEq]; apply Decimal.ext; simp; grind

/-! ## Levels on their scale -/

/-- **A level on its scale**: a level that keeps its reference. Levels of one kind combine as points: a gain added, the
gain between two; levels of different references are re-referenced exactly, never confused. A level plus a level,
or a gain minus a level, has no operation: levels are points, gains their displacements. Levels of different kinds
(power, voltage) do not meet: their scales are of different kinds. -/
structure ScaledLevel (k : Dimension) where
  scale : LogScale k
  level : Level

namespace ScaledLevel

variable {k : Dimension}

/-- Whether two scales count the same steps: the same base, steps per base, exponent and direction. -/
def sameSteps (a b : LogScale k) : Bool :=
  a.base == b.base && a.perBase == b.perBase && a.exponent == b.exponent && a.negated == b.negated

/-- **A level re-referenced** on another scale, exactly. Counting the same steps, it moves by the steps between the
references (`nonTerminating` unless their ratio is a power of the base): `33 dBm` is `3 dBW`. Counting other steps,
it goes through its quantity (`nonTerminating` unless that is exact on the other scale). -/
def rebase (l : ScaledLevel k) (s : LogScale k) : Outcome (ScaledLevel k) :=
  if sameSteps l.scale s then
    match l.level with
    | .nothing => .ok ⟨s, .nothing⟩
    | .finite _ => (s.gain (l.scale.reference.value / s.reference.value)).map fun g => ⟨s, l.level.add g⟩
  else do
    let x ← l.scale.toQuantity l.level
    let m ← s.level x
    pure ⟨s, m⟩

/-- **The gain from a level to another**, in the steps of the first's scale: the second re-referenced on it, then the
difference (`outOfDomain` from or to `nothing`, an infinite gain). -/
def gainTo (a b : ScaledLevel k) : Outcome Gain := do
  let b' ← b.rebase a.scale
  a.level.gainTo b'.level

/-- **A level moved by a gain**, in its scale's steps. -/
def add (l : ScaledLevel k) (g : Gain) : ScaledLevel k := ⟨l.scale, l.level.add g⟩

/-- **The quantity at a level** on its scale. -/
def toQuantity (l : ScaledLevel k) : Outcome (Quantity k) := l.scale.toQuantity l.level

end ScaledLevel

/-! ## Nepers: rounded, certified

A neper is a natural logarithm: `1 Np = 20 lg e dB`, so a conversion between nepers and decibels multiplies or
divides by `ln 10`, which is irrational. Rounded, it is exact: `ln 10` is bracketed by rationals, narrowed until both
ends round alike; the value is never a rounding boundary (an irrational times a nonzero rational), so the narrowing
ends. -/

/-- `ln z` between two rationals, from `n` terms of `ln z = 2 Σ y^(2k+1)/(2k+1)`, `y = (z-1)/(z+1)` in `(0, 1)`: the
partial sum below, and above it the sum plus a bound of the rest, `2 y^(2n+1) / ((2n+1)(1 - y²))`. -/
def lnSeries (y : Rat) (n : Nat) : Rat × Rat :=
  let s := (List.range n).foldl (fun acc k => acc + 2 * y ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) 0
  (s, s + 2 * y ^ (2 * n + 1) / (((2 * n + 1 : Nat) : Rat) * (1 - y * y)))

/-- `ln 10` between two rationals: `3 ln 2 + ln (5/4)`, with `y = 1/3` and `y = 1/9`. -/
def ln10Within (n : Nat) : Rat × Rat :=
  let (a, b) := lnSeries (1 / 3) n
  let (c, d) := lnSeries (1 / 9) n
  (3 * a + c, 3 * b + d)

/-- **`c × ln 10`, or `c / ln 10`, rounded** to `decimals` by `mode`, certified: `outOfRange` if the narrowing does not
settle within its budget (it settles for every rational `c`; the budget only bounds the work). -/
def roundLn10 (c : Rat) (divide : Bool) (decimals : Nat) (mode : RoundingMode) : Outcome Decimal :=
  if c = 0 then .ok (Decimal.make 0 0) else
  let scale : Rat := (10 : Rat) ^ decimals
  let at' (l : Rat) : Int := roundRat ((if divide then c / l else c * l) * scale) mode
  let rec go (n : Nat) (fuel : Nat) : Outcome Decimal :=
    let (lo, hi) := ln10Within n
    if at' lo == at' hi then .ok (Decimal.make (at' lo) (-(decimals : Int)))
    else match fuel with
      | 0 => .error .outOfRange
      | f + 1 => go (2 * n) f
  go 8 12

end Quantity
