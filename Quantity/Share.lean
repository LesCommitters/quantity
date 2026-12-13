module

public import Quantity.Quantity

@[expose] public section
/-!
# Rounding to a quantum, division with remainder, decomposition, allocation, partition, proration, totals

All in the common unit of the quantities involved, so every result is exact before its one explicit rounding.
Proved, on values:

- **Rounding to a quantum** gives a whole number of quanta, within one quantum of the value (half a quantum for the
  `half` modes), and leaves a whole number of quanta alone (`round_multiple`, `round_within`, `round_nearest`,
  `round_exact`).
- **Division with remainder** by a convention, floored by default: `x = q·y + r` with `r/y` in `(-1, 1)`
  (`divideAndRemainder_spec`).
- **Decomposition** (`1.75 h` in `h`, `min`) gives parts summing to the whole (`decompose_sum`).
- **Allocation** by ratios (largest remainder) gives whole numbers of quanta summing exactly to the whole
  (`allocate_sum`), each within one quantum of its exact share (`largestRemainder_within`).
- **Partition** into bands sums to the whole (`bands_sum`).
- **Totals** of lists are the sums of the values (`sumIn_value`, `sumAll_value`).
-/

namespace Quantity

namespace Quantity

variable {k a b : Dimension} {κ κ₁ κ₂ : Option String}

/-! ## A unit for a list of quantities of a dimension -/

theorem isDecimal_div_trans {p f g : Rat} (h1 : IsDecimal (p / f)) (h2 : IsDecimal (f / g)) (hf : f ≠ 0) :
    IsDecimal (p / g) := by
  have : p / g = p / f * (f / g) := by grind
  rw [this]; exact h1.mul h2

theorem isDecimal_one : IsDecimal 1 := ⟨1, 0, by rw [Rat.pow_zero]; grind⟩

theorem isDecimal_div_self (u : QUnit k) : IsDecimal (u.1.factor / u.1.factor) := by
  rw [rat_div_self (Rat.ne_of_gt u.1.pos)]; exact isDecimal_one

theorem ite_prop {P : Rat → Prop} {c : Prop} [Decidable c] {a b : Rat} (ha : P a) (hb : P b) :
    P (if c then a else b) := if hc : c then by rw [if_pos hc]; exact ha else by rw [if_neg hc]; exact hb

/-- A unit every listed quantity has a decimal amount in: the first's unit, widened by `common` as needed. -/
def commonAllUnit (u : QUnit k) : List (Quantity k κ) → QUnit k
  | [] => u
  | q :: qs => commonAllUnit (common u q.qunit).1 qs

theorem commonAllUnit_spec : ∀ (u : QUnit k) (qs : List (Quantity k κ)),
    IsDecimal (u.1.factor / (commonAllUnit u qs).1.factor) ∧
    ∀ q ∈ qs, IsDecimal (q.unit.factor / (commonAllUnit u qs).1.factor)
  | u, [] => ⟨isDecimal_div_self u, fun _ h => nomatch h⟩
  | u, q :: qs => by
    have c := (common u q.qunit).2
    have r := commonAllUnit_spec (common u q.qunit).1 qs
    simp only [commonAllUnit]
    refine ⟨isDecimal_div_trans c.1 r.1 (Rat.ne_of_gt (common u q.qunit).1.1.pos), fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with h | h
    · subst h; exact isDecimal_div_trans c.2 r.1 (Rat.ne_of_gt (common u p.qunit).1.1.pos)
    · exact r.2 p h

/-- The unit of `commonAllUnit`, with its property. -/
def commonAll (u : QUnit k) (qs : List (Quantity k κ)) :
    {c : QUnit k // IsDecimal (u.1.factor / c.1.factor) ∧ ∀ q ∈ qs, IsDecimal (q.unit.factor / c.1.factor)} :=
  ⟨commonAllUnit u qs, commonAllUnit_spec u qs⟩

theorem value_in {q : Quantity k κ} {c : QUnit k} (h : IsDecimal (q.unit.factor / c.1.factor)) :
    IsDecimal (q.value / c.1.factor) := isDecimal_in q c h

theorem int_mul_in {v f : Rat} (n : Int) (h : IsDecimal (v / f)) : IsDecimal ((n * v) / f) := by
  have : (n * v) / f = n * (v / f) := by grind
  rw [this]; exact (IsDecimal.int n).mul h

/-! ## Rounding to a quantum -/

/-- **Rounds to a whole number of quanta** by a mode, in the common unit: `outOfDomain` unless the quantum is
positive. -/
def round (x quantum : Quantity k κ) (mode : RoundingMode) : Outcome (Quantity k κ) :=
  if quantum.value ≤ 0 then .error .outOfDomain else
  if mode = .unnecessary ∧ (x.value / quantum.value).den ≠ 1 then .error .inexact else
  let c := common x.qunit quantum.qunit
  .ok ((ofValue c.1 (roundRat (x.value / quantum.value) mode * quantum.value)
    (int_mul_in _ (common_in x quantum).2)))

/-- **An exact value rounded to a whole number of quanta** by a mode, in the quantum's unit: `outOfDomain` unless the
quantum is positive, `inexact` for a rounding `unnecessary` that would change it. -/
def roundValue (v : Rat) (quantum : Quantity k κ) (mode : RoundingMode) : Outcome (Quantity k κ) :=
  if quantum.value ≤ 0 then .error .outOfDomain else
  if mode = .unnecessary ∧ (v / quantum.value).den ≠ 1 then .error .inexact else
  .ok (quantum.timesDecimal (Decimal.ofInt (roundRat (v / quantum.value) mode)))

/-- **A conversion rounded to a quantum** (quantity-spec D84): the multiple of the quantum the mode chooses. -/
def convertRoundedTo (x quantum : Quantity k κ) (mode : RoundingMode) : Outcome (Quantity k κ) :=
  roundValue x.value quantum mode

/-- **A quotient rounded to a quantum** of its dimension: `outOfDomain` unless the quantum is positive, then
`divisionByZero` for a zero divisor. -/
def divideRoundedTo (x : Quantity a κ₁) (y : Quantity b κ₂) (quantum : Quantity (a.div b)) (mode : RoundingMode) :
    Outcome (Quantity (a.div b)) :=
  if quantum.value ≤ 0 then .error .outOfDomain else
  if y.value = 0 then .error .divisionByZero else roundValue (x.value / y.value) quantum mode

/-- **A ratio rounded to a quantum**, a positive number: `outOfDomain` unless it is positive, then `divisionByZero`. -/
def ratioRoundedTo (x y : Quantity k κ) (quantum : Decimal) (mode : RoundingMode) : Outcome Decimal :=
  if quantum.val ≤ 0 then .error .outOfDomain else
  if y.value = 0 then .error .divisionByZero else
  let t := x.value / y.value / quantum.val
  if mode = .unnecessary ∧ t.den ≠ 1 then .error .inexact else .ok (quantum * Decimal.ofInt (roundRat t mode))

def floor (x quantum : Quantity k κ) : Outcome (Quantity k κ) := round x quantum .floor
def ceil (x quantum : Quantity k κ) : Outcome (Quantity k κ) := round x quantum .ceil
def truncate (x quantum : Quantity k κ) : Outcome (Quantity k κ) := round x quantum .toZero

theorem round_outOfDomain {x quantum : Quantity k κ} {mode} :
    round x quantum mode = .error .outOfDomain ↔ quantum.value ≤ 0 := by
  unfold round; split
  · simp_all
  · split <;> simp_all

theorem round_eq {x quantum r : Quantity k κ} {mode} (h : round x quantum mode = .ok r) :
    0 < quantum.value ∧ r.value = roundRat (x.value / quantum.value) mode * quantum.value := by
  unfold round at h; split at h
  · simp at h
  · rename_i hq; split at h
    · simp at h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Rat.not_le.1 hq, value_ofValue ..⟩

/-- **A whole number of quanta.** -/
theorem round_multiple {x quantum r : Quantity k κ} {mode} (h : round x quantum mode = .ok r) :
    ∃ n : Int, r.value = n * quantum.value := ⟨_, (round_eq h).2⟩

/-- **Within one quantum** of the value. -/
theorem round_within {x quantum r : Quantity k κ} {mode} (h : round x quantum mode = .ok r) :
    r.value - quantum.value < x.value ∧ x.value < r.value + quantum.value := by
  obtain ⟨hq, hr⟩ := round_eq h
  have ⟨h1, h2⟩ := roundRat_within (x.value / quantum.value) mode
  rw [hr]
  generalize roundRat (x.value / quantum.value) mode = n at h1 h2
  have e : x.value = x.value / quantum.value * quantum.value := by have := Rat.ne_of_gt hq; grind
  have a1 := Rat.mul_lt_mul_of_pos_right h1 hq
  have a2 := Rat.mul_lt_mul_of_pos_right h2 hq
  constructor <;> grind

/-- **Within half a quantum** for the `half` modes. -/
theorem round_nearest {x quantum r : Quantity k κ} {mode} (h : round x quantum mode = .ok r)
    (hm : mode.nearest = true) :
    r.value - quantum.value / 2 ≤ x.value ∧ x.value ≤ r.value + quantum.value / 2 := by
  obtain ⟨hq, hr⟩ := round_eq h
  have ⟨h1, h2⟩ := roundRat_nearest (x.value / quantum.value) mode hm
  rw [hr]
  generalize roundRat (x.value / quantum.value) mode = n at h1 h2
  have e : x.value = x.value / quantum.value * quantum.value := by have := Rat.ne_of_gt hq; grind
  have a1 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hq)
  have a2 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hq)
  constructor <;> grind

/-- **A whole number of quanta is left alone** by every mode. -/
theorem round_exact {x quantum r : Quantity k κ} {mode} (h : round x quantum mode = .ok r) (n : Int)
    (hx : x.value = n * quantum.value) : r.value = x.value := by
  obtain ⟨hq, hr⟩ := round_eq h
  have : x.value / quantum.value = n := by rw [hx]; have := Rat.ne_of_gt hq; grind
  rw [hr, this, roundRat_int, hx]

/-! ## Division with remainder -/

/-- The sign of a remainder, which mathematics leaves to a choice (Boute, 1992): `floored` takes the sign of the
divisor (Knuth, *TAOCP* 1.2.4: `x mod y = x - y⌊x/y⌋`, the default), `euclidean` is never negative, `truncated` takes
the sign of the dividend. -/
inductive Convention where
  | floored | euclidean | truncated
  deriving DecidableEq, Repr, Inhabited

/-- The quotient of a division by a convention: `⌊t⌋` floored, toward zero truncated, `⌊t⌋` or `⌈t⌉` by the divisor's
sign Euclidean. -/
def Convention.quotient (c : Convention) (t y : Rat) : Int :=
  match c with
  | .floored => roundRat t .floor
  | .truncated => roundRat t .toZero
  | .euclidean => if 0 < y then roundRat t .floor else roundRat t .ceil

theorem Convention.quotient_within (c : Convention) (t y : Rat) :
    -1 < t - c.quotient t y ∧ t - c.quotient t y < 1 := by
  have ⟨a1, a2⟩ := roundRat_within t .floor
  have ⟨b1, b2⟩ := roundRat_within t .toZero
  have ⟨c1, c2⟩ := roundRat_within t .ceil
  cases c <;> simp only [Convention.quotient] <;> (try split) <;> constructor <;> grind

/-- **Quotient and remainder** by a convention (floored by default), in the common unit: `x = q·y + r`. -/
def divideAndRemainder (x y : Quantity k κ) (convention : Convention := .floored) : Outcome (Int × Quantity k κ) :=
  if y.value = 0 then .error .divisionByZero else
  let c := common x.qunit y.qunit
  let q := convention.quotient (x.value / y.value) y.value
  .ok (q, (ofValue c.1 (x.value - q * y.value) (by
    rw [Rat.sub_eq_add_neg]
    exact isDecimal_add_in (common_in x y).1 (isDecimal_neg_in (int_mul_in q (common_in x y).2)))))

/-- The remainder of a division by a convention (floored by default). -/
def remainder (x y : Quantity k κ) (convention : Convention := .floored) : Outcome (Quantity k κ) :=
  (divideAndRemainder x y convention).map (·.2)

theorem divideAndRemainder_spec {x y r : Quantity k κ} {q : Int} {cv : Convention}
    (h : divideAndRemainder x y cv = .ok (q, r)) :
    x.value = q * y.value + r.value ∧ -1 < x.value / y.value - q ∧ x.value / y.value - q < 1 := by
  unfold divideAndRemainder at h; split at h
  · simp at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hq, hr⟩ := h; subst hq hr
    have ⟨h1, h2⟩ := cv.quotient_within (x.value / y.value) y.value
    refine ⟨by rw [value_ofValue]; grind, h1, h2⟩

/-! ## Decomposition into decreasing units -/

/-- **Decomposes** into whole numbers of each unit but the last, the rest exactly in the last (`1.75 h` is `1 h 45
min`): `outOfDomain` unless the units decrease, `nonTerminating` when the rest has no decimal amount in the last. -/
def decompose (x : Quantity k κ) : List (QUnit k) → Outcome (List (Quantity k κ))
  | [] => .error .outOfDomain
  | [u] => (x.convert u).map ([·])
  | u :: v :: us =>
    if v.1.factor < u.1.factor then
      let n := roundRat (x.value / u.1.factor) .toZero
      let c := common x.qunit u
      let part : Quantity k κ := (make (Decimal.ofInt n) u).adopt
      let rest : Quantity k κ := ofValue c.1 (x.value - n * u.1.factor) (by
        rw [Rat.sub_eq_add_neg]
        have hc := common_in x (make 1 u)
        rw [qunit_make] at hc
        refine isDecimal_add_in hc.1 (isDecimal_neg_in ?_)
        have := int_mul_in n hc.2
        simp only [value_make] at this
        have e : ((1 : Decimal).val) = 1 := rfl
        rw [e, Rat.one_mul] at this; exact this)
      (decompose rest (v :: us)).map (part :: ·)
    else .error .outOfDomain

/-- **The parts sum to the whole.** -/
theorem decompose_sum : ∀ (x : Quantity k κ) (us : List (QUnit k)) (ps : List (Quantity k κ)),
    decompose x us = .ok ps → (ps.map value).sum = x.value
  | x, [], ps, h => by simp [decompose] at h
  | x, [u], ps, h => by
    simp only [decompose] at h
    cases e : x.convert u with
    | error _ => rw [e] at h; simp [Except.map] at h
    | ok r =>
      rw [e] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      simp [(convert_value e).1, Rat.add_zero]
  | x, u :: v :: us, ps, h => by
    simp only [decompose] at h
    split at h
    · cases e : decompose _ (v :: us) with
      | error _ => rw [e] at h; simp [Except.map] at h
      | ok rs =>
        rw [e] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
        have := decompose_sum _ _ _ e
        simp only [List.map_cons, List.sum_cons, this, value_ofValue, value_adopt, value_make, Decimal.val_ofInt]
        grind
    · simp at h

/-! ## Allocation: the largest remainder method -/

/-- **Shares of `size` by weights**, each the floor of its exact share, then one more to each of the largest
remainders (ties to the first) until they sum to `size`. The specification: `largestRemainder` computes it in
`O(n log n)` operations on the weights. -/
def largestRemainderSpec (size : Nat) (ws : List Nat) : List Nat :=
  let total := ws.sum
  let n := ws.length
  let rest (i : Nat) : Nat := size * ws.getD i 0 % total
  let floorShare (i : Nat) : Nat := size * ws.getD i 0 / total
  let left := size - ((List.range n).map floorShare).sum
  let order := (List.range n).mergeSort fun i j => rest j < rest i || (rest j == rest i && i ≤ j)
  let chosen := order.take left
  (List.range n).map fun i => floorShare i + if i ∈ chosen then 1 else 0

/-- **Shares of `size` by weights**, as `largestRemainderSpec` (`largestRemainder_eq_spec`): the weights read
from an array and the chosen marked in one, not searched in lists, which made it quadratic in their number
(20000 ratios took seconds). -/
def largestRemainder (size : Nat) (ws : List Nat) : List Nat :=
  let total := ws.sum
  let n := ws.length
  let weights := ws.toArray
  let rest (i : Nat) : Nat := size * weights.getD i 0 % total
  let floorShare (i : Nat) : Nat := size * weights.getD i 0 / total
  let left := size - ((List.range n).map floorShare).sum
  let order := (List.range n).mergeSort fun i j => rest j < rest i || (rest j == rest i && i ≤ j)
  let marked := (order.take left).foldl (fun a j => a.setIfInBounds j true) (Array.replicate n false)
  (List.range n).map fun i => floorShare i + if marked.getD i false then 1 else 0

theorem toArray_getD_nat (ws : List Nat) (i : Nat) : ws.toArray.getD i 0 = ws.getD i 0 := by
  simp [Array.getD, List.getD_eq_getElem?_getD]
  split <;> simp_all

theorem marks_getD (l : List Nat) (a : Array Bool) (i : Nat) (hi : i < a.size) :
    (l.foldl (fun a j => a.setIfInBounds j true) a).getD i false = (a.getD i false || decide (i ∈ l)) := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simpa using hi)]
    simp only [Array.getD, Array.size_setIfInBounds, hi, ↓reduceDIte, List.mem_cons]
    by_cases h : i = j
    · subst h; simp [Array.getElem_setIfInBounds_self]
    · simp [Array.getElem_setIfInBounds_ne, hi, Ne.symm h, h]

theorem largestRemainder_eq_spec (size : Nat) (ws : List Nat) :
    largestRemainder size ws = largestRemainderSpec size ws := by
  simp only [largestRemainder, largestRemainderSpec, toArray_getD_nat]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [marks_getD _ _ _ (by simpa using hi)]
  simp [Array.getD, hi]

theorem sum_map_add (l : List Nat) (f g : Nat → Nat) : (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_indicator (l : List Nat) (p : Nat → Prop) [DecidablePred p] :
    (l.map fun i => if p i then 1 else 0).sum = (l.filter fun i => decide (p i)).length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih] <;> omega

theorem filter_mem_length {n : Nat} {c : List Nat} (hc : c.Nodup) (hsub : ∀ i ∈ c, i < n) :
    ((List.range n).filter fun i => decide (i ∈ c)).length = c.length := by
  apply List.Perm.length_eq
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ c
  · rw [List.count_filter (p := fun i => decide (i ∈ c)) (by simpa using ha), List.Nodup.count List.nodup_range,
      List.Nodup.count hc]
    simp [List.mem_range, hsub a ha, ha]
  · rw [List.count_eq_zero.2 ha, List.count_eq_zero]
    intro hm; exact ha (of_decide_eq_true (List.mem_filter.1 hm).2)

theorem sum_range_getD (ws : List Nat) (f : Nat → Nat) :
    ((List.range ws.length).map fun i => f (ws.getD i 0)).sum = (ws.map f).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < ws.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]

theorem sum_div_mul (size t : Nat) (ws : List Nat) :
    (ws.map fun w => size * w / t * t).sum = (ws.map fun w => size * w / t).sum * t := by
  induction ws with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih, Nat.add_mul]

theorem sum_mod_le (size T t : Nat) (ws : List Nat) (hb : ∀ w ∈ ws, size * w % T ≤ t) :
    (ws.map fun w => size * w % T).sum ≤ ws.length * t := by
  induction ws with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hb a (by simp)
    have h2 := ih (fun w hw => hb w (List.mem_cons_of_mem a hw))
    omega

theorem sum_mul_left (c : Nat) (ws : List Nat) : (ws.map fun w => c * w).sum = c * ws.sum := by
  induction ws with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih, Nat.mul_add]

/-- **The shares sum to the whole** (weights not all zero). -/
theorem largestRemainder_sum (size : Nat) (ws : List Nat) (ht : 0 < ws.sum) :
    (largestRemainder size ws).sum = size := by
  rw [largestRemainder_eq_spec]; simp only [largestRemainderSpec]
  rw [sum_map_add, sum_indicator]
  generalize hS : ((List.range ws.length).map fun i => size * ws.getD i 0 / ws.sum).sum = S
  have hn : 0 < ws.length := by
    cases ws with
    | nil => simp at ht
    | cons _ _ => simp
  -- S·total + R = size·total, each remainder below total
  have hS' : S = (ws.map fun w => size * w / ws.sum).sum := by
    rw [← hS]; exact sum_range_getD ws (fun w => size * w / ws.sum)
  have hR : (ws.map fun w => size * w / ws.sum * ws.sum + size * w % ws.sum).sum = size * ws.sum := by
    have : (ws.map fun w => size * w / ws.sum * ws.sum + size * w % ws.sum) = ws.map fun w => size * w := by
      congr 1; funext w; exact Nat.div_add_mod' (size * w) ws.sum
    rw [this, sum_mul_left]
  rw [sum_map_add] at hR
  have hdiv : (ws.map fun w => size * w / ws.sum * ws.sum).sum = S * ws.sum := by
    rw [hS', sum_div_mul]
  have hrest : (ws.map fun w => size * w % ws.sum).sum ≤ ws.length * (ws.sum - 1) :=
    sum_mod_le size ws.sum (ws.sum - 1) ws fun w _ => by have := Nat.mod_lt (size * w) ht; omega
  rw [hdiv] at hR
  -- left = size - S is below the number of parts
  have hleft : size - S < ws.length := by
    have hSle : S * ws.sum ≤ size * ws.sum := by omega
    have hS2 : S ≤ size := Nat.le_of_mul_le_mul_right hSle ht
    have : (size - S) * ws.sum ≤ ws.length * (ws.sum - 1) := by
      rw [Nat.sub_mul]; omega
    have : (size - S) * ws.sum < ws.length * ws.sum := by
      have : ws.length * (ws.sum - 1) < ws.length * ws.sum := Nat.mul_lt_mul_of_pos_left (by omega) hn
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hSle : S ≤ size := by
    have : S * ws.sum ≤ size * ws.sum := by omega
    exact Nat.le_of_mul_le_mul_right this ht
  -- the chosen indices: a nodup sublist of a permutation of the indices
  generalize horder : (List.range ws.length).mergeSort _ = order
  have hperm : order.Perm (List.range ws.length) := horder ▸ List.mergeSort_perm _ _
  have hnd : (order.take (size - S)).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) (hperm.nodup_iff.2 List.nodup_range)
  have hsub : ∀ i ∈ order.take (size - S), i < ws.length := fun i hi =>
    List.mem_range.1 (hperm.mem_iff.1 (List.mem_of_mem_take hi))
  rw [filter_mem_length hnd hsub, List.length_take, hperm.length_eq, List.length_range]
  omega

/-- **Each share is its exact share's floor or one more**: within one of it. -/
theorem largestRemainder_within (size : Nat) (ws : List Nat) (i : Nat) (h : i < ws.length) :
    size * ws.getD i 0 / ws.sum ≤ (largestRemainder size ws).getD i 0 ∧
    (largestRemainder size ws).getD i 0 ≤ size * ws.getD i 0 / ws.sum + 1 := by
  rw [largestRemainder_eq_spec]
  simp only [largestRemainderSpec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some]
  split <;> omega

/-- **Allocates** a whole number of quanta by integer ratios (largest remainder), in the common unit:
`outOfDomain` unless the quantum is positive and divides the quantity, and when the ratios sum to zero (all-zero
weights, or none, are an invalid parameter; a zero divisor is a quantity). -/
def allocate (x : Quantity k κ) (ratios : List Nat) (quantum : Quantity k κ) : Outcome (List (Quantity k κ)) :=
  if hq : quantum.value ≤ 0 then .error .outOfDomain else
  let t := x.value / quantum.value
  if ht : t.den ≠ 1 then .error .outOfDomain else
  if ratios.sum = 0 then .error .outOfDomain else
  let c := common x.qunit quantum.qunit
  let shares := largestRemainder t.num.natAbs ratios
  let sign : Int := if t.num < 0 then -1 else 1
  .ok (shares.map fun (s : Nat) => (ofValue c.1 (((sign * (s : Int) : Int) : Rat) * quantum.value)
    (int_mul_in _ (common_in x quantum).2)))

/-- `n` equal parts. -/
def split (x : Quantity k κ) (parts : Nat) (quantum : Quantity k κ) : Outcome (List (Quantity k κ)) :=
  if parts = 0 then .error .outOfDomain else allocate x (List.replicate parts 1) quantum

theorem sum_map_mul_right (l : List Nat) (f : Nat → Int) (c : Rat) :
    (l.map fun s => (f s : Rat) * c).sum = ((l.map f).sum : Rat) * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; grind

theorem sum_map_mul_int (l : List Nat) (sg : Int) : (l.map fun (s : Nat) => sg * (s : Int)).sum = sg * (l.sum : Int) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; grind

theorem rat_num_of_den_one {t : Rat} (h : t.den = 1) : (t.num : Rat) = t := by
  conv => rhs; rw [rat_eq_num_div_den t, h]
  rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind

/-- **The parts sum to the whole.** -/
theorem allocate_sum {x quantum : Quantity k κ} {ratios : List Nat} {ps} (h : allocate x ratios quantum = .ok ps) :
    (ps.map value).sum = x.value := by
  unfold allocate at h
  split at h; · simp at h
  rename_i hq
  dsimp only at h
  split at h; · simp at h
  rename_i ht
  split at h; · simp at h
  rename_i hr
  simp only [Except.ok.injEq] at h; subst h
  simp only [List.map_map, Function.comp_def, value_ofValue]
  rw [sum_map_mul_right]
  have hsum : ((largestRemainder (x.value / quantum.value).num.natAbs ratios).map fun (s : Nat) =>
      ((if (x.value / quantum.value).num < 0 then -1 else 1 : Int) * (s : Int))).sum =
      (if (x.value / quantum.value).num < 0 then -1 else 1 : Int) * (x.value / quantum.value).num.natAbs := by
    rw [sum_map_mul_int, largestRemainder_sum (x.value / quantum.value).num.natAbs ratios (by omega)]
  rw [hsum]
  have hd : (x.value / quantum.value).den = 1 := Decidable.not_not.1 ht
  have hnum : ((if (x.value / quantum.value).num < 0 then -1 else 1 : Int) *
      ((x.value / quantum.value).num.natAbs : Int)) = (x.value / quantum.value).num := by
    split <;> omega
  have e := rat_eq_num_div_den (x.value / quantum.value)
  rw [hd] at e
  have hq' := Rat.not_le.1 hq
  rw [hnum]
  rw [rat_num_of_den_one hd]; have := Rat.ne_of_gt hq'; grind

/-! ## Partition into bands -/

/-- The bands of `x ≥ 0` above `lower` cut at increasing breakpoints: `max(min(x, u) - lower, 0)` each, the rest
above the last. -/
def bands (x : Rat) : Rat → List Rat → List Rat
  | lower, [] => [if x - lower < 0 then 0 else x - lower]
  | lower, u :: us => (let m := if x < u then x else u; if m - lower < 0 then 0 else m - lower) :: bands x u us

/-- Increasing breakpoints above a lower bound. -/
def increasing : Rat → List Rat → Bool
  | _, [] => true
  | lower, u :: us => decide (lower < u) && increasing u us

/-- **The bands sum to what lies above the lower bound.** -/
theorem bands_sum (x : Rat) : ∀ (lower : Rat) (us : List Rat), increasing lower us = true →
    (bands x lower us).sum = if x - lower < 0 then 0 else x - lower
  | lower, [], _ => by simp [bands, Rat.add_zero]
  | lower, u :: us, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlu, hinc⟩ := h
    simp only [bands, List.sum_cons]
    rw [bands_sum x u us hinc]
    repeat' split
    all_goals grind

/-- Every band is built from the quantity and the breakpoints by differences: a property of them all that holds
for `0` and differences holds for every band. -/
theorem bands_mem (P : Rat → Prop) (h0 : P 0) (hsub : ∀ a b, P a → P b → P (a - b)) (x : Rat) (hx : P x) :
    ∀ (lower : Rat) (us : List Rat), P lower → (∀ u ∈ us, P u) → ∀ p ∈ bands x lower us, P p
  | lower, [], hl, _, p, hp => by
    simp only [bands, List.mem_singleton] at hp; subst hp
    exact ite_prop h0 (hsub _ _ hx hl)
  | lower, u :: us, hl, hus, p, hp => by
    simp only [bands, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      have hu := hus u (by simp)
      exact ite_prop h0 (hsub _ _ (ite_prop hx hu) hl)
    · exact bands_mem P h0 hsub x hx u us (hus u (by simp)) (fun v hv => hus v (by simp [hv])) p hp

/-- **Partitions** into bands at breakpoints (tax brackets): the part of the quantity's magnitude between each two,
with its sign, in a unit every one of them has a decimal amount in; `outOfDomain` unless the breakpoints increase
above zero. -/
def partition (x : Quantity k κ) (breakpoints : List (Quantity k κ)) : Outcome (List (Quantity k κ)) :=
  if increasing 0 (breakpoints.map value) then
    let c := commonAll x.qunit breakpoints
    let D : Rat → Prop := fun v => IsDecimal (v / c.1.1.factor)
    have D0 : D 0 := by show IsDecimal (0 / _); rw [Rat.div_def, Rat.zero_mul]; exact IsDecimal.int 0
    have Dsub : ∀ a b, D a → D b → D (a - b) := fun a b ha hb => by
      show IsDecimal ((a - b) / _); rw [Rat.sub_eq_add_neg]; exact isDecimal_add_in ha (isDecimal_neg_in hb)
    have hx : D x.value := isDecimal_in x c.1 c.2.1
    have hbs : ∀ u ∈ breakpoints.map value, D u := fun u hu => by
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hu; subst e; exact isDecimal_in q c.1 (c.2.2 q hq)
    let mag := if x.value < 0 then -x.value else x.value
    have hm : D mag := by
      show D (if x.value < 0 then -x.value else x.value); split
      · have := Dsub 0 x.value D0 hx; rwa [show (0 : Rat) - x.value = -x.value by grind] at this
      · exact hx
    have hall := bands_mem D D0 Dsub mag hm 0 (breakpoints.map value) D0 hbs
    .ok ((bands mag 0 (breakpoints.map value)).attach.map fun ⟨p, hp⟩ =>
      ofValue c.1 (if x.value < 0 then -p else p) (by
        split
        · have := Dsub 0 p D0 (hall p hp); rwa [show (0 : Rat) - p = -p by grind] at this
        · exact hall p hp))
  else .error .outOfDomain

/-- **The bands sum to the whole.** -/
theorem partition_sum {x : Quantity k κ} {bps ps} (h : partition x bps = .ok ps) : (ps.map value).sum = x.value := by
  unfold partition at h; split at h
  · rename_i hinc
    simp only [Except.ok.injEq] at h; subst h
    simp only [List.map_map, Function.comp_def]
    have e : ∀ (l : List Rat) (f : {p // p ∈ l} → Rat), (∀ p, f p = (if x.value < 0 then -p.1 else p.1)) →
        (l.attach.map f).sum = if x.value < 0 then -l.sum else l.sum := by
      intro l f hf
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.attach_cons, List.map_cons, List.map_map, List.sum_cons]
        rw [hf]
        have := ih (fun p => f ⟨p.1, List.mem_cons_of_mem a p.2⟩) (fun p => hf _)
        simp only [Function.comp_def] at this ⊢
        rw [this]; split <;> grind
    rw [e _ _ (fun p => value_ofValue ..)]
    rw [bands_sum _ 0 _ hinc]
    split <;> split <;> grind
  · simp at h

/-! ## Proration -/

/-- **Prorates**: the quantity times `part / whole`, rounded to a whole number of quanta by a mode, in the common unit:
`outOfDomain` unless the quantum is positive, then `divisionByZero` for a zero whole, `inexact` for a rounding
`unnecessary` that would change the share. -/
def prorate (x : Quantity k κ) (part whole : Decimal) (quantum : Quantity k κ) (mode : RoundingMode) :
    Outcome (Quantity k κ) :=
  if quantum.value ≤ 0 then .error .outOfDomain else
  if whole.val = 0 then .error .divisionByZero else
  if mode = .unnecessary ∧ (x.value * part.val / whole.val / quantum.value).den ≠ 1 then .error .inexact else
  .ok ((ofValue (common x.qunit quantum.qunit).1
    (roundRat (x.value * part.val / whole.val / quantum.value) mode * quantum.value)
    (int_mul_in _ (common_in x quantum).2)))

/-- **Within one quantum** of the exact share. -/
theorem prorate_within {x quantum r : Quantity k κ} {part whole : Decimal} {mode}
    (h : prorate x part whole quantum mode = .ok r) :
    r.value - quantum.value < x.value * part.val / whole.val ∧
    x.value * part.val / whole.val < r.value + quantum.value := by
  unfold prorate at h; split at h; · simp at h
  rename_i hq; have hq := Rat.not_le.1 hq
  split at h; · simp at h
  split at h; · simp at h
  simp only [Except.ok.injEq] at h; subst h; rw [value_ofValue]
  generalize x.value * part.val / whole.val = v
  have ⟨h1, h2⟩ := roundRat_within (v / quantum.value) mode
  generalize roundRat (v / quantum.value) mode = n at h1 h2
  have e : v = v / quantum.value * quantum.value := by have := Rat.ne_of_gt hq; grind
  have a1 := Rat.mul_lt_mul_of_pos_right h1 hq
  have a2 := Rat.mul_lt_mul_of_pos_right h2 hq
  constructor <;> grind

/-! ## Totals -/

theorem foldl_add_value (xs : List (Quantity k κ)) : ∀ acc : Quantity k κ,
    (xs.foldl (· + ·) acc).value = acc.value + (xs.map value).sum := by
  induction xs with
  | nil => intro acc; simp [Rat.add_zero]
  | cons a l ih => intro acc; simp only [List.foldl_cons, ih, value_add, List.map_cons, List.sum_cons]; grind

/-- **The total of a list in a unit** (zero for an empty one: the sum reducer of the unit). -/
def sumIn (u : QUnit k) (xs : List (Quantity k κ)) : Quantity k κ := xs.foldl (· + ·) (zero u)
/-- **The total of a non-empty list.** -/
def sumAll (x : Quantity k κ) (xs : List (Quantity k κ)) : Quantity k κ := xs.foldl (· + ·) x

theorem sumIn_value (u : QUnit k) (xs : List (Quantity k κ)) : (sumIn u xs).value = (xs.map value).sum := by
  simp [sumIn, foldl_add_value, Rat.zero_add]
theorem sumAll_value (x : Quantity k κ) (xs : List (Quantity k κ)) :
    (sumAll x xs).value = x.value + (xs.map value).sum := foldl_add_value xs x

/-- A quantity of some dimension (decoded text, or a heterogeneous list). -/
abbrev Some := Σ k, Quantity k

/-- The value of a quantity of some dimension. -/
def Some.value (s : Some) : Rat := s.2.value

/-- **The product of a list** of quantities of any dimensions (one, for an empty list: the product reducer). -/
def productAll (xs : List Some) : Some :=
  xs.foldl (fun acc q => ⟨acc.1.mul q.1, mul acc.2 q.2⟩) ⟨Dimension.one, make 1 ⟨QUnit'.one, rfl⟩⟩

theorem productAll_value (xs : List Some) : (productAll xs).value = (xs.map Some.value).foldl (· * ·) 1 := by
  unfold productAll
  have : ∀ (acc : Some) (r : Rat), acc.value = r →
      (xs.foldl (fun acc q => ⟨acc.1.mul q.1, mul acc.2 q.2⟩) acc).value = (xs.map Some.value).foldl (· * ·) r := by
    induction xs with
    | nil => intro acc r h; simpa using h
    | cons a l ih =>
      intro acc r h; simp only [List.foldl_cons, List.map_cons]
      apply ih; simp only [Some.value, value_mul]; rw [← h]; rfl
  apply this; simp only [Some.value, value_make]; show (((1 : Nat) : Int) : Rat) * (1 : Rat) = 1; simp

/-- Adds a quantity into the total of its dimension, or appends it. -/
def addInto : List Some → Some → List Some
  | [], q => [q]
  | t :: ts, q => if h : t.1 = q.1 then ⟨t.1, t.2 + h ▸ q.2⟩ :: ts else t :: addInto ts q

/-- **Totals by dimension**, in first-seen order. -/
def sumByDimension (xs : List Some) : List Some := xs.foldl addInto []

/-- The total value of the quantities of a dimension in a list. -/
def totalOf (k : Dimension) (xs : List Some) : Rat := ((xs.filter fun s => s.1 == k).map Some.value).sum

theorem cast_value {k k' : Dimension} (h : k = k') (q : Quantity k κ) : (h ▸ q).value = q.value := by subst h; rfl

theorem totalOf_addInto (k : Dimension) : ∀ (ts : List Some) (q : Some),
    totalOf k (addInto ts q) = totalOf k ts + if q.1 == k then q.value else 0
  | [], q => by simp [addInto, totalOf, List.filter]; split <;> simp_all [Rat.add_zero, Rat.zero_add]
  | t :: ts, q => by
    simp only [addInto]
    split
    · rename_i h
      simp only [totalOf, List.filter_cons]
      have hk : (t.1 == k) = (q.1 == k) := by rw [h]
      by_cases hq : q.1 == k
      · simp only [hk, hq, ↓reduceIte, List.map_cons, List.sum_cons, Some.value, value_add, cast_value]; grind
      · simp only [hk, hq, Bool.false_eq_true, ↓reduceIte]; grind
    · simp only [totalOf, List.filter_cons] at *
      have := totalOf_addInto k ts q
      simp only [totalOf] at this
      split <;> simp only [List.map_cons, List.sum_cons, this] <;> grind

/-- **Totals by dimension keep each dimension's total.** -/
theorem sumByDimension_total (k : Dimension) (xs : List Some) : totalOf k (sumByDimension xs) = totalOf k xs := by
  unfold sumByDimension
  have : ∀ (acc : List Some), totalOf k (xs.foldl addInto acc) = totalOf k acc + totalOf k xs := by
    induction xs with
    | nil => intro acc; simp [totalOf, Rat.add_zero]
    | cons a l ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih, totalOf_addInto]
      simp only [totalOf, List.filter_cons]; split <;> simp_all <;> grind
  rw [this]; simp [totalOf, Rat.zero_add]

/-! ## Units defined by quantities, dimensions checked at runtime, the normal form -/

/-- **A unit defined by a quantity** (`1 mi` is `1609.344 m`): `outOfDomain` unless it is positive. -/
def defineUnit (q : Quantity k κ) : Outcome (QUnit k) :=
  if h : 0 < q.value then .ok ⟨⟨k, q.value, h⟩, rfl⟩ else .error .outOfDomain

theorem defineUnit_value {q : Quantity k κ} {u} (h : defineUnit q = .ok u) : (make 1 u).value = q.value := by
  unfold defineUnit at h; split at h
  · simp only [Except.ok.injEq] at h; subst h; rw [value_make]; show (1 : Decimal).val * q.value = q.value
    show ((1 : Int) : Rat) * q.value = q.value; simp
  · simp at h

/-- **Whether a quantity of some dimension has a dimension.** -/
def Some.hasDimension (s : Some) (k : Dimension) : Bool := s.1 == k
/-- **A quantity of some dimension, refined to a dimension** when it has it. -/
def Some.refine (s : Some) (k : Dimension) : Option (Quantity k) := if h : s.1 = k then some (h ▸ s.2) else none

theorem isDecimal_div_25 (m : Int) (a b : Nat) : IsDecimal ((m : Rat) / ((2 ^ a * 5 ^ b : Nat) : Rat)) := by
  refine ⟨m * (2 ^ (Max.max a b - a) * 5 ^ (Max.max a b - b) : Nat), Max.max a b, ?_⟩
  have hk : (2 ^ a * 5 ^ b) * (2 ^ (Max.max a b - a) * 5 ^ (Max.max a b - b)) = 10 ^ Max.max a b := by
    rw [show (10 : Nat) = 2 * 5 from rfl, Nat.mul_pow]
    rw [show 2 ^ a * 5 ^ b * (2 ^ (Max.max a b - a) * 5 ^ (Max.max a b - b)) =
      (2 ^ a * 2 ^ (Max.max a b - a)) * (5 ^ b * 5 ^ (Max.max a b - b)) by simp only [Nat.mul_assoc, Nat.mul_left_comm]]
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 2 <;> omega
  have hkq : ((2 ^ a * 5 ^ b : Nat) : Rat) * ((2 ^ (Max.max a b - a) * 5 ^ (Max.max a b - b) : Nat) : Rat) =
      (10 : Rat) ^ Max.max a b := by exact_mod_cast hk
  rw [Rat.intCast_mul, show (((2 ^ (Max.max a b - a) * 5 ^ (Max.max a b - b) : Nat) : Int) : Rat) =
    ((2 ^ (Max.max a b - a) * 5 ^ (Max.max a b - b) : Nat) : Rat) from rfl]
  generalize ((2 ^ a * 5 ^ b : Nat) : Rat) = p at hkq ⊢
  generalize ((2 ^ (Max.max a b - a) * 5 ^ (Max.max a b - b) : Nat) : Rat) = c at hkq ⊢
  have := ten_pow_ne (Max.max a b)
  have hp : p ≠ 0 := by intro h0; rw [h0, Rat.zero_mul] at hkq; exact this hkq.symm
  have hc : c ≠ 0 := by intro h0; rw [h0, Rat.mul_zero] at hkq; exact this hkq.symm
  rw [← hkq]; grind

/-- A rational times the part of its denominator coprime to 10 is a decimal. -/
theorem isDecimal_mul_rest (r : Rat) : IsDecimal (r * ((strip25 r.den).2.2 : Rat)) := by
  obtain ⟨e, -⟩ := strip25_spec r.den
  have hr := rat_eq_num_div_den r
  generalize (strip25 r.den).1 = a at e; generalize (strip25 r.den).2.1 = b at e
  generalize (strip25 r.den).2.2 = c at e ⊢
  have hc : (c : Rat) ≠ 0 := by
    intro h0; have : c = 0 := by exact_mod_cast h0
    rw [this, Nat.mul_zero] at e; exact absurd e (Nat.ne_of_gt r.den_pos)
  have : r * (c : Rat) = (r.num : Rat) / ((2 ^ a * 5 ^ b : Nat) : Rat) := by
    have hd : (r.den : Rat) = ((2 ^ a * 5 ^ b : Nat) : Rat) * (c : Rat) := by exact_mod_cast e
    have hp : ((2 ^ a * 5 ^ b : Nat) : Rat) ≠ 0 := by
      intro h0; rw [h0, Rat.zero_mul] at hd; exact rat_den_ne r hd
    rw [hr, hd]; grind
  rw [this]; exact isDecimal_div_25 r.num a b

/-- **The normal form of a value**: its digits in the base unit when they are a decimal, else in the unit `1/q` with
`q` the part of the value's denominator coprime to 10 (`5/9 K`'s amount `5` in `K×1/9`). -/
def normalOf (k : Dimension) (v : Rat) : Quantity k κ :=
  let q := (strip25 v.den).2.2
  have hq : (0 : Rat) < q := by
    obtain ⟨e, -⟩ := strip25_spec v.den
    have : q ≠ 0 := by intro h0; simp only [q] at h0; rw [h0, Nat.mul_zero] at e; exact Nat.ne_of_gt v.den_pos e
    exact_mod_cast Nat.pos_of_ne_zero this
  (make ⟨v * q, isDecimal_mul_rest v⟩ ⟨⟨k, (q : Rat)⁻¹, Rat.inv_pos.2 hq⟩, rfl⟩).adopt

/-- **The normal form**: one quantity per value. -/
def normalize (x : Quantity k κ) : Quantity k κ := (normalOf k x.value)

theorem normalOf_value (k : Dimension) (v : Rat) : (normalOf k v : Quantity k κ).value = v := by
  have : ((strip25 v.den).2.2 : Rat) ≠ 0 := by
    obtain ⟨e, -⟩ := strip25_spec v.den
    intro h0; have : (strip25 v.den).2.2 = 0 := by exact_mod_cast h0
    rw [this, Nat.mul_zero] at e; exact Nat.ne_of_gt v.den_pos e
  simp only [normalOf, value_adopt, value_make]
  show v * ((strip25 v.den).2.2 : Rat) * ((strip25 v.den).2.2 : Rat)⁻¹ = v
  generalize ((strip25 v.den).2.2 : Rat) = q at this ⊢
  grind

theorem normalize_value (x : Quantity k κ) : (normalize x).value = x.value := normalOf_value k x.value

/-- **Equivalent quantities of one kind have one normal form** (the kind is kept: it is in the type). -/
theorem normalize_eq {x y : Quantity k κ} (h : equiv x y) : normalize x = normalize y := by
  simp only [normalize]; rw [show x.value = y.value from h]

/-- **`min` and `max` are associative** (on values: ties may pick either equal argument). -/
theorem min_assoc (x y z : Quantity k κ) : equiv (min (min x y) z) (min x (min y z)) := by
  simp only [equiv, min, le_def]; repeat' split
  all_goals grind
theorem max_assoc (x y z : Quantity k κ) : equiv (max (max x y) z) (max x (max y z)) := by
  simp only [equiv, max, le_def]; repeat' split
  all_goals grind

end Quantity

end Quantity
