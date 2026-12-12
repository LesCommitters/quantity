module

public import Quantity.Dimension

@[expose] public section
/-!
# The kind tree (ISO 80000 / mp-units: kinds are declared, as a tree)

A tree declares each child with its parent (`Fee` under `Cents`); a child's kind is its parent's kind with its own
name added (`childKind`: `{Cents: 1, Fee: 1}`). Going up the tree drops declared child names (`drop`): a value flows
into a place when the place is the value with some declared children dropped (`flowsBy`, the set named), so a child
flows into its parent implicitly, never down or across. Laws (the first `flows` held for any
predicate): dropping commutes with products (`drop_mul`: flows survive multiplication), composes (`drop_drop`), and
two kinds of one root both flow into it (`flows_root`).
-/

namespace Quantity

/-- The checks of a tree's declarations against the dimensions in use (`bases`, a vocabulary's): children are valid
names, each declared once, never a dimension in use and never a name of any parent's kind (their own included), and
no parent is a plain number. So a child is a pure marker: declaring `m` a child would make `m·s` flow into `s`, a
dimension lost by a declaration; a marker of a plain number would make a bare `Fee` flow into `1`. -/
def Tree.validEntries (l : List (String × Dimension)) (bases : List String) : Bool :=
  let cs := l.map (·.1)
  cs.all validName && decide cs.Nodup && cs.all (fun c => !bases.contains c) &&
    l.all (fun (_, p) => !p.entries.isEmpty) &&
    cs.all fun c => l.all fun (_, p) => !p.entries.any (·.1 == c)

/-- **A kind tree**: each declared child with its parent's kind, checked against the dimensions in use
(`Tree.validEntries`). Going up drops declared children: a group homomorphism (`drop_mul`), so any kind holding a
marker flows consistently (`kg·Fee` is `(kg/Cents)·fee`, and flows into `kg`); a child never flows into another
child (`fee` into `price`) nor a parent into its child. -/
structure Tree where
  entries : List (String × Dimension)
  bases : List String
  checked : Tree.validEntries entries bases = true

/-- **A tree from its declarations** against the dimensions a vocabulary uses (`bases`, required: a child named
like a dimension in use is refused), or why it is refused. -/
def Tree.make? (l : List (String × Dimension)) (bases : List String) : Except String Tree :=
  match l.find? (fun (c, _) => bases.contains c) with
  | some (c, _) => .error s!"the child {c} is a dimension in use"
  | none => if h : Tree.validEntries l bases = true then .ok ⟨l, bases, h⟩
    else .error "a child is not a name or is declared twice, a parent is a plain number, or a child is a name of a parent's kind"

/-- A declared child's kind: its parent's with its own name added. -/
def childKind (parent : Dimension) (c : String) (h : validName c = true := by decide) : Dimension := parent.mul (Dimension.base c h)

/-- Keep the entries whose name `keep` accepts (still canonical: a sublist of a canonical list). -/
def Dimension.restrict (keep : String → Bool) (a : Dimension) : Dimension :=
  Dimension.ofCanon (a.entries.filter (fun p => keep p.1)) (by
    obtain ⟨hp, hz⟩ := a.canon
    exact ⟨hp.sublist List.filter_sublist, fun p h => hz p ((List.mem_filter.mp h).1)⟩)

theorem expOf_filter (keep : String → Bool) : ∀ (l : List (String × Int)) (x : String),
    expOf (l.filter fun p => keep p.1) x = if keep x then expOf l x else 0
  | [], x => by simp [expOf]
  | (a, e) :: l, x => by
    by_cases ha : keep a <;> by_cases hx : keep x <;> by_cases hax : a = x <;>
      simp_all [List.filter, expOf, expOf_filter keep l x]

theorem Dimension.exp_restrict (keep : String → Bool) (a : Dimension) (x : String) :
    (a.restrict keep).exp x = if keep x then a.exp x else 0 := expOf_filter keep _ x

/-- Drop the names in `S` (going up the tree past those children). -/
def Dimension.drop (S : List String) (a : Dimension) : Dimension := a.restrict (fun n => !S.contains n)

theorem Dimension.exp_drop (S : List String) (a : Dimension) (x : String) :
    (a.drop S).exp x = if S.contains x then 0 else a.exp x := by
  simp only [Dimension.drop, Dimension.exp_restrict]; cases S.contains x <;> simp

/-- **Dropping commutes with products**: a flow survives multiplication (it did not). -/
theorem Dimension.drop_mul (S : List String) (a b : Dimension) : (a.mul b).drop S = (a.drop S).mul (b.drop S) :=
  Dimension.ext' fun x => by simp only [Dimension.exp_drop, Dimension.exp_mul]; split <;> simp

theorem Dimension.drop_nil (a : Dimension) : a.drop [] = a := Dimension.ext' fun x => by simp [Dimension.exp_drop]

theorem Dimension.drop_drop (S T : List String) (a : Dimension) : (a.drop S).drop T = a.drop (S ++ T) :=
  Dimension.ext' fun x => by
    simp only [Dimension.exp_drop, List.contains_append, Bool.or_eq_true]
    by_cases hs : S.contains x <;> by_cases ht : T.contains x <;> simp_all

/-- The declared children's names. -/
def Tree.children (t : Tree) : List String := t.entries.map (·.1)

/-- **`a` flows into `b` by going up past the children `S`**: every name of `S` a declared child, and `b` is `a` with
them dropped (so a child flows into its parent; never down, never across). -/
def Dimension.flowsBy (t : Tree) (S : List String) (a b : Dimension) : Prop :=
  (∀ c ∈ S, c ∈ t.children) ∧ b = a.drop S

theorem Dimension.flowsBy_refl (t : Tree) (a : Dimension) : a.flowsBy t [] a := ⟨fun _ h => by simp at h, (Dimension.drop_nil a).symm⟩

theorem Dimension.flowsBy_trans (t : Tree) {S T : List String} {a b c : Dimension} (h₁ : a.flowsBy t S b) (h₂ : b.flowsBy t T c) :
    a.flowsBy t (S ++ T) c := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact h₁.1 x h
    · exact h₂.1 x h
  · rw [h₂.2, h₁.2, Dimension.drop_drop]

/-- **A flow survives products**: `a` up to `b` and `a'` up to `b'` (past the same children) make `a·a'` up to `b·b'`. -/
theorem Dimension.flowsBy_mul (t : Tree) {S : List String} {a b a' b' : Dimension} (h : a.flowsBy t S b) (h' : a'.flowsBy t S b') :
    (a.mul a').flowsBy t S (b.mul b') := ⟨h.1, by rw [h.2, h'.2, Dimension.drop_mul]⟩

/-- A kind's root: every declared child dropped. -/
def Dimension.root (t : Tree) (a : Dimension) : Dimension := a.drop t.children

/-- **Two kinds of one root both flow into it** (siblings combine to their parent: `Fee` and `Price` under `Cents`
both flow into `Cents`, so their sum is a `Cents`). -/
theorem Dimension.flows_root (t : Tree) (a : Dimension) : a.flowsBy t t.children (a.root t) := ⟨fun _ h => h, rfl⟩

/-- A declared child flows into its parent when the parent names no child (one level of the tree). -/
theorem childKind_flows (t : Tree) (parent : Dimension) (c : String) (hv : validName c = true) (hc : c ∈ t.children)
    (hp : parent.drop [c] = parent) : (childKind parent c hv).flowsBy t [c] parent := by
  refine ⟨fun x hx => by simp at hx; subst hx; exact hc, ?_⟩
  rw [childKind, Dimension.drop_mul, hp]
  apply Dimension.ext'; intro x
  simp only [Dimension.exp_mul, Dimension.exp_drop, List.contains_cons, List.contains_nil, Bool.or_false]
  by_cases h : x = c
  · subst h; simp [Dimension.exp, Dimension.base, Dimension.ofCanon, expOf]
  · have : (Dimension.base c hv).exp x = 0 := by simp [Dimension.exp, Dimension.base, Dimension.ofCanon, expOf, Ne.symm h]
    simp [beq_iff_eq, h, this]

end Quantity
