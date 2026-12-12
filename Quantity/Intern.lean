module

public import Quantity.Dimension
public import Std.Data.HashMap

@[expose] public section
/-!
# Sharing: each distinct value stored once

An `Interner` hands back the value it already holds when an equal one is interned, so equal dimensions (or names) become
one object: memory holds each once, and `Dimension`'s equality then succeeds by one pointer comparison (`withPtrEq`).
`intern` returns `{b // b = a}`: sharing never changes a value, by its type (no lemma to trust).

**Using it well** (measured, `qbench`, ns per operation with ~8 ns of loop): intern dimensions first, then compare and
multiply the shared ones. Equal shared dimensions compare in ~8 (98 structurally); unequal ones in ~27 (45); a product by
`ProductCache.mul` costs ~23 per product with shared operands, but ~49 with freshly built equal ones (a full
comparison per hit), more than computing it (~35): cache only interned operands. Proofs: `decide` does not evaluate
`Dimension.base` equalities (the hash uses the runtime's string hash); use `Dimension.ext'` or `simp [Dimension.base, Dimension.ofCanon]`.
A structure update `{ k with entries := … }` must give `hash_eq` too.
-/

namespace Quantity

/-- A sharing table: each value stored under itself (`ok`: a stored value equals its key, carried as a proof, so a
hit needs no second comparison). -/
structure Interner (α : Type) [BEq α] [Hashable α] where
  table : Std.HashMap α α := {}
  ok : ∀ (k v : α), table[k]? = some v → v = k := by
    intro k v h; simp [Std.HashMap.getElem?_empty] at h

variable {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]

/-- **Intern a value**: the held equal value if any (the same object every time: one lookup), else this one, now held. -/
def Interner.intern (t : Interner α) (a : α) : Interner α × {b : α // b = a} :=
  match h : t.table[a]? with
  | some b => (t, ⟨b, t.ok a b h⟩)
  | none =>
    ({ table := t.table.insert a a
       ok := by
        intro k v hk
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i he
          have hak : a = k := eq_of_beq he
          simp only [Option.some.injEq] at hk
          rw [← hk, hak]
        · exact t.ok k v hk }
     , ⟨a, rfl⟩)

/-- Intern every value of a list, threading the table (the values come back equal, in order). -/
def Interner.internAll (t : Interner α) : List α → Interner α × List α
  | [] => (t, [])
  | a :: as =>
    let (t', ⟨b, _⟩) := t.intern a
    let (t'', bs) := t'.internAll as
    (t'', b :: bs)

theorem Interner.internAll_eq (t : Interner α) : ∀ (as : List α), (t.internAll as).2 = as
  | [] => rfl
  | a :: as => by
    simp only [Interner.internAll]
    obtain ⟨b, hb⟩ := (t.intern a).2
    rw [Interner.internAll_eq _ as]
    exact congrArg (· :: as) (t.intern a).2.2

/-- The number of distinct values held. -/
def Interner.size (t : Interner α) : Nat := t.table.size

/-! ## Products by lookup -/

instance : LawfulHashable Dimension where
  hash_eq {a b} h := by rw [eq_of_beq h]

/-- **A product cache**: each product computed once; its invariant, carried as a proof, is that every stored result
is its key's product, so a hit is returned without recomputing and without trusting the table. -/
structure ProductCache where
  products : Std.HashMap (Dimension × Dimension) Dimension := {}
  ok : ∀ (a b k : Dimension), products[(a, b)]? = some k → k = a.mul b := by
    intro a b k h; simp [Std.HashMap.getElem?_empty] at h

/-- **The product, looked up or computed** (then stored); the result is the product by its type. -/
def ProductCache.mul (c : ProductCache) (a b : Dimension) : ProductCache × {k : Dimension // k = a.mul b} :=
  match h : c.products[(a, b)]? with
  | some k => (c, ⟨k, c.ok a b k h⟩)
  | none =>
    let r := a.mul b
    ({ products := c.products.insert (a, b) r
       ok := by
        intro a' b' k (hk : (c.products.insert (a, b) r)[(a', b')]? = some k)
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i he
          have : (a, b) = (a', b') := eq_of_beq he
          simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
          simp only [Option.some.injEq] at hk; exact hk.symm
        · exact c.ok a' b' k hk }, ⟨r, rfl⟩)

end Quantity
