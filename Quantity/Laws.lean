module

public import Quantity.Codec

@[expose] public section
/-!
# The algebra, as structures

The laws proved elsewhere, packaged as the structures they make, so that they can be named and used generically:

- dimensions and units are **commutative groups** (`CommGroup Dimension`, `CommGroup QUnit'`);
- a unit's dimension and its factor are **group morphisms** (`unitDimension`, `unitFactor`): units are graded by
  dimensions, and multiplying units multiplies their factors;
- quantities multiply along their dimensions with **values multiplying** (`valueMul`): a graded morphism to `Rat`;
- quantities of one dimension **act** on points by translation, and gains act on levels (`Action`): points and levels are
  torsors, differences their displacements;
- the exact logarithm is a morphism from products to sums (`exactLog_mul`, in `Level`).
-/

namespace Quantity

/-- **A commutative group**: associative, commutative, with a unit and inverses. -/
class CommGroup (α : Type) extends Mul α, One α, Inv α where
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  one_mul : ∀ a : α, 1 * a = a
  mul_inv : ∀ a : α, a * a⁻¹ = 1

namespace CommGroup
variable {α : Type} [CommGroup α]
theorem mul_one (a : α) : a * 1 = a := by rw [mul_comm, one_mul]
theorem inv_mul (a : α) : a⁻¹ * a = 1 := by rw [mul_comm, mul_inv]
/-- Inverses are unique. -/
theorem inv_unique {a b : α} (h : a * b = 1) : b = a⁻¹ := by
  calc b = 1 * b := (one_mul b).symm
    _ = a⁻¹ * a * b := by rw [inv_mul]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ := by rw [h, mul_one]
end CommGroup

/-- **A morphism of groups**: one to one, products to products. -/
structure GroupHom (α β : Type) [CommGroup α] [CommGroup β] where
  toFun : α → β
  map_one : toFun 1 = 1
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

namespace GroupHom
variable {α β γ : Type} [CommGroup α] [CommGroup β] [CommGroup γ]
/-- A morphism keeps inverses. -/
theorem map_inv (f : GroupHom α β) (a : α) : f.toFun a⁻¹ = (f.toFun a)⁻¹ :=
  CommGroup.inv_unique (by rw [← f.map_mul, CommGroup.mul_inv, f.map_one])
/-- The identity morphism. -/
def id : GroupHom α α := ⟨fun a => a, rfl, fun _ _ => rfl⟩
/-- Morphisms compose (a category). -/
def comp (g : GroupHom β γ) (f : GroupHom α β) : GroupHom α γ :=
  ⟨g.toFun ∘ f.toFun, by simp [f.map_one, g.map_one], fun a b => by simp [f.map_mul, g.map_mul]⟩
theorem comp_id (f : GroupHom α β) : f.comp id = f := rfl
theorem id_comp (f : GroupHom α β) : id.comp f = f := rfl
theorem comp_assoc {δ : Type} [CommGroup δ] (h : GroupHom γ δ) (g : GroupHom β γ) (f : GroupHom α β) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end GroupHom

instance : CommGroup Dimension where
  mul_assoc := Dimension.mul_assoc
  mul_comm := Dimension.mul_comm
  one_mul := Dimension.one_mul
  mul_inv := Dimension.mul_inv

instance : One QUnit' := ⟨QUnit'.one⟩
instance : Inv QUnit' := ⟨QUnit'.inv⟩

instance : CommGroup QUnit' where
  mul_assoc a b c := QUnit'.ext (Dimension.mul_assoc _ _ _) (by show a.factor * b.factor * c.factor = a.factor * (b.factor * c.factor); grind)
  mul_comm a b := QUnit'.ext (Dimension.mul_comm _ _) (by show a.factor * b.factor = b.factor * a.factor; grind)
  one_mul a := QUnit'.ext (Dimension.one_mul _) (by show 1 * a.factor = a.factor; grind)
  mul_inv a := QUnit'.ext (Dimension.mul_inv _) (by
    show a.factor * a.factor⁻¹ = 1; have := Rat.ne_of_gt a.pos; grind)

/-- **Positive rationals** under products: the group of unit factors. -/
abbrev PosRat := {r : Rat // 0 < r}
instance : Mul PosRat := ⟨fun a b => ⟨a.1 * b.1, Rat.mul_pos a.2 b.2⟩⟩
instance : One PosRat := ⟨⟨1, by decide⟩⟩
instance : Inv PosRat := ⟨fun a => ⟨a.1⁻¹, Rat.inv_pos.2 a.2⟩⟩
instance : CommGroup PosRat where
  mul_assoc a b c := Subtype.ext (show a.1 * b.1 * c.1 = a.1 * (b.1 * c.1) by grind)
  mul_comm a b := Subtype.ext (show a.1 * b.1 = b.1 * a.1 by grind)
  one_mul a := Subtype.ext (show 1 * a.1 = a.1 by grind)
  mul_inv a := Subtype.ext (show a.1 * a.1⁻¹ = 1 by have := Rat.ne_of_gt a.2; grind)

/-- **A unit's dimension** is a morphism: units are graded by dimensions. -/
def unitDimension : GroupHom QUnit' Dimension := ⟨QUnit'.dimension, rfl, fun _ _ => rfl⟩

/-- **A unit's factor** is a morphism to the positive rationals. -/
def unitFactor : GroupHom QUnit' PosRat := ⟨fun u => ⟨u.factor, u.pos⟩, rfl, fun _ _ => rfl⟩

/-- **Values multiply along dimensions**: `value (x·y) = value x · value y`, the product landing in the product of the
dimensions (a graded morphism). -/
theorem valueMul {a b : Dimension} (x : Quantity a) (y : Quantity b) :
    (Quantity.mul x y).value = x.value * y.value ∧ (Quantity.mul x y).unit.dimension = a * b := by
  refine ⟨Quantity.value_mul x y, ?_⟩
  rw [Quantity.mul, Quantity.make_unit]
  show (x.unit.mul y.unit).dimension = a.mul b
  simp only [QUnit'.mul, x.dimension_eq, y.dimension_eq]

/-- **An action** of displacements `D` (with zero and addition) on positions `P`, measured by `m`: acting by zero
does nothing, acting twice is acting by the sum. -/
structure Action (D P : Type) [Add D] [Zero D] (m : P → Rat) where
  act : P → D → P
  act_zero : ∀ p, m (act p 0) = m p
  act_add : ∀ p d e, m (act (act p d) e) = m (act p (d + e))

instance : Zero Decimal := ⟨0⟩

/-- **Gains act on levels.** -/
def gainAction : Action Decimal Level (fun l => match l with | .nothing => 0 | .finite d => d.val) where
  act := Level.add
  act_zero l := by cases l <;> simp [Level.add, Rat.add_zero]
  act_add l d e := by rw [Level.add_add]


/-! ## A category -/

/-- **A category**: objects, morphisms, identities and composition, with the unit and associativity laws. -/
structure Category where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  comp_id : ∀ {a b} (f : Hom a b), comp f (id a) = f
  id_comp : ∀ {a b} (f : Hom a b), comp (id b) f = f
  assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b), comp (comp h g) f = comp h (comp g f)

/-- A commutative group, bundled: an object of `CommGroups`. -/
structure Bundled where
  carrier : Type
  inst : CommGroup carrier

/-- **Commutative groups and their morphisms form a category**, which units, dimensions and factors live in
(`unitDimension`, `unitFactor` are morphisms of it). -/
def CommGroups : Category where
  Obj := Bundled
  Hom a b := @GroupHom a.carrier b.carrier a.inst b.inst
  id a := @GroupHom.id a.carrier a.inst
  comp {a b c} g f := @GroupHom.comp a.carrier b.carrier c.carrier a.inst b.inst c.inst g f
  comp_id _ := rfl
  id_comp _ := rfl
  assoc _ _ _ := rfl

/-- **A functor** between categories: objects and morphisms mapped, identities and composition kept. -/
structure Functor (C D : Category) where
  obj : C.Obj → D.Obj
  map : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b), map (C.comp g f) = D.comp (map g) (map f)

/-- The identity functor. -/
def Functor.id (C : Category) : Functor C C := ⟨fun a => a, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

/-- Units, dimensions, factors as objects of the category. -/
def unitsObj : Bundled := ⟨QUnit', inferInstance⟩
def dimensionsObj : Bundled := ⟨Dimension, inferInstance⟩
def factorsObj : Bundled := ⟨PosRat, inferInstance⟩

/-- The grading of units by dimensions, as a morphism of the category. -/
def gradingHom : CommGroups.Hom unitsObj dimensionsObj := unitDimension
/-- The factors of units, as a morphism of the category. -/
def factorHom : CommGroups.Hom unitsObj factorsObj := unitFactor

end Quantity
