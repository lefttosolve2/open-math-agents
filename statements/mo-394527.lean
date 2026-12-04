import Mathlib.Init

/-!
# Density is strictly more general than generation by uniform weights

Source: https://mathoverflow.net/questions/394527/density-with-respect-to-a-family-of-diagrams-versus-a-class-of-weights

Scope: the strictness question in item 1 and the natural example requested in item 2.
A uniform weight must give a colimit preserved by the restricted Yoneda functor for
all diagrams of that weight. We exhibit the full subcategory of sets of cardinality
at most two in Set. It is dense, but no class of uniform weights generates Set
from it. The explicit Set-valued coend models a weighted colimit by its quotient.
-/

namespace OMA.S_mo_394527

universe u v

def SmallSet (X : Type u) : Prop := ∀ a b c : X, a = b ∨ a = c ∨ b = c

/- `SmallSet` selects the full, replete subcategory of sets of cardinality at most two.
This predicate expresses that its restricted Yoneda functor is fully faithful. -/
def DenseInclusion : Prop :=
  ∀ (X Y : Type u) (τ : ∀ (A : Type u), SmallSet A → (A → X) → (A → Y)),
    (∀ (A B : Type u) (hA : SmallSet A) (hB : SmallSet B)
      (g : A → B) (f : B → X) (a : A), τ A hA (f ∘ g) a = τ B hB f (g a)) →
    ∃ k : X → Y,
      (∀ (A : Type u) (hA : SmallSet A) (f : A → X) (a : A), τ A hA f a = k (f a)) ∧
      (∀ k' : X → Y, (∀ (A : Type u) (hA : SmallSet A) (f : A → X) (a : A),
        τ A hA f a = k' (f a)) → k' = k)

structure Shape where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (j : Obj) → Hom j j
  comp : {i j k : Obj} → Hom i j → Hom j k → Hom i k
  id_comp : ∀ {i j} (f : Hom i j), comp (id i) f = f
  comp_id : ∀ {i j} (f : Hom i j), comp f (id j) = f
  assoc : ∀ {i j k l} (f : Hom i j) (g : Hom j k) (h : Hom k l),
    comp (comp f g) h = comp f (comp g h)

structure SetDiagram (S : Shape.{u,v}) where
  obj : S.Obj → Type u
  map : {i j : S.Obj} → S.Hom i j → obj i → obj j
  map_id : ∀ j x, map (S.id j) x = x
  map_comp : ∀ {i j k} (f : S.Hom i j) (g : S.Hom j k) (x : obj i),
    map (S.comp f g) x = map g (map f x)

structure Weight (S : Shape.{u,v}) where
  obj : S.Obj → Type u
  map : {i j : S.Obj} → S.Hom i j → obj j → obj i
  map_id : ∀ j x, map (S.id j) x = x
  map_comp : ∀ {i j k} (f : S.Hom i j) (g : S.Hom j k) (x : obj k),
    map (S.comp f g) x = map f (map g x)

variable {S : Shape.{u,v}}

abbrev Terms (W : Weight S) (D : SetDiagram S) := Σ j : S.Obj, W.obj j × D.obj j

inductive Related (W : Weight S) (D : SetDiagram S) : Terms W D → Terms W D → Prop
  | step {i j : S.Obj} (f : S.Hom i j) (w : W.obj j) (x : D.obj i) :
      Related W D ⟨i, W.map f w, x⟩ ⟨j, w, D.map f x⟩

abbrev WeightedColim (W : Weight S) (D : SetDiagram S) := Quot (Related W D)

def tag {W : Weight S} {D : SetDiagram S} (j : S.Obj) (w : W.obj j) (x : D.obj j) :
    WeightedColim W D := Quot.mk _ ⟨j, w, x⟩

def tag_step {W : Weight S} {D : SetDiagram S} {i j : S.Obj}
    (f : S.Hom i j) (w : W.obj j) (x : D.obj i) :
    tag (W := W) (D := D) i (W.map f w) x = tag j w (D.map f x) :=
  Quot.sound (Related.step f w x)

def products (P Q : SetDiagram S) : SetDiagram S where
  obj j := P.obj j × Q.obj j
  map f x := (P.map f x.1, Q.map f x.2)
  map_id j x := by simp only [P.map_id, Q.map_id]
  map_comp f g x := by simp only [P.map_comp, Q.map_comp]

def sums (P Q : SetDiagram S) : SetDiagram S where
  obj j := P.obj j ⊕ Q.obj j
  map f := Sum.map (P.map f) (Q.map f)
  map_id j x := by cases x <;> simp [Sum.map, P.map_id, Q.map_id]
  map_comp f g x := by cases x <;> simp [Sum.map, P.map_comp, Q.map_comp]

def compare {W : Weight S} (P Q : SetDiagram S) :
    WeightedColim W (products P Q) → WeightedColim W P × WeightedColim W Q :=
  Quot.lift (fun ⟨j, w, p, q⟩ => (tag j w p, tag j w q)) (by
    intro a b h
    cases h with
    | step f w x => exact Prod.ext (tag_step f w x.1) (tag_step f w x.2))

def leftView {W : Weight S} (P Q : SetDiagram S) :
    WeightedColim W (sums P Q) → Option (WeightedColim W P) :=
  Quot.lift (fun ⟨j, w, x⟩ => Sum.elim (fun p => some (tag j w p)) (fun _ => none) x) (by
    intro a b h
    cases h with
    | step f w x =>
      cases x with
      | inl p => exact congrArg some (tag_step f w p)
      | inr q => rfl)

def rightView {W : Weight S} (P Q : SetDiagram S) :
    WeightedColim W (sums P Q) → Option (WeightedColim W Q) :=
  Quot.lift (fun ⟨j, w, x⟩ => Sum.elim (fun _ => none) (fun q => some (tag j w q)) x) (by
    intro a b h
    cases h with
    | step f w x =>
      cases x with
      | inl p => rfl
      | inr q => exact congrArg some (tag_step f w q))

/-- The condition imposed by the two-element observer for all diagrams of this weight. -/
def UniformSquares (W : Weight S) : Prop :=
  ∀ P : SetDiagram S,
    (∀ a b, compare (W := W) P P a = compare P P b → a = b) ∧
    (∀ y, ∃ x, compare (W := W) P P x = y)

def unitDiagram (S : Shape.{u,v}) : SetDiagram S where
  obj _ := PUnit
  map _ := id
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- All the observers of the full subcategory: for sets of size two, the condition is
`UniformSquares`; for size one it is automatic, and size zero asks that the weighted
colimit of the constant singleton diagram be a singleton. -/
def UniformAbsolute (W : Weight S) : Prop :=
  UniformSquares W ∧ ∃ z : WeightedColim W (unitDiagram S), ∀ z', z' = z

/-- A class of weights of fixed object and morphism universes. The obstruction works
for every choice of those universes. -/
abbrev WeightClass := ∀ (S : Shape.{u,v}), Weight S → Prop

def ClosedUnder (Φ : WeightClass.{u, v}) (P : Type u → Prop) : Prop :=
  ∀ (S : Shape.{u,v}) (W : Weight S) (D : SetDiagram S),
    Φ S W → (∀ j, P (D.obj j)) → P (WeightedColim W D)

def IsoClosed (P : Type u → Prop) : Prop :=
  ∀ (X Y : Type u) (f : X → Y) (g : Y → X),
    (∀ x, g (f x) = x) → (∀ y, f (g y) = y) → P X → P Y

def InClosure (Φ : WeightClass.{u, v}) (X : Type u) : Prop :=
  ∀ (P : Type u → Prop), (∀ Y, SmallSet Y → P Y) → IsoClosed P → ClosedUnder Φ P → P X

theorem main : DenseInclusion.{u} ∧
    ∀ Φ : WeightClass.{u,v},
      (∀ S (W : Weight S), Φ S W → UniformAbsolute W) →
      ¬ (∀ X : Type u, InClosure Φ X) := by
  sorry

end OMA.S_mo_394527
