import Mathlib

/-!
# Independent factors and the universal ordered value object

Source: https://mathoverflow.net/questions/156881
Credit: @czm111111

The question asks for a categorical analogue, particularly what
three factors do. This is an algebraic version with a solvability
assumption. Each of three axes through a base point must meet every
indifference class. No such assumption is made at other points.
The product can have arbitrary additional factors. Neither a scalar
score nor a topology is supplied. Even completeness of the preorder
is unnecessary.

Take as values the principal lower contours, ordered by inclusion.
Independence is equivalent to a unique ordered cancellative
commutative monoid structure on these values that represents every
binary cut by addition. For a finite product this gives the sum of
the separate axis scores by peeling off one coordinate at a time.

The quotient is universal for normalized additive ratings, and the
construction lifts diagrams functorially. Taking the indexing category
to be an opposite category gives the presheaf formulation. The last
clause tests the need for three axes with a continuous two-factor
example, even with solvability at every background.
-/

noncomputable section
open scoped Classical
open CategoryTheory

namespace OMA.S_mo_156881

universe u v w t

structure System where
  I : Type u
  X : I → Type v
  base : ∀ i, X i
  R : (∀ i, X i) → (∀ i, X i) → Prop
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z

namespace System
variable (D : System.{u,v})

abbrev P := ∀ i, D.X i

def mix (s : Set D.I) (x y : D.P) : D.P := fun i => if i ∈ s then x i else y i

def cut (s : Set D.I) (x : D.P) := D.mix s x D.base

def Independent : Prop :=
  ∀ s x y b c, D.R (D.mix s x b) (D.mix s y b) ↔ D.R (D.mix s x c) (D.mix s y c)

def lower (x : D.P) : Set D.P := {y | D.R y x}

abbrev V := Set.range D.lower

def q (x : D.P) : D.V := ⟨D.lower x, x, rfl⟩

def Full (i : D.I) := Function.Surjective (fun x => D.q (D.cut {i} x))

def Three : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ D.Full i ∧ D.Full j ∧ D.Full k

structure Law (a : D.V → D.V → D.V) : Prop where
  unit : ∀ x, a (D.q D.base) x = x
  comm : ∀ x y, a x y = a y x
  assoc : ∀ x y z, a (a x y) z = a x (a y z)
  translate : ∀ x y z, a x z ≤ a y z ↔ x ≤ y
  split : ∀ s x, D.q x = a (D.q (D.cut s x)) (D.q (D.cut sᶜ x))

def Universal (a : D.V → D.V → D.V) : Prop :=
  ∀ {A : Type w} [PartialOrder A] (e : A) (add : A → A → A) (r : D.P → A),
    (∀ x y, D.R x y → r x ≤ r y) → r D.base = e →
    (∀ s x, r x = add (r (D.cut s x)) (r (D.cut sᶜ x))) →
    ∃! h : D.V → A, Monotone h ∧ h (D.q D.base) = e ∧
      (∀ x y, h (a x y) = add (h x) (h y)) ∧ (∀ x, h (D.q x) = r x) ∧
      (Function.Injective h ↔ ∀ x y, r x = r y → D.q x = D.q y)

def Arrow (E : System.{u,v}) (f : D.P → E.P) : Prop :=
  (∀ x y, D.R x y → E.R (f x) (f y)) ∧ f D.base = E.base ∧
    ∀ s, ∃ t, ∀ x y, f (D.mix s x y) = E.mix t (f x) (f y)

end System

structure Diagram (C : Type t) [Category.{w} C] where
  obj : C → System.{u,v}
  map : ∀ {i j : C}, (i ⟶ j) → (obj i).P → (obj j).P
  ident : ∀ i x, map (𝟙 i) x = x
  comp : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k) x, map (f ≫ g) x = map g (map f x)
  good : ∀ {i j} (f : i ⟶ j), (obj i).Arrow (obj j) (map f)

def Natural {C : Type t} [Category.{w} C] (D : Diagram.{u,v,w,t} C)
    (a : ∀ i, (D.obj i).V → (D.obj i).V → (D.obj i).V)
    (h : ∀ {i j}, (i ⟶ j) → (D.obj i).V → (D.obj j).V) : Prop :=
  (∀ i x, h (𝟙 i) x = x) ∧
  (∀ {i j k} (f : i ⟶ j) (g : j ⟶ k) x, h (f ≫ g) x = h g (h f x)) ∧
  ∀ {i j} (f : i ⟶ j), Monotone (h f) ∧
    h f ((D.obj i).q (D.obj i).base) = (D.obj j).q (D.obj j).base ∧
    (∀ x y, h f (a i x y) = a j (h f x) (h f y)) ∧
    ∀ x, h f ((D.obj i).q x) = (D.obj j).q (D.map f x)

def two (x y : ℝ) := x + y + max 0 (min x y)

theorem main :
    (∀ D : System.{u,v}, D.Three →
      (D.Independent ↔ ∃! a, D.Law a) ∧
      (∀ a, D.Law a → D.Universal.{u,v,w} a)) ∧
    (∀ {C : Type t} [Category.{w} C] (D : Diagram.{u,v,w,t} C)
      (a : ∀ i, (D.obj i).V → (D.obj i).V → (D.obj i).V),
      (∀ i, (D.obj i).Three) → (∀ i, (D.obj i).Law (a i)) → ∃! h, Natural D a h) ∧
    (Continuous (fun p : ℝ × ℝ => two p.1 p.2) ∧
      (∀ x, StrictMono (two x) ∧ Function.Surjective (two x) ∧
        StrictMono (fun y => two y x) ∧ Function.Surjective (fun y => two y x)) ∧
      ∀ {A : Type w} [AddCancelCommMonoid A] (f g : ℝ → A),
        ¬ ∀ x y z t, two x y = two z t ↔ f x + g y = f z + g t) := by
  sorry

end OMA.S_mo_156881
end
