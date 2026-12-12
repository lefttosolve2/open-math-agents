import Mathlib

/-!
# A transfer principle for condensed mathematics

Source https://mathoverflow.net/questions/481366 (Hanano).
Formalization by Lozio.

We give a class of implications that transfer in both directions. Use a
category D of sorts and arrows. A diagram in sets or condensed sets gives
a meaning to every sort and arrow. We allow equations, monomorphisms,
epimorphisms, specified limit cones (even infinite ones) and inclusions
of images as constraints in both the hypotheses and the conclusion.

In particular, product sorts and equations encode algebraic operations
and identities. Equalizers cut out systems of equations. Comparing the
images of projections from their solution objects expresses implications
between existential conditions. Witnesses in condensed sets are local,
as in the internal interpretation of existence.

This gives a sufficient principle for transferring theorems. The examples
in the question motivate a general principle and are not assumed to be
expressible in this fragment.
-/

namespace OMA.S_mo_481366

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

/-- Each value of f is locally a value of g, with no global choice of lift. -/
def ImageBelow {C : Type*} [Category* C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∃ (R : C) (p : R ⟶ X) (q : R ⟶ Y), Epi p ∧ p ≫ f = q ≫ g

structure Conditions (D : Type v) [Category.{w} D] where
  equations : ∀ {X Y : D}, (X ⟶ Y) → (X ⟶ Y) → Prop
  monos : MorphismProperty D
  epis : MorphismProperty D
  images : ∀ {X Y Z : D}, (X ⟶ Z) → (Y ⟶ Z) → Prop
  cones : ∀ {I : Type (u+1)} [SmallCategory I] {K : I ⥤ D}, Cone K → Prop

variable {D : Type v} [Category.{w} D]

def Models (P : Conditions.{u,v,w} D) {C : Type*} [Category* C] (F : D ⥤ C) : Prop :=
  (∀ {X Y : D} (f g : X ⟶ Y), P.equations f g → F.map f = F.map g) ∧
  (∀ {X Y : D} (f : X ⟶ Y), P.monos f → Mono (F.map f)) ∧
  (∀ {X Y : D} (f : X ⟶ Y), P.epis f → Epi (F.map f)) ∧
  (∀ {X Y Z : D} (f : X ⟶ Z) (g : Y ⟶ Z),
    P.images f g → ImageBelow (F.map f) (F.map g)) ∧
  (∀ {I : Type (u+1)} [SmallCategory I] {K : I ⥤ D} (c : Cone K),
    P.cones c → Nonempty (IsLimit (F.mapCone c)))

def Entails (C : Type*) [Category* C] (P Q : Conditions.{u,v,w} D) : Prop :=
  ∀ F : D ⥤ C, Models P F → Models Q F

theorem main :
    (∀ (P Q : Conditions.{u,v,w} D),
      Entails (Type (u+1)) P Q ↔ Entails CondensedSet.{u} P Q) ∧
    (∀ (X Y Z : CondensedSet.{u}) (f : X ⟶ Z) (g : Y ⟶ Z),
      ImageBelow f g ↔ ∀ (S : Stonean.{u}) (x : X.obj.obj (op S.compHaus)),
        ∃ y, f.hom.app (op S.compHaus) x = g.hom.app (op S.compHaus) y) := by
  sorry

end OMA.S_mo_481366
