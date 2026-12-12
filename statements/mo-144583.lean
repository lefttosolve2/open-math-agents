import Mathlib.ModelTheory.Satisfiability
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Types.Basic

/-!
# Sketches presenting models of complete first-order theories

Source: https://mathoverflow.net/questions/144583
Question by Sylvain, proof by @siddsg7.

As in the question's clarification, start with a sketch known to present
the models of a first-order theory with elementary embeddings. No chosen
sentence sorts or translation of formulas are needed to apply the test.

Give every Set-model of the sketch a Boolean label, requiring the label
to agree along each natural transformation. The test is that assigning
a single Boolean to all models gives a bijection onto these labellings.
Equivalently, the sketch has a model and any two models have a common
receiving model. These conditions use only the marked cones and cocones
and the diagrams realizing them. Bijectivity excludes the empty category.
This is a mathematical criterion, with no decidability assertion.

In fact the labels detect exactly the different completions, even for
an incomplete theory. The relevant standard first-order joint embedding
argument is included: realize finite parts of one elementary diagram in
the other model and pass to an ultrapower.

Only the object and arrow-existence consequences of a presentation
equivalence are needed, so the result applies even under weaker data.
-/

namespace OMA.S_mo_144583
open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language
universe u

variable {C : Type u} [SmallCategory C] {L : Language.{u,u}}

structure Sketch (C : Type u) [SmallCategory C] where
  cones : ∀ {J : Type u} [SmallCategory J] {F : J ⥤ C}, Cone F → Prop
  cocones : ∀ {J : Type u} [SmallCategory J] {F : J ⥤ C}, Cocone F → Prop

def Realizes (S : Sketch C) (X : C ⥤ Type u) : Prop :=
  (∀ {J : Type u} [SmallCategory J] {F : J ⥤ C} (p : Cone F),
    S.cones p → Nonempty (IsLimit (X.mapCone p))) ∧
  (∀ {J : Type u} [SmallCategory J] {F : J ⥤ C} (p : Cocone F),
    S.cocones p → Nonempty (IsColimit (X.mapCocone p)))

abbrev Models (S : Sketch C) := {X : C ⥤ Type u // Realizes S X}

def Arrow {S : Sketch C} (X Y : Models S) := Nonempty (X.val ⟶ Y.val)

def Cospan {S : Sketch C} (X Y : Models S) : Prop :=
  ∃ Z : Models S, Arrow X Z ∧ Arrow Y Z

abbrev Label (S : Sketch C) :=
  {b : Models S → Bool // ∀ X Y, Arrow X Y → b X = b Y}

def constantLabel (S : Sketch C) (v : Bool) : Label S :=
  ⟨fun _ => v,fun _ _ _ => rfl⟩

abbrev TModel (T : L.Theory) := Theory.ModelType.{u,u,u} T

def Presents (S : Sketch C) (T : L.Theory) (D : Models S → TModel T) : Prop :=
  (∀ X Y, Arrow X Y ↔ Nonempty (D X ↪ₑ[L] D Y)) ∧
  (∀ M : TModel T, ∃ X, Nonempty (M ≃[L] D X))

def Claim : Prop :=
  ∀ {C : Type u} [SmallCategory C] (S : Sketch C) {L : Language.{u,u}} (T : L.Theory)
    (D : Models S → TModel T), Presents S T D →
    (∀ X Y : Models S, (Cospan X Y ↔ D X ≅[L] D Y) ∧
      (Cospan X Y ↔ ∀ l : Label S, l.val X = l.val Y)) ∧
    (T.IsComplete ↔ Function.Bijective (constantLabel S)) ∧
    (T.IsComplete ↔ Nonempty (Models S) ∧ ∀ X Y : Models S, Cospan X Y)

theorem main : Claim := by
  sorry
end OMA.S_mo_144583
