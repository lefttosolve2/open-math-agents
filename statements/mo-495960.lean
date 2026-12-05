import Mathlib
/-! # Conditions on the unit and coünit of a geometric morphism
https://mathoverflow.net/questions/495960

A general categorical answer to one of the missing questions: the counit of
an adjunction is componentwise epic exactly when its right adjoint is
faithful. This applies in particular to the inverse/direct-image
adjunction of a geometric morphism. -/
namespace OMA.S_mo_495960
open CategoryTheory
universe v₁ v₂ u₁ u₂

theorem main : ∀ {E : Type u₁} {F : Type u₂} [Category.{v₁} E] [Category.{v₂} F]
    (L : E ⥤ F) (R : F ⥤ E) (a : L ⊣ R),
    (∀ Y, Epi (a.counit.app Y)) ↔ R.Faithful := by sorry
end OMA.S_mo_495960
