import Mathlib

/-!
# Are monomorphisms between algebraic spaces representable?

Source: https://mathoverflow.net/questions/155219
See also https://stacks.math.columbia.edu/tag/0B89.
Credit: @xstreck1
-/

namespace OMA.S_mo_155219

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- An algebraic space on the big étale site has representable diagonal and
admits a representable étale cover by a scheme. -/
def IsAlgebraicSpace (F : Sheaf Scheme.etaleTopology.{u} (Type u)) : Prop :=
  yoneda.relativelyRepresentable (prod.lift (𝟙 F.obj) (𝟙 F.obj)) ∧
  ∃ (U : Scheme.{u}) (atlas : yoneda.obj U ⟶ F.obj),
    MorphismProperty.presheaf (C := Scheme.{u}) @Etale atlas ∧
    Presheaf.IsLocallySurjective Scheme.etaleTopology atlas

/-- The source asks equivalently whether an algebraic space admitting a
monomorphism to a scheme is itself represented by a scheme. -/
theorem main :
    ∀ (F : Sheaf Scheme.etaleTopology.{u} (Type u)), IsAlgebraicSpace F →
    ∀ (X : Scheme.{u}) (f : F.obj ⟶ yoneda.obj X), Mono f → F.obj.IsRepresentable := by
  sorry

end OMA.S_mo_155219
