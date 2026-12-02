import Mathlib
/-! # Can any radiciel morphism be presented as the composition of a universal homeomorphism with an immersion?
https://mathoverflow.net/questions/59173
-/
namespace OMA.S_mo_59173
open AlgebraicGeometry CategoryTheory
noncomputable def f := Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
theorem main : UniversallyInjective f ∧ ¬ ∃ (Z : Scheme) (g : Spec (.of ℚ) ⟶ Z) (i : Z ⟶ Spec (.of ℤ)), (topologically @IsHomeomorph).universally g ∧ IsImmersion i ∧ g ≫ i = f := by sorry
end OMA.S_mo_59173
