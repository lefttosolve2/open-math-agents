import Mathlib

/-! Minkowski, “Freeness of the action of the ground monoid in a monoidal
category”, https://mathoverflow.net/questions/390428 (April 2021). The edit
asks for sufficient conditions reproducing the nonzero-vector phenomenon over
a field; the zero morphism must be excluded, as noted by Maxime Ramzi. We
give such conditions on the category alone: tensor is biadditive and each
nonzero endomorphism of the tensor unit is invertible. The objects are
arbitrary, in particular the source can be the tensor unit. -/

namespace OMA.S_mo_390428

open CategoryTheory MonoidalCategory

theorem main : ∀ {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C], (∀ s : 𝟙_ C ⟶ 𝟙_ C, s ≠ 0 → IsIso s) →
    ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 → ∀ s : 𝟙_ C ⟶ 𝟙_ C,
    (ρ_ X).inv ≫ (f ⊗ₘ s) ≫ (ρ_ Y).hom = f → s = 𝟙 (𝟙_ C) := by sorry

end OMA.S_mo_390428
