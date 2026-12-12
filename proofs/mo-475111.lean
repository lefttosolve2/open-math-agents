import OMAStatements.S_mo_475111
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_475111.main := by
  intro C _ _ M μ η₁ η₂ h1 h2
  have ue : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := unitors_equal
  have a : (𝟙_ C ◁ η₂) ≫ (η₁ ▷ M) ≫ μ = (λ_ (𝟙_ C)).hom ≫ η₂ := by
    rw [h1, leftUnitor_naturality]
  have b : (η₁ ▷ 𝟙_ C) ≫ (M ◁ η₂) ≫ μ = (ρ_ (𝟙_ C)).hom ≫ η₁ := by
    rw [h2, rightUnitor_naturality]
  have c : (𝟙_ C ◁ η₂) ≫ (η₁ ▷ M) = (η₁ ▷ 𝟙_ C) ≫ (M ◁ η₂) := whisker_exchange _ _
  rw [← Category.assoc, c, Category.assoc, b, ue] at a
  exact ((cancel_epi (ρ_ (𝟙_ C)).hom).mp a)
