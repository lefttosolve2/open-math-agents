import Mathlib

/-!
# In a finite abelian group, the product x of all elements satisfies x² = e

The question: if `G` is a finite abelian group and `a₁, …, aₙ` are all its elements, show that `x = a₁a₂⋯aₙ` satisfies `x² = e`. Inversion permutes `G`, so `x = ∏ aᵢ⁻¹ = x⁻¹`; equivalently `x² = ∏ aᵢ⁻¹ · ∏ aᵢ = ∏ (aᵢ⁻¹aᵢ) = e`.

Source: https://math.stackexchange.com/questions/768246
-/

namespace OMA.S_mse_768246

theorem main : ∀ (G : Type) [CommGroup G] [Fintype G], (∏ x : G, x) ^ 2 = 1 := by
  sorry

end OMA.S_mse_768246
