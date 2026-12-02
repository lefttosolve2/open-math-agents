import Mathlib

/-!
# The image of a subgroup under a homomorphism is a subgroup

The question asks: to show that `f(H₁) ≤ G₂` when `H₁ ≤ G₁` and `f` is a homomorphism.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/4029562
-/

namespace OMA.S_mse_4029562

theorem main : ∀ (G1 G2 : Type) [Group G1] [Group G2] (f : G1 →* G2) (H : Subgroup G1), ∃ K : Subgroup G2, (K : Set G2) = f '' (H : Set G1) := by
  sorry

end OMA.S_mse_4029562
