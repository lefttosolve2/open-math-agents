import Mathlib

/-!
# If x² ∈ H for every x ∈ G, then H is normal and G/H is abelian

The question: `H` is a subgroup of `G` with `x² ∈ H` for every `x ∈ G`; prove that `H` is normal in `G` and `G/H` is abelian. The quotient is stated under the normality instance. `ghg⁻¹ = (gh)²·h⁻¹·(g⁻¹)²`, and `(xy)⁻¹(yx) = (y⁻¹x⁻¹)²·(xy²x⁻¹)·x²`.

Source: https://math.stackexchange.com/questions/3445300
-/

namespace OMA.S_mse_3445300

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), (∀ x : G, x ^ 2 ∈ H) → H.Normal ∧ ∀ [H.Normal], ∀ a b : G ⧸ H, a * b = b * a := by
  sorry

end OMA.S_mse_3445300
