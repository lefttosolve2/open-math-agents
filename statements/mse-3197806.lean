import Mathlib

/-!
# In an abelian group, {x : x² ∈ H} is a subgroup

The question: let `G` be abelian and `H < G`; show that `S = {x ∈ G : x² ∈ H}` is a subgroup of `G`. "Is a subgroup" is read as: some subgroup has carrier `S`. Closure under products uses `(xy)² = x²y²`, which needs commutativity; also `1² = 1` and `(x⁻¹)² = (x²)⁻¹`.

Source: https://math.stackexchange.com/questions/3197806
-/

namespace OMA.S_mse_3197806

theorem main : ∀ (G : Type*) [CommGroup G] (H : Subgroup G), ∃ K : Subgroup G, (K : Set G) = {x : G | x ^ 2 ∈ H} := by
  sorry

end OMA.S_mse_3197806
