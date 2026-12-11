import Mathlib

/-!
# The only subgroup of its order is normal

The question: if `G` has exactly one subgroup `H` of order `k`, prove that `H` is normal in `G`. For `g ∈ G`, the conjugate `gHg⁻¹` is a subgroup with the same order as `H`, so it equals `H`; hence `g h g⁻¹ ∈ H` for every `h ∈ H`.

Source: https://math.stackexchange.com/questions/2687352
-/

namespace OMA.S_mse_2687352

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), (∀ K : Subgroup G, Nat.card K = Nat.card H → K = H) → H.Normal := by
  sorry

end OMA.S_mse_2687352
