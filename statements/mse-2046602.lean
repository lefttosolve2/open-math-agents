import Mathlib

/-!
# The product HK of normal subgroups is a subgroup

The question asks to prove that `HK ≤ G` when `H` and `K` are normal subgroups of `G`.
Formalized here: for normal subgroups `H K`, there is a subgroup `L` of `G` whose elements are exactly the products `h * k` with `h ∈ H`, `k ∈ K`.

Source: https://math.stackexchange.com/questions/2046602
-/

namespace OMA.S_mse_2046602

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal], ∃ L : Subgroup G, ∀ x : G, x ∈ L ↔ ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
  sorry

end OMA.S_mse_2046602
