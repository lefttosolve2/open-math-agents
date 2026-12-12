import Mathlib

/-!
# If G \ H is finite for a proper subgroup H, then G is finite

The question asks: for a group `G` and a proper subgroup `H`, prove that if `G \ H` is finite then `G` is finite.

Source: https://math.stackexchange.com/questions/1176382
-/

namespace OMA.S_mse_1176382

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), H ≠ ⊤ → ((H : Set G)ᶜ).Finite → Finite G := by
  sorry

end OMA.S_mse_1176382
