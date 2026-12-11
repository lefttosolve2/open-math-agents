import Mathlib

/-!
# In a group, (πσ)² = π²σ² implies πσ = σπ

The question: for elements `π, σ` of a group with `(πσ)² = π²σ²`, show that `πσ = σπ`. Writing out `πσπσ = ππσσ` and cancelling `π` on the left and `σ` on the right gives `σπ = πσ`.

Source: https://math.stackexchange.com/questions/885821
-/

namespace OMA.S_mse_885821

theorem main : ∀ (G : Type) [Group G] (p s : G), (p * s) ^ 2 = p ^ 2 * s ^ 2 → p * s = s * p := by
  sorry

end OMA.S_mse_885821
