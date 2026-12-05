import Mathlib

/-!
# A unique element of order 2 lies in the center

The question: prove that if a group contains exactly one element of order `2`, then that element is in the center of the group. Stated as: if `x` has order `2` and every element of order `2` equals `x`, then `gx = xg` for all `g`. Conjugation preserves order, so `gxg⁻¹` has order `2`, hence `gxg⁻¹ = x`.

Source: https://math.stackexchange.com/questions/821309
-/

namespace OMA.S_mse_821309

theorem main : ∀ (G : Type) [Group G] (x : G), orderOf x = 2 → (∀ y : G, orderOf y = 2 → y = x) → ∀ g : G, g * x = x * g := by
  sorry

end OMA.S_mse_821309
