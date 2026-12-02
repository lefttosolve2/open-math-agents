import Mathlib

/-!
# The commutator identity [x, y][y, x] = 1

The question asks for a proof that `[x, y][y, x] = 1`, where `[x, y] = x⁻¹ y⁻¹ x y`.
Formalized here: `(x⁻¹ y⁻¹ x y)(y⁻¹ x⁻¹ y x) = 1` in any group.

Source: https://math.stackexchange.com/questions/2942391
-/

namespace OMA.S_mse_2942391

theorem main : ∀ (G : Type) [Group G] (x y : G), (x⁻¹ * y⁻¹ * x * y) * (y⁻¹ * x⁻¹ * y * x) = 1 := by
  sorry

end OMA.S_mse_2942391
