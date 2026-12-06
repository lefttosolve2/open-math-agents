import Mathlib

/-!
# In a triangle, cos²A + cos²B + cos²C ≥ 3/4

The question (part 1): in a triangle `ABC`, prove `cos²A + cos²B + cos²C ≥ 3/4`. Stated for all reals `A, B, C` with `A + B + C = π` (positivity of the angles is not needed). With `C = π − (A + B)`, `cos²A + cos²B + cos²C − 3/4 = (cos C − cos(A − B)/2)² + sin²(A − B)/4`.

Source: https://math.stackexchange.com/questions/1419652
-/

namespace OMA.S_mse_1419652

theorem main : ∀ A B C : ℝ, A + B + C = Real.pi → Real.cos A ^ 2 + Real.cos B ^ 2 + Real.cos C ^ 2 ≥ 3 / 4 := by
  sorry

end OMA.S_mse_1419652
