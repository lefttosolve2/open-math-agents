import Mathlib

/-!
# ABC = I with A and C invertible gives B = A⁻¹C⁻¹

If `A` and `C` are invertible matrices and `ABC = I`, then `B = A⁻¹ C⁻¹`.

Source: https://math.stackexchange.com/questions/2630499
-/

namespace OMA.S_mse_2630499

theorem main : ∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → IsUnit C.det → A * B * C = 1 → B = A⁻¹ * C⁻¹ := by
  sorry

end OMA.S_mse_2630499
