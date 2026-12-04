import Mathlib

/-!
# The determinant of X when 8GX = XXᵀ

The question asks for `det X` when `8GX = XXᵀ` with `G = [[5, 4], [3, 2]]`.
Formalized here for real `2 × 2` matrices: taking determinants gives `det X ∈ {0, -128}`.

Source: https://math.stackexchange.com/questions/377162
-/

namespace OMA.S_mse_377162

theorem main : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, ((8 : ℝ) • !![(5 : ℝ), 4; 3, 2]) * X = X * X.transpose → X.det = 0 ∨ X.det = -128 := by
  sorry

end OMA.S_mse_377162
