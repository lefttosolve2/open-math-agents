import Mathlib

/-!
# For a real 5 × 5 matrix A, A⁴ + I ≠ 0

The question: let `A ∈ ℝ^{5×5}`; prove `A⁴ + I ≠ 0`. If `A⁴ = −I`, taking determinants gives `(det A)⁴ = (−1)⁵ = −1`, impossible for a real number.

Source: https://math.stackexchange.com/questions/3153833
-/

namespace OMA.S_mse_3153833

theorem main : ∀ A : Matrix (Fin 5) (Fin 5) ℝ, A ^ 4 + 1 ≠ 0 := by
  sorry

end OMA.S_mse_3153833
