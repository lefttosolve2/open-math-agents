import Mathlib

/-!
# 1 + |x+y| >= (1+|x|)/(1+|y|)

The question asks to show `1 + ‖x+y‖ ≥ (1+‖x‖)/(1+‖y‖)` for `x, y ∈ ℝ^n`.
Formalized here for `x, y : EuclideanSpace ℝ (Fin n)` with the Euclidean norm.

Source: https://math.stackexchange.com/questions/926606
-/

namespace OMA.S_mse_926606

theorem main : ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)), (1 + ‖x‖) / (1 + ‖y‖) ≤ 1 + ‖x + y‖ := by
  sorry

end OMA.S_mse_926606
