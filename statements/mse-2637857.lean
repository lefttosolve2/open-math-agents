import Mathlib

/-!
# cos(2π/x) ≤ 1 − 1/x² for x ≥ 2

The question: prove that for all real `x ≥ 2`, `cos(2π/x) ≤ 1 − 1/x²`.

Source: https://math.stackexchange.com/questions/2637857
-/

namespace OMA.S_mse_2637857

theorem main : ∀ x : ℝ, 2 ≤ x → Real.cos (2 * Real.pi / x) ≤ 1 - 1 / x ^ 2 := by
  sorry

end OMA.S_mse_2637857
