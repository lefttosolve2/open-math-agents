import Mathlib

/-!
# sin⁴θ + cos⁴θ = 1 − 2 sin²θ cos²θ

The question: prove `sin⁴θ + cos⁴θ = 1 − 2 sin²θ cos²θ`. Square `sin²θ + cos²θ = 1`: `sin⁴θ + 2 sin²θ cos²θ + cos⁴θ = 1`.

Source: https://math.stackexchange.com/questions/1217039
-/

namespace OMA.S_mse_1217039

theorem main : ∀ θ : ℝ, Real.sin θ ^ 4 + Real.cos θ ^ 4 = 1 - 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
  sorry

end OMA.S_mse_1217039
