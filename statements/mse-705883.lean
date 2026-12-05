import Mathlib

/-!
# For 0 < a < b: a < √(ab) < b and √(ab) ≤ (a+b)/2

The question: suppose that `0 < a < b`. Prove that `a < √(ab) < b` and `√(ab) ≤ (a+b)/2`. Squares: `a² < ab < b²`, and `ab ≤ ((a+b)/2)²` because `((a+b)/2)² − ab = ((a−b)/2)² ≥ 0`.

Source: https://math.stackexchange.com/questions/705883
-/

namespace OMA.S_mse_705883

theorem main : ∀ a b : ℝ, 0 < a → a < b → a < Real.sqrt (a * b) ∧ Real.sqrt (a * b) < b ∧ Real.sqrt (a * b) ≤ (a + b) / 2 := by
  sorry

end OMA.S_mse_705883
