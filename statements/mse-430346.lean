import Mathlib

/-!
# The functions 3, 3 sin² t and 4 cos² t are linearly dependent

The question: are `x₁(t) = 3`, `x₂(t) = 3 sin² t`, `x₃(t) = 4 cos² t` linearly independent (as real functions on `ℝ`)? No. Stated: the family is not linearly independent over `ℝ`; indeed `4·x₁ − 4·x₂ − 3·x₃ = 12 − 12(sin² t + cos² t) = 0`.

Source: https://math.stackexchange.com/questions/430346
-/

namespace OMA.S_mse_430346

theorem main : ¬ LinearIndependent ℝ ![fun _ : ℝ => (3 : ℝ), fun t : ℝ => 3 * Real.sin t ^ 2, fun t : ℝ => 4 * Real.cos t ^ 2] := by
  sorry

end OMA.S_mse_430346
