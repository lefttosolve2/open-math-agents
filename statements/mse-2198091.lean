import Mathlib

/-!
# sin²(a + b) + sin²(a − b) = 1 − cos 2a cos 2b

The question: prove `sin²(a + b) + sin²(a − b) = 1 − cos(2a) cos(2b)`. Expand with the addition formulas and `cos 2t = 2cos²t − 1`; the difference of the two sides is a combination of `sin²a + cos²a − 1` and `sin²b + cos²b − 1`.

Source: https://math.stackexchange.com/questions/2198091
-/

namespace OMA.S_mse_2198091

theorem main : ∀ a b : ℝ, Real.sin (a + b) ^ 2 + Real.sin (a - b) ^ 2 = 1 - Real.cos (2 * a) * Real.cos (2 * b) := by
  sorry

end OMA.S_mse_2198091
