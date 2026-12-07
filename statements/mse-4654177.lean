import Mathlib

/-!
# √((x + 1)/(x³ − x²)) = (1/x + 1)/√(x² − 1)

The question: prove `√((x + 1)/(x³ − x²)) = (1/x + 1)/√(x² − 1)`. Stated wherever the right side is defined with a non-zero denominator, `|x| > 1`. Both sides are non-negative there (`1/x + 1 ≥ 0`), and the squares agree: `(1/x + 1)²/(x² − 1) = (x + 1)²/(x²(x − 1)(x + 1)) = (x + 1)/(x³ − x²)`.

Source: https://math.stackexchange.com/questions/4654177
-/

namespace OMA.S_mse_4654177

theorem main : ∀ x : ℝ, 1 < |x| → Real.sqrt ((x + 1) / (x ^ 3 - x ^ 2)) = (1 / x + 1) / Real.sqrt (x ^ 2 - 1) := by
  sorry

end OMA.S_mse_4654177
