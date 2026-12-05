import Mathlib

/-!
# Points on y = -(x+1)^2 + 4 at distance sqrt 14 from (-1, 2)

The question asks for the points on the curve `y = -(x+1)² + 4` whose distance to `(-1, 2)` is `√14`.
Formalized here: a point `(x, y)` is on the curve at that distance iff `x = -1 ± √5` and `y = -1`.

Source: https://math.stackexchange.com/questions/2430658
-/

namespace OMA.S_mse_2430658

theorem main : ∀ x y : ℝ, (y = -(x + 1) ^ 2 + 4 ∧ Real.sqrt ((x + 1) ^ 2 + (y - 2) ^ 2) = Real.sqrt 14) ↔ ((x = -1 + Real.sqrt 5 ∨ x = -1 - Real.sqrt 5) ∧ y = -1) := by
  sorry

end OMA.S_mse_2430658
