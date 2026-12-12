import Mathlib

/-!
# 4x³ + 4x − 6 has exactly one real root

The question: show that `f(x) = 4x³ + 4x − 6` has exactly one real root. `f(0) < 0 < f(1)` gives a root; two roots `y, c` would give `(y − c)(4(y² + yc + c²) + 4) = 0` with the second factor positive.

Source: https://math.stackexchange.com/questions/2965499
-/

namespace OMA.S_mse_2965499

theorem main : ∃! x : ℝ, 4 * x ^ 3 + 4 * x - 6 = 0 := by
  sorry

end OMA.S_mse_2965499
