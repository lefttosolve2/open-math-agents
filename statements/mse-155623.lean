import Mathlib

/-!
# x²y/(x² + y²), with value 0 at the origin, is continuous at (0, 0)

The question: prove or disprove that `f(x, y) = x²y/(x² + y²)`, `f(0, 0) = 0`, is continuous at `(0, 0)`. It is continuous; Lean's `t/0 = 0` gives exactly the value `0` at the origin. `|x²y/(x² + y²)| ≤ |y|`, which tends to `0`.

Source: https://math.stackexchange.com/questions/155623
-/

namespace OMA.S_mse_155623

theorem main : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) (0, 0) := by
  sorry

end OMA.S_mse_155623
