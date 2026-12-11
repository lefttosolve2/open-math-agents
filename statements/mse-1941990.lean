import Mathlib

/-!
# The function 1/(x² + 1) is bounded

The question: prove that `f(x) = 1/(x² + 1)` is bounded on `ℝ`. Since `x² + 1 ≥ 1 > 0`, `0 < f(x) ≤ 1`, so `|f(x)| ≤ 1`.

Source: https://math.stackexchange.com/questions/1941990
-/

namespace OMA.S_mse_1941990

theorem main : ∃ M : ℝ, ∀ x : ℝ, |1 / (x ^ 2 + 1)| ≤ M := by
  sorry

end OMA.S_mse_1941990
