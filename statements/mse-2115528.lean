import Mathlib

/-!
# 2a + 3b + 6c = 0 gives a root of ax² + bx + c in [0, 1]

The question: if `a, b, c` are real numbers with `2a + 3b + 6c = 0`, prove that `ax² + bx + c = 0` has a solution in `[0, 1]`.

Source: https://math.stackexchange.com/questions/2115528
-/

namespace OMA.S_mse_2115528

theorem main : ∀ a b c : ℝ, 2 * a + 3 * b + 6 * c = 0 → ∃ x ∈ Set.Icc (0 : ℝ) 1, a * x ^ 2 + b * x + c = 0 := by
  sorry

end OMA.S_mse_2115528
