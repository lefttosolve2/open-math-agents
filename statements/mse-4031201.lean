import Mathlib

/-!
# If n > 0 is a perfect square, then n + 4 is not a perfect square

The question: prove that for any integer `n > 0` that is a perfect square, `n + 4` is not a perfect square. If `a² + 4 = b²` with `a ≥ 1`, then `a < b < a + 2`, so `b = a + 1` and `2a + 1 = 4`, which has no integer solution.

Source: https://math.stackexchange.com/questions/4031201
-/

namespace OMA.S_mse_4031201

theorem main : ∀ n : ℕ, 0 < n → IsSquare n → ¬ IsSquare (n + 4) := by
  sorry

end OMA.S_mse_4031201
