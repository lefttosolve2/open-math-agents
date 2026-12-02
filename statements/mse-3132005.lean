import Mathlib

/-!
# The union of [1/n, 1] over n is (0, 1]

The question asks for a proof that `⋃_{n ∈ ℕ} [1/n, 1] = (0, 1]`.
Formalized here: with `n` running over `ℕ` and the interval `[1/(n+1), 1]`.

Source: https://math.stackexchange.com/questions/3132005
-/

namespace OMA.S_mse_3132005

theorem main : (⋃ n : ℕ, Set.Icc (1 / ((n : ℝ) + 1)) 1) = Set.Ioc 0 1 := by
  sorry

end OMA.S_mse_3132005
