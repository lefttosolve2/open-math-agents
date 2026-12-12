import Mathlib

/-!
# n² + 5n - 12 = 0 implies n³ = 37n - 60

The question asks how to deduce `n³ = 37n - 60` from `n² + 5n - 12 = 0`.
Formalized here for real `n`.

Source: https://math.stackexchange.com/questions/1270986
-/

namespace OMA.S_mse_1270986

theorem main : ∀ n : ℝ, n ^ 2 + 5 * n - 12 = 0 → n ^ 3 = 37 * n - 60 := by
  sorry

end OMA.S_mse_1270986
