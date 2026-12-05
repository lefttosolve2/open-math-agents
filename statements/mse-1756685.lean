import Mathlib

/-!
# n^(2n+1) ≥ (n+1)^(n+1) (n-1)^n

The question: for natural numbers `n ≥ 1`, prove `n^(2n+1) ≥ (n+1)^(n+1) (n-1)^n`.

Source: https://math.stackexchange.com/questions/1756685
-/

namespace OMA.S_mse_1756685

theorem main : ∀ n : ℕ, 1 ≤ n → (n + 1) ^ (n + 1) * (n - 1) ^ n ≤ n ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_1756685
