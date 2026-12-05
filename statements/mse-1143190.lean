import Mathlib

/-!
# n² + 4n + 3 is not prime for positive integers n

The question asks to prove that for every positive integer `n`, `n² + 4n + 3` is not prime.

Source: https://math.stackexchange.com/questions/1143190
-/

namespace OMA.S_mse_1143190

theorem main : ∀ n : ℕ, 0 < n → ¬ (n ^ 2 + 4 * n + 3).Prime := by
  sorry

end OMA.S_mse_1143190
