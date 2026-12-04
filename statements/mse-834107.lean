import Mathlib

/-!
# 3^n > 2n^2 + 3n for n ≥ 4

The question asks to prove `3^n > 2n^2 + 3n` for natural numbers `n ≥ 4`.
Formalized over ℕ with the hypothesis `4 ≤ n`.

Source: https://math.stackexchange.com/questions/834107
-/

namespace OMA.S_mse_834107

theorem main : ∀ n : ℕ, 4 ≤ n → 2 * n ^ 2 + 3 * n < 3 ^ n := by
  sorry

end OMA.S_mse_834107
