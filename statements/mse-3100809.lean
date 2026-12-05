import Mathlib

/-!
# n/(2n+1) < √(n²+n) - n < 1/2

The question: prove `n/(2n+1) < √(n² + n) - n < 1/2` for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/3100809
-/

namespace OMA.S_mse_3100809

theorem main : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / (2 * n + 1) < Real.sqrt ((n : ℝ) ^ 2 + n) - n ∧ Real.sqrt ((n : ℝ) ^ 2 + n) - n < 1 / 2 := by
  sorry

end OMA.S_mse_3100809
