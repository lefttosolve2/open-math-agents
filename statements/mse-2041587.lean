import Mathlib

/-!
# a_n = (2n+1)/(n-1)² decreases monotonically

The question asks to show that `a_n = (2n+1)/(n-1)²` decreases monotonically.
Formalized here: `a_{n+1} < a_n` for every natural `n ≥ 2`.

Source: https://math.stackexchange.com/questions/2041587
-/

namespace OMA.S_mse_2041587

theorem main : ∀ n : ℕ, 2 ≤ n → (2 * ((n : ℝ) + 1) + 1) / (((n : ℝ) + 1) - 1) ^ 2 < (2 * (n : ℝ) + 1) / ((n : ℝ) - 1) ^ 2 := by
  sorry

end OMA.S_mse_2041587
