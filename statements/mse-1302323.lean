import Mathlib

/-!
# x_{n+1} = (2x_n^2 + 4x_n - 2)/(2x_n + 3) with x_1 = 3 stays above 2

The question asks to prove by induction that `x_n > 2` for all `n`, where `x_1 = 3` and `x_{n+1} = (2x_n² + 4x_n - 2)/(2x_n + 3)`.
Formalized here for a real sequence and every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1302323
-/

namespace OMA.S_mse_1302323

theorem main : ∀ x : ℕ → ℝ, x 1 = 3 → (∀ n : ℕ, 1 ≤ n → x (n + 1) = (2 * x n ^ 2 + 4 * x n - 2) / (2 * x n + 3)) → ∀ n : ℕ, 1 ≤ n → 2 < x n := by
  sorry

end OMA.S_mse_1302323
