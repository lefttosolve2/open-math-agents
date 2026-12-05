import Mathlib

/-!
# p_1 = 1, p_{n+1} + p_n/6 = (1/2)(5/6)^(n-1): p_n = (3/5)(5/6)ⁿ - 3(-1/6)ⁿ

The question asks to solve `p_{n+1} + p_n/6 = ½(5/6)^{n-1}` with `p₁ = 1`.
Formalized as the closed form `p_n = (3/5)(5/6)ⁿ - 3(-1/6)ⁿ` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1320529
-/

namespace OMA.S_mse_1320529

theorem main : ∀ p : ℕ → ℝ, p 1 = 1 → (∀ n, 1 ≤ n → p (n + 1) + p n / 6 = 1 / 2 * (5 / 6) ^ (n - 1)) → ∀ n, 1 ≤ n → p n = 3 / 5 * (5 / 6) ^ n - 3 * (-1 / 6) ^ n := by
  sorry

end OMA.S_mse_1320529
