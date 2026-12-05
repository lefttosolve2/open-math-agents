import Mathlib

/-!
# x(n) = 2(x(n-1) - x(n-2)) + x(n-1), x(0) = 1, x(1) = 5 gives x(n) = 2^(n+2) - 3

The question asks for a closed form of `x_n = 2(x_{n-1} - x_{n-2}) + x_{n-1}` (`n ≥ 2`), `x_0 = 1`, `x_1 = 5`. Answer: `x_n = 4·2^n - 3 = 2^(n+2) - 3`.

Source: https://math.stackexchange.com/questions/935396
-/

namespace OMA.S_mse_935396

theorem main : ∀ x : ℕ → ℤ, x 0 = 1 → x 1 = 5 → (∀ n : ℕ, 2 ≤ n → x n = 2 * (x (n - 1) - x (n - 2)) + x (n - 1)) → ∀ n : ℕ, x n = 2 ^ (n + 2) - 3 := by
  sorry

end OMA.S_mse_935396
