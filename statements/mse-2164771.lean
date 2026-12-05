import Mathlib

/-!
# For n > 1, n² + 4n − 8 is a perfect square only when n = 2

The question asks: let `n` be a positive integer bigger than `1`; show that `n² + 4n − 8` is not a square if `n ≠ 2`.
Formalized here as: for natural `n > 1`, `n² + 4n − 8` is the square of an integer if and only if `n = 2`.

Source: https://math.stackexchange.com/questions/2164771
-/

namespace OMA.S_mse_2164771

theorem main : ∀ n : ℕ, 1 < n → ((∃ m : ℤ, (n : ℤ) ^ 2 + 4 * n - 8 = m ^ 2) ↔ n = 2) := by
  sorry

end OMA.S_mse_2164771
