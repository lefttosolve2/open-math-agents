import Mathlib

/-!
# The positive n with n^2 + 9n + 1 a perfect square

The question asks for all positive integers `n` such that `n^2 + 9n + 1` is a perfect square. The answer is `n = 15` (`15^2 + 9·15 + 1 = 19^2`).

Source: https://math.stackexchange.com/questions/1970903
-/

namespace OMA.S_mse_1970903

theorem main : ∀ n : ℕ, 0 < n → (IsSquare (n ^ 2 + 9 * n + 1) ↔ n = 15) := by
  sorry

end OMA.S_mse_1970903
