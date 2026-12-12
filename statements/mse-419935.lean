import Mathlib

/-!
# 3^m + 3^n + 1 is never a perfect square

The question asks to show that `3^m + 3^n + 1` cannot be a perfect square for positive integers `m, n`. Modulo `8` the sum is `3, 5` or `7`, which no square is.

Source: https://math.stackexchange.com/questions/419935
-/

namespace OMA.S_mse_419935

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → ¬ IsSquare (3 ^ m + 3 ^ n + 1) := by
  sorry

end OMA.S_mse_419935
