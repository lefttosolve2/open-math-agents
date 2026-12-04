import Mathlib

/-!
# Every n >= 8 is 3x + 5y with nonnegative x, y

The question asks to prove that for every integer `n ≥ 8` there are nonnegative integers `x` and `y` with `3x + 5y = n`.
Formalized here with `n, x, y` natural numbers.

Source: https://math.stackexchange.com/questions/574347
-/

namespace OMA.S_mse_574347

theorem main : ∀ n : ℕ, 8 ≤ n → ∃ x y : ℕ, 3 * x + 5 * y = n := by
  sorry

end OMA.S_mse_574347
