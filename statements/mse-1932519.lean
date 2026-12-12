import Mathlib

/-!
# Closed form of a_{n+1} = a_n² - 2a_n + 2

The question asks for the form of the recurrence `a_{n+1} = a_n² - 2a_n + 2`.
Formalized here: `a_n = (a_0 - 1)^(2^n) + 1`.

Source: https://math.stackexchange.com/questions/1932519
-/

namespace OMA.S_mse_1932519

theorem main : ∀ a : ℕ → ℝ, (∀ n, a (n + 1) = a n ^ 2 - 2 * a n + 2) → ∀ n : ℕ, a n = (a 0 - 1) ^ (2 ^ n) + 1 := by
  sorry

end OMA.S_mse_1932519
