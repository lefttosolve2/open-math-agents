import Mathlib

/-!
# Closed form of a_{n+1} = a_n/(1 + n a_n) with a_0 = 1

The question asks how to derive the closed form of `a_{n+1} = a_n/(1 + n·a_n)`, `a_0 = 1`, given by Wolfram Alpha as `2/((n-1)² + n + 1)`.
Formalized here for a real sequence: `a_n = 2/(n² - n + 2)` for every `n`.

Source: https://math.stackexchange.com/questions/1758054
-/

namespace OMA.S_mse_1758054

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n : ℕ, a (n + 1) = a n / (1 + n * a n)) → ∀ n : ℕ, a n = 2 / ((n : ℝ) ^ 2 - n + 2) := by
  sorry

end OMA.S_mse_1758054
