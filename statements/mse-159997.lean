import Mathlib

/-!
# c + 2(n - c) + (n - c)²/4 ≤ (n - 1)²/4 + 1 for integers n ≥ c ≥ 5

The question: for positive integers `n ≥ c ≥ 5`, why does `c + 2(n - c) + (n - c)²/4 ≤ (n - 1)²/4 + 1` hold? Formalized over `ℝ` with the integers cast.

Source: https://math.stackexchange.com/questions/159997
-/

namespace OMA.S_mse_159997

theorem main : ∀ n c : ℕ, 5 ≤ c → c ≤ n → (c : ℝ) + 2 * ((n : ℝ) - c) + ((n : ℝ) - c) ^ 2 / 4 ≤ ((n : ℝ) - 1) ^ 2 / 4 + 1 := by
  sorry

end OMA.S_mse_159997
