import Mathlib

/-!
# a_n = eⁿ/(e²ⁿ - 1) is non-increasing

The question: with `a_n = eⁿ/(e^{2n} - 1)`, show `a_{n+1} ≤ a_n`.
Formalized for `n ≥ 1`, where `a_n` is defined (at `n = 0` the denominator is `0`).

Source: https://math.stackexchange.com/questions/1246423
-/

namespace OMA.S_mse_1246423

theorem main : ∀ a : ℕ → ℝ, (∀ n : ℕ, a n = Real.exp n / (Real.exp (2 * n) - 1)) → ∀ n : ℕ, 1 ≤ n → a (n + 1) ≤ a n := by
  sorry

end OMA.S_mse_1246423
