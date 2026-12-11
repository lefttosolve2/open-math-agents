import Mathlib

/-!
# a(0) = 0, a(n+1) = a(n)² + 1/4 gives 0 < a(n) < 1 for n ≥ 1

The question: with `a_0 = 0` and `a_{n+1} = a_n² + 1/4`, prove `0 < a_n < 1` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2073732
-/

namespace OMA.S_mse_2073732

theorem main : ∀ a : ℕ → ℝ, a 0 = 0 → (∀ n : ℕ, a (n + 1) = a n ^ 2 + 1 / 4) → ∀ n : ℕ, 1 ≤ n → 0 < a n ∧ a n < 1 := by
  sorry

end OMA.S_mse_2073732
