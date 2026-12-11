import Mathlib

/-!
# a₁ = 1, a_{n+1} = 1/(1 + aₙ) is bounded

The question: for `a_1 = 1`, `a_{n+1} = 1/(1 + a_n)`, prove the sequence is bounded. Stated with the index starting at `0`, proving the explicit bounds `0 < a_n ≤ 1`. Induction: if `0 < a_n ≤ 1` then `1 + a_n > 1`, so `0 < 1/(1 + a_n) < 1`.

Source: https://math.stackexchange.com/questions/1544443
-/

namespace OMA.S_mse_1544443

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, a (n + 1) = 1 / (1 + a n)) → ∀ n, 0 < a n ∧ a n ≤ 1 := by
  sorry

end OMA.S_mse_1544443
