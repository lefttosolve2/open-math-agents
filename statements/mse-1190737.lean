import Mathlib

/-!
# A perfect square between n and 2n

For every positive integer `n` there is a perfect square among `n, n + 1, …, 2n`.

Source: https://math.stackexchange.com/questions/1190737
-/

namespace OMA.S_mse_1190737

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, n ≤ k ^ 2 ∧ k ^ 2 ≤ 2 * n := by
  sorry

end OMA.S_mse_1190737
