import Mathlib

/-!
# (4k − 1)² + (4k)² is a perfect square for infinitely many k (e.g. k = 30)

The question: let `k > 1`. Is there any integer `k` such that `(4k − 1)² + (4k)²` is a perfect square? (The asker's solution manual says no.) Answer: yes, e.g. `k = 30` gives `119² + 120² = 169²`, and there are infinitely many: from a solution `(k, m)` the pair `(17k + 3m − 2, 96k + 17m − 12)` is another, larger one.

Source: https://math.stackexchange.com/questions/428649
-/

namespace OMA.S_mse_428649

theorem main : (4 * 30 - 1) ^ 2 + (4 * 30) ^ 2 = 169 ^ 2 ∧ ∀ N : ℤ, ∃ k m : ℤ, N < k ∧ (4 * k - 1) ^ 2 + (4 * k) ^ 2 = m ^ 2 := by
  sorry

end OMA.S_mse_428649
