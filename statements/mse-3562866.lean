import Mathlib

/-!
# 2019^(2n) is a sum of ten different positive squares

The question: show that `2019^(2n)` can be expressed as a sum of ten different positive squares, for every positive integer `n`. Formalized as: there is a set of ten distinct positive integers whose squares sum to `2019^(2n)`. The proof uses `2019² = 2018² + 61² + 12² + 9² + 6² + 5² + 4² + 3² + 2² + 1²` and scales by `2019^(n−1)`.

Source: https://math.stackexchange.com/questions/3562866
-/

namespace OMA.S_mse_3562866

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ s : Finset ℕ, s.card = 10 ∧ 0 ∉ s ∧ ∑ k ∈ s, k ^ 2 = 2019 ^ (2 * n) := by
  sorry

end OMA.S_mse_3562866
