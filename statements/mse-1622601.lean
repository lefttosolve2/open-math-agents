import Mathlib

/-!
# n·b^{n−1} > b^{n−1} + b^{n−2}a + ⋯ + a^{n−1} for 0 < a < b

The question asks to show that `n·b^{n−1} > b^{n−1} + b^{n−2}a + ⋯ + a^{n−1}` when `0 < a < b`.
Formalized here for real `a`, `b` and natural `n ≥ 2` (for `n = 1` both sides equal `1`), with the right side written as `∑_{i < n} b^{n−1−i} aⁱ`.

Source: https://math.stackexchange.com/questions/1622601
-/

namespace OMA.S_mse_1622601

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ a b : ℝ, 0 < a → a < b → ∑ i ∈ Finset.range n, b ^ (n - 1 - i) * a ^ i < n * b ^ (n - 1) := by
  sorry

end OMA.S_mse_1622601
