import Mathlib

/-!
# aⁿ − bⁿ ≤ n·aⁿ⁻¹·(a − b) for 0 < b < a

The question: suppose `a` and `b` are real numbers with `0 < b < a`. Prove that if `n` is a positive integer, then `aⁿ − bⁿ ≤ n·aⁿ⁻¹·(a − b)`.

Source: https://math.stackexchange.com/questions/368725
-/

namespace OMA.S_mse_368725

theorem main : ∀ a b : ℝ, 0 < b → b < a → ∀ n : ℕ, 1 ≤ n → a ^ n - b ^ n ≤ n * a ^ (n - 1) * (a - b) := by
  sorry

end OMA.S_mse_368725
