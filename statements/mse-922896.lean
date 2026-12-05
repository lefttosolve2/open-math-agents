import Mathlib

/-!
# 19 divides (5/4)·8ⁿ + 3^(3n−1)

The question: prove by induction that for all natural numbers `n`, `(5/4)·8ⁿ + 3^(3n−1)` is divisible by `19`. The expression is an integer only for `n ≥ 1` (for `n = 0` it is `5/4 + 1/3`), so `n ≥ 1` is assumed; divisibility is stated over ℚ as "equals `19k` for a natural number `k`".

Source: https://math.stackexchange.com/questions/922896
-/

namespace OMA.S_mse_922896

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (5 / 4 : ℚ) * 8 ^ n + 3 ^ (3 * n - 1) = 19 * k := by
  sorry

end OMA.S_mse_922896
