import Mathlib

/-!
# 1/x + 2/x² + 3/x³ + ⋯ = x/(x − 1)² for x > 1

The question: prove `1/x + 2/x² + 3/x³ + ⋯ = x/(x−1)²`; the domain is taken as `x > 1`. Stated as `∑_{n ≥ 0} n/xⁿ` (the `n = 0` term is `0`). With `r = 1/x`, `∑ n rⁿ = r/(1 − r)²`, which simplifies to `x/(x − 1)²`.

Source: https://math.stackexchange.com/questions/829168
-/

namespace OMA.S_mse_829168

theorem main : ∀ x : ℝ, 1 < x → ∑' n : ℕ, (n : ℝ) / x ^ n = x / (x - 1) ^ 2 := by
  sorry

end OMA.S_mse_829168
