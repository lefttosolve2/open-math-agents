import Mathlib

/-!
# 1·3 + 2·4 + ⋯ + n(n+2) = n(n+1)(2n+7)/6

The question: prove by mathematical induction that `1·3 + 2·4 + 3·5 + ⋯ + n(n + 2) = n(n + 1)(2n + 7)/6`. Stated over the reals for every natural `n`.

Source: https://math.stackexchange.com/questions/72660
-/

namespace OMA.S_mse_72660

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc (1 : ℕ) n, (k : ℝ) * ((k : ℝ) + 2) = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 7) / 6 := by
  sorry

end OMA.S_mse_72660
