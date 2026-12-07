import Mathlib

/-!
# ∑_{r=1}^{n} cot(rπ/(n + 1)) = 0

The question: compute `∑ 1/(xᵢ − 1)` over the roots of `xⁿ + ⋯ + x + 1`, and hence prove `∑_{r=1}^{n} cot(rπ/(n + 1)) = 0`. The statement is the cotangent sum. The terms for `r` and `n + 1 − r` cancel: `cot(π − t) = cos(π − t)/sin(π − t) = −cot t`.

Source: https://math.stackexchange.com/questions/2532206
-/

namespace OMA.S_mse_2532206

theorem main : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, Real.cot ((r : ℝ) * Real.pi / ((n : ℝ) + 1)) = 0 := by
  sorry

end OMA.S_mse_2532206
