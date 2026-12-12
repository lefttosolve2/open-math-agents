import Mathlib

/-!
# Σ xⁿ/n² is continuous on [0, 1]

The question: prove that `f(x) = Σ_{n≥1} xⁿ/n²` is continuous on `[0, 1]`. The index `n ≥ 1` is written `n + 1` with `n : ℕ`. On `[0, 1]` each term is at most `1/n²`, which is summable, so the series converges uniformly and the sum is continuous.

Source: https://math.stackexchange.com/questions/3019664
-/

namespace OMA.S_mse_3019664

theorem main : ContinuousOn (fun x : ℝ => ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (Set.Icc 0 1) := by
  sorry

end OMA.S_mse_3019664
