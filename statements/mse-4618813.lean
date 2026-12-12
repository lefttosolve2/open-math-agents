import Mathlib

/-!
# Σ (1² + 2² + ⋯ + n²)/n⁴ diverges

The question: the series `Σ_{n ≥ 1} (1² + 2² + ⋯ + n²)/nᵖ` diverges for `p ≤ 3`, converges for `p > 4`, and Raabe settles `3 < p < 4`; what happens at `p = 4`? It diverges: `1² + ⋯ + n² = n(n + 1)(2n + 1)/6 ≥ n³/3`, so the term is at least `1/(3n)`. The `n = 0` term is `0/0 = 0` in Lean and does not change convergence.

Source: https://math.stackexchange.com/questions/4618813
-/

namespace OMA.S_mse_4618813

theorem main : ¬ Summable (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) / (n : ℝ) ^ 4) := by
  sorry

end OMA.S_mse_4618813
