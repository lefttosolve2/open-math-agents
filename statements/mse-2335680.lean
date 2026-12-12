import Mathlib

/-!
# Σ 1/(√1 + √2 + ⋯ + √n) converges

The question: convergence of `Σ_{n≥1} 1/(√1 + √2 + ⋯ + √n)`. It converges: `√k ≥ k/√n` for `k ≤ n`, so `√1 + ⋯ + √n ≥ n(n + 1)/(2√n) ≥ n√n/2`, and the terms are at most `2/n^(3/2)`. The sum is indexed from `n = 0`; that term is `1/0 = 0` in Lean.

Source: https://math.stackexchange.com/questions/2335680
-/

namespace OMA.S_mse_2335680

theorem main : Summable (fun n : ℕ => 1 / ∑ k ∈ Finset.Icc 1 n, Real.sqrt (k : ℝ)) := by
  sorry

end OMA.S_mse_2335680
