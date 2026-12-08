import Mathlib

/-!
# Σ (−1)ⁿ(√(n + 1) − √n) converges

The question: test the convergence of `Σ_{n≥1} (−1)ⁿ(√(n + 1) − √n)`. It converges, by the alternating series test: `√(n + 1) − √n = 1/(√(n + 1) + √n)` decreases to `0`. Convergence is stated as: the partial sums tend to a real limit. The summation index is shifted by one, so the `n`-th summand is `(−1)^(n+1)·(√(n + 2) − √(n + 1))` for `n = 0, 1, 2, ...`, written `√((n + 1) + 1) − √(n + 1)`.

Source: https://math.stackexchange.com/questions/327474
-/

namespace OMA.S_mse_327474

theorem main : ∃ l : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) * (Real.sqrt ((n : ℝ) + 1 + 1) - Real.sqrt ((n : ℝ) + 1))) Filter.atTop (nhds l) := by
  sorry

end OMA.S_mse_327474
