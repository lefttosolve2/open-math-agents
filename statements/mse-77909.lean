import Mathlib

/-!
# Σ_{k=1}^{n} n/(n² + k) → 1

The question: does `aₙ = Σ_{k=1}^{n} n/(n² + k)` converge? It converges, to `1`. For `n ≥ 1` each of the `n` terms lies between `n/(n² + n)` and `n/n²`, so `n/(n + 1) ≤ aₙ ≤ 1`.

Source: https://math.stackexchange.com/questions/77909
-/

namespace OMA.S_mse_77909

theorem main : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / ((n : ℝ) ^ 2 + k)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_77909
