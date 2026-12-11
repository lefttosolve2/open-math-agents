import Mathlib

/-!
# ∑ n/(n² + 1) diverges

The question: prove that `∑_{n≥1} n/(n² + 1)` diverges. Indexed from `n = 0` here; the `n = 0` term is `0`. For `n ≥ 1`, `1/n ≤ 2n/(n² + 1)`, so convergence would make the harmonic series converge.

Source: https://math.stackexchange.com/questions/2212504
-/

namespace OMA.S_mse_2212504

theorem main : ¬ Summable (fun n : ℕ => (n : ℝ) / (n ^ 2 + 1)) := by
  sorry

end OMA.S_mse_2212504
