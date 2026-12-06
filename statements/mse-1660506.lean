import Mathlib

/-!
# (−1)ⁿ n does not converge

The question: prove that `(−1)ⁿ n` does not converge. Stated for natural `n` with real values: no real `L` is its limit. If it converged to `L`, then eventually every term is within `1` of `L`; but the terms at `2N + 2` and `2N + 4` are `2N + 2` and `2N + 4`, which are `2` apart.

Source: https://math.stackexchange.com/questions/1660506
-/

namespace OMA.S_mse_1660506

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * n) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1660506
