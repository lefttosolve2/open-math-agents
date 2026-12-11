import Mathlib

/-!
# The sequence (−1)ⁿ + 1/n diverges

The question: show from the definition that `sₙ = (−1)ⁿ + 1/n` is divergent. Stated as: no real `L` is the limit (the `n = 0` term, `1 + 1/0 = 1` in Lean, does not affect convergence). If `|sₙ − L| < 1/2` for all `n ≥ N`, then `s_{2N+2} > 1` forces `L > 1/2` while `s_{2N+3} ≤ −1 + 1/3` forces `L < 0`.

Source: https://math.stackexchange.com/questions/1917113
-/

namespace OMA.S_mse_1917113

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n + 1 / (n : ℝ)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1917113
