import Mathlib

/-!
# 2ⁿ(n!)²/(2n + 1)! → 0

The question: show `lim_{n→∞} 2ⁿ(n!)²/(2n + 1)! = 0`. With `aₙ` the term, `aₙ₊₁ = aₙ·(n + 1)/(2n + 3) ≤ aₙ/2` and `a₀ = 1`, so `0 ≤ aₙ ≤ (1/2)ⁿ`.

Source: https://math.stackexchange.com/questions/534915
-/

namespace OMA.S_mse_534915

theorem main : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_534915
