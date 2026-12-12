import Mathlib

/-!
# ((n + 1)/n)^(n²) · (1/eⁿ) → e^(−1/2)

The question: evaluate `lim_{n→∞} ((n + 1)/n)^(n²) · 1/eⁿ`. The limit is `e^(−1/2)`, over natural `n`. The term equals `exp(n² log(1 + 1/n) − n)`, and the bound `|log(1 + y) − y + y²/2| ≤ y³/(1 − y) ≤ 2y³` for `y = 1/n ≤ 1/2` gives `|n² log(1 + 1/n) − n + 1/2| ≤ 2/n`.

Source: https://math.stackexchange.com/questions/553763
-/

namespace OMA.S_mse_553763

theorem main : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1) / n) ^ (n ^ 2) * (1 / Real.exp n)) Filter.atTop (nhds (Real.exp (-(1 / 2)))) := by
  sorry

end OMA.S_mse_553763
