import Mathlib

/-!
# x + √(x² + 2x) → −1 as x → −∞

The question: evaluate `lim_{x→−∞} (x + √(x² + 2x))`. The limit is `−1`. With `u = −x − 1 ≥ 1` (for `x ≤ −2`), `x² + 2x = u² − 1` and `u − 1/u ≤ √(u² − 1) ≤ u`, so `−1 − 1/u ≤ x + √(x² + 2x) ≤ −1`.

Source: https://math.stackexchange.com/questions/1766582
-/

namespace OMA.S_mse_1766582

theorem main : Filter.Tendsto (fun x : ℝ => x + Real.sqrt (x ^ 2 + 2 * x)) Filter.atBot (nhds (-1)) := by
  sorry

end OMA.S_mse_1766582
