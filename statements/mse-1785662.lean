import Mathlib

/-!
# For t < 1, y/(t − 1) · e^{y(t − 1)} → 0 as y → ∞

The question: for `t < 1`, show `lim_{y→∞} (y/(t − 1)) e^{y(t − 1)} = 0` (a step in the moment generating function of `ye^{−y}`). With `s = 1 − t > 0` the expression is `−(1/s²)·(sy)e^{−sy}`, and `u e^{−u} → 0` as `u → ∞`.

Source: https://math.stackexchange.com/questions/1785662
-/

namespace OMA.S_mse_1785662

theorem main : ∀ t : ℝ, t < 1 → Filter.Tendsto (fun y : ℝ => y / (t - 1) * Real.exp (y * (t - 1))) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1785662
