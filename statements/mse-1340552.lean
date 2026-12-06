import Mathlib

/-!
# x² is not uniformly continuous on [0, ∞)

The question: show that `f(x) = x²` is not uniformly continuous on `[0, ∞)`. For `ε = 1` and any `δ > 0`, the points `x = 1/δ` and `y = 1/δ + δ/2` are within `δ` of each other, but `y² − x² = 1 + δ²/4 ≥ 1`.

Source: https://math.stackexchange.com/questions/1340552
-/

namespace OMA.S_mse_1340552

theorem main : ¬ UniformContinuousOn (fun x : ℝ => x ^ 2) (Set.Ici 0) := by
  sorry

end OMA.S_mse_1340552
