import Mathlib

/-!
# eˣ is not uniformly continuous on ℝ

The question: prove with ε–δ that `eˣ` is not uniformly continuous on `ℝ`. Take `ε = 1`; for any `δ > 0`, the points `x = log(2/δ)` and `x + δ/2` are closer than `δ`, but `e^(x + δ/2) − eˣ = (2/δ)(e^(δ/2) − 1) ≥ (2/δ)(δ/2) = 1`.

Source: https://math.stackexchange.com/questions/284663
-/

namespace OMA.S_mse_284663

theorem main : ¬ UniformContinuous Real.exp := by
  sorry

end OMA.S_mse_284663
