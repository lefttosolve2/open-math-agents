import Mathlib

/-!
# f(x) = x⁴ is not uniformly continuous on ℝ

The question: show that `x⁴` is not uniformly continuous on `ℝ`. With `ε = 1`, for any `δ > 0` take `y = 1/δ + 1` and `x = y + δ/2`: then `|x − y| < δ` but `x⁴ − y⁴ ≥ 4y³·δ/2 ≥ 2yδ = 2 + 2δ > 1`.

Source: https://math.stackexchange.com/questions/135234
-/

namespace OMA.S_mse_135234

theorem main : ¬ UniformContinuous (fun x : ℝ => x ^ 4) := by
  sorry

end OMA.S_mse_135234
