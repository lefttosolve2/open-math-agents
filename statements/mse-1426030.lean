import Mathlib

/-!
# sqrt(1 - x^2) is uniformly continuous on [-1, 1]

The question asks to show that `f(x) = √(1 - x^2)` is uniformly continuous on `[-1, 1]`.
Formalized here: `UniformContinuousOn` on `Set.Icc (-1) 1`.

Source: https://math.stackexchange.com/questions/1426030
-/

namespace OMA.S_mse_1426030

theorem main : UniformContinuousOn (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (Set.Icc (-1) 1) := by
  sorry

end OMA.S_mse_1426030
