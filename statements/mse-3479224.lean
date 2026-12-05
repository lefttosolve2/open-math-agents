import Mathlib

/-!
# f(x) = 3x² + 2x is uniformly continuous on [0, 1]

The question asks to prove that `f(x) = 3x² + 2x` is uniformly continuous on `[0, 1]`.
Formalized here with `UniformContinuousOn`.

Source: https://math.stackexchange.com/questions/3479224
-/

namespace OMA.S_mse_3479224

theorem main : UniformContinuousOn (fun x : ℝ => 3 * x ^ 2 + 2 * x) (Set.Icc (0 : ℝ) 1) := by
  sorry

end OMA.S_mse_3479224
