import Mathlib

/-!
# lim_{x→0} sqrt(3x^2 + 4) = 2

The question asks for an epsilon-delta proof that `lim_{x → 0} √(3x^2 + 4) = 2`.
Formalized here: `x ↦ √(3x^2 + 4)` tends to `2` as `x → 0`.

Source: https://math.stackexchange.com/questions/1045712
-/

namespace OMA.S_mse_1045712

theorem main : Filter.Tendsto (fun x : ℝ => Real.sqrt (3 * x ^ 2 + 4)) (nhds 0) (nhds 2) := by
  sorry

end OMA.S_mse_1045712
