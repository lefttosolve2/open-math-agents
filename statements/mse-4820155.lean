import Mathlib

/-!
# sin²x cos²x = (1 − cos 4x)/8

The question: show `sin²x cos²x = (1/8)(1 − cos 4x)`. `cos 4x = 2cos²2x − 1` and `cos 2x = 2cos²x − 1`, so `1 − cos 4x = 8cos²x − 8cos⁴x = 8cos²x(1 − cos²x) = 8 sin²x cos²x`.

Source: https://math.stackexchange.com/questions/4820155
-/

namespace OMA.S_mse_4820155

theorem main : ∀ x : ℝ, Real.sin x ^ 2 * Real.cos x ^ 2 = 1 / 8 * (1 - Real.cos (4 * x)) := by
  sorry

end OMA.S_mse_4820155
