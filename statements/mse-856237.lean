import Mathlib

/-!
# sin 2x + x sin² x < x²/4 + 2 for all real x

The question asks to prove `sin(2x) + x sin(x)² < x²/4 + 2` for every real `x`.

Source: https://math.stackexchange.com/questions/856237
-/

namespace OMA.S_mse_856237

theorem main : ∀ x : ℝ, Real.sin (2 * x) + x * Real.sin x ^ 2 < x ^ 2 / 4 + 2 := by
  sorry

end OMA.S_mse_856237
