import Mathlib

/-!
# cos x = -15/17 in quadrant II: sin(x/2) = 4/√17, cos(x/2) = 1/√17

The question asks for the exact values of `sin(x/2)` and `cos(x/2)` given `cos x = -15/17` with `x` in quadrant II.
Formalized here with quadrant II as `π/2 < x < π`: `sin(x/2) = 4/√17` and `cos(x/2) = 1/√17`.

Source: https://math.stackexchange.com/questions/2979999
-/

namespace OMA.S_mse_2979999

theorem main : ∀ x : ℝ, Real.pi / 2 < x → x < Real.pi → Real.cos x = -15 / 17 → Real.sin (x / 2) = 4 / Real.sqrt 17 ∧ Real.cos (x / 2) = 1 / Real.sqrt 17 := by
  sorry

end OMA.S_mse_2979999
