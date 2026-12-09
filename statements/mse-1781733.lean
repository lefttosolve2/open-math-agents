import Mathlib

/-!
# The least positive period of sin is 2π

The question: prove that the period of `sin x` is `2π`, as the asker did for `tan x` and `π`. Stated as: `2π` is a period, and every positive period `T` is at least `2π`. A period `T` gives `cos T = sin(π/2 + T) = sin(π/2) = 1`, so `T = 2πn` for an integer `n`, and `T > 0` forces `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1781733
-/

namespace OMA.S_mse_1781733

theorem main : Function.Periodic Real.sin (2 * Real.pi) ∧ ∀ T : ℝ, 0 < T → Function.Periodic Real.sin T → 2 * Real.pi ≤ T := by
  sorry

end OMA.S_mse_1781733
