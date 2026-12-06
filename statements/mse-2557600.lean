import Mathlib

/-!
# 2 sin α + 2 sin β = 3 sin(α + β) implies tan(α/2) tan(β/2) = 1/5

The question: given `2 sin α + 2 sin β = 3 sin(α + β)`, prove `tan(α/2) tan(β/2) = 1/5`, where all the expressions are nonzero and defined. Those conditions enter as the hypotheses `sin(α + β) ≠ 0`, `cos(α/2) ≠ 0`, `cos(β/2) ≠ 0`. With `u = α/2`, `v = β/2`: `sin α + sin β = 2 sin(u+v) cos(u−v)` and `sin(α+β) = 2 sin(u+v) cos(u+v)`, so `2 cos(u−v) = 3 cos(u+v)`, that is `5 sin u sin v = cos u cos v`.

Source: https://math.stackexchange.com/questions/2557600
-/

namespace OMA.S_mse_2557600

theorem main : ∀ α β : ℝ, Real.sin (α + β) ≠ 0 → Real.cos (α / 2) ≠ 0 → Real.cos (β / 2) ≠ 0 → 2 * Real.sin α + 2 * Real.sin β = 3 * Real.sin (α + β) → Real.tan (α / 2) * Real.tan (β / 2) = 1 / 5 := by
  sorry

end OMA.S_mse_2557600
