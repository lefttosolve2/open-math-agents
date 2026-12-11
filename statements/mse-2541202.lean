import Mathlib

/-!
# 1/√65 ≤ arctan(1/8) ≤ 1/8

The question: check that `1/8 ≥ tan⁻¹(1/8) ≥ 1/√65`. The lower bound: `sin(arctan(1/8)) = (1/8)/√(1 + 1/64) = 1/√65` and `sin t ≤ t` for `t ≥ 0`. The upper bound: `t ≤ tan t` on `[0, π/2)` with `t = arctan(1/8)`.

Source: https://math.stackexchange.com/questions/2541202
-/

namespace OMA.S_mse_2541202

theorem main : 1 / Real.sqrt 65 ≤ Real.arctan (1 / 8) ∧ Real.arctan (1 / 8) ≤ 1 / 8 := by
  sorry

end OMA.S_mse_2541202
