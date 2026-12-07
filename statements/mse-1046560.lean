import Mathlib

/-!
# tan x + cot x ≥ 2 for an acute angle x

The question: prove `tan x + cot x ≥ 2` when `x` is acute, and check a proposed proof. For `0 < x < π/2`, `sin x, cos x > 0` and `tan x + cot x − 2 = (sin x − cos x)²/(sin x cos x) ≥ 0`.

Source: https://math.stackexchange.com/questions/1046560
-/

namespace OMA.S_mse_1046560

theorem main : ∀ x : ℝ, 0 < x → x < Real.pi / 2 → 2 ≤ Real.tan x + Real.cot x := by
  sorry

end OMA.S_mse_1046560
