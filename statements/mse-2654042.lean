import Mathlib

/-!
# 1/x + log x − log(x + 1) ≥ 0 for x ≥ 1

The question asks to show that `1/x + log x − log(x + 1) ≥ 0` for `x ≥ 1`.
Formalized here with the natural logarithm on `ℝ`.

Source: https://math.stackexchange.com/questions/2654042
-/

namespace OMA.S_mse_2654042

theorem main : ∀ x : ℝ, 1 ≤ x → 1 / x + Real.log x - Real.log (x + 1) ≥ 0 := by
  sorry

end OMA.S_mse_2654042
