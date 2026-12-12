import Mathlib

/-!
# ln x > 1 - 1/x for 0 < x < 1

The question asks how to prove `ln x > 1 - 1/x` for `0 < x < 1` without derivatives or integrals.
Formalized here: for real `0 < x < 1`, `1 - 1/x < log x`.

Source: https://math.stackexchange.com/questions/3349261
-/

namespace OMA.S_mse_3349261

theorem main : ∀ x : ℝ, 0 < x → x < 1 → 1 - 1 / x < Real.log x := by
  sorry

end OMA.S_mse_3349261
