import Mathlib

/-!
# x^2 + e^x ≥ 1/e

The question asks for a proof of `x^2 + e^x ≥ 1/e` for real `x`.
Formalized here: `exp (-1) ≤ x^2 + exp x` for every real `x`.

Source: https://math.stackexchange.com/questions/4346355
-/

namespace OMA.S_mse_4346355

theorem main : ∀ x : ℝ, Real.exp (-1) ≤ x ^ 2 + Real.exp x := by
  sorry

end OMA.S_mse_4346355
