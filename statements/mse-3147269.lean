import Mathlib

/-!
# 1/(x+1) <= ln(1+x) - ln x <= 1/x

The question asks for a proof, without integrals, that `1/(x+1) ≤ ln(1+x) − ln(x) ≤ 1/x`.
Formalized here: for real `x > 0`, both inequalities hold.

Source: https://math.stackexchange.com/questions/3147269
-/

namespace OMA.S_mse_3147269

theorem main : ∀ x : ℝ, 0 < x → 1 / (x + 1) ≤ Real.log (1 + x) - Real.log x ∧ Real.log (1 + x) - Real.log x ≤ 1 / x := by
  sorry

end OMA.S_mse_3147269
