import Mathlib

/-!
# (x-1)/x ≤ log x ≤ x-1 for x > 1

The question asks how to prove `(x-1)/x ≤ log x ≤ x-1` for `x > 1`.
Formalized here: for a real `x` with `1 < x`, `(x - 1) / x ≤ Real.log x` and `Real.log x ≤ x - 1`.

Source: https://math.stackexchange.com/questions/1466004
-/

namespace OMA.S_mse_1466004

theorem main : ∀ x : ℝ, 1 < x → (x - 1) / x ≤ Real.log x ∧ Real.log x ≤ x - 1 := by
  sorry

end OMA.S_mse_1466004
