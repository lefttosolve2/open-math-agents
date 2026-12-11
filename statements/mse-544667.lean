import Mathlib

/-!
# (1 - 1/x)^x ≤ e^(-1) for x ≥ 1

The question asks under which condition `(1 - 1/x)^x ≤ e^(-1)` holds. Formalized: it holds for every real `x ≥ 1` (for `0 < x < 1` the base `1 - 1/x` is negative and the real power is not the intended quantity).

Source: https://math.stackexchange.com/questions/544667
-/

namespace OMA.S_mse_544667

theorem main : ∀ x : ℝ, 1 ≤ x → (1 - 1 / x) ^ x ≤ Real.exp (-1) := by
  sorry

end OMA.S_mse_544667
