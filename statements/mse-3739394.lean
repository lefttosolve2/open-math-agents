import Mathlib

/-!
# -1 - r^2 <= cos^3 t + r^2 cos^5 t <= 1 + r^2

The question asks to show `-1 - r² ≤ cos³θ + r²cos⁵θ ≤ 1 + r²`.
Formalized here for all real `r, θ`.

Source: https://math.stackexchange.com/questions/3739394
-/

namespace OMA.S_mse_3739394

theorem main : ∀ r θ : ℝ, -1 - r ^ 2 ≤ Real.cos θ ^ 3 + r ^ 2 * Real.cos θ ^ 5 ∧ Real.cos θ ^ 3 + r ^ 2 * Real.cos θ ^ 5 ≤ 1 + r ^ 2 := by
  sorry

end OMA.S_mse_3739394
