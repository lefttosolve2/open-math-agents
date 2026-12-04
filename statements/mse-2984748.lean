import Mathlib

/-!
# |1 - x + x^2 + x^3| <= (1 - |x|^4)/(1 - |x|)

The question asks to prove `|1 - x + x^2 + x^3| ≤ (1 - |x|^4)/(1 - |x|)`.
Formalized here for real `x` with `|x| ≠ 1`, where the right-hand side is defined.

Source: https://math.stackexchange.com/questions/2984748
-/

namespace OMA.S_mse_2984748

theorem main : ∀ x : ℝ, |x| ≠ 1 → |1 - x + x ^ 2 + x ^ 3| ≤ (1 - |x| ^ 4) / (1 - |x|) := by
  sorry

end OMA.S_mse_2984748
