import Mathlib

/-!
# 1 + 2 ln x ≤ x² for all x > 0

The question asks to prove that for all `x > 0`, `1 + 2 ln x ≤ x²`.

Source: https://math.stackexchange.com/questions/601096
-/

namespace OMA.S_mse_601096

theorem main : ∀ x : ℝ, 0 < x → 1 + 2 * Real.log x ≤ x ^ 2 := by
  sorry

end OMA.S_mse_601096
