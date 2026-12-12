import Mathlib

/-!
# |√x - √y| ≤ √|x - y|

The question asks to prove that for any `x ≥ 0` and `y ≥ 0`, `|√x - √y| ≤ √|x - y|`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/2422791
-/

namespace OMA.S_mse_2422791

theorem main : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  sorry

end OMA.S_mse_2422791
