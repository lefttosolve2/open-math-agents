import Mathlib

/-!
# |√x - √y| ≤ (1/2)|x - y| for x, y ≥ 1

The question asks to show that for `x, y ≥ 1`, `|√x - √y| ≤ 0.5 |x - y|`.
Formalized here for real numbers.

Source: https://math.stackexchange.com/questions/1174990
-/

namespace OMA.S_mse_1174990

theorem main : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → |Real.sqrt x - Real.sqrt y| ≤ 1 / 2 * |x - y| := by
  sorry

end OMA.S_mse_1174990
