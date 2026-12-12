import Mathlib

/-!
# x² = a² does not imply x = a

The question: prove or disprove: if `x² = a²`, then `x = a`. Disproved over `ℝ`: `x = −1`, `a = 1`.

Source: https://math.stackexchange.com/questions/1280426
-/

namespace OMA.S_mse_1280426

theorem main : ¬ ∀ x a : ℝ, x ^ 2 = a ^ 2 → x = a := by
  sorry

end OMA.S_mse_1280426
