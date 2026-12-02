import Mathlib

/-!
# x^y + x^(-y) ≥ 2 for positive x

The question asks for a proof that `x^y + x^(-y) ≥ 2` for `x ≥ 0` and `0 < y < 1`.
Formalized here: for every real `x > 0` and every real `y`, `2 ≤ x ^ y + x ^ (-y)`.

Source: https://math.stackexchange.com/questions/1918684
-/

namespace OMA.S_mse_1918684

theorem main : ∀ x y : ℝ, 0 < x → 2 ≤ x ^ y + x ^ (-y) := by
  sorry

end OMA.S_mse_1918684
