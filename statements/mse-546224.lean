import Mathlib

/-!
# x^2 - 5x + 4 >= 0 implies x <= 1 or x >= 4

The question asks to prove that for real `x`, if `x^2 - 5x + 4 ≥ 0` then `x ≤ 1` or `x ≥ 4`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/546224
-/

namespace OMA.S_mse_546224

theorem main : ∀ x : ℝ, 0 ≤ x ^ 2 - 5 * x + 4 → x ≤ 1 ∨ 4 ≤ x := by
  sorry

end OMA.S_mse_546224
