import Mathlib

/-!
# x + y + z = 12 and x^2 + y^2 + z^2 = 54 force one value ≤ 3 and one ≥ 5

The question asks: if `x + y + z = 12` and `x^2 + y^2 + z^2 = 54`, prove that one of `x, y, z` is at most 3 and one is at least 5.
Formalized for real `x, y, z`.

Source: https://math.stackexchange.com/questions/1035106
-/

namespace OMA.S_mse_1035106

theorem main : ∀ x y z : ℝ, x + y + z = 12 → x ^ 2 + y ^ 2 + z ^ 2 = 54 → (x ≤ 3 ∨ y ≤ 3 ∨ z ≤ 3) ∧ (5 ≤ x ∨ 5 ≤ y ∨ 5 ≤ z) := by
  sorry

end OMA.S_mse_1035106
