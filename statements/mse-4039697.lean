import Mathlib

/-!
# The area of a right triangle is at most the square of the hypotenuse divided by 4

The question asks to prove that the area of a right triangle is no more than the square of the hypotenuse divided by `4`.
Formalized here with legs `a`, `b` and hypotenuse `c` (positive reals with `a² + b² = c²`) and area `ab/2`.

Source: https://math.stackexchange.com/questions/4039697
-/

namespace OMA.S_mse_4039697

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 → a * b / 2 ≤ c ^ 2 / 4 := by
  sorry

end OMA.S_mse_4039697
