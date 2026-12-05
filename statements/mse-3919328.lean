import Mathlib

/-!
# x^2 + 3xy - 2y^2 = 1992 has no integer solutions

The question asks to show that `x^2 + 3xy - 2y^2 = 1992` has no solutions in integers. The proof works modulo 17 (the discriminant of the form is 17 and 1992 is not a value of the form modulo 17).

Source: https://math.stackexchange.com/questions/3919328
-/

namespace OMA.S_mse_3919328

theorem main : ∀ x y : ℤ, x ^ 2 + 3 * x * y - 2 * y ^ 2 ≠ 1992 := by
  sorry

end OMA.S_mse_3919328
