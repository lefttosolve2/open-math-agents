import Mathlib

/-!
# x^3 + y^3 + z^3 = 4 has no integer solutions

The question asks to show that `x³ + y³ + z³ = 4` has no solutions.
Formalized here for integers `x`, `y`, `z`.

Source: https://math.stackexchange.com/questions/1509225
-/

namespace OMA.S_mse_1509225

theorem main : ¬ ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 4 := by
  sorry

end OMA.S_mse_1509225
