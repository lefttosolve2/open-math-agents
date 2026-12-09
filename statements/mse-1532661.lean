import Mathlib

/-!
# No Pythagorean triangle has area equal to its hypotenuse

The question asks to show that no Pythagorean triangle can have its area equal to its hypotenuse.
Formalized here for positive integer legs `a`, `b` and hypotenuse `c` with `a² + b² = c²`; the area condition `ab/2 = c` is written `ab = 2c`.

Source: https://math.stackexchange.com/questions/1532661
-/

namespace OMA.S_mse_1532661

theorem main : ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * c := by
  sorry

end OMA.S_mse_1532661
