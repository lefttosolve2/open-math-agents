import Mathlib

/-!
# x^3 + 10000 = y^3 has no integer solutions

The question asks to prove that the equation `x^3 + 10000 = y^3` has no solutions. Formalized over the integers; the proof works modulo 7.

Source: https://math.stackexchange.com/questions/732139
-/

namespace OMA.S_mse_732139

theorem main : ∀ x y : ℤ, x ^ 3 + 10000 ≠ y ^ 3 := by
  sorry

end OMA.S_mse_732139
