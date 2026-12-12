import Mathlib

/-!
# 3x² + 2 = y² + 6z³ has no integer solutions

The question asks to show that the Diophantine equation `3x² + 2 = y² + 6z³` has no solutions.
Formalized here over the integers.

Source: https://math.stackexchange.com/questions/126972
-/

namespace OMA.S_mse_126972

theorem main : ∀ x y z : ℤ, 3 * x ^ 2 + 2 ≠ y ^ 2 + 6 * z ^ 3 := by
  sorry

end OMA.S_mse_126972
