import Mathlib

/-!
# y² − xy − x² = 0 has no positive integer solutions

The question asks to show that `y² − xy − x² = 0` has no solutions in positive integers.
Formalized here for integers `x, y > 0`.

Source: https://math.stackexchange.com/questions/3480684
-/

namespace OMA.S_mse_3480684

theorem main : ∀ x y : ℤ, 0 < x → 0 < y → y ^ 2 - x * y - x ^ 2 ≠ 0 := by
  sorry

end OMA.S_mse_3480684
