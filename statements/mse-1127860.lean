import Mathlib

/-!
# a^2 + b^2 = c^2 + 3 has infinitely many integer solutions

The equation `a^2 + b^2 = c^2 + 3` has infinitely many integer solutions `(a, b, c)`.

Source: https://math.stackexchange.com/questions/1127860
-/

namespace OMA.S_mse_1127860

theorem main : Set.Infinite {t : ℤ × ℤ × ℤ | t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2 + 3} := by
  sorry

end OMA.S_mse_1127860
