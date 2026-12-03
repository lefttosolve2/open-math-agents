import Mathlib

/-!
# a^2 - 5a + 6 is even for every integer a

A direct proof that `a^2 - 5a + 6` is even for any integer `a`.

Source: https://math.stackexchange.com/questions/1098937
-/

namespace OMA.S_mse_1098937

theorem main : ∀ a : ℤ, Even (a ^ 2 - 5 * a + 6) := by
  sorry

end OMA.S_mse_1098937
