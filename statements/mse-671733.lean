import Mathlib

/-!
# a^2 + (a+2)^2 + (a+4)^2 + 1 is divisible by 12 for odd a

Given an odd integer `a`, `a² + (a + 2)² + (a + 4)² + 1` is divisible by `12`.

Source: https://math.stackexchange.com/questions/671733
-/

namespace OMA.S_mse_671733

theorem main : ∀ a : ℤ, Odd a → 12 ∣ a ^ 2 + (a + 2) ^ 2 + (a + 4) ^ 2 + 1 := by
  sorry

end OMA.S_mse_671733
