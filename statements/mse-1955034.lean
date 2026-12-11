import Mathlib

/-!
# If a + b divides a^2 then a + b divides b^2

The question asks to prove that if `(a + b) ∣ a²` then `(a + b) ∣ b²`.
Formalized here for integers `a`, `b`.

Source: https://math.stackexchange.com/questions/1955034
-/

namespace OMA.S_mse_1955034

theorem main : ∀ a b : ℤ, a + b ∣ a ^ 2 → a + b ∣ b ^ 2 := by
  sorry

end OMA.S_mse_1955034
