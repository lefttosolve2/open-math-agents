import Mathlib

/-!
# If 10 divides a^2 + ab + b^2 then 1000 divides a^3 - b^3

The question asks to prove that if `10 ∣ a² + ab + b²` then `1000 ∣ a³ − b³`, for integers `a`, `b`.

Source: https://math.stackexchange.com/questions/2070405
-/

namespace OMA.S_mse_2070405

theorem main : ∀ a b : ℤ, 10 ∣ a ^ 2 + a * b + b ^ 2 → 1000 ∣ a ^ 3 - b ^ 3 := by
  sorry

end OMA.S_mse_2070405
