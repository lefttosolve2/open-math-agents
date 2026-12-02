import Mathlib

/-!
# 2^b + 1 = 3^b only for b = 1

The question asks to solve `2^b = 3^b - 1` in natural numbers.
Formalized here as `2^b + 1 = 3^b ↔ b = 1`.

Source: https://math.stackexchange.com/questions/984488
-/

namespace OMA.S_mse_984488

theorem main : ∀ b : ℕ, 2 ^ b + 1 = 3 ^ b ↔ b = 1 := by
  sorry

end OMA.S_mse_984488
