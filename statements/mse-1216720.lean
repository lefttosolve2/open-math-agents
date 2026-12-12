import Mathlib

/-!
# Natural solutions of 2^a + 5 = b^2

The question asks for all natural solutions of `2^a + 5 = b^2`.
Formalized here: the solutions are exactly `a = 2`, `b = 3`.

Source: https://math.stackexchange.com/questions/1216720
-/

namespace OMA.S_mse_1216720

theorem main : ∀ a b : ℕ, 2 ^ a + 5 = b ^ 2 ↔ a = 2 ∧ b = 3 := by
  sorry

end OMA.S_mse_1216720
