import Mathlib

/-!
# Three consecutive squares never sum to a perfect square

The question asks to prove that the sum of three consecutive squares is never a perfect square.
Formalized here for integers: `(x − 1)² + x² + (x + 1)² ≠ m²` for all integers `x, m`.

Source: https://math.stackexchange.com/questions/3294402
-/

namespace OMA.S_mse_3294402

theorem main : ∀ x m : ℤ, (x - 1) ^ 2 + x ^ 2 + (x + 1) ^ 2 ≠ m ^ 2 := by
  sorry

end OMA.S_mse_3294402
