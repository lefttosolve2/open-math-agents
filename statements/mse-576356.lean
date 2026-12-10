import Mathlib

/-!
# All integers x such that 4x^2 - 1 is prime

The question asks for all integers `x` such that `4x^2 - 1` is prime.
Formalized here: for an integer `x`, `4 * x ^ 2 - 1` is a prime element of `ℤ` iff `x = 1 ∨ x = -1`.

Source: https://math.stackexchange.com/questions/576356
-/

namespace OMA.S_mse_576356

theorem main : ∀ x : ℤ, Prime (4 * x ^ 2 - 1) ↔ (x = 1 ∨ x = -1) := by
  sorry

end OMA.S_mse_576356
