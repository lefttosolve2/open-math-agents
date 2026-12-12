import Mathlib

/-!
# x^2 + 2x - 3 is prime only for x = 2

The question asks for all positive integers `x` such that `x² + 2x − 3` is prime.
Formalized here as: for `x ≥ 1`, `x² + 2x − 3` is prime if and only if `x = 2`.

Source: https://math.stackexchange.com/questions/2623643
-/

namespace OMA.S_mse_2623643

theorem main : ∀ x : ℕ, 0 < x → ((x ^ 2 + 2 * x - 3).Prime ↔ x = 2) := by
  sorry

end OMA.S_mse_2623643
