import Mathlib

/-!
# Factorization of x^5 + x + 1

The question asks to factor the polynomial `x^5 + x + 1`.
Formalized here as the identity `x^5 + x + 1 = (x^2 + x + 1)(x^3 - x^2 + 1)` for real `x`.

Source: https://math.stackexchange.com/questions/106837
-/

namespace OMA.S_mse_106837

theorem main : ∀ x : ℝ, x ^ 5 + x + 1 = (x ^ 2 + x + 1) * (x ^ 3 - x ^ 2 + 1) := by
  sorry

end OMA.S_mse_106837
