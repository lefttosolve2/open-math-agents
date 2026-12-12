import Mathlib

/-!
# p^2 - 4qr is never a perfect square for odd p, q, r

The question asks: for odd natural numbers `p, q, r`, prove that `p^2 - 4qr` is never a perfect square.
Formalized with the difference taken in the integers.

Source: https://math.stackexchange.com/questions/1872018
-/

namespace OMA.S_mse_1872018

theorem main : ∀ p q r : ℕ, Odd p → Odd q → Odd r → ¬ IsSquare ((p : ℤ) ^ 2 - 4 * q * r) := by
  sorry

end OMA.S_mse_1872018
