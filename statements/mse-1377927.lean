import Mathlib

/-!
# x + y divides x^(2n) − y^(2n)

The question asks: to prove by induction that `x + y ∣ x^(2n) − y^(2n)`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1377927
-/

namespace OMA.S_mse_1377927

theorem main : ∀ (x y : ℤ) (n : ℕ), x + y ∣ x ^ (2 * n) - y ^ (2 * n) := by
  sorry

end OMA.S_mse_1377927
