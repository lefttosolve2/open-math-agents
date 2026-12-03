import Mathlib

/-!
# x^4 + x^3 + x^2 + x + 1 has no real roots

The question asks for a proof that `x^4 + x^3 + x^2 + x + 1` has no (real) roots.
Formalized here: `x^4 + x^3 + x^2 + x + 1 ≠ 0` for every real `x`.

Source: https://math.stackexchange.com/questions/1390587
-/

namespace OMA.S_mse_1390587

theorem main : ∀ x : ℝ, x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ≠ 0 := by
  sorry

end OMA.S_mse_1390587
