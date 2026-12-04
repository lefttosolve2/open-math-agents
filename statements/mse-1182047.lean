import Mathlib

/-!
# x^2 + 4x + 18 ≡ 0 (mod 49) has no solution

The question asks to show that the congruence `x² + 4x + 18 ≡ 0 (mod 49)` has no solution.
Formalized here for integers `x`.

Source: https://math.stackexchange.com/questions/1182047
-/

namespace OMA.S_mse_1182047

theorem main : ∀ x : ℤ, ¬ 49 ∣ x ^ 2 + 4 * x + 18 := by
  sorry

end OMA.S_mse_1182047
