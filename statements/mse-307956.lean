import Mathlib

/-!
# Values of a with (a+4)x^2 - 2ax + 2a - 6 < 0 for all real x

The question asks for all real `a` such that `(a+4)x^2 - 2ax + 2a - 6 < 0` for every real `x`.
Formalized here as the equivalence with `a < -6`.

Source: https://math.stackexchange.com/questions/307956
-/

namespace OMA.S_mse_307956

theorem main : ∀ a : ℝ, (∀ x : ℝ, (a + 4) * x ^ 2 - 2 * a * x + 2 * a - 6 < 0) ↔ a < -6 := by
  sorry

end OMA.S_mse_307956
