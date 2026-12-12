import Mathlib

/-!
# x^4 - x + 1/2 has no real roots

The question asks for the simplest proof that `p(x) = x^4 - x + 1/2` has no real roots.
Formalized here: `x^4 - x + 1/2 ≠ 0` for every real `x`.

Source: https://math.stackexchange.com/questions/3571703
-/

namespace OMA.S_mse_3571703

theorem main : ∀ x : ℝ, x ^ 4 - x + 1 / 2 ≠ 0 := by
  sorry

end OMA.S_mse_3571703
