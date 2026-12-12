import Mathlib

/-!
# Minimum of x^2 + 4x + 4/x + 1/x^2 for x > 0

The question asks for the minimum of `f(x) = x^2 + 4x + 4/x + 1/x^2` for `x > 0` (AM-GM seems not to apply directly).
Formalized here: the set of values of `f` on `(0, ∞)` has least element `10` (attained at `x = 1`).

Source: https://math.stackexchange.com/questions/2754372
-/

namespace OMA.S_mse_2754372

theorem main : IsLeast ((fun x : ℝ => x ^ 2 + 4 * x + 4 / x + 1 / x ^ 2) '' Set.Ioi 0) 10 := by
  sorry

end OMA.S_mse_2754372
