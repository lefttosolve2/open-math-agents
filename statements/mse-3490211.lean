import Mathlib

/-!
# Minimum of g(f(x)) for f(x) = x + 1/x and g(x) = x^2 + 4x - 6

The question asks for the minimum of `g(f(x))` where `f(x) = x + 1/x` on `x ≥ 1` and `g(x) = x^2 + 4x - 6`.
Formalized here: the set of values of `g(f(x))` over `x ≥ 1` has least element `6` (attained at `x = 1`).

Source: https://math.stackexchange.com/questions/3490211
-/

namespace OMA.S_mse_3490211

theorem main : IsLeast ((fun x : ℝ => (x + 1 / x) ^ 2 + 4 * (x + 1 / x) - 6) '' Set.Ici 1) 6 := by
  sorry

end OMA.S_mse_3490211
