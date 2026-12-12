import Mathlib

/-!
# -2yx^3/(x^2+y^2)^2 is bounded

The question asks to show that `-2yx^3/(x^2+y^2)^2` is bounded.
Formalized here as: there is `M` with `|-2yx^3/(x^2+y^2)^2| ≤ M` for all real `x, y` (Lean's `a / 0 = 0` covers the origin, where the expression is undefined).

Source: https://math.stackexchange.com/questions/1191477
-/

namespace OMA.S_mse_1191477

theorem main : ∃ M : ℝ, ∀ x y : ℝ, |-(2 * y * x ^ 3) / (x ^ 2 + y ^ 2) ^ 2| ≤ M := by
  sorry

end OMA.S_mse_1191477
