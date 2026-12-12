import Mathlib

/-!
# 1 is not of the form 2f + xg in ℤ[x]

The question: prove that `1` is not a linear combination of the polynomials `2` and `x` in `ℤ[x]`. Evaluating `2f + xg = 1` at `0` gives `2f(0) = 1` in `ℤ`.

Source: https://math.stackexchange.com/questions/2967331
-/

namespace OMA.S_mse_2967331

theorem main : ¬ ∃ f g : Polynomial ℤ, 2 * f + Polynomial.X * g = 1 := by
  sorry

end OMA.S_mse_2967331
