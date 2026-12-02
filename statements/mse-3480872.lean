import Mathlib

/-!
# Polynomials other than x^2 with P(sin x) + P(cos x) = 1

The question asks whether there are polynomials `P`, other than `P(x) = x^2`, with `P(sin x) + P(cos x) = 1` for all real `x`.
Formalized here: yes, the constant polynomial `1/2` works.

Source: https://math.stackexchange.com/questions/3480872
-/

namespace OMA.S_mse_3480872

theorem main : ∃ P : Polynomial ℝ, P ≠ Polynomial.X ^ 2 ∧ ∀ x : ℝ, P.eval (Real.sin x) + P.eval (Real.cos x) = 1 := by
  sorry

end OMA.S_mse_3480872
