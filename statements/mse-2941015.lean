import Mathlib

/-!
# No polynomial p satisfies p(sin x) = sin(2x)

The question asks whether a polynomial `p` exists with `p(sin x) = sin(2x)` for all real `x`. None does.
Formalized here: there is no real polynomial `p` with `p.eval (sin x) = sin (2 * x)` for all `x`.

Source: https://math.stackexchange.com/questions/2941015
-/

namespace OMA.S_mse_2941015

theorem main : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval (Real.sin x) = Real.sin (2 * x) := by
  sorry

end OMA.S_mse_2941015
