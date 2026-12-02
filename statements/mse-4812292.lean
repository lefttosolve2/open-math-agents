import Mathlib

/-!
# cos is not a polynomial function of sin

The question asks whether `cos` is a polynomial function of `sin`. It is not.
Formalized here: no real polynomial `p` has `cos x = p(sin x)` for all `x`.

Source: https://math.stackexchange.com/questions/4812292
-/

namespace OMA.S_mse_4812292

theorem main : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, Real.cos x = p.eval (Real.sin x) := by
  sorry

end OMA.S_mse_4812292
