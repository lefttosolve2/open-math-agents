import Mathlib

/-!
# e^x is not a polynomial function

The question asks how to prove that `f(x) = e^x` is not a polynomial.
Formalized here as: no real polynomial `p` has `p(x) = e^x` for every real `x`.

Source: https://math.stackexchange.com/questions/2126628
-/

namespace OMA.S_mse_2126628

theorem main : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = Real.exp x := by
  sorry

end OMA.S_mse_2126628
