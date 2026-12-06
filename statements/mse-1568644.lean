import Mathlib

/-!
# sin x and cos x are not polynomial functions

The question: use boundedness to show that `sin x` and `cos x` cannot be polynomials. Stated as: no real polynomial `p` has `p(x) = sin x` for all real `x`, and none has `p(x) = cos x` for all real `x`. A polynomial of positive degree has `|p(x)| → ∞`, so a bounded one is constant; but `sin 0 ≠ sin(π/2)` and `cos 0 ≠ cos π`.

Source: https://math.stackexchange.com/questions/1568644
-/

namespace OMA.S_mse_1568644

theorem main : (¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, Real.sin x = p.eval x) ∧ (¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, Real.cos x = p.eval x) := by
  sorry

end OMA.S_mse_1568644
