import Mathlib

/-!
# x^y need not be rational for rational x and y

The question asks for a proof that `x^y` is not always rational when `x` and `y` are rational, with the
counterexample `x = 2`, `y = 1/2`.
Formalized here: it is not the case that for all rationals `x ≥ 0` and `y`, the real power `x ^ y` is a rational number.

Source: https://math.stackexchange.com/questions/503995
-/

namespace OMA.S_mse_503995

theorem main : ¬ ∀ x y : ℚ, 0 ≤ x → ∃ q : ℚ, (x : ℝ) ^ (y : ℝ) = (q : ℝ) := by
  sorry

end OMA.S_mse_503995
