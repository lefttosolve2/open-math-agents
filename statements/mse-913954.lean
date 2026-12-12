import Mathlib

/-!
# sqrt(ab) = sqrt(a) sqrt(b) is not always true

The question asks why `√(ab) = √a · √b` is not always true. It fails for negative reals.
Formalized here: the identity does not hold for all real `a, b`.

Source: https://math.stackexchange.com/questions/913954
-/

namespace OMA.S_mse_913954

theorem main : ¬ ∀ a b : ℝ, Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := by
  sorry

end OMA.S_mse_913954
