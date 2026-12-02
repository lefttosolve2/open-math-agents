import Mathlib

/-!
# sqrt(x^2 + y^2) ≤ |x| + |y|

The question asks how to prove `√(x²+y²) ≤ |x| + |y|`.
Formalized here: for all real `x, y`.

Source: https://math.stackexchange.com/questions/688869
-/

namespace OMA.S_mse_688869

theorem main : ∀ x y : ℝ, Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  sorry

end OMA.S_mse_688869
