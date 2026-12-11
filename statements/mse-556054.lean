import Mathlib

/-!
# sqrt(a^2 + b^2) >= |a - b| / sqrt 2

The question asks to prove `√(a^2 + b^2) ≥ |a - b|/√2`.
Formalized here for all real `a, b`.

Source: https://math.stackexchange.com/questions/556054
-/

namespace OMA.S_mse_556054

theorem main : ∀ a b : ℝ, |a - b| / Real.sqrt 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  sorry

end OMA.S_mse_556054
