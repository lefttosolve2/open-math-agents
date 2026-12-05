import Mathlib

/-!
# If a/b = c/d then (a+c)/(b+d) = a/b = c/d

The question asks why `a/b = c/d` gives `(a+c)/(b+d) = a/b = c/d`.
Formalized here: for reals with `b, d, b+d` nonzero.

Source: https://math.stackexchange.com/questions/2251426
-/

namespace OMA.S_mse_2251426

theorem main : ∀ a b c d : ℝ, b ≠ 0 → d ≠ 0 → b + d ≠ 0 → a / b = c / d → (a + c) / (b + d) = a / b ∧ a / b = c / d := by
  sorry

end OMA.S_mse_2251426
