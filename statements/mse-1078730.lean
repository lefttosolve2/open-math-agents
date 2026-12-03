import Mathlib

/-!
# (a - x)/(x - a) = -1

The question asks why `(a - x)/(x - a) = -1`.
Formalized here: for reals with `x ≠ a`.

Source: https://math.stackexchange.com/questions/1078730
-/

namespace OMA.S_mse_1078730

theorem main : ∀ a x : ℝ, x ≠ a → (a - x) / (x - a) = -1 := by
  sorry

end OMA.S_mse_1078730
