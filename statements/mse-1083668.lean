import Mathlib

/-!
# ln(1 + 1/(x-1)) ≥ 1/x for x ≥ 2

The question asks whether `ln(1 + 1/(x-1)) ≥ 1/x` for all `x ≥ 2`. It does.
Formalized here: as stated.

Source: https://math.stackexchange.com/questions/1083668
-/

namespace OMA.S_mse_1083668

theorem main : ∀ x : ℝ, 2 ≤ x → 1 / x ≤ Real.log (1 + 1 / (x - 1)) := by
  sorry

end OMA.S_mse_1083668
