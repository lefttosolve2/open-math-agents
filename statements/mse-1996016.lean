import Mathlib

/-!
# x/sqrt(y) + y/sqrt(x) ≥ sqrt(x) + sqrt(y)

The question asks for a proof that `x/√y + y/√x ≥ √x + √y`.
Formalized here: for positive reals `x, y`.

Source: https://math.stackexchange.com/questions/1996016
-/

namespace OMA.S_mse_1996016

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → Real.sqrt x + Real.sqrt y ≤ x / Real.sqrt y + y / Real.sqrt x := by
  sorry

end OMA.S_mse_1996016
