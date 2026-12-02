import Mathlib

/-!
# 1 + (1/2) ln x ≤ sqrt(x) for x ≥ 1

The question asks for a proof that `1 + (1/2) ln x ≤ √x` when `x ≥ 1`.
Formalized here: as stated.

Source: https://math.stackexchange.com/questions/4028228
-/

namespace OMA.S_mse_4028228

theorem main : ∀ x : ℝ, 1 ≤ x → 1 + 1 / 2 * Real.log x ≤ Real.sqrt x := by
  sorry

end OMA.S_mse_4028228
