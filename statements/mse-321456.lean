import Mathlib

/-!
# A nonnegative real below every positive real is zero

The question asks for a proof that if `x ≥ 0` and `x ≤ E` for every positive real `E`, then `x = 0`.
Formalized here: for real `x`, `0 ≤ x` and `∀ E > 0, x ≤ E` imply `x = 0`.

Source: https://math.stackexchange.com/questions/321456
-/

namespace OMA.S_mse_321456

theorem main : ∀ x : ℝ, 0 ≤ x → (∀ E : ℝ, 0 < E → x ≤ E) → x = 0 := by
  sorry

end OMA.S_mse_321456
