import Mathlib

/-!
# If 0 ≤ x ≤ ε for all ε > 0 then x = 0

The question asks for a proof that if `x ≥ 0` and `x ≤ ε` for all `ε > 0` then `x = 0`.
Formalized here: for real `x`, that implication.

Source: https://math.stackexchange.com/questions/475549
-/

namespace OMA.S_mse_475549

theorem main : ∀ x : ℝ, 0 ≤ x → (∀ ε : ℝ, 0 < ε → x ≤ ε) → x = 0 := by
  sorry

end OMA.S_mse_475549
