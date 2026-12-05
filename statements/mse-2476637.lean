import Mathlib

/-!
# If p + √2·q = 0 for rationals p, q then p = q = 0

The question asks to prove that `p + √2 q = 0` forces `p = q = 0`.
Formalized here for rational `p q`.

Source: https://math.stackexchange.com/questions/2476637
-/

namespace OMA.S_mse_2476637

theorem main : ∀ p q : ℚ, (p : ℝ) + Real.sqrt 2 * q = 0 → p = 0 ∧ q = 0 := by
  sorry

end OMA.S_mse_2476637
