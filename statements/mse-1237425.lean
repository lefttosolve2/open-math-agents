import Mathlib

/-!
# Sums, differences and products of algebraic numbers are algebraic

The question asks for a proof that if `a` and `b` are algebraic then `a + b`, `a - b` and `ab` are algebraic.
Formalized here: for reals algebraic over `ℚ`, the three combinations are algebraic over `ℚ`.

Source: https://math.stackexchange.com/questions/1237425
-/

namespace OMA.S_mse_1237425

theorem main : ∀ a b : ℝ, IsAlgebraic ℚ a → IsAlgebraic ℚ b → IsAlgebraic ℚ (a + b) ∧ IsAlgebraic ℚ (a - b) ∧ IsAlgebraic ℚ (a * b) := by
  sorry

end OMA.S_mse_1237425
