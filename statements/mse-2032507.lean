import Mathlib

/-!
# If a > 0 then 1 + a^9 ≤ 1/a + a^10

The question asks for an algebraic proof that `1 + a⁹ ≤ 1/a + a¹⁰` for `a > 0`.
Formalized here: for real `a > 0`, that inequality.

Source: https://math.stackexchange.com/questions/2032507
-/

namespace OMA.S_mse_2032507

theorem main : ∀ a : ℝ, 0 < a → 1 + a ^ 9 ≤ 1 / a + a ^ 10 := by
  sorry

end OMA.S_mse_2032507
