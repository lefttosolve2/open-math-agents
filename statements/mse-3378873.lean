import Mathlib

/-!
# a^8 + b^8 >= a^3 b^5 + a^5 b^3 for a, b >= 0

The question asks for a proof that `a^8 + b^8 ≥ a^3 b^5 + a^5 b^3` for `a, b ≥ 0`.
Formalized here: for real `a, b ≥ 0`, `a ^ 8 + b ^ 8 ≥ a ^ 3 * b ^ 5 + a ^ 5 * b ^ 3`.

Source: https://math.stackexchange.com/questions/3378873
-/

namespace OMA.S_mse_3378873

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 8 + b ^ 8 ≥ a ^ 3 * b ^ 5 + a ^ 5 * b ^ 3 := by
  sorry

end OMA.S_mse_3378873
