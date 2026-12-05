import Mathlib

/-!
# If a ≥ b ≥ c ≥ 0 and a + b + c ≤ 1 then a² + 3b² + 5c² ≤ 1

The question asks: `a ≥ b ≥ c ≥ 0` and `a + b + c ≤ 1`; prove that `a² + 3b² + 5c² ≤ 1`.
Formalized here for real `a, b, c`.

Source: https://math.stackexchange.com/questions/4186722
-/

namespace OMA.S_mse_4186722

theorem main : ∀ a b c : ℝ, a ≥ b → b ≥ c → c ≥ 0 → a + b + c ≤ 1 → a ^ 2 + 3 * b ^ 2 + 5 * c ^ 2 ≤ 1 := by
  sorry

end OMA.S_mse_4186722
