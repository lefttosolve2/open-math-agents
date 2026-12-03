import Mathlib

/-!
# a^3 + b^3 + c^3 + d^3 ≥ 1/2

The question asks for a proof that if `a, b, c, d ≥ -1` and `a + b + c + d = 2` then
`a^3 + b^3 + c^3 + d^3 ≥ 1/2`.
Formalized here: that statement.

Source: https://math.stackexchange.com/questions/3492663
-/

namespace OMA.S_mse_3492663

theorem main : ∀ a b c d : ℝ, -1 ≤ a → -1 ≤ b → -1 ≤ c → -1 ≤ d → a + b + c + d = 2 → 1 / 2 ≤ a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  sorry

end OMA.S_mse_3492663
