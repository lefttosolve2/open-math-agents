import Mathlib

/-!
# (1+x+y)^2 + (1+y+z)^2 + (1+z+x)^2 <= 3(x+y+z)^2 when xyz >= 1, equality iff x = y = z = 1

The question asks to prove that for positive reals `x, y, z` with `xyz ≥ 1`, `(1+x+y)^2 + (1+y+z)^2 + (1+z+x)^2 ≤ 3(x+y+z)^2`, with equality if and only if `x = y = z = 1`.
Formalized here as the inequality together with the equality case.

Source: https://math.stackexchange.com/questions/1752731
-/

namespace OMA.S_mse_1752731

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → 1 ≤ x * y * z → (1 + x + y) ^ 2 + (1 + y + z) ^ 2 + (1 + z + x) ^ 2 ≤ 3 * (x + y + z) ^ 2 ∧ ((1 + x + y) ^ 2 + (1 + y + z) ^ 2 + (1 + z + x) ^ 2 = 3 * (x + y + z) ^ 2 ↔ x = 1 ∧ y = 1 ∧ z = 1) := by
  sorry

end OMA.S_mse_1752731
