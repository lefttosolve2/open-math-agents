import Mathlib

/-!
# Sum of 1/(11 + a^2) is at most 1/3 when a + b + c + d = 4

The question asks to prove that for positive `a, b, c, d` with `a + b + c + d = 4`, the sum of `1/(11 + x^2)` over the four numbers is at most `1/3`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/650900
-/

namespace OMA.S_mse_650900

theorem main : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a + b + c + d = 4 → 1 / (11 + a ^ 2) + 1 / (11 + b ^ 2) + 1 / (11 + c ^ 2) + 1 / (11 + d ^ 2) ≤ 1 / 3 := by
  sorry

end OMA.S_mse_650900
