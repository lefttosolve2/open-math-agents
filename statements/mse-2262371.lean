import Mathlib

/-!
# 2/(a+b) + 2/(b+c) + 2/(c+a) ≥ 9/(a+b+c)

The question asks for a proof that `2/(a+b) + 2/(b+c) + 2/(c+a) ≥ 9/(a+b+c)` for positive reals.
Formalized here: for positive reals `a, b, c`, the inequality holds.

Source: https://math.stackexchange.com/questions/2262371
-/

namespace OMA.S_mse_2262371

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 9 / (a + b + c) ≤ 2 / (a + b) + 2 / (b + c) + 2 / (c + a) := by
  sorry

end OMA.S_mse_2262371
