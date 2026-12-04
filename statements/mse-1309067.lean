import Mathlib

/-!
# (1/2)(a+b)^2 + (1/4)(a+b) ≥ a√b + b√a

The question asks to prove `(1/2)(a+b)^2 + (1/4)(a+b) ≥ a√b + b√a` for `a, b ≥ 0`.
Formalized for real `a, b ≥ 0` with `Real.sqrt`.

Source: https://math.stackexchange.com/questions/1309067
-/

namespace OMA.S_mse_1309067

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * √b + b * √a ≤ 1 / 2 * (a + b) ^ 2 + 1 / 4 * (a + b) := by
  sorry

end OMA.S_mse_1309067
