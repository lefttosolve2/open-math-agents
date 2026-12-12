import Mathlib

/-!
# (1+a+b)(1+b+c)(1+c+a) ≥ 9(ab+bc+ca)

The question asks to prove `(1+a+b)(1+b+c)(1+c+a) ≥ 9(ab+bc+ca)` for non-negative reals `a, b, c`.
Formalized exactly so.

Source: https://math.stackexchange.com/questions/1996771
-/

namespace OMA.S_mse_1996771

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 9 * (a * b + b * c + c * a) ≤ (1 + a + b) * (1 + b + c) * (1 + c + a) := by
  sorry

end OMA.S_mse_1996771
