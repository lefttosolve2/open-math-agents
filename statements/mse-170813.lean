import Mathlib

/-!
# (-a+b+c)(a-b+c)(a+b-c) <= abc for positive reals

The question asks to prove `(-a+b+c)(a-b+c)(a+b-c) ≤ abc` for positive real numbers `a, b, c`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/170813
-/

namespace OMA.S_mse_170813

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (-a + b + c) * (a - b + c) * (a + b - c) ≤ a * b * c := by
  sorry

end OMA.S_mse_170813
