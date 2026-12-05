import Mathlib

/-!
# 1/(1/(a+c) + 1/(b+d)) ≥ 1/(1/a + 1/b) + 1/(1/c + 1/d)

The question asks to prove that for positive reals `a, b, c, d`, `1/(1/(a+c) + 1/(b+d)) ≥ 1/(1/a + 1/b) + 1/(1/c + 1/d)`.
Formalized here as stated, for positive reals.

Source: https://math.stackexchange.com/questions/1116903
-/

namespace OMA.S_mse_1116903

theorem main : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 1 / (1 / a + 1 / b) + 1 / (1 / c + 1 / d) ≤ 1 / (1 / (a + c) + 1 / (b + d)) := by
  sorry

end OMA.S_mse_1116903
