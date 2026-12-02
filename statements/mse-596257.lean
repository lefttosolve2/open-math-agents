import Mathlib

/-!
# 4(a^3 + b^3) ≥ (a + b)^3 and 9(a^3 + b^3 + c^3) ≥ (a + b + c)^3

The question asks for proofs, for positive reals, of `4(a^3 + b^3) ≥ (a + b)^3` and `9(a^3 + b^3 + c^3) ≥ (a + b + c)^3`.
Formalized here: both inequalities, as a conjunction, for positive reals `a`, `b`, `c`.

Source: https://math.stackexchange.com/questions/596257
-/

namespace OMA.S_mse_596257

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    4 * (a ^ 3 + b ^ 3) ≥ (a + b) ^ 3 ∧ 9 * (a ^ 3 + b ^ 3 + c ^ 3) ≥ (a + b + c) ^ 3 := by
  sorry

end OMA.S_mse_596257
