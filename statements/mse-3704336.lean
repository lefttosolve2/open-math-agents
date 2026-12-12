import Mathlib

/-!
# a^3 b + b^3 c + c^3 a ≥ abc(a + b + c)

The question asks for a proof that `a^3 b + b^3 c + c^3 a ≥ abc(a+b+c)` for positive reals.
Formalized here: the inequality for positive real `a, b, c`.

Source: https://math.stackexchange.com/questions/3704336
-/

namespace OMA.S_mse_3704336

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c * (a + b + c) ≤ a ^ 3 * b + b ^ 3 * c + c ^ 3 * a := by
  sorry

end OMA.S_mse_3704336
