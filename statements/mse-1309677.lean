import Mathlib

/-!
# ab/c + bc/a + ac/b ≥ a + b + c

The question asks for a proof that `ab/c + bc/a + ac/b ≥ a + b + c`.
Formalized here: for positive reals `a, b, c`.

Source: https://math.stackexchange.com/questions/1309677
-/

namespace OMA.S_mse_1309677

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c ≤ a * b / c + b * c / a + a * c / b := by
  sorry

end OMA.S_mse_1309677
