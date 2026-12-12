import Mathlib

/-!
# If a > 0 and ab > 0 then b > 0

The question asks for a proof that `a > 0` and `ab > 0` give `b > 0`.
Formalized here: the implication for real `a, b`.

Source: https://math.stackexchange.com/questions/3866244
-/

namespace OMA.S_mse_3866244

theorem main : ∀ a b : ℝ, 0 < a → 0 < a * b → 0 < b := by
  sorry

end OMA.S_mse_3866244
