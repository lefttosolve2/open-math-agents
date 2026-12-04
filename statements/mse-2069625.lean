import Mathlib

/-!
# a^2 + b^2 > ab for positive reals a, b

The question asks to prove that if `a, b` are positive reals then `a^2 + b^2 > ab`.
Formalized for real `a, b > 0`.

Source: https://math.stackexchange.com/questions/2069625
-/

namespace OMA.S_mse_2069625

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a ^ 2 + b ^ 2 > a * b := by
  sorry

end OMA.S_mse_2069625
