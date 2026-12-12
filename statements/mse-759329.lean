import Mathlib

/-!
# For all real x, 2^x > x

The question asks to prove `2^x > x` for all real `x`.
Formalized here with the real power `2 ^ x`.

Source: https://math.stackexchange.com/questions/759329
-/

namespace OMA.S_mse_759329

theorem main : ∀ x : ℝ, x < (2 : ℝ) ^ x := by
  sorry

end OMA.S_mse_759329
