import Mathlib

/-!
# ∛60 > 2 + ∛7

The question asks to prove `∛60 > 2 + ∛7`.
Formalized with real cube roots written as `x ^ (1/3)` for positive `x`.

Source: https://math.stackexchange.com/questions/207036
-/

namespace OMA.S_mse_207036

theorem main : (60 : ℝ) ^ ((1 : ℝ) / 3) > 2 + (7 : ℝ) ^ ((1 : ℝ) / 3) := by
  sorry

end OMA.S_mse_207036
