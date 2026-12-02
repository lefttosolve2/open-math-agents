import Mathlib

/-!
# If 31 divides 6x + 11y then 31 divides x + 7y

For integers `x`, `y`: if `31 ∣ 6x + 11y` then `31 ∣ x + 7y`.

Source: https://math.stackexchange.com/questions/2232470
-/

namespace OMA.S_mse_2232470

theorem main : ∀ x y : ℤ, 31 ∣ 6 * x + 11 * y → 31 ∣ x + 7 * y := by
  sorry

end OMA.S_mse_2232470
