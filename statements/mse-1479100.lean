import Mathlib

/-!
# If 2 divides x² − 5 then 4 divides x² − 5

The question asks to prove that if `2` divides `x² − 5` then `4` divides `x² − 5`.
Formalized here for integers `x`.

Source: https://math.stackexchange.com/questions/1479100
-/

namespace OMA.S_mse_1479100

theorem main : ∀ x : ℤ, 2 ∣ x ^ 2 - 5 → 4 ∣ x ^ 2 - 5 := by
  sorry

end OMA.S_mse_1479100
