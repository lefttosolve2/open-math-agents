import Mathlib

/-!
# No rational r has r^3 = 6

The question asks to show that there are no rational numbers `r` with `r^3 = 6`.
Formalized here: there is no `r : ℚ` with `r ^ 3 = 6`.

Source: https://math.stackexchange.com/questions/2511028
-/

namespace OMA.S_mse_2511028

theorem main : ¬ ∃ r : ℚ, r ^ 3 = 6 := by
  sorry

end OMA.S_mse_2511028
