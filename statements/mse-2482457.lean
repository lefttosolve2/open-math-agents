import Mathlib

/-!
# No rational number has square 3

The question asks for a proof that there is no rational number `r` with `r² = 3`.
Formalized here: for every rational `r`, `r ^ 2 ≠ 3`.

Source: https://math.stackexchange.com/questions/2482457
-/

namespace OMA.S_mse_2482457

theorem main : ∀ r : ℚ, r ^ 2 ≠ 3 := by
  sorry

end OMA.S_mse_2482457
