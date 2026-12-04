import Mathlib

/-!
# m + 4/m^2 >= 3 for every m > 0

The question asks to prove `m + 4/m^2 ≥ 3` for every `m > 0`.
Formalized here for real `m > 0`.

Source: https://math.stackexchange.com/questions/1001834
-/

namespace OMA.S_mse_1001834

theorem main : ∀ m : ℝ, 0 < m → 3 ≤ m + 4 / m ^ 2 := by
  sorry

end OMA.S_mse_1001834
