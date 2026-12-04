import Mathlib

/-!
# m³ + 14n³ = 12 has no integer solutions

The question asks to show that `m³ + 14n³ = 12` has no solution in the integers.
Formalized here as the nonexistence of integers `m, n` with `m^3 + 14 n^3 = 12`.

Source: https://math.stackexchange.com/questions/1330216
-/

namespace OMA.S_mse_1330216

theorem main : ¬ ∃ m n : ℤ, m ^ 3 + 14 * n ^ 3 = 12 := by
  sorry

end OMA.S_mse_1330216
