import Mathlib

/-!
# x^15 + 7x^3 - 5 = 0 has exactly one real solution

The question asks to prove that `x^15 + 7x^3 - 5 = 0` has exactly one real solution.
Formalized here as `∃! x : ℝ, x ^ 15 + 7 * x ^ 3 - 5 = 0`.

Source: https://math.stackexchange.com/questions/1979783
-/

namespace OMA.S_mse_1979783

theorem main : ∃! x : ℝ, x ^ 15 + 7 * x ^ 3 - 5 = 0 := by
  sorry

end OMA.S_mse_1979783
