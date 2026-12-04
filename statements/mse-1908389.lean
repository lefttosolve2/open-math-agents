import Mathlib

/-!
# c^2/a + a^2/c + 16√(ac) ≥ 9(a + c) for a, c > 0

The question asks to show `c^2/a + a^2/c + 16√(ac) ≥ 9(a + c)` for `a, c > 0`.
Formalized for positive reals `a, c`.

Source: https://math.stackexchange.com/questions/1908389
-/

namespace OMA.S_mse_1908389

theorem main : ∀ a c : ℝ, 0 < a → 0 < c → c ^ 2 / a + a ^ 2 / c + 16 * Real.sqrt (a * c) ≥ 9 * (a + c) := by
  sorry

end OMA.S_mse_1908389
