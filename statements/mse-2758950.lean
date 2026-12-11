import Mathlib

/-!
# (1/a + 1/(bc))(1/b + 1/(ca))(1/c + 1/(ab)) >= 1728 when a + b + c = 1

The question (an olympiad problem) asks to show `(1/a + 1/(bc))(1/b + 1/(ca))(1/c + 1/(ab)) ≥ 1728` for positive reals with `a + b + c = 1`.
Formalized here over `ℝ` exactly so.

Source: https://math.stackexchange.com/questions/2758950
-/

namespace OMA.S_mse_2758950

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 → 1728 ≤ (1 / a + 1 / (b * c)) * (1 / b + 1 / (c * a)) * (1 / c + 1 / (a * b)) := by
  sorry

end OMA.S_mse_2758950
