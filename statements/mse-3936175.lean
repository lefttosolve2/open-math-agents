import Mathlib

/-!
# a² + b² ≤ 1 and c² + d² < 1 give a² + b² + c² + d² ≤ 1 + a²c² + b²d² + b²c² + a²d²

The question asks whether `a² + b² ≤ 1` and `c² + d² < 1` imply `a² + b² + c² + d² ≤ 1 + a²c² + b²d² + b²c² + a²d²`. It is true.
Formalized here for real `a, b, c, d`.

Source: https://math.stackexchange.com/questions/3936175
-/

namespace OMA.S_mse_3936175

theorem main : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 ≤ 1 → c ^ 2 + d ^ 2 < 1 → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1 + a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 := by
  sorry

end OMA.S_mse_3936175
