import Mathlib

/-!
# If a² + b² − ab = c² then (a − c)(b − c) ≤ 0

The question asks to show, for positive numbers `a, b, c` with `a² + b² − ab = c²`, that `(a − c)(b − c) ≤ 0`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/3820511
-/

namespace OMA.S_mse_3820511

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 - a * b = c ^ 2 → (a - c) * (b - c) ≤ 0 := by
  sorry

end OMA.S_mse_3820511
