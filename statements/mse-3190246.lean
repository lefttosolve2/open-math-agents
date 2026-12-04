import Mathlib

/-!
# The solutions of (1 + 1/z)^4 = 1 are collinear

The question asks to show that the solutions `z` of `(1 + 1/z)^4 = 1` are collinear points of the complex plane.
Formalized here as: there is a real line `a·Re z + b·Im z = c` (with `(a, b) ≠ (0, 0)`) containing every nonzero solution. `z = 0` is excluded because `1/z` is undefined there.

Source: https://math.stackexchange.com/questions/3190246
-/

namespace OMA.S_mse_3190246

theorem main : ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z : ℂ, z ≠ 0 → (1 + 1 / z) ^ 4 = 1 → a * z.re + b * z.im = c := by
  sorry

end OMA.S_mse_3190246
