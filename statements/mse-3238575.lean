import Mathlib

/-!
# Solve (x+2)(x-3)(x-1) + 4 = 0 by factoring

The question asks to use the factor `x + a + b + c` to solve `(x+2)(x-3)(x-1) + 4 = 0`.
Formalized here: for real `x`, the equation holds iff `x = 2` or `x = √5` or `x = -√5`.

Source: https://math.stackexchange.com/questions/3238575
-/

namespace OMA.S_mse_3238575

theorem main : ∀ x : ℝ, (x + 2) * (x - 3) * (x - 1) + 4 = 0 ↔ (x = 2 ∨ x = Real.sqrt 5 ∨ x = -Real.sqrt 5) := by
  sorry

end OMA.S_mse_3238575
