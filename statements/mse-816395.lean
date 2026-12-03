import Mathlib

/-!
# x² > (x - y)(x + y) when y ≠ 0

The question asks whether `x² > (x-y)(x+y)`. It holds exactly when `y ≠ 0`.
Formalized here: for real `x, y` with `y ≠ 0`.

Source: https://math.stackexchange.com/questions/816395
-/

namespace OMA.S_mse_816395

theorem main : ∀ x y : ℝ, y ≠ 0 → (x - y) * (x + y) < x ^ 2 := by
  sorry

end OMA.S_mse_816395
