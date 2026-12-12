import Mathlib

/-!
# |z| ≤ |z − 1| + 1 and |z − 1| ≤ |z| + 1

The question: prove that for any `z ∈ ℂ`, `|z| ≤ |z − 1| + 1` and `|z − 1| ≤ |z| + 1`. Both follow from the triangle inequality, writing `z = (z − 1) + 1` and `z − 1 = z − 1`.

Source: https://math.stackexchange.com/questions/470706
-/

namespace OMA.S_mse_470706

theorem main : ∀ z : ℂ, ‖z‖ ≤ ‖z - 1‖ + 1 ∧ ‖z - 1‖ ≤ ‖z‖ + 1 := by
  sorry

end OMA.S_mse_470706
