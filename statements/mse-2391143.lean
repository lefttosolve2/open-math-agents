import Mathlib

/-!
# Real triples with x^2+1 = 2y, y^2+1 = 2z, z^2+1 = 2x

The question asks to find all real triples `(x, y, z)` with `x^2 + 1 = 2y`, `y^2 + 1 = 2z`, `z^2 + 1 = 2x`.
Formalized here with the answer: the only solution is `x = y = z = 1`.

Source: https://math.stackexchange.com/questions/2391143
-/

namespace OMA.S_mse_2391143

theorem main : ∀ x y z : ℝ, (x ^ 2 + 1 = 2 * y ∧ y ^ 2 + 1 = 2 * z ∧ z ^ 2 + 1 = 2 * x) ↔ (x = 1 ∧ y = 1 ∧ z = 1) := by
  sorry

end OMA.S_mse_2391143
