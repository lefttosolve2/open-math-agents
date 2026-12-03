import Mathlib

/-!
# The cross product is distributive over addition

For vectors `u, v, w` in `ℝ³`: `(u + v) × w = u × w + v × w`.

Source: https://math.stackexchange.com/questions/1115748
-/

namespace OMA.S_mse_1115748

theorem main : ∀ u v w : Fin 3 → ℝ, crossProduct (u + v) w = crossProduct u w + crossProduct v w := by
  sorry

end OMA.S_mse_1115748
