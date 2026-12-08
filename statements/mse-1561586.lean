import Mathlib

/-!
# The cross product on ℝ³ has no identity element

The question: is there `e ∈ ℝ³` with `e × v = v × e = v` for all `v ∈ ℝ³`? No. Taking `v = e` gives `e = e × e = 0`, and then `0 × v = 0 ≠ v` for `v = (1, 0, 0)`.

Source: https://math.stackexchange.com/questions/1561586
-/

namespace OMA.S_mse_1561586

theorem main : ¬ ∃ e : Fin 3 → ℝ, ∀ v : Fin 3 → ℝ, crossProduct e v = v ∧ crossProduct v e = v := by
  sorry

end OMA.S_mse_1561586
