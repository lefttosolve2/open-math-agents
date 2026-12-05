import Mathlib

/-!
# sin(x)/x < 1 for every real x ≠ 0

The question asks for a good way to show that `sin(x)/x` is bounded above by `1`.
Formalized here as the strict bound `sin(x)/x < 1` for every real `x ≠ 0`.

Source: https://math.stackexchange.com/questions/1725574
-/

namespace OMA.S_mse_1725574

theorem main : ∀ x : ℝ, x ≠ 0 → Real.sin x / x < 1 := by
  sorry

end OMA.S_mse_1725574
