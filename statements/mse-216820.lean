import Mathlib

/-!
# ℝ³ with componentwise operations is not a field

The question: why is `ℝ³` with componentwise addition and multiplication not a field, when each component is? Stated: the ring `Fin 3 → ℝ` (componentwise operations) is not a field. The nonzero element `(1, 0, 0)` has no inverse: `(1, 0, 0)·b` has second component `0`, never `1`.

Source: https://math.stackexchange.com/questions/216820
-/

namespace OMA.S_mse_216820

theorem main : ¬ IsField (Fin 3 → ℝ) := by
  sorry

end OMA.S_mse_216820
