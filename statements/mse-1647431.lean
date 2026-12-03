import Mathlib

/-!
# e^x (1 - e^x) ≤ 1/4 for x < 0

The question asks whether `e^x (1 - e^x) ≤ 1/4` holds for `x < 0`.
Formalized here for real `x < 0`; it holds.

Source: https://math.stackexchange.com/questions/1647431
-/

namespace OMA.S_mse_1647431

theorem main : ∀ x : ℝ, x < 0 → Real.exp x * (1 - Real.exp x) ≤ 1 / 4 := by
  sorry

end OMA.S_mse_1647431
