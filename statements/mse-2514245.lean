import Mathlib

/-!
# t/(t + 1) ≤ 1 − e^{−t} ≤ 2t/(1 + t) for t > 0

The question asks to prove that for `t > 0`, `t/(t + 1) ≤ 1 − e^{−t} ≤ 2t/(1 + t)`.

Source: https://math.stackexchange.com/questions/2514245
-/

namespace OMA.S_mse_2514245

theorem main : ∀ t : ℝ, 0 < t → t / (t + 1) ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ 2 * t / (1 + t) := by
  sorry

end OMA.S_mse_2514245
