import Mathlib

/-!
# ∑ 1/n² < 2

The question: show `∑_{n ≥ 1} 1/n² < 2`; the asker knows the value `π²/6` and wants another route. The statement is the inequality; the sum is indexed from `0` as `1/(n + 1)²`. It equals `π²/6`, and `π < 3.15` gives `π²/6 < 1.66`.

Source: https://math.stackexchange.com/questions/1000642
-/

namespace OMA.S_mse_1000642

theorem main : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 < 2 := by
  sorry

end OMA.S_mse_1000642
