import Mathlib

/-!
# |π/4 − (1 − 1/3 + 1/5 − 1/7 + 1/9)| < 0.1

The question: show `|π/4 − (1 − 1/3 + 1/5 − 1/7 + 1/9)| < 0.1` (the post points at the alternating series bound; the statement records the inequality). `0.1` is written `1/10`. The sum is `263/315 ≈ 0.835`, and `3.14 < π < 3.15` puts `π/4` in `(0.785, 0.7875)`.

Source: https://math.stackexchange.com/questions/3328422
-/

namespace OMA.S_mse_3328422

theorem main : |Real.pi / 4 - (1 - 1 / 3 + 1 / 5 - 1 / 7 + 1 / 9)| < (1 / 10 : ℝ) := by
  sorry

end OMA.S_mse_3328422
