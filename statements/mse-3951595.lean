import Mathlib

/-!
# x + 1/(x² + 1) is strictly increasing on ℝ

The question: show `f(x) = x + 1/(x² + 1)` is strictly increasing. For `x < y`, `1/(x² + 1) − 1/(y² + 1) = (y − x)(x + y)/((x² + 1)(y² + 1))`, and `x + y < (x² + 1)(y² + 1)` because `x² − x + y² − y + 1 > 0`.

Source: https://math.stackexchange.com/questions/3951595
-/

namespace OMA.S_mse_3951595

theorem main : StrictMono (fun x : ℝ => x + 1 / (x ^ 2 + 1)) := by
  sorry

end OMA.S_mse_3951595
