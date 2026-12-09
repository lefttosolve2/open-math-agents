import Mathlib

/-!
# ∛(5 − √2) is not rational

The question: prove that `∛(5 − √2)` is not a rational number. Stated as: no rational `q` has `q³ = 5 − √2` (the real cube root is the only real number with that cube). If it did, `√2 = 5 − q³` would be rational.

Source: https://math.stackexchange.com/questions/629157
-/

namespace OMA.S_mse_629157

theorem main : ¬ ∃ q : ℚ, (q : ℝ) ^ 3 = 5 - Real.sqrt 2 := by
  sorry

end OMA.S_mse_629157
