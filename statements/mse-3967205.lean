import Mathlib

/-!
# 1 − cos x ≥ x²/3 for |x| ≤ 1

The question asks how to show `1 − cos x ≥ x²/3` for `|x| ≤ 1`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/3967205
-/

namespace OMA.S_mse_3967205

theorem main : ∀ x : ℝ, |x| ≤ 1 → 1 - Real.cos x ≥ x ^ 2 / 3 := by
  sorry

end OMA.S_mse_3967205
