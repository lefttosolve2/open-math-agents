import Mathlib

/-!
# 1 − cos x < x² for x ≠ 0

The question asks to prove (using the mean value theorem) that `1 − cos x < x²` for `x ≠ 0`.
Formalized here for real `x ≠ 0`; the proof uses the bound `cos x ≥ 1 − x²/2`.

Source: https://math.stackexchange.com/questions/1907064
-/

namespace OMA.S_mse_1907064

theorem main : ∀ x : ℝ, x ≠ 0 → 1 - Real.cos x < x ^ 2 := by
  sorry

end OMA.S_mse_1907064
