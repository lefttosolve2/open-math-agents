import Mathlib

/-!
# (a−1)x² + 3(a+1)x + 4(a−1) = 0 has a real solution iff 7a² − 50a + 7 ≤ 0

The question: prove that `(a − 1)x² + 3(a + 1)x + 4(a − 1) = 0` has real solutions (in `x`) if and only if `7a² − 50a + 7 ≤ 0`, for real `a`.

Source: https://math.stackexchange.com/questions/250361
-/

namespace OMA.S_mse_250361

theorem main : ∀ a : ℝ, (∃ x : ℝ, (a - 1) * x ^ 2 + 3 * (a + 1) * x + 4 * (a - 1) = 0) ↔ 7 * a ^ 2 - 50 * a + 7 ≤ 0 := by
  sorry

end OMA.S_mse_250361
