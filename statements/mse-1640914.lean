import Mathlib

/-!
# (2n+1)/(2n+2) ≥ sqrt(n)/sqrt(n+1)

The question asks for a proof that for every integer `n ≥ 1`, `(2n+1)/(2n+2) ≥ √n/√(n+1)`.
Formalized here: the inequality in the reals.

Source: https://math.stackexchange.com/questions/1640914
-/

namespace OMA.S_mse_1640914

theorem main : ∀ n : ℕ, 1 ≤ n → Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
  sorry

end OMA.S_mse_1640914
