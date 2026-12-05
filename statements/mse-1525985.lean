import Mathlib

/-!
# If p = 3(x² + 1)/(2x − 1) then p² − 3(p + 3) ≥ 0

The question asks: if `x` is real and `p = 3(x² + 1)/(2x − 1)`, prove that `p² − 3(p + 3) ≥ 0`.
Formalized here with the hypothesis `2x − 1 ≠ 0`, which the definition of `p` requires.

Source: https://math.stackexchange.com/questions/1525985
-/

namespace OMA.S_mse_1525985

theorem main : ∀ x p : ℝ, 2 * x - 1 ≠ 0 → p = 3 * (x ^ 2 + 1) / (2 * x - 1) → p ^ 2 - 3 * (p + 3) ≥ 0 := by
  sorry

end OMA.S_mse_1525985
