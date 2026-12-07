import Mathlib

/-!
# The roots of x² − (2 + k)x − 3 are real and of opposite signs

The question: prove that for every `k` the roots of `x² − (2 + k)x − 3` are real, and that they have opposite signs. Stated for real `k`: there are reals `r < 0 < s` that are exactly the roots. The discriminant `(2 + k)² + 12` is positive and its root exceeds `|2 + k|`, so the roots `((2 + k) ± √((2 + k)² + 12))/2` straddle `0` (their product is `−3`).

Source: https://math.stackexchange.com/questions/2228975
-/

namespace OMA.S_mse_2228975

theorem main : ∀ k : ℝ, ∃ r s : ℝ, r < 0 ∧ 0 < s ∧ ∀ x : ℝ, (x ^ 2 - (2 + k) * x - 3 = 0 ↔ x = r ∨ x = s) := by
  sorry

end OMA.S_mse_2228975
