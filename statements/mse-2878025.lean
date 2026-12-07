import Mathlib

/-!
# n/(2n + 1) + 1/n³ is a Cauchy sequence

The question: show that `aₙ = n/(2n + 1) + 1/n³` is a Cauchy sequence. For `n ≥ 1` the term equals `1/(2 + 1/n) + (1/n)³`, which tends to `1/2`, and a convergent sequence is Cauchy.

Source: https://math.stackexchange.com/questions/2878025
-/

namespace OMA.S_mse_2878025

theorem main : CauchySeq (fun n : ℕ => (n : ℝ) / (2 * n + 1) + 1 / (n : ℝ) ^ 3) := by
  sorry

end OMA.S_mse_2878025
