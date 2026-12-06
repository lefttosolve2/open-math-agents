import Mathlib

/-!
# (1 + 4n²)/(2 + 2n²) is a Cauchy sequence

The question: show that `(1 + 4n²)/(2 + 2n²)` is a Cauchy sequence. Stated for natural `n`. `(1 + 4n²)/(2 + 2n²) = 2 − 3/(2 + 2n²) → 2`, and a convergent sequence is Cauchy.

Source: https://math.stackexchange.com/questions/1539786
-/

namespace OMA.S_mse_1539786

theorem main : CauchySeq (fun n : ℕ => (1 + 4 * (n : ℝ) ^ 2) / (2 + 2 * (n : ℝ) ^ 2)) := by
  sorry

end OMA.S_mse_1539786
