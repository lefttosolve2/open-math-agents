import Mathlib

/-!
# The series of 4^n (n!)^2 / (2n)! diverges

The question asks to show that `∑ 4^n (n!)^2 / (2n)!` diverges (without Stirling).
Formalized as: the sequence of terms is not summable over the reals. The terms are positive, so divergence of the series is non-summability; the starting index does not matter.

Source: https://math.stackexchange.com/questions/2765353
-/

namespace OMA.S_mse_2765353

theorem main : ¬ Summable (fun n : ℕ => (4 : ℝ) ^ n * ((n.factorial : ℝ)) ^ 2 / ((2 * n).factorial : ℝ)) := by
  sorry

end OMA.S_mse_2765353
