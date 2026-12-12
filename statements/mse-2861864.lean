import Mathlib

/-!
# (2n² − 3n + 5)/(9 − n²) → −2

The question: prove that `lim_{n→∞} (2n² − 3n + 5)/(9 − n²) = −2` for the sequence. For `n > 3` the term equals `(2 − 3/n + 5/n²)/(9/n² − 1)`, and `1/n → 0`.

Source: https://math.stackexchange.com/questions/2861864
-/

namespace OMA.S_mse_2861864

theorem main : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) ^ 2 - 3 * n + 5) / (9 - (n : ℝ) ^ 2)) Filter.atTop (nhds (-2)) := by
  sorry

end OMA.S_mse_2861864
