import Mathlib

/-!
# lim (6n³ − 1)/(3n³ − n − 1) = 2

The question: using the definition of the limit of a sequence, prove `lim_{n→∞} (6n³ − 1)/(3n³ − n − 1) = 2`. Stated for natural `n` as a `Filter.Tendsto` limit. For `n ≥ 1`, dividing by `n³` gives `(6 − u³)/(3 − u² − u³)` with `u = 1/n → 0`.

Source: https://math.stackexchange.com/questions/1669593
-/

namespace OMA.S_mse_1669593

theorem main : Filter.Tendsto (fun n : ℕ => (6 * (n : ℝ) ^ 3 - 1) / (3 * (n : ℝ) ^ 3 - n - 1)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_1669593
