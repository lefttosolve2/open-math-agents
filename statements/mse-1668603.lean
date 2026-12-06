import Mathlib

/-!
# If aₙ + bₙ and aₙbₙ converge, so does aₙ² + bₙ²

The question: prove or disprove: if the limits of `(a_n + b_n)` and `(a_n b_n)` exist, the limit of `(a_n² + b_n²)` also exists. It is true, stated for real sequences: `a_n² + b_n² = (a_n + b_n)² − 2a_n b_n`.

Source: https://math.stackexchange.com/questions/1668603
-/

namespace OMA.S_mse_1668603

theorem main : ∀ (a b : ℕ → ℝ) (s p : ℝ), Filter.Tendsto (fun n => a n + b n) Filter.atTop (nhds s) → Filter.Tendsto (fun n => a n * b n) Filter.atTop (nhds p) → ∃ L : ℝ, Filter.Tendsto (fun n => a n ^ 2 + b n ^ 2) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1668603
