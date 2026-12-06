import Mathlib

/-!
# aₙ − bₙ → 0 does not force lim aₙ = lim bₙ

The question: show that `lim(aₙ − bₙ) = 0` does not imply `lim aₙ = lim bₙ`, by a counterexample. With `aₙ = bₙ = n`, `aₙ − bₙ = 0 → 0` while `aₙ` has no limit, so `lim aₙ = lim bₙ` has no meaning.

Source: https://math.stackexchange.com/questions/1966907
-/

namespace OMA.S_mse_1966907

theorem main : ∃ a b : ℕ → ℝ, Filter.Tendsto (fun n => a n - b n) Filter.atTop (nhds 0) ∧ ¬ ∃ L, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1966907
