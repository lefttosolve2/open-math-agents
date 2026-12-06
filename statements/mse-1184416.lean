import Mathlib

/-!
# If aₙ → 0 and bₙ is bounded, then aₙbₙ → 0

The question: prove that if `aₙ` converges to `0` and `bₙ` is bounded, then `aₙbₙ` converges to `0`. With `|bₙ| ≤ M`, `|aₙbₙ| ≤ M|aₙ| → 0`, and squeeze.

Source: https://math.stackexchange.com/questions/1184416
-/

namespace OMA.S_mse_1184416

theorem main : ∀ a b : ℕ → ℝ, Filter.Tendsto a Filter.atTop (nhds 0) → (∃ M : ℝ, ∀ n, |b n| ≤ M) → Filter.Tendsto (fun n => a n * b n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1184416
