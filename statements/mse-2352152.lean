import Mathlib

/-!
# If aₙbₙ → 1 and aₙ + bₙ → 2, then aₙ → 1 and bₙ → 1

The question: for real sequences with `aₙbₙ → 1` and `aₙ + bₙ → 2`, do `aₙ` and `bₙ` both converge to `1`? Yes. Since `(aₙ − bₙ)² = (aₙ + bₙ)² − 4aₙbₙ → 4 − 4 = 0`, `aₙ − bₙ → 0`, and then `aₙ = ((aₙ + bₙ) + (aₙ − bₙ))/2 → 1` and `bₙ = ((aₙ + bₙ) − (aₙ − bₙ))/2 → 1`.

Source: https://math.stackexchange.com/questions/2352152
-/

namespace OMA.S_mse_2352152

theorem main : ∀ a b : ℕ → ℝ, Filter.Tendsto (fun n => a n * b n) Filter.atTop (nhds 1) → Filter.Tendsto (fun n => a n + b n) Filter.atTop (nhds 2) → Filter.Tendsto a Filter.atTop (nhds 1) ∧ Filter.Tendsto b Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_2352152
