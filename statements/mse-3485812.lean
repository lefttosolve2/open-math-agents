import Mathlib

/-!
# If aₙ → 0 and bₙ → ∞, then aₙ^{bₙ} → 0

The question: `aₙ → 0` and `bₙ → ∞`; prove `aₙ^{bₙ} → 0`. Added: `aₙ ≥ 0`, so that the real power `aₙ^{bₙ}` is defined. Eventually `aₙ ≤ 1/2` and `bₙ ≥ 1`, so `0 ≤ aₙ^{bₙ} ≤ (1/2)^{bₙ} → 0`.

Source: https://math.stackexchange.com/questions/3485812
-/

namespace OMA.S_mse_3485812

theorem main : ∀ a b : ℕ → ℝ, (∀ n, 0 ≤ a n) → Filter.Tendsto a Filter.atTop (nhds 0) → Filter.Tendsto b Filter.atTop Filter.atTop → Filter.Tendsto (fun n => a n ^ b n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3485812
