import Mathlib

/-!
# If aₙ → α and |bₙ − aₙ| ≤ 2⁻ⁿ r, then bₙ → α

The question: real sequences with `aₙ → α` and `|bₙ − aₙ| ≤ 2^{−n} r`, `r > 0`; show `bₙ → α`. `2^{−n} r` is written `r/2ⁿ`. `bₙ − aₙ → 0` by squeezing, and `bₙ = aₙ + (bₙ − aₙ)`.

Source: https://math.stackexchange.com/questions/3550566
-/

namespace OMA.S_mse_3550566

theorem main : ∀ (a b : ℕ → ℝ) (α r : ℝ), 0 < r → Filter.Tendsto a Filter.atTop (nhds α) → (∀ n, |b n - a n| ≤ r / 2 ^ n) → Filter.Tendsto b Filter.atTop (nhds α) := by
  sorry

end OMA.S_mse_3550566
