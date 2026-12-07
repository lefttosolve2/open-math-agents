import Mathlib

/-!
# a₁ = 1, aₙ₊₁ = 1/(3 + aₙ) converges to (√13 − 3)/2

The question: show that the sequence `a₁ = 1`, `aₙ₊₁ = 1/(3 + aₙ)` converges and find its limit. The sequence is indexed from `0`. The limit is `L = (√13 − 3)/2`, the positive root of `L(3 + L) = 1`. All terms are `≥ 0`, and `aₙ₊₁ − L = (L − aₙ)/((3 + aₙ)(3 + L))`, so `|aₙ₊₁ − L| ≤ |aₙ − L|/9`.

Source: https://math.stackexchange.com/questions/2888072
-/

namespace OMA.S_mse_2888072

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, a (n + 1) = 1 / (3 + a n)) → Filter.Tendsto a Filter.atTop (nhds ((-3 + Real.sqrt 13) / 2)) := by
  sorry

end OMA.S_mse_2888072
