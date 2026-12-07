import Mathlib

/-!
# a₁ = 1, aₙ₊₁ = aₙ/2 + 1 converges to 2

The question: show that the sequence `a₁ = 1`, `aₙ₊₁ = ½aₙ + 1` converges and find its limit. Indexed from `0` here. By induction `aₙ = 2 − (1/2)ⁿ`, so the limit is `2`.

Source: https://math.stackexchange.com/questions/4464064
-/

namespace OMA.S_mse_4464064

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, a (n + 1) = a n / 2 + 1) → Filter.Tendsto a Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_4464064
