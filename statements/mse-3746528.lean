import Mathlib

/-!
# If a₁ ≥ 2 and aₙ₊₁ = 1 + √(aₙ − 1), then aₙ → 2

The question: prove that `aₙ` converges when `a₁ ≥ 2` and `aₙ₊₁ = 1 + √(aₙ − 1)`, and find the limit. The sequence is indexed from `0`. By induction `aₙ ≥ 2`; with `s = √(aₙ − 1) ≥ 1`, `aₙ₊₁ − 2 = s − 1 ≤ (s² − 1)/2 = (aₙ − 2)/2`. So `0 ≤ aₙ − 2 ≤ (a₀ − 2)/2ⁿ`, and the limit is `2`.

Source: https://math.stackexchange.com/questions/3746528
-/

namespace OMA.S_mse_3746528

theorem main : ∀ a : ℕ → ℝ, 2 ≤ a 0 → (∀ n, a (n + 1) = 1 + Real.sqrt (a n - 1)) → Filter.Tendsto a Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_3746528
