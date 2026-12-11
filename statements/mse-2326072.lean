import Mathlib

/-!
# aₙ₊₁ ≤ (bₙ + cₙ)/3, bₙ₊₁ ≤ (aₙ + cₙ)/3, cₙ₊₁ ≤ (aₙ + bₙ)/3 with positive terms force all three to 0

The question: three sequences of positive terms satisfy `aₙ₊₁ ≤ (bₙ + cₙ)/3`, `bₙ₊₁ ≤ (aₙ + cₙ)/3`, `cₙ₊₁ ≤ (aₙ + bₙ)/3`; decide whether they converge and find the limits. All three converge to `0`: the sum `sₙ = aₙ + bₙ + cₙ` satisfies `sₙ₊₁ ≤ (2/3)sₙ`, so `0 < aₙ, bₙ, cₙ ≤ (2/3)ⁿ s₀`.

Source: https://math.stackexchange.com/questions/2326072
-/

namespace OMA.S_mse_2326072

theorem main : ∀ a b c : ℕ → ℝ, (∀ n, 0 < a n) → (∀ n, 0 < b n) → (∀ n, 0 < c n) → (∀ n, a (n + 1) ≤ (b n + c n) / 3) → (∀ n, b (n + 1) ≤ (a n + c n) / 3) → (∀ n, c (n + 1) ≤ (a n + b n) / 3) → Filter.Tendsto a Filter.atTop (nhds 0) ∧ Filter.Tendsto b Filter.atTop (nhds 0) ∧ Filter.Tendsto c Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2326072
