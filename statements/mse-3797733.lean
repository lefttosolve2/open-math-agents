import Mathlib

/-!
# If 5^(aₙ₊₁ − aₙ) = 1 + 1/(n + 2/3) and a₁ = 1, then ⌊a₂₀₇⌋ = 3

The question: `5^(aₙ₊₁ − aₙ) = 1 + 1/(n + 2/3)` for `n ≥ 1` and `a₁ = 1`; prove `⌊a₂₀₇⌋ = 3`. By induction `5^(aₙ) = 3n + 2` for `n ≥ 1`, so `5^(a₂₀₇) = 623`, and `125 ≤ 623 < 625` gives `3 ≤ a₂₀₇ < 4`.

Source: https://math.stackexchange.com/questions/3797733
-/

namespace OMA.S_mse_3797733

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n : ℕ, 1 ≤ n → (5 : ℝ) ^ (a (n + 1) - a n) = 1 + 1 / ((n : ℝ) + 2 / 3)) → ⌊a 207⌋ = 3 := by
  sorry

end OMA.S_mse_3797733
