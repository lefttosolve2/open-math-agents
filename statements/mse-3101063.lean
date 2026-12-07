import Mathlib

/-!
# aₙ > n + 1/3 for n ≥ 4 when aₙ₊₂ = aₙ₊₁ + (2n + 1)/(n + 2) · aₙ

The question: with `a₁ = 1`, `a₂ = 3/2`, `aₙ₊₂ = aₙ₊₁ + (2n + 1)aₙ/(n + 2)` for `n ≥ 1`, prove `aₙ > n + 1/3` for `n ≥ 4`, and check an induction attempt. The value `a₀` is unused. `a₄ = 35/8` and `a₅ = 63/8` start a two-step induction; for `n ≥ 4`, `(2n + 1)aₙ/(n + 2) > (2n + 1)(n + 1/3)/(n + 2) ≥ 1`.

Source: https://math.stackexchange.com/questions/3101063
-/

namespace OMA.S_mse_3101063

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → a 2 = 3 / 2 → (∀ n : ℕ, 1 ≤ n → a (n + 2) = a (n + 1) + (2 * (n : ℝ) + 1) / ((n : ℝ) + 2) * a n) → ∀ n : ℕ, 4 ≤ n → (n : ℝ) + 1 / 3 < a n := by
  sorry

end OMA.S_mse_3101063
