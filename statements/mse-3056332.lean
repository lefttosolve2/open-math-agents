import Mathlib

/-!
# a₀ = 0, aₙ₊₁ = (6 + aₙ)/(6 − aₙ) stays in [0, 2)

The question: with `a₀ = 0` and `aₙ₊₁ = (6 + aₙ)/(6 − aₙ)`, prove `aₙ ∈ [0, 2)` for all `n`. By induction: if `0 ≤ aₙ < 2` then `6 − aₙ > 4 > 0`, the quotient is nonnegative, and `6 + aₙ < 2(6 − aₙ)` because `3aₙ < 6`.

Source: https://math.stackexchange.com/questions/3056332
-/

namespace OMA.S_mse_3056332

theorem main : ∀ a : ℕ → ℝ, a 0 = 0 → (∀ n, a (n + 1) = (6 + a n) / (6 - a n)) → ∀ n, 0 ≤ a n ∧ a n < 2 := by
  sorry

end OMA.S_mse_3056332
