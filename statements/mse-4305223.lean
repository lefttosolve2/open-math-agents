import Mathlib

/-!
# a₁ = 1, aₙ₊₁ = 2(2aₙ + 1)/(aₙ + 3) is increasing

The question: given `a₁ = 1` and `aₙ₊₁ = 2(2aₙ + 1)/(aₙ + 3)`, show `aₙ ≤ aₙ₊₁`. Indexed from `0` here. By induction `1 ≤ aₙ < 2`, and `aₙ₊₁ − aₙ = (2 − aₙ)(aₙ + 1)/(aₙ + 3) ≥ 0`.

Source: https://math.stackexchange.com/questions/4305223
-/

namespace OMA.S_mse_4305223

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, a (n + 1) = 2 * (2 * a n + 1) / (a n + 3)) → Monotone a := by
  sorry

end OMA.S_mse_4305223
