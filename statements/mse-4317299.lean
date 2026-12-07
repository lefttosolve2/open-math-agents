import Mathlib

/-!
# a₁ = 1, aₙ₊₁ = (6aₙ + 3)/(aₙ + 4): aₙ < 3 and (aₙ) is increasing

The question: with `a₁ = 1` and `aₙ₊₁ = (6aₙ + 3)/(aₙ + 4)`, show that `aₙ < 3` and that the sequence is increasing. Indexed from `0` here. By induction `1 ≤ aₙ < 3`, and `aₙ₊₁ − aₙ = (3 − aₙ)(aₙ + 1)/(aₙ + 4) ≥ 0`.

Source: https://math.stackexchange.com/questions/4317299
-/

namespace OMA.S_mse_4317299

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, a (n + 1) = (6 * a n + 3) / (a n + 4)) → (∀ n, a n < 3) ∧ Monotone a := by
  sorry

end OMA.S_mse_4317299
