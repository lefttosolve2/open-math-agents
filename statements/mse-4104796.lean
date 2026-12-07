import Mathlib

/-!
# Every real number is a ratio p/q with p, q ∈ [−1, 1]

The question: prove without trigonometry that every real `y` can be written as `p/q` with `p, q ∈ [−1, 1]`. Take `p = y/(1 + |y|)` and `q = 1/(1 + |y|)`: both lie in `[−1, 1]`, `q ≠ 0`, and `p/q = y`.

Source: https://math.stackexchange.com/questions/4104796
-/

namespace OMA.S_mse_4104796

theorem main : ∀ y : ℝ, ∃ p q : ℝ, p ∈ Set.Icc (-1 : ℝ) 1 ∧ q ∈ Set.Icc (-1 : ℝ) 1 ∧ q ≠ 0 ∧ y = p / q := by
  sorry

end OMA.S_mse_4104796
