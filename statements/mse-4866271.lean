import Mathlib

/-!
# For k ∈ (0, 1) there is L > 0 with (1 + kt)/(1 − kt) ≤ e^{Lt} on [0, 1]

The question: show `∀ k ∈ (0, 1), ∃ L > 0, ∀ t ∈ [0, 1], (1 + kt)/(1 − kt) ≤ e^{Lt}`. Take `L = 2k/(1 − k)`: `(1 + kt)/(1 − kt) = 1 + 2kt/(1 − kt) ≤ 1 + Lt ≤ e^{Lt}`.

Source: https://math.stackexchange.com/questions/4866271
-/

namespace OMA.S_mse_4866271

theorem main : ∀ k : ℝ, 0 < k → k < 1 → ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 + k * t) / (1 - k * t) ≤ Real.exp (L * t) := by
  sorry

end OMA.S_mse_4866271
