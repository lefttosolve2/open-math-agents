import Mathlib

/-!
# n sin(1/n) > 0 for every positive integer n

The question: show that `aₙ = n sin(1/n)` is positive for all `n ∈ ℕ` (natural numbers start at `1` there, which is the hypothesis `1 ≤ n`). Since `0 < 1/n ≤ 1 < π`, `sin(1/n) > 0`.

Source: https://math.stackexchange.com/questions/1924125
-/

namespace OMA.S_mse_1924125

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) * Real.sin (1 / (n : ℝ)) := by
  sorry

end OMA.S_mse_1924125
