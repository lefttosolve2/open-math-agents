import Mathlib

/-!
# The sequence y₁ = 1, y_{n+1} = (2yₙ + 3)/4 is bounded

The question: show that the sequence with `y₁ = 1` and `y_{n+1} = (2yₙ + 3)/4` is bounded. Indexed from `0` here (`y 0 = 1`). By induction `1 ≤ yₙ ≤ 3/2` for every `n`, so `|yₙ| ≤ 3/2`.

Source: https://math.stackexchange.com/questions/925558
-/

namespace OMA.S_mse_925558

theorem main : ∀ y : ℕ → ℝ, y 0 = 1 → (∀ n, y (n + 1) = (2 * y n + 3) / 4) → ∃ M : ℝ, ∀ n, |y n| ≤ M := by
  sorry

end OMA.S_mse_925558
