import Mathlib

/-!
# √(n² + 4) − n is strictly decreasing

The question: why is `aₙ = √(n² + 4) − n` strictly decreasing, by a simpler algebraic reason than the derivative? Stated for `n ∈ ℕ`. With `a = √(n² + 4)`, `n < a`, so `(n + 1)² + 4 < (a + 1)²`, that is `√((n + 1)² + 4) < a + 1`, which is `aₙ₊₁ < aₙ`.

Source: https://math.stackexchange.com/questions/2778826
-/

namespace OMA.S_mse_2778826

theorem main : StrictAnti (fun n : ℕ => Real.sqrt ((n : ℝ) ^ 2 + 4) - n) := by
  sorry

end OMA.S_mse_2778826
