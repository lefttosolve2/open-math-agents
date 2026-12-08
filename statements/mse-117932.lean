import Mathlib

/-!
# x² + 4xy + y² = 1 has infinitely many integer solutions

The question: prove that `x² + 4xy + y² = 1` has infinitely many integer solutions. With `s₀ = 0`, `s₁ = 1`, `sₙ₊₂ = 4sₙ₊₁ − sₙ`, the quantity `sₙ₊₁² − 4sₙ₊₁sₙ + sₙ²` is invariant (equal to `1`), so every `(sₙ₊₁, −sₙ)` is a solution; `(sₙ)` is strictly increasing, so these solutions are distinct.

Source: https://math.stackexchange.com/questions/117932
-/

namespace OMA.S_mse_117932

theorem main : Set.Infinite {p : ℤ × ℤ | p.1 ^ 2 + 4 * p.1 * p.2 + p.2 ^ 2 = 1} := by
  sorry

end OMA.S_mse_117932
