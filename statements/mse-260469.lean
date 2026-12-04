import Mathlib

/-!
# The sequence y_0 = 1, y_{n+1} = 1/(2 + y_n) converges

The question defines `y₀ = 1`, `y_{n+1} = 1/(2 + yₙ)` and asks to show that `(yₙ)` converges.
Formalized here as: every real sequence with these two properties has a limit.

Source: https://math.stackexchange.com/questions/260469
-/

namespace OMA.S_mse_260469

theorem main : ∀ y : ℕ → ℝ, y 0 = 1 → (∀ n, y (n + 1) = 1 / (2 + y n)) → ∃ L : ℝ, Filter.Tendsto y Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_260469
