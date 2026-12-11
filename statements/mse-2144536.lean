import Mathlib

/-!
# The sequence n²/(n + 1) is unbounded

The question: prove that the sequence `bₙ = n²/(n + 1)` is unbounded. Since `bₙ > 0`, unbounded means not bounded above. As `n² > (n − 1)(n + 1)`, `bₙ > n − 1`, which exceeds any `M` once `n > M + 1`.

Source: https://math.stackexchange.com/questions/2144536
-/

namespace OMA.S_mse_2144536

theorem main : ¬ ∃ M : ℝ, ∀ n : ℕ, (n : ℝ) ^ 2 / (n + 1) ≤ M := by
  sorry

end OMA.S_mse_2144536
