import Mathlib

/-!
# Σ_{n ≥ 2} 3/(n² + 3n) = 13/12

The question: decide whether `Σ_{n=2}^∞ 3/(n² + 3n)` converges and, if so, find its sum. It converges to `13/12`: `3/(n² + 3n) = 1/n − 1/(n + 3)`, so the sum telescopes to `1/2 + 1/3 + 1/4`. The index is shifted so that `n = 0` here stands for `n = 2`.

Source: https://math.stackexchange.com/questions/2194172
-/

namespace OMA.S_mse_2194172

theorem main : HasSum (fun n : ℕ => 3 / (((n : ℝ) + 2) ^ 2 + 3 * ((n : ℝ) + 2))) (13 / 12) := by
  sorry

end OMA.S_mse_2194172
